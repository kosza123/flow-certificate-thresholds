import Energy
import ScaledData
import Limit

/-! # A finite two-scale Sidon inequality for arbitrary certified WT data. -/
open Finset
namespace Sidon
noncomputable section

theorem weighted_cs (k n : ℕ) (p : ℕ → ℝ) (u v : ℕ → ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (∑ i ∈ range k, p i * ∑ s ∈ range n, u i s * v i s)^2 ≤
    (∑ i ∈ range k, p i * ∑ s ∈ range n, u i s ^ 2) *
    (∑ i ∈ range k, p i * ∑ s ∈ range n, v i s ^ 2) := by
  have hc := sum_mul_sq_le_sq_mul_sq ((range k) ×ˢ (range n))
    (fun z => Real.sqrt (p z.1) * u z.1 z.2)
    (fun z => Real.sqrt (p z.1) * v z.1 z.2)
  have he (i s : ℕ) :
      Real.sqrt (p i) * u i s * (Real.sqrt (p i) * v i s) = p i * (u i s * v i s) := by
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hp i)]
  simp only [sum_product, he, mul_pow, Real.sq_sqrt (hp _), ← mul_sum] at hc
  exact hc

variable {T : Finset ℕ} {D L M S : ℕ} {d : Data}

theorem shift_lt (hTD : ∀ a ∈ T, a ≤ D) (hDS : (D+1)*M ≤ S)
    {a j : ℕ} (ha : a ∈ T) (hj : j ∈ range M) : a*M+j < S := by
  have ham := Nat.mul_le_mul_right M (hTD a ha)
  rw [Nat.add_mul, one_mul] at hDS
  rw [mem_range] at hj
  omega

theorem dot_h (n : ℕ) (w z : ℕ → ℝ)
    (hTD : ∀ a ∈ T, a ≤ D) (hDS : (D+1)*M ≤ S) :
    ∑ s ∈ range (S+n), SidonEnergy.h T (range n) w M s * z s =
    ∑ a ∈ T, ∑ j ∈ range M, ∑ r ∈ range n, w r * z (r+(a*M+j)) := by
  simp only [SidonEnergy.h, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  have hq := shift_lt hTD hDS ha hj
  have hm : r + a*M + j ∈ range (S+n) := by
    rw [mem_range] at hr ⊢
    omega
  simp only [ite_mul, zero_mul]
  rw [sum_ite_eq']
  simp [hm, ← Nat.add_assoc]

def F (d : Data) (T : Finset ℕ) (L M i : ℕ) :=
  SidonEnergy.h T (range (d.n*L)) (d.W L i) M

theorem cross_lower (v : d.Valid) (hL : 0 < L)
    (hS : 2*d.n*L ≤ S) (hTD : ∀ a ∈ T, a ≤ D) (hDS : (D+1)*M ≤ S) :
    (T.card : ℝ) * M ≤
    ∑ i ∈ range d.k, d.P i * ∑ s ∈ range (S+d.n*L), F d T L M i s * d.Z L S i s := by
  simp only [F, dot_h _ _ _ hTD hDS, mul_sum]
  rw [sum_comm]
  have hcount : (T.card : ℝ)*M = ∑ _a ∈ T, ∑ _j ∈ range M, (1:ℝ) := by simp
  rw [hcount]
  refine sum_le_sum fun a ha => ?_
  rw [sum_comm]
  refine sum_le_sum fun j hj => ?_
  simpa only [mul_sum] using v.WZ hL hS _ (shift_lt hTD hDS ha hj)

theorem upper_energy (v : d.Valid) (hT : SidonEnergy.Sidon T) (hne : T.Nonempty)
    (hL : 0 < L) (hM : 0 < M) (S : ℕ) :
    (∑ i ∈ range d.k, d.P i * ∑ s ∈ range (S+d.n*L), F d T L M i s ^ 2) ≤
    (M:ℝ)+((T.card:ℝ)-1)*(M:ℝ)^2*d.B/((d.n:ℝ)*L) := by
  refine le_trans (sum_le_sum (s := range d.k) (fun i hi =>
    mul_le_mul_of_nonneg_left (SidonEnergy.energy T (range (d.n*L)) (range (S+d.n*L))
      (d.W L i) M hT hne hM (fun r _ => d.Wnonneg L i r) (v.sumW hL i (mem_range.mp hi)))
         (d.Pnonneg i))) ?_
  simp only [mul_add, sum_add_distrib, ← sum_mul, v.sumP, one_mul]
  rw [show ((T.card:ℝ)-1)*(M:ℝ)^2*d.B/((d.n:ℝ)*L) =
      ((T.card:ℝ)-1)*(M:ℝ)^2*(d.B/((d.n:ℝ)*L)) by ring, ← v.Wenergy hL, mul_sum]
  exact le_of_eq (congrArg ((M:ℝ) + ·) (sum_congr rfl (fun _ _ => mul_left_comm _ _ _)))

theorem profile (v : d.Valid) (hT : SidonEnergy.Sidon T)
    (hne : T.Nonempty) (hTD : ∀ a ∈ T, a ≤ D)
    (R : ℝ) (hR : 0 < R) :
    (T.card:ℝ)^2 ≤ (1+((T.card:ℝ)-1)*d.B/R)*(max ((D:ℝ)+1) (2*R)+d.A*R) := by
  refine passage v.npos _ _ _ ?_ R hR
  intro L M S hL hM hS hDS
  have hp := cross_lower v hL hS hTD hDS
  have hcs := weighted_cs d.k (S+d.n*L) d.P (F d T L M) (d.Z L S) d.Pnonneg
  rw [v.Zenergy hL hS] at hcs
  have ha := v.apos
  exact (pow_le_pow_left₀ (by positivity) hp 2).trans
    (hcs.trans (mul_le_mul_of_nonneg_right (upper_energy v hT hne hL hM S) (by positivity)))

theorem interval_bound (v : d.Valid) (c r : ℝ) (hc : 0 < c) (hr : 0 < r)
    (hcr : c+2*r ≤ 557/100) (hA : d.A*r ≤ c) (hB : d.B ≤ c*r)
    (hT : SidonEnergy.Sidon T) (hTD : ∀ a ∈ T, a ≤ D) (hk : 30 ≤ T.card) :
    ((T.card:ℝ) - c*Real.sqrt ((T.card:ℝ)-1))^2 ≤ (D:ℝ)+1 := by
  have hne : T.Nonempty := card_pos.mp (by omega)
  exact optimize _ d.A d.B c r (by exact_mod_cast hk) hc hr hcr hA hB v.bpos.le
    (profile v hT hne hTD)

end
end Sidon
