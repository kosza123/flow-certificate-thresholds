import Bounds
import LimitGamma
import EnergyGamma

open Finset
namespace Sidon
noncomputable section

variable {T : Finset ℕ} {D L M S g : ℕ} {d : Data}

theorem upper_gamma (v : d.Valid) (hT : GammaEnergy.Golomb T g) (hg : g ≤ T.card)
    (hL : 0 < L) (hM : 0 < M) (S : ℕ) :
    (∑ i ∈ range d.k, d.P i * ∑ s ∈ range (S+d.n*L), F d T L M i s ^ 2) ≤
    (g:ℝ)*M+((T.card:ℝ)-g)*(M:ℝ)^2*d.B/((d.n:ℝ)*L) := by
  refine le_trans (sum_le_sum (s := range d.k) (fun i hi =>
    mul_le_mul_of_nonneg_left (GammaEnergy.energy T (range (d.n*L)) (range (S+d.n*L))
      (d.W L i) M g hT hg hM (fun r _ => d.Wnonneg L i r) (v.sumW hL i (mem_range.mp hi)))
         (d.Pnonneg i))) ?_
  simp only [mul_add, sum_add_distrib, ← sum_mul, v.sumP, one_mul]
  rw [show ((T.card:ℝ)-g)*(M:ℝ)^2*d.B/((d.n:ℝ)*L) =
      ((T.card:ℝ)-g)*(M:ℝ)^2*(d.B/((d.n:ℝ)*L)) by ring, ← v.Wenergy hL, mul_sum]
  exact le_of_eq (congrArg ((g:ℝ)*M + ·) (sum_congr rfl (fun _ _ => mul_left_comm _ _ _)))

theorem profile_gamma (v : d.Valid) (hT : GammaEnergy.Golomb T g)
    (hg : g ≤ T.card) (hTD : ∀ a ∈ T, a ≤ D)
    (R : ℝ) (hR : 0 < R) :
    (T.card:ℝ)^2 ≤ (g+((T.card:ℝ)-g)*d.B/R)*(max ((D:ℝ)+1) (2*R)+d.A*R) := by
  refine passageGamma v.npos _ _ _ _ ?_ R hR
  intro L M S hL hM hS hDS
  have hp := cross_lower v hL hS hTD hDS
  have hcs := weighted_cs d.k (S+d.n*L) d.P (F d T L M) (d.Z L S) d.Pnonneg
  rw [v.Zenergy hL hS] at hcs
  have ha := v.apos
  exact (pow_le_pow_left₀ (by positivity) hp 2).trans
    (hcs.trans (mul_le_mul_of_nonneg_right (upper_gamma v hT hg hL hM S) (by positivity)))

theorem interval_gamma (v : d.Valid) (c r : ℝ) (hc : 0 < c) (hr : 0 < r)
    (hcr : c+2*r ≤ 557/100) (hA : d.A*r ≤ c) (hB : d.B ≤ c*r)
    (hT : GammaEnergy.Golomb T g) (hg : 1 ≤ g) (hgk : g < T.card)
    (hTD : ∀ a ∈ T, a ≤ D) (hk : 30 ≤ T.card) :
    ((T.card:ℝ) - c*Real.sqrt ((T.card:ℝ)-g))^2 ≤ g*((D:ℝ)+1) := by
  exact optimizeGamma _ _ d.A d.B c r (by exact_mod_cast hk) (by exact_mod_cast hg)
    (by exact_mod_cast hgk) hc hr hcr hA hB v.bpos.le (profile_gamma v hT hgk.le hTD)

end
end Sidon
