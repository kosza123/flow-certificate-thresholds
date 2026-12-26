import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite energy of a Sidon set after replacing each mark with a block of length M.
All sums are finite. The values of u outside U are ignored.
-/

open Finset
noncomputable section
namespace SidonEnergy

def Sidon (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a ≠ b → a + d = b + c → a = c ∧ b = d

def h (A U : Finset ℕ) (u : ℕ → ℝ) (M s : ℕ) : ℝ :=
  ∑ a ∈ A, ∑ j ∈ range M, ∑ r ∈ U, if s = r + a*M + j then u r else 0

private def term (u : ℕ → ℝ) (M a s : ℕ) (i : ℕ × ℕ) : ℝ :=
  if s = i.2 + a*M + i.1 then u i.2 else 0

private def block (U : Finset ℕ) (u : ℕ → ℝ) (M a s : ℕ) : ℝ :=
  ∑ i ∈ range M ×ˢ U, term u M a s i

/-- All nonzero differences and a single representative of difference zero. -/
private def reps (A : Finset ℕ) (o : ℕ) :=
  (A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∨ p.1 = o)

private theorem pair_unique {A : Finset ℕ} (hA : Sidon A) {o : ℕ}
    {p q : ℕ × ℕ} (hp : p ∈ reps A o) (hq : q ∈ reps A o)
    (he : p.1 + q.2 = p.2 + q.1) : p = q := by
  obtain ⟨⟨ha,hb⟩,hp'⟩ := (show (p.1 ∈ A ∧ p.2 ∈ A) ∧ (p.1 ≠ p.2 ∨ p.1 = o) by
    simpa only [reps, mem_filter, mem_product] using hp)
  obtain ⟨⟨hc,hd⟩,hq'⟩ := (show (q.1 ∈ A ∧ q.2 ∈ A) ∧ (q.1 ≠ q.2 ∨ q.1 = o) by
    simpa only [reps, mem_filter, mem_product] using hq)
  by_cases hn : p.1 = p.2
  · apply Prod.ext <;> omega
  · exact Prod.ext_iff.mpr (hA _ ha _ hb _ hc _ hd hn he)

private theorem unique_strip {M a b j l : ℕ} (ha : j < M) (hb : l < M)
    (he : a*M + j = b*M + l) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · have hh := Nat.mul_le_mul_right M (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at hh
    omega
  · exact h
  · have hh := Nat.mul_le_mul_right M (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at hh
    omega

/-- With i=(j,r) and t fixed, at most one (s,(a,b),l) gives a collision. -/
private theorem one_collision (A S : Finset ℕ) (u : ℕ → ℝ) (M o : ℕ)
    (hA : Sidon A) (i : ℕ × ℕ) (t : ℕ) (hi : 0 ≤ u i.2) (ht : 0 ≤ u t) :
    ∑ x ∈ S ×ˢ reps A o, ∑ l ∈ range M,
      term u M x.2.1 x.1 i * term u M x.2.2 x.1 (l,t) ≤ u i.2 * u t := by
  let C := (S ×ˢ reps A o) ×ˢ range M
  let P (x : (ℕ × ℕ × ℕ) × ℕ) :=
    x.1.1 = i.2 + x.1.2.1*M + i.1 ∧ x.1.1 = t + x.1.2.2*M + x.2
  have uniq : ∀ x ∈ C, ∀ y ∈ C, P x → P y → x = y := by
    rintro ⟨⟨s,p⟩,l⟩ hx ⟨⟨s',q⟩,l'⟩ hy px py
    simp only [C, mem_product, mem_range] at hx hy
    simp only [P] at px py
    have he : (p.1+q.2)*M + l' = (p.2+q.1)*M + l := by
      simp only [Nat.add_mul]
      omega
    have hpq := pair_unique hA hx.1.2 hy.1.2 (unique_strip hy.2 hx.2 he)
    subst q
    have hss : s = s' := by omega
    have hll : l = l' := by omega
    subst s'
    subst l'
    rfl
  classical
  rw [← sum_product']
  change ∑ x ∈ C, term u M x.1.2.1 x.1.1 i * term u M x.1.2.2 x.1.1 (x.2,t) ≤ _
  by_cases hex : ∃ x ∈ C, P x
  · obtain ⟨x,hx,hpx⟩ := hex
    rw [sum_eq_single_of_mem x hx]
    · simp only [term]
      rw [ite_eq_left hpx.1, ite_eq_left hpx.2]
    · intro y hy hn
      have hy' := mt (uniq y hy x hx · hpx) hn
      simp only [term]
      unfold P at hy'
      split_ifs <;> simp_all only [zero_mul, mul_zero]
      tauto
  · rw [sum_eq_zero]
    · exact mul_nonneg hi ht
    · intro x hx
      have hpx : ¬ P x := fun h => hex ⟨x,hx,h⟩
      simp only [term]
      unfold P at hpx
      split_ifs <;> simp_all only [zero_mul, mul_zero]
      tauto


private theorem main_sum (A U S : Finset ℕ) (u : ℕ → ℝ) (M o : ℕ)
    (hA : Sidon A) (hu : ∀ r ∈ U, 0 ≤ u r) (hmass : ∑ r ∈ U, u r = 1) :
    ∑ s ∈ S, ∑ p ∈ reps A o, block U u M p.1 s * block U u M p.2 s ≤ (M:ℝ) := by
  rw [← sum_product']
  simp_rw [block, sum_mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ i ∈ range M ×ˢ U, ∑ t ∈ U, u i.2 * u t := by
      refine sum_le_sum (fun i hi => ?_)
      simp_rw [sum_product_right (range M) U]
      rw [sum_comm]
      exact sum_le_sum (fun t ht =>
        one_collision A S u M o hA i t (hu _ (mem_product.mp hi).2) (hu t ht))
    _ = _ := by
      simp_rw [← mul_sum, hmass, mul_one]
      rw [sum_product]
      simp [hmass]

private theorem column_bound (U S : Finset ℕ) (u : ℕ → ℝ) (M a j : ℕ) :
    ∑ s ∈ S, (∑ r ∈ U, term u M a s (j,r))^2 ≤ ∑ r ∈ U, u r ^ 2 := by
  calc
    _ = ∑ s ∈ S, ∑ r ∈ U, if s = r+a*M+j then u r ^ 2 else 0 := by
      refine sum_congr rfl (fun s _ => ?_)
      simp only [term]
      by_cases h : ∃ r ∈ U, s = r+a*M+j
      · obtain ⟨r, hr, hsr⟩ := h
        rw [sum_eq_single_of_mem r hr, sum_eq_single_of_mem r hr]
        · simp [hsr]
        · intro r' _ hn
          exact ite_eq_right (by omega)
        · intro r' _ hn
          exact ite_eq_right (by omega)
      · push Not at h
        rw [sum_eq_zero (fun r hr => ite_eq_right (h r hr)),
            sum_eq_zero (fun r hr => ite_eq_right (h r hr))]
        simp
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum (fun r _ => ?_)
      rw [sum_ite_eq']
      split
      · exact le_rfl
      · exact sq_nonneg _

private theorem diagonal_bound (U S : Finset ℕ) (u : ℕ → ℝ) (M a : ℕ) (hM : 0 < M) :
    ∑ s ∈ S, block U u M a s ^ 2 ≤ (M:ℝ)^2 * ∑ r ∈ U, u r ^ 2 := by
  calc
    _ ≤ ∑ s ∈ S, (M:ℝ) * ∑ j ∈ range M, (∑ r ∈ U, term u M a s (j,r)) ^ 2 := by
      refine sum_le_sum (fun s _ => ?_)
      rw [block, sum_product]
      simpa using sum_mul_sq_le_sq_mul_sq (range M) (fun _ => (1:ℝ))
        (fun j => ∑ r ∈ U, term u M a s (j,r))
    _ ≤ _ := by
      rw [← mul_sum, sum_comm, sq, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (le_of_lt (Nat.cast_pos.mpr hM))
      simpa using sum_le_card_nsmul (range M)
        (fun j => ∑ s ∈ S, (∑ r ∈ U, term u M a s (j,r)) ^ 2)
        (∑ r ∈ U, u r ^ 2) (fun j _ => column_bound U S u M a j)

private theorem separate (A : Finset ℕ) (o : ℕ) (f : ℕ → ℝ) :
    (∑ a ∈ A, f a)^2 =
       (∑ p ∈ reps A o, f p.1 * f p.2) + ∑ a ∈ A.erase o, f a^2 := by
  rw [sq, sum_mul_sum, ← sum_product']
  let pred := fun p : ℕ × ℕ => p.1 ≠ p.2 ∨ p.1 = o
  have rest : (A ×ˢ A).filter (fun p => ¬ pred p) =
      (A.erase o).image (fun a => (a,a)) := by
    ext ⟨a,b⟩
    simp only [mem_filter, mem_product, pred, not_or, not_not, mem_image, mem_erase,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha,hb⟩,hab,hao⟩
      exact ⟨a, ⟨hao,ha⟩, rfl, hab⟩
    · rintro ⟨x, ⟨hxo,hx⟩, rfl, rfl⟩
      exact ⟨⟨hx,hx⟩,rfl,hxo⟩
  rw [← sum_filter_add_sum_filter_not (A ×ˢ A) pred, rest, sum_image]
  · simp only [reps, pred, sq]
  · exact fun a _ b _ he => (Prod.mk.inj he).1

/-- Finite Sidon energy estimate with no support assumption beyond the set U. -/
theorem energy (A U S : Finset ℕ) (u : ℕ → ℝ) (M : ℕ)
    (hA : Sidon A) (hne : A.Nonempty) (hM : 0 < M)
    (hu : ∀ r ∈ U, 0 ≤ u r) (hmass : ∑ r ∈ U, u r = 1) :
    ∑ s ∈ S, h A U u M s ^ 2 ≤
      (M:ℝ) + ((A.card:ℝ)-1) * (M:ℝ)^2 * ∑ r ∈ U, u r ^ 2 := by
  obtain ⟨o, ho⟩ := hne
  have hb (s : ℕ) : h A U u M s = ∑ a ∈ A, block U u M a s := by
    simp only [h, block, sum_product, term]
  simp_rw [hb, separate A o]
  rw [sum_add_distrib]
  apply add_le_add (main_sum A U S u M o hA hu hmass)
  rw [sum_comm]
  have hcard : 1 ≤ A.card := card_pos.mpr ⟨o,ho⟩
  have aux := sum_le_card_nsmul (A.erase o)
    (fun a => ∑ s ∈ S, block U u M a s ^ 2)
    ((M:ℝ)^2 * ∑ r ∈ U, u r ^ 2) (fun a _ => diagonal_bound U S u M a hM)
  rw [card_erase_of_mem ho, nsmul_eq_mul, Nat.cast_sub hcard, Nat.cast_one, ← mul_assoc] at aux
  exact aux

end SidonEnergy
