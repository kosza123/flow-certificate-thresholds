import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.NatDivisors

/-!
# A necessary density bound for a cover of period N

Each modulus has a single assigned residue. Counting its class inside one
period gives an integer form of the density bound, without division in ℚ.
-/

namespace M8Density

open Finset

/-- A class modulo a divisor `d` occupies at most `N / d` places in a period.
The quotient `z / d` determines a member `z` because its remainder is fixed. -/
theorem class_card_le {N d : ℕ} (hN : 0 < N) (hd : d ∣ N) (a : ℕ) :
    ((range N).filter fun z => z % d = a % d).card ≤ N / d := by
  have hp := Nat.pos_of_dvd_of_pos hd hN
  let f := fun k => a % d + d * k
  have hs : (range N).filter (fun z => z % d = a % d) ⊆ (range (N / d)).image f := by
    intro z hz
    obtain ⟨hz, hr⟩ := mem_filter.mp hz
    refine mem_image.mpr ⟨z / d, mem_range.mpr ?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hp, Nat.div_mul_cancel hd]
      exact mem_range.mp hz
    · unfold f
      rw [← hr, Nat.mod_add_div]
  exact (card_le_card hs).trans (card_image_le.trans (card_range _).le)

/-- A cover must have total density at least one, even if classes overlap.
The sum contains one summand per eligible divisor. -/
theorem necessary (N : ℕ) (hN : 0 < N) (r : ℕ → ℕ)
    (h : ∀ z : Fin N, ∃ d ∈ Nat.divisors N, 8 ≤ d ∧ z.val % d = r d % d) :
    N ≤ ∑ d ∈ (Nat.divisors N).filter (fun d => 8 ≤ d), N / d := by
  let D := (Nat.divisors N).filter (fun d => 8 ≤ d)
  let C := fun d => (range N).filter (fun z => z % d = r d % d)
  have hc : range N ⊆ D.biUnion C := by
    intro z hz
    obtain ⟨d, hd, h8, hmod⟩ := h ⟨z, mem_range.mp hz⟩
    exact mem_biUnion.mpr ⟨d, mem_filter.mpr ⟨hd, h8⟩, mem_filter.mpr ⟨hz, hmod⟩⟩
  calc
    N = (range N).card := (card_range N).symm
    _ ≤ (D.biUnion C).card := card_le_card hc
    _ ≤ ∑ d ∈ D, (C d).card := card_biUnion_le
    _ ≤ ∑ d ∈ D, N / d := sum_le_sum fun d hd =>
      class_card_le hN (Nat.mem_divisors.mp (mem_filter.mp hd).1).1 (r d)

end M8Density
