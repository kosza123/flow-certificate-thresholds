module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-!
The product-set calculation in the admissible-character average. A CRT
identification of the actual residue set with this product is a separate step.
-/

open scoped BigOperators

@[expose] public section

namespace RitPrimeDensity

/-- After decomposition into local factors, one local average of absolute value
at most 1/3 bounds the absolute mean on the entire product. -/
theorem sum_character_product_le {I : Type*} [Fintype I] [DecidableEq I] {U : I → Type*}
    [∀ i, DecidableEq (U i)] (allowed : ∀ i, Finset (U i)) (χ : ∀ i, U i → ℝ)
    (hu : ∀ i, ∀ x ∈ allowed i, |χ i x| ≤ 1) (j : I)
    (hj : |∑ x ∈ allowed j, χ j x| ≤ ((allowed j).card : ℝ) / 3) :
    |∑ a ∈ Fintype.piFinset allowed, ∏ i, χ i (a i)| ≤
      ((Fintype.piFinset allowed).card : ℝ) / 3 := by
  have hcard : ((Fintype.piFinset allowed).card : ℝ) =
      ∏ i, ((allowed i).card : ℝ) := by
    exact_mod_cast Fintype.card_piFinset allowed
  rw [← Finset.prod_univ_sum, Finset.abs_prod, hcard]
  calc
    _ ≤ ∏ i, (if i = j then ((allowed i).card : ℝ) / 3 else (allowed i).card) := by
      apply Finset.prod_le_prod₀
      · intro _ _
        exact abs_nonneg _
      · intro i _
        by_cases hi : i = j
        · subst i
          simpa using hj
        · simp only [ite_eq_right hi]
          calc
            _ ≤ ∑ x ∈ allowed i, |χ i x| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _x ∈ allowed i, (1 : ℝ) := Finset.sum_le_sum (hu i)
            _ = _ := by simp
    _ = _ := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ (fun i => ((allowed i).card : ℝ))
          (Finset.mem_univ j), ite_eq_left rfl]
      have h : (∏ i ∈ Finset.univ.erase j,
           (if i = j then ((allowed i).card : ℝ) / 3 else (allowed i).card)) =
          ∏ i ∈ Finset.univ.erase j, ((allowed i).card : ℝ) := by
        apply Finset.prod_congr rfl
        intro i hi
        simp [(Finset.mem_erase.mp hi).1]
      rw [h]
      ring

end RitPrimeDensity
