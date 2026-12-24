module

public import KStruct.Small

/- Module-system port for Palomar. See NOTICE for source and changes. -/
@[expose] public section


/-!
# (U5) `T(4) = T(3, 4) = 5` and the cutoff example

* `numTrees_three_mult` : on three vertices, `τ = xy + xz + yz` with `x + y + z = m`;
* `numTrees_le_five_of_four` : every loopless multigraph with four edges has at most `5` trees;
* `Tmax_four : Tmax 4 = 5`, `Tnm_three_four : Tnm 3 4 = 5`;
* `tri211_cutoff` : the triangle with multiplicities `(2,1,1)` attains `T(4)`, its two vertices of
  the double edge have degree `3` and are joined by exactly two edges, and `8 τ = 40 > 35 = 7 T(4)`:
  the hypothesis `m ≥ 5` of `eight_tau_le_seven` cannot be dropped.

Credits: Filip Majchrzak's work with GPT (OpenAI); formalisation — Claude sessions.
-/

open Matrix Finset Kenyon Delta5

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace KStruct

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem numTrees_three_mult (src tgt : E → V) (hloop : ∀ e, src e ≠ tgt e)
    (h3 : Fintype.card V = 3) :
    ∃ x y z : ℕ, x + y + z = Fintype.card E ∧ numTrees src tgt = x * y + x * z + y * z := by
  classical
  set σ : Fin 3 ≃ V := (Fintype.equivFinOfCardEq h3).symm
  have hτ := numTrees_three hloop σ
  have hsum := sum_deg hloop (src := src) (tgt := tgt)
  have hdeg : ∀ i, deg src tgt (σ i) = ∑ j : Fin 3, mult src tgt (σ i) (σ j) := by
    intro i; rw [deg_eq_sum_mult hloop, ← Equiv.sum_comp σ]
  have hs : ∑ v, deg src tgt v = ∑ i : Fin 3, deg src tgt (σ i) := (Equiv.sum_comp σ _).symm
  rw [hs] at hsum
  have d0 := hdeg 0; have d1 := hdeg 1; have d2 := hdeg 2
  simp only [Fin.sum_univ_three, mult_self hloop, mult_comm src tgt (σ 1) (σ 0),
    mult_comm src tgt (σ 2) (σ 0), mult_comm src tgt (σ 2) (σ 1), zero_add, add_zero]
    at d0 d1 d2 hsum
  rw [d1, d2] at hτ
  rw [d0, d1, d2] at hsum
  refine ⟨mult src tgt (σ 0) (σ 1), mult src tgt (σ 0) (σ 2), mult src tgt (σ 1) (σ 2),
    by omega, ?_⟩
  have : (numTrees src tgt : ℝ) = ((mult src tgt (σ 0) (σ 1) * mult src tgt (σ 0) (σ 2)
      + mult src tgt (σ 0) (σ 1) * mult src tgt (σ 1) (σ 2)
      + mult src tgt (σ 0) (σ 2) * mult src tgt (σ 1) (σ 2) : ℕ) : ℝ) := by
    rw [hτ]; push_cast; ring
  exact_mod_cast this

/-- **Four edges, at most five spanning trees.** -/
theorem numTrees_le_five_of_four (src tgt : E → V) (hloop : ∀ e, src e ≠ tgt e)
    (h4 : Fintype.card E = 4) : numTrees src tgt ≤ 5 := by
  classical
  by_cases h3 : Fintype.card V = 3
  · obtain ⟨x, y, z, hs, hτ⟩ := numTrees_three_mult src tgt hloop h3
    rw [h4] at hs
    rw [hτ]
    have : (x + y + z) ^ 2 = 16 := by rw [hs]; norm_num
    nlinarith [sq_nonneg ((x : ℤ) - y), sq_nonneg ((x : ℤ) - z), sq_nonneg ((y : ℤ) - z)]
  · have hch := numTrees_le_choose src tgt
    rw [h4] at hch
    have : (4 : ℕ).choose (Fintype.card V - 1) ≤ 4 := by
      rcases Nat.lt_or_ge (Fintype.card V - 1) 5 with h | h
      · have : Fintype.card V - 1 ≠ 2 := by omega
        interval_cases (Fintype.card V - 1) <;> simp_all [Nat.choose]
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; omega
    omega

/-- The triangle with multiplicities `(2, 1, 1)`. -/
def tri211Src : Fin 4 → Fin 3 := ![0, 0, 1, 0]
def tri211Tgt : Fin 4 → Fin 3 := ![1, 1, 2, 2]

theorem tri211_loopless : ∀ e, tri211Src e ≠ tri211Tgt e := by decide

theorem numTrees_tri211 : numTrees tri211Src tri211Tgt = 5 := by
  have h := numTrees_three tri211_loopless (Equiv.refl _)
  have hd1 : deg tri211Src tri211Tgt 1 = 3 := by decide
  have hd2 : deg tri211Src tri211Tgt 2 = 2 := by decide
  have hm : mult tri211Src tri211Tgt 1 2 = 1 := by decide
  simp only [Equiv.refl_apply, hd1, hd2, hm] at h
  norm_num at h
  exact_mod_cast h

/-- **`T(4) = 5`.** -/
theorem Tmax_four : Tmax 4 = 5 := by
  apply le_antisymm
  · refine csSup_le (treeCounts_nonempty 4) ?_
    rintro n ⟨V', E', _, _, s, t, hE, hl, rfl⟩
    classical
    exact numTrees_le_five_of_four s t hl hE
  · have h := le_Tmax tri211Src tri211Tgt tri211_loopless
    rw [numTrees_tri211, Fintype.card_fin] at h
    exact h

/-- **`T(3, 4) = 5`.** -/
theorem Tnm_three_four : Tnm 3 4 = 5 := by
  apply le_antisymm
  · refine csSup_le ⟨_, Fin 3, Fin 4, inferInstance, inferInstance, tri211Src, tri211Tgt, rfl, rfl,
      tri211_loopless, rfl⟩ ?_
    rintro n ⟨V', E', _, _, s, t, -, hE, hl, rfl⟩
    classical
    exact numTrees_le_five_of_four s t hl hE
  · have h := le_Tnm tri211Src tri211Tgt tri211_loopless
    rw [numTrees_tri211] at h
    simpa using h

/-- **Cutoff example.** -/
theorem tri211_cutoff :
    numTrees tri211Src tri211Tgt = Tmax 4 ∧
    deg tri211Src tri211Tgt 0 = 3 ∧ deg tri211Src tri211Tgt 1 = 3 ∧
    (univ.filter fun e => (tri211Src e = 0 ∧ tri211Tgt e = 1)
        ∨ (tri211Src e = 1 ∧ tri211Tgt e = 0)).card = 2 ∧
    7 * Tmax 4 < 8 * numTrees tri211Src tri211Tgt := by
  rw [numTrees_tri211, Tmax_four]
  refine ⟨rfl, by decide, by decide, by decide, by norm_num⟩

end KStruct
