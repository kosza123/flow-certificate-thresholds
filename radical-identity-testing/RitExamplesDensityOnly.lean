module

public import RitExamples
public import RitOrderNorm
public import RitSLP

/-!
# Concrete instances for the theorems without the Besicovitch and height hypotheses

* `BesicovitchPrimes` for `P = {2, 3}`, `D = 2`, and the injectivity hypothesis for
  `b = ![2, 3]`, `D = 6`, now without any hypothesis.
* Height bounds for the class of `x - 3` at `x = √2` (`b = ![2]`, `D = 2`): in the presentation
  ring and in the input order.
* The assembled theorems `rit_main_density_only`, `rit_main_order_density_only` and
  `rit_main_density_only_size` with every hypothesis discharged except `DensityHypothesis`, which
  is also discharged here for `K = 5`, `θ = 4/5` (candidates `3, 7, 11, 15, 19`).
-/

@[expose] public section

namespace Rit.Examples

open Rit Pres Circuit

/-- `BesicovitchPrimes` for `P = {2, 3}` and `D = 2`: `1, √2, √3, √6` are `ℚ`-linearly
independent. -/
theorem besicovitch_instance :
    LinearIndependent ℚ (fun e : ({2, 3} : Finset ℕ) → Fin 2 =>
      ∏ q : ({2, 3} : Finset ℕ), realRoot 2 (q : ℕ) ^ (e q : ℕ)) :=
  besicovitchPrimes {2, 3} 2 (by
    intro q hq
    rw [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> norm_num) (by norm_num)

/-- The injectivity hypothesis for `b = ![2, 3]`, `D = 6`, without hypotheses. -/
theorem reduction_instance_unconditional : BesicovitchInjective 2 6 ![2, 3] (by norm_num) :=
  reduction_instance besicovitchPrimes

/-- Radicand `a_0 = 2`. -/
def a2 : Fin 1 → ℕ := ![2]

/-- Root index `d_0 = 2`. -/
def d2 : Fin 1 → ℕ := ![2]

/-- `√2 = 2 ^ (1/2)` with the base `b_0 = 2`, `D = 2`, `e_00 = r_00 = 1`. -/
theorem pres_instance : IsCoherentPresentation (D := 2 ^ 1 * 1) (b := b2) a2 d2 c1 r1 r1 := by
  intro i
  fin_cases i
  refine ⟨by decide, Or.inr ⟨rfl, ?_, ?_⟩⟩
  · simp [a2, b2, r1]
  · intro j; fin_cases j; simp [d2, r1]

theorem b2_coprime : Pairwise fun i j => Nat.Coprime (b2 i) (b2 j) :=
  fun i j hij => absurd (Subsingleton.elim i j) hij

theorem b2_gt_one : ∀ j, 1 < b2 j := by
  intro j; fin_cases j; simp [b2]

theorem b2_not_power : ∀ j, ∀ c k : ℕ, c ^ k = b2 j → k = 1 := by
  intro j c k h
  fin_cases j
  exact (Nat.prime_two.pow_eq_iff.mp h).2

theorem b2_prod : ∏ j, b2 j ≤ 2 ^ 2 := by simp [b2]

theorem a2_le : ∀ i, a2 i ≤ 2 ^ 2 := by
  intro i; fin_cases i; simp [a2]

theorem d2_prod : ∏ i, d2 i ≤ 2 ^ 2 := by simp [d2]

theorem Cnz_size : Cnz.size = 3 := rfl

theorem Cnz_maxConst : Cnz.maxConst ≤ 2 ^ 2 := by decide

theorem Czero_maxConst : Czero.maxConst ≤ 2 ^ 2 := by decide

/-- Height bound in the presentation ring for `√2 - 3`:
`|N| ≤ 2 ^ (2 · (1 + 4 · 3)) = 2 ^ 26` (the true value is `7`). -/
theorem height_pres_instance :
    NormSizeBound (circuitClass (D := 2 ^ 1 * 1) (b := b2) Cnz c1 r1)
      ((2 ^ 1 * 1) ^ 1 * (1 * 1 + 2 * 2 * Cnz.size)) :=
  normSizeBound_of_presentation (by norm_num) (fun j => (b2_gt_one j).le) Cnz pres_instance 2 1
    (by norm_num) (by norm_num) b2_prod a2_le Cnz_maxConst

/-- Height bound in the input order for `√2 - 3`: `|N_A| ≤ 2 ^ (2 · (1 + 4 · 3))`. -/
theorem height_order_instance :
    (Algebra.norm ℤ (orderElem (D := 2 ^ 1 * 1) (b := b2) Cnz c1 r1)).natAbs ≤
      2 ^ ((∏ i, d2 i) * (1 * 1 + 2 * 2 * Cnz.size)) :=
  normSizeBound_order (by norm_num) besicovitchInjective_two' (fun j => (b2_gt_one j).le) Cnz
    pres_instance 2 1 (by norm_num) (by norm_num) b2_prod a2_le Cnz_maxConst

theorem original_Czero :
    Czero.eval (fun i => (a2 i : ℝ) ^ ((d2 i : ℝ)⁻¹)) = 0 := by
  rw [realValue_eq_original (by norm_num) Czero pres_instance]
  exact f3_instance_real_zero

theorem original_Cnz :
    Cnz.eval (fun i => (a2 i : ℝ) ^ ((d2 i : ℝ)⁻¹)) ≠ 0 := by
  rw [realValue_eq_original (by norm_num) Cnz pres_instance]
  exact realValue_Cnz_ne_zero

/-- `rit_main_density_only`, zero circuit `x * x - 2` at `x = √2`. -/
theorem densityOnly_instance_zero (p : ℕ) [Fact p.Prime] (w : Fin 1 → GaloisField p 2)
    (hw : ∀ j, w j ^ (2 ^ 1 * 1) = (b2 j : GaloisField p 2)) :
    Czero.eval (coherentInput 1 c1 r1 w) = 0 :=
  (rit_main_density_only 1 odd_one b2 b2_coprime b2_gt_one b2_not_power Czero a2 d2 c1 r1 r1
    pres_instance 2 1 (by norm_num) (by norm_num) b2_prod a2_le Czero_maxConst 5 (4 / 5)
    density_instance').1 original_Czero p w hw

open Classical in
/-- `rit_main_density_only`, nonzero circuit `x - 3` at `x = √2`: every hypothesis is
discharged. -/
theorem densityOnly_instance_nonzero
    (z : ∀ k (hk : Admissible (progModulus 1) 1 k),
      Fin 1 → Fp2 (candidate (progModulus 1) k) hk.1)
    (hz : ∀ k hk j, z k hk j ^ (2 ^ 1 * 1) = (b2 j : Fp2 (candidate (progModulus 1) k) hk.1)) :
    (4 / 5 : ℝ) * 5 - (((2 ^ 1 * 1) ^ 1 * (1 * 1 + 2 * 2 * Cnz.size) : ℕ) : ℝ) ≤
      (((Finset.Icc 1 5).filter (fun k => ∃ hk : Admissible (progModulus 1) 1 k,
        Cnz.eval (coherentInput 1 c1 r1 (z k hk)) ≠ 0)).card : ℝ) :=
  ((rit_main_density_only 1 odd_one b2 b2_coprime b2_gt_one b2_not_power Cnz a2 d2 c1 r1 r1
    pres_instance 2 1 (by norm_num) (by norm_num) b2_prod a2_le Cnz_maxConst 5 (4 / 5)
    density_instance').2.2 original_Cnz z hz).1

open Classical in
/-- `rit_main_order_density_only`, nonzero circuit `x - 3`. -/
theorem densityOnly_order_instance_nonzero
    (z : ∀ k (hk : Admissible (progModulus 1) 1 k),
      Fin 1 → Fp2 (candidate (progModulus 1) k) hk.1)
    (hz : ∀ k hk j, z k hk j ^ (2 ^ 1 * 1) = (b2 j : Fp2 (candidate (progModulus 1) k) hk.1)) :
    (4 / 5 : ℝ) * 5 - (((∏ i, d2 i) * (1 * 1 + 2 * 2 * Cnz.size) : ℕ) : ℝ) ≤
      (((Finset.Icc 1 5).filter (fun k => ∃ hk : Admissible (progModulus 1) 1 k,
        Cnz.eval (coherentInput 1 c1 r1 (z k hk)) ≠ 0)).card : ℝ) :=
  ((rit_main_order_density_only 1 odd_one b2 b2_coprime b2_gt_one b2_not_power Cnz a2 d2 c1 r1
    r1 pres_instance 2 1 (by norm_num) (by norm_num) b2_prod a2_le Cnz_maxConst 5 (4 / 5)
    density_instance').2.2 original_Cnz z hz).1

open Classical in
/-- `rit_main_density_only_size` with `σ = 2`, nonzero circuit `x - 3`. -/
theorem densityOnly_size_instance_nonzero
    (z : ∀ k (hk : Admissible (progModulus 1) 1 k),
      Fin 1 → Fp2 (candidate (progModulus 1) k) hk.1)
    (hz : ∀ k hk j, z k hk j ^ (2 ^ 1 * 1) = (b2 j : Fp2 (candidate (progModulus 1) k) hk.1)) :
    (4 / 5 : ℝ) * 5 - ((3 * 2 * 4 ^ 2 : ℕ) : ℝ) ≤
      (((Finset.Icc 1 5).filter (fun k => ∃ hk : Admissible (progModulus 1) 1 k,
        Cnz.eval (coherentInput 1 c1 r1 (z k hk)) ≠ 0)).card : ℝ) :=
  ((rit_main_density_only_size 1 odd_one b2 b2_coprime b2_gt_one b2_not_power Cnz a2 d2 c1 r1
    r1 pres_instance 2 (by norm_num) (by norm_num) (by norm_num) b2_prod a2_le d2_prod
    Cnz_maxConst (by rw [Cnz_size]; norm_num) 5 (4 / 5) density_instance').2.2 original_Cnz z hz).1

/-- Root families exist at the admissible candidate `k = 2` (`p = 7`), from
`rit_main_density_only`. -/
theorem densityOnly_instance_roots :
    ∃ w : Fin 1 → Fp2 (candidate (progModulus 1) 2) admissible_two.1,
      ∀ j, w j ^ (2 ^ 1 * 1) = (b2 j : Fp2 (candidate (progModulus 1) 2) admissible_two.1) :=
  (rit_main_density_only 1 odd_one b2 b2_coprime b2_gt_one b2_not_power Cnz a2 d2 c1 r1 r1
    pres_instance 2 1 (by norm_num) (by norm_num) b2_prod a2_le Cnz_maxConst 5 (4 / 5)
    density_instance').2.1 2 admissible_two

/-- The program `g₀ = x, g₁ = 3, g₂ = g₀ - g₁` unfolds to the trees `x`, `3`, `x - 3`. -/
theorem slp_instance :
    unfold [SLPGate.input (0 : Fin 1), SLPGate.const 3, SLPGate.sub 0 1] =
      [Circuit.input 0, Circuit.const 3, Cnz] := rfl

/-- The unfolded tree `x - 3` of that program satisfies the size hypotheses with `σ = 4`. -/
theorem slp_size_instance : Cnz.size ≤ 2 ^ 4 ∧ Cnz.maxConst ≤ 2 ^ 4 :=
  unfold_size_hyps [SLPGate.input (0 : Fin 1), SLPGate.const 3, SLPGate.sub 0 1] 4 (by decide)
    (by decide) (by rw [slp_instance]; simp)

end Rit.Examples
