module

public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.Tactic

/-!
A uniform zero-free real neighbourhood of 1 for the characters with conductor
dividing 24. This uses unconditional nonvanishing at 1 and finiteness at bounded
level. It does not assert positivity on the entire positive real axis.
-/

open Filter
open scoped Topology BigOperators

@[expose] public section

namespace RitPrimeDensity

private theorem fixedLevel_eventually_nonvanishing (f : ℕ) [NeZero f] :
    ∀ᶠ s : ℝ in 𝓝 1, ∀ χ : DirichletCharacter ℂ f, χ ≠ 1 →
      χ.LFunction (s : ℂ) ≠ 0 := by
  classical
  have h (χ : DirichletCharacter ℂ f) :
      ∀ᶠ s : ℝ in 𝓝 1, χ ≠ 1 → χ.LFunction (s : ℂ) ≠ 0 := by
    by_cases hχ : χ = 1
    · exact Filter.Eventually.of_forall fun _ h => False.elim (h hχ)
    · have hcont : Continuous fun s : ℝ => χ.LFunction (s : ℂ) :=
        (DirichletCharacter.differentiable_LFunction hχ).continuous.comp
          Complex.continuous_ofReal
      have hne : χ.LFunction ((1 : ℝ) : ℂ) ≠ 0 := by
        simpa using DirichletCharacter.LFunction_apply_one_ne_zero hχ
      exact (hcont.continuousAt.eventually_ne hne).mono fun _ hs _ => hs
  have hall := (Filter.eventually_all_finite
    (Set.finite_univ : (Set.univ : Set (DirichletCharacter ℂ f)).Finite)).2 fun χ _ => h χ
  exact hall.mono fun _ hs χ => hs χ (Set.mem_univ _)

private theorem smallLevel_gap :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ (j : Fin 24) (χ : DirichletCharacter ℂ (j.val + 1)), χ ≠ 1 →
        ∀ β : ℝ, 1 - δ ≤ β → β ≤ 1 → χ.LFunction (β : ℂ) ≠ 0 := by
  have h := (Filter.eventually_all_finite (Set.finite_univ : (Set.univ : Set (Fin 24)).Finite)).2
    fun j _ => fixedLevel_eventually_nonvanishing (j.val + 1)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp h
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδr : δ ≤ r / 2 := min_le_left _ _
  refine ⟨δ, lt_min (by linarith) (by norm_num), min_le_right _ _, ?_⟩
  intro j χ hχ β hlo hhi
  have hdist : dist β (1 : ℝ) < r := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hhi)]
    linarith
  exact hball hdist j (Set.mem_univ _) χ hχ

private theorem euler_factor_nonzero {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    {p : ℕ} (hp : p.Prime) {β : ℝ} (hβ : 0 < β) :
    1 - χ p * (p : ℂ) ^ (-(β : ℂ)) ≠ 0 := by
  have hpNorm : ‖(p : ℂ) ^ (-(β : ℂ))‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos]
    simp only [Complex.neg_re, Complex.ofReal_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have hmul : ‖χ p * (p : ℂ) ^ (-(β : ℂ))‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans_lt hpNorm
  intro hz
  have hone : χ p * (p : ℂ) ^ (-(β : ℂ)) = 1 := (sub_eq_zero.mp hz).symm
  rw [hone, norm_one] at hmul
  exact (lt_irrefl (1 : ℝ)) hmul

/-- An induced, nonprincipal character of level q and conductor dividing 24 has
    no real zero on [1-δ,1], for a single δ that is independent of q. -/
theorem smallConductor_gap :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ ≠ 1 → χ.conductor ∣ 24 →
        ∀ β : ℝ, 1 - δ ≤ β → β ≤ 1 → χ.LFunction (β : ℂ) ≠ 0 := by
  obtain ⟨δ, hδ, hδ', hsmall⟩ := smallLevel_gap
  refine ⟨δ, hδ, hδ', ?_⟩
  intro q hq χ hχ hf β hlo hhi
  have hβ : 0 < β := by linarith
  have hf24 : χ.conductor ≤ 24 := Nat.le_of_dvd (by decide) hf
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have anySmall (f : ℕ) [NeZero f] (hf : f ≤ 24)
      (ψ : DirichletCharacter ℂ f) (hψ : ψ ≠ 1) : ψ.LFunction (β : ℂ) ≠ 0 := by
    cases f with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => exact hsmall ⟨n, by omega⟩ ψ hψ β hlo hhi
  have hψ : χ.primitiveCharacter ≠ 1 := by
    intro heq
    apply hχ
    rw [← χ.changeLevel_primitiveCharacter, heq, DirichletCharacter.changeLevel_one]
  have hnonzero : χ.primitiveCharacter.LFunction (β : ℂ) ≠ 0 :=
    anySmall χ.conductor hf24 χ.primitiveCharacter hψ
  rw [← χ.changeLevel_primitiveCharacter, DirichletCharacter.LFunction_changeLevel _ _
    (Or.inl hψ)]
  exact mul_ne_zero hnonzero <| Finset.prod_ne_zero_iff.mpr fun p hp =>
    euler_factor_nonzero _ (Nat.prime_of_mem_primeFactors hp) hβ

end RitPrimeDensity
