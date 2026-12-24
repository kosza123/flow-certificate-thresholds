module

public import RitPrimeDensity
public import RitSmallConductor
public import RitDensity

/-!
The exact Lean statement that connects the analytic estimate to the RIT package.
The prime number theorem in arithmetic progressions and the finite
character-mean/conductor dichotomy are explicit hypotheses of the main result.
-/

open scoped BigOperators

@[expose] public section

namespace RitPrimeDensity

structure ExceptionalZero (q : ℕ) [NeZero q] where
  beta : ℝ
  character : DirichletCharacter ℂ q
  nonprincipal : character ≠ 1
  quadratic : character ^ 2 = 1
  zero : character.LFunction (beta : ℂ) = 0
  lt_one : beta < 1
  cutoff : 1 - 1 / (13 * Real.log (3 * (q : ℝ))) ≤ beta

noncomputable def mainTerm {q : ℕ} [NeZero q] (e : Option (ExceptionalZero q))
    (x a : ℕ) : ℝ :=
  match e with
  | none => 1
  | some z => 1 - (z.character (a : ZMod q)).re * ((x : ℝ) ^ (z.beta - 1) / z.beta)

/-- The integer-x specialization of the relative estimate in Thorner–Zaman,
    Corollary 1.4 and Remark 1.5, with the data for McCurley's exceptional zero.
    The same constants and the same exceptional data are used across all x and a. -/
def ProgressionEstimate : Prop :=
  ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
    ∀ q : ℕ, ∀ [NeZero q], 4 ≤ q →
      ∃ e : Option (ExceptionalZero q), ∀ x a : ℕ, q ^ 12 ≤ x → Nat.Coprime a q →
        |classWeight q x (a % q) - mainTerm e x a * ((x : ℝ) / q.totient)| ≤
          mainTerm e x a * ((x : ℝ) / q.totient) * (c * progressionError d q x)

/-- Arithmetic part of the proof in the paper. These two alternatives only
    need to hold for characters with exceptional-zero data. -/
def AdmissibleCharacterDichotomy : Prop :=
  ∀ (t N : ℕ), 2 ≤ t → Odd N → Squarefree N →
    ∀ [NeZero (2 ^ t * N)] (z : ExceptionalZero (2 ^ t * N)),
      (∑ a ∈ admissibleClasses (2 ^ t) N,
        (z.character (a : ZMod (2 ^ t * N))).re) ≤
          ((admissibleClasses (2 ^ t) N).card : ℝ) / 3 ∨ z.character.conductor ∣ 24

/-- Proposition "Density of admissible primes" at integer x, from its two
    remaining inputs. The quantified power C is uniform in the moduli. -/
theorem admissiblePrimeDensity_of_progressions
    (hprogressions : ProgressionEstimate) (hdichotomy : AdmissibleCharacterDichotomy) :
    ∃ C : ℕ, 12 ≤ C ∧ ∀ t N x : ℕ, 2 ≤ t → Odd N → Squarefree N →
      (2 ^ t * N) ^ C ≤ x →
      let q := 2 ^ t * N
      let classes := admissibleClasses (2 ^ t) N
      (classes.card : ℝ) / q.totient * x / 4 ≤ totalWeight q x classes ∧
        (classes.card : ℝ) / q.totient * x / (4 * Real.log (x : ℝ)) ≤
          (primesInClasses q x classes).card := by
  obtain ⟨c, d, hc, hd, hTZ⟩ := hprogressions
  obtain ⟨A, hA, herror⟩ := progressionError_small hc hd
  obtain ⟨δ, hδ, _, hgap⟩ := smallConductor_gap
  obtain ⟨B, _, hshift⟩ := exceptionalFactor_small_of_gap hδ
  refine ⟨max A B, hA.trans (le_max_left _ _), ?_⟩
  intro t N x ht hN hs hx
  dsimp only at hx ⊢
  let q := 2 ^ t * N
  let classes := admissibleClasses (2 ^ t) N
  have hNpos : 0 < N := by
    obtain ⟨b, hb⟩ := hN
    omega
  have hbase : 4 ≤ (2 : ℕ) ^ t := by
    exact pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) ht
  have hq : 4 ≤ q := by
    dsimp [q]
    exact hbase.trans (Nat.le_mul_of_pos_right _ hNpos)
  let _ : NeZero q := ⟨by omega⟩
  have hxA : q ^ A ≤ x := (pow_le_pow_right₀ (by omega : 1 ≤ q) (le_max_left _ _)).trans hx
  have hxB : q ^ B ≤ x := (pow_le_pow_right₀ (by omega : 1 ≤ q) (le_max_right _ _)).trans hx
  have hx12 : q ^ 12 ≤ x := (pow_le_pow_right₀ (by omega : 1 ≤ q) hA).trans hxA
  have hxgt : 1 < x := by
    have hh : q ^ (1 : ℕ) ≤ q ^ 12 := pow_le_pow_right₀ (by omega) (by decide)
    rw [pow_one] at hh
    omega
  have hφ : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  let ε := c * progressionError d q x
  have hε : 0 ≤ ε := by
    dsimp [ε, progressionError]
    positivity
  have hε' : ε ≤ 1 / 2 := herror q x hq hxA
  obtain ⟨e, he⟩ := hTZ q hq
  have hclass (a : ℕ) (ha : a ∈ classes) : a < q ∧ Nat.Coprime a q := by
    have hh := Finset.mem_filter.mp ha
    exact ⟨Finset.mem_range.mp hh.1, hh.2.2.2⟩
  have he' (a : ℕ) (ha : a ∈ classes) := he x a hx12 (hclass a ha).2
  cases e with
  | none =>
    apply primeDensity_of_relativeClassEstimate hxgt hφ classes (fun _ => 0)
      (α := 0) (by norm_num) (by norm_num) (by simp; positivity) hε hε'
    intro a ha
    simpa [mainTerm, Nat.mod_eq_of_lt (hclass a ha).1] using he' a ha
  | some z =>
    let χ (a : ℕ) := (z.character (a : ZMod q)).re
    let α := (x : ℝ) ^ (z.beta - 1) / z.beta
    have hzβ := four_fifths_le_of_zeroFreeCutoff hq z.cutoff
    have ⟨hα, hα'⟩ := exceptionalFactor_le
      (by exact_mod_cast hxgt.le : (1 : ℝ) ≤ x) hzβ z.lt_one.le
    have hEst : ∀ a ∈ classes,
        |classWeight q x a - (1 - χ a * α) * ((x : ℝ) / q.totient)| ≤
          (1 - χ a * α) * ((x : ℝ) / q.totient) * ε := by
      intro a ha
      simpa [mainTerm, χ, α, ε, Nat.mod_eq_of_lt (hclass a ha).1] using he' a ha
    rcases hdichotomy t N ht hN hs z with hmean | hcond
    · exact primeDensity_of_relativeClassEstimate hxgt hφ classes χ hα hα' hmean
        hε hε' hEst
    · have hβ : z.beta ≤ 1 - δ := by
        by_contra! hh
        exact hgap q z.character z.nonprincipal hcond z.beta hh.le z.lt_one.le z.zero
      have hsmall : α ≤ 1 / 4 := hshift q x hq hxB z.beta hzβ hβ
      have hn (a : ℕ) (_ : a ∈ classes) : χ a ≤ 1 :=
        (Complex.re_le_norm _).trans (z.character.norm_le_one _)
      exact primeDensity_of_smallExceptionalFactor hxgt hφ classes χ hα hsmall hn hε' hEst

/-- A direct bridge to the published definition used by rit_main_density_only. -/
theorem publishedDensityHypothesis_of_primeCount {B N D K : ℕ} (hB : 4 ≤ B)
    (hN : N ≠ 0) (hD : D ≠ 0) (hfac : N.primeFactors = D.primeFactors) {θ : ℝ}
    (hθ : θ * K ≤ (admissibleClasses B N).card / ((B * N).totient : ℝ) * (B * K) /
      (4 * Real.log (B * K))) (hcount :
      (admissibleClasses B N).card / ((B * N).totient : ℝ) * (B * K) /
      (4 * Real.log (B * K)) ≤
        (primesInClasses (B * N) (B * K) (admissibleClasses B N)).card) :
    Rit.DensityHypothesis B D K θ := by
  change θ * K ≤ (admissibleIndices B D K).card
  exact admissibleDensity_of_primeCount hB hN hD hfac hθ hcount

end RitPrimeDensity
