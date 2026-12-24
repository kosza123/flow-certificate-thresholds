module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Tactic

/-!
The explicit reduction from the prime-in-progressions estimates to the RIT prime count.
The analytic inputs to the last theorems are hypotheses of those theorems.
No Riemann hypothesis is used.
-/

open scoped BigOperators
open Filter

@[expose] public section

namespace RitPrimeDensity

def primesInClasses (q x : ℕ) (classes : Finset ℕ) : Finset ℕ :=
  (Finset.range (x + 1)).filter fun p => p.Prime ∧ p % q ∈ classes

noncomputable def classWeight (q x a : ℕ) : ℝ :=
  ∑ p ∈ primesInClasses q x {a}, Real.log (p : ℝ)

noncomputable def totalWeight (q x : ℕ) (classes : Finset ℕ) : ℝ :=
  ∑ p ∈ primesInClasses q x classes, Real.log (p : ℝ)

theorem sum_classWeight (q x : ℕ) (classes : Finset ℕ) :
    (∑ a ∈ classes, classWeight q x a) = totalWeight q x classes := by
  classical
  unfold classWeight totalWeight primesInClasses
  simp only [Finset.sum_filter, Finset.mem_singleton]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.Prime
  · simp [hp]
  · simp [hp]

theorem totalWeight_le (q x : ℕ) (classes : Finset ℕ) :
    totalWeight q x classes ≤
      (primesInClasses q x classes).card * Real.log (x : ℝ) := by
  unfold totalWeight
  calc
    _ ≤ ∑ _p ∈ primesInClasses q x classes, Real.log (x : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      exact Real.log_le_log (by exact_mod_cast hp'.2.1.pos)
        (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hp'.1))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem count_ge_of_weight_ge {q x : ℕ} (hx : 1 < x) (classes : Finset ℕ)
    (lower : ℝ) (hw : lower ≤ totalWeight q x classes) :
    lower / Real.log (x : ℝ) ≤ (primesInClasses q x classes).card := by
  have hlog : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast hx)
  exact (div_le_iff₀ hlog).2 (hw.trans (totalWeight_le q x classes))

/-- The factor in Remark 1.5 of Thorner–Zaman is bounded using only
    a lower bound for the exceptional zero from its zero-free region. -/
theorem exceptionalFactor_le {x β : ℝ} (hx : 1 ≤ x) (hβ : 4 / 5 ≤ β)
    (hβ' : β ≤ 1) : 0 ≤ x ^ (β - 1) / β ∧ x ^ (β - 1) / β ≤ 5 / 4 := by
  have hβpos : 0 < β := by linarith
  constructor
  · exact div_nonneg (Real.rpow_nonneg (by linarith) _) hβpos.le
  · apply (div_le_iff₀ hβpos).2
    exact (Real.rpow_le_one_of_one_le_of_nonpos hx (sub_nonpos.mpr hβ')).trans
      (by linarith)

/-- McCurley's real cutoff for q ≥ 4 implies the elementary bound needed above. -/
theorem four_fifths_le_of_zeroFreeCutoff {q : ℕ} (hq : 4 ≤ q) {β : ℝ}
    (hβ : 1 - 1 / (13 * Real.log (3 * (q : ℝ))) ≤ β) : 4 / 5 ≤ β := by
  have hq' : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have hlogTwo : Real.log 2 ≥ 1 / 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at this ⊢
    linarith
  have hlog : Real.log (3 * (q : ℝ)) ≥ 1 / 2 :=
    hlogTwo.trans (Real.log_le_log (by norm_num) (by linarith))
  have hd : 0 < 13 * Real.log (3 * (q : ℝ)) := by linarith
  have hinv : 1 / (13 * Real.log (3 * (q : ℝ))) ≤ 1 / 5 := by
    apply (div_le_iff₀ hd).2
    linarith
  linarith

/-- The exceptional contribution is controlled by its signed mean.
    This includes the case with no exceptional zero by taking α = 0. -/
theorem sum_mainTerms_ge (classes : Finset ℕ) (χ : ℕ → ℝ) {α : ℝ}
    (hα : 0 ≤ α) (hα' : α ≤ 5 / 4)
    (hχ : (∑ a ∈ classes, χ a) ≤ (classes.card : ℝ) / 3) :
    (7 / 12 : ℝ) * classes.card ≤ ∑ a ∈ classes, (1 - χ a * α) := by
  have hcard : (0 : ℝ) ≤ classes.card := Nat.cast_nonneg _
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h1 := mul_le_mul_of_nonneg_right hχ hα
  have h2 := mul_le_mul_of_nonneg_left hα' (div_nonneg hcard (by norm_num : (0 : ℝ) ≤ 3))
  linarith

/-- A per-class absolute error of x/(3φ(q)), as in (H) of the preprint, suffices. -/
theorem primeDensity_of_absoluteClassEstimate {q x : ℕ} (hx : 1 < x)
    (hφ : 0 < (q.totient : ℝ)) (classes : Finset ℕ) (χ : ℕ → ℝ) {α : ℝ}
    (hα : 0 ≤ α) (hα' : α ≤ 5 / 4)
    (hχ : (∑ a ∈ classes, χ a) ≤ (classes.card : ℝ) / 3)
    (hestimate : ∀ a ∈ classes,
      |classWeight q x a - (1 - χ a * α) * ((x : ℝ) / q.totient)| ≤
        ((x : ℝ) / q.totient) / 3) :
    (classes.card : ℝ) / q.totient * x / 4 ≤ totalWeight q x classes ∧
      (classes.card : ℝ) / q.totient * x / (4 * Real.log (x : ℝ)) ≤
        (primesInClasses q x classes).card := by
  set u : ℝ := x / (q.totient : ℝ)
  have hu : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) hφ.le
  have hb : ∀ a ∈ classes,
      (1 - χ a * α) * u - u / 3 ≤ classWeight q x a := by
    intro a ha
    have := (abs_le.mp (hestimate a ha)).1
    change -(u / 3) ≤ classWeight q x a - (1 - χ a * α) * u at this
    linarith
  have hsum := Finset.sum_le_sum hb
  rw [sum_classWeight, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Finset.sum_const, nsmul_eq_mul] at hsum
  have hmain := mul_le_mul_of_nonneg_right (sum_mainTerms_ge classes χ hα hα' hχ) hu
  have hw : u * classes.card / 4 ≤ totalWeight q x classes := by
    have huc := mul_nonneg hu (Nat.cast_nonneg classes.card)
    linarith
  have heq : (classes.card : ℝ) / q.totient * x = u * classes.card := by
    dsimp [u]
    ring
  rw [heq]
  refine ⟨hw, ?_⟩
  have hc := count_ge_of_weight_ge hx classes _ hw
  rwa [div_div] at hc

/-- Uniform error shape in Thorner–Zaman, Corollary 1.4. -/
noncomputable def progressionError (d : ℝ) (q x : ℕ) : ℝ :=
  Real.exp (-d * (Real.log (x : ℝ) / Real.log (q : ℝ))) +
    Real.exp (-d * ((Real.log (x : ℝ)) ^ (3 / 5 : ℝ) /
      (Real.log (Real.log (x : ℝ))) ^ (1 / 5 : ℝ)))

/-- The two relative errors are simultaneously small at a uniform power of q. -/
theorem progressionError_small {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ∃ C : ℕ, 12 ≤ C ∧ ∀ q x : ℕ, 4 ≤ q → q ^ C ≤ x →
      c * progressionError d q x ≤ 1 / 2 := by
  let M : ℝ := max 1 (Real.log (4 * c) / d)
  have hM : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := by linarith
  obtain ⟨C, hC⟩ := exists_nat_ge (max 12 (max M (M ^ (5 / 2 : ℝ))))
  have hC12 : 12 ≤ C := by
    exact_mod_cast (show (12 : ℝ) ≤ C from (le_max_left _ _).trans hC)
  have hCM : M ≤ (C : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hC)
  have hCMpow : M ^ (5 / 2 : ℝ) ≤ (C : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hC)
  refine ⟨C, hC12, ?_⟩
  intro q x hq hx
  have hqx : (q : ℝ) ^ C ≤ x := by exact_mod_cast hx
  have hqR : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hqlog : 1 ≤ Real.log (q : ℝ) := by
    have hlogTwo := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    have hlogFour : Real.log 4 = 2 * Real.log 2 := by
      convert Real.log_pow (2 : ℝ) 2 using 1
      norm_num
    have hlog := Real.log_le_log (show (0 : ℝ) < 4 by norm_num) hqR
    linarith
  have hlogPower := Real.log_le_log (pow_pos hqpos C) hqx
  rw [Real.log_pow] at hlogPower
  have hCpos : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have huC : (C : ℝ) ≤ Real.log (x : ℝ) := by
    have := mul_le_mul_of_nonneg_left hqlog hCpos
    linarith
  have hu : 1 < Real.log (x : ℝ) := by
    have : (12 : ℝ) ≤ C := by exact_mod_cast hC12
    linarith
  have hratio : M ≤ Real.log (x : ℝ) / Real.log (q : ℝ) := by
    apply (le_div_iff₀ (by linarith : 0 < Real.log (q : ℝ))).2
    exact (mul_le_mul_of_nonneg_right hCM (by linarith)).trans hlogPower
  have hrpow : M ≤ (Real.log (x : ℝ)) ^ (2 / 5 : ℝ) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hMpos.le _) (hCMpow.trans huC)
      (by norm_num : (0 : ℝ) ≤ 2 / 5)
    rw [← Real.rpow_mul hMpos.le, show (5 / 2 : ℝ) * (2 / 5 : ℝ) = 1 by norm_num,
      Real.rpow_one] at h
    exact h
  have hlogu : 0 < Real.log (Real.log (x : ℝ)) := Real.log_pos hu
  have hlogu_le := Real.log_le_sub_one_of_pos (show 0 < Real.log (x : ℝ) by linarith)
  have hfactor :
      M ≤ (Real.log (x : ℝ)) ^ (3 / 5 : ℝ) /
        (Real.log (Real.log (x : ℝ))) ^ (1 / 5 : ℝ) := by
    refine hrpow.trans ?_
    have h := Real.rpow_le_rpow hlogu.le (by linarith : Real.log (Real.log (x : ℝ)) ≤
      Real.log (x : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 5)
    have hden := Real.rpow_pos_of_pos hlogu (1 / 5 : ℝ)
    rw [show (2 / 5 : ℝ) = (3 / 5 : ℝ) - (1 / 5 : ℝ) by norm_num,
      Real.rpow_sub (by linarith : 0 < Real.log (x : ℝ))]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith) _) hden h
  have hMlog : Real.log (4 * c) ≤ d * M := by
    have hj : Real.log (4 * c) / d ≤ M := le_max_right _ _
    linarith [(div_le_iff₀ hd).mp hj]
  have hb (z : ℝ) (hz : M ≤ z) : c * Real.exp (-d * z) ≤ 1 / 4 := by
    have hh := mul_le_mul_of_nonneg_left hz hd.le
    have hExp := Real.exp_le_exp.mpr
      (show -d * z ≤ -Real.log (4 * c) by linarith)
    rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 4 * c)] at hExp
    calc
      _ ≤ c * (4 * c)⁻¹ := mul_le_mul_of_nonneg_left hExp hc.le
      _ = _ := by field_simp
  unfold progressionError
  linarith [hb _ hratio, hb _ hfactor]

/-- At scale x ≥ q^C, the per-class published relative estimate with the
    exceptional term implies the counting and weighted conclusions. -/
theorem primeDensity_of_relativeClassEstimate {q x : ℕ} (hx : 1 < x)
    (hφ : 0 < (q.totient : ℝ)) (classes : Finset ℕ) (χ : ℕ → ℝ) {α : ℝ}
    (hα : 0 ≤ α) (hα' : α ≤ 5 / 4)
    (hχ : (∑ a ∈ classes, χ a) ≤ (classes.card : ℝ) / 3)
    {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2)
    (hestimate : ∀ a ∈ classes,
      |classWeight q x a - (1 - χ a * α) * ((x : ℝ) / q.totient)| ≤
        ((1 - χ a * α) * ((x : ℝ) / q.totient)) * ε) :
    (classes.card : ℝ) / q.totient * x / 4 ≤ totalWeight q x classes ∧
      (classes.card : ℝ) / q.totient * x / (4 * Real.log (x : ℝ)) ≤
        (primesInClasses q x classes).card := by
  set u : ℝ := x / (q.totient : ℝ)
  have hu : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) hφ.le
  have hb : ∀ a ∈ classes,
      (1 - χ a * α) * u / 2 ≤ classWeight q x a := by
    intro a ha
    set main := (1 - χ a * α) * u
    by_cases h : 0 ≤ main
    · have hEst : |classWeight q x a - main| ≤ main * ε := hestimate a ha
      have hh := (abs_le.mp hEst).1
      have hb := mul_le_mul_of_nonneg_left hε' h
      linarith
    · have hEst : |classWeight q x a - main| ≤ main * ε := hestimate a ha
      have hp := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hε
      have hh := (abs_le.mp (hEst.trans hp)).1
      have hWeight : 0 ≤ classWeight q x a := by
        unfold classWeight
        apply Finset.sum_nonneg
        intro p hp'
        have hpp := (Finset.mem_filter.mp hp').2.1
        exact Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
      linarith
  have hsum := Finset.sum_le_sum hb
  simp only [div_eq_mul_inv] at hsum
  rw [sum_classWeight, ← Finset.sum_mul, ← Finset.sum_mul] at hsum
  have hmain := mul_le_mul_of_nonneg_right (sum_mainTerms_ge classes χ hα hα' hχ) hu
  have hw : u * classes.card / 4 ≤ totalWeight q x classes := by
    have huc := mul_nonneg hu (Nat.cast_nonneg classes.card)
    linarith
  have heq : (classes.card : ℝ) / q.totient * x = u * classes.card := by
    dsimp [u]
    ring
  rw [heq]
  refine ⟨hw, ?_⟩
  have hc := count_ge_of_weight_ge hx classes _ hw
  rwa [div_div] at hc

/-- Residues of classes used by the algorithm, with the radical of D₀ as odd part. -/
def admissibleClasses (B N : ℕ) : Finset ℕ :=
  (Finset.range (B * N)).filter fun a =>
    a % B = B - 1 ∧ Nat.Coprime (a - 1) N ∧ Nat.Coprime a (B * N)

/-- The set counted in the published Lean definition of Rit.admissibleCount. -/
def admissibleIndices (B D K : ℕ) : Finset ℕ :=
  (Finset.Icc 1 K).filter fun k =>
    (B * k - 1).Prime ∧ Nat.Coprime (B * k - 1 - 1) D

theorem coprime_of_same_primeFactors {a m n : ℕ} (ha : a ≠ 0) (hm : m ≠ 0)
    (hn : n ≠ 0) (h : m.primeFactors = n.primeFactors) :
    Nat.Coprime a m ↔ Nat.Coprime a n := by
  rw [← Nat.disjoint_primeFactors ha hm, ← Nat.disjoint_primeFactors ha hn, h]

private theorem coprime_of_modEq {a b N : ℕ} (h : a ≡ b [MOD N]) :
    Nat.Coprime a N ↔ Nat.Coprime b N := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm a, Nat.gcd_comm b, Nat.gcd_rec N a, Nat.gcd_rec N b, h]

/-- Every prime counted by the weighted estimate gives a valid sampling index
    when x = B*K. The classes definition includes the coprime-residue condition
    required by the prime-number theorem. -/
theorem countedPrimes_le_admissibleIndices {B N D K : ℕ} (hB : 4 ≤ B)
    (hN : N ≠ 0) (hD : D ≠ 0) (hfac : N.primeFactors = D.primeFactors) :
    (primesInClasses (B * N) (B * K) (admissibleClasses B N)).card ≤
      (admissibleIndices B D K).card := by
  have hb : 0 < B := by omega
  have hBN : 0 < B * N := Nat.mul_pos hb (Nat.pos_of_ne_zero hN)
  let index (p : ℕ) := (p + 1) / B
  have recover p (hp : p ∈ primesInClasses (B * N) (B * K) (admissibleClasses B N)) :
      B * index p = p + 1 := by
    have hc := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).2.2).2.1
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right B N)] at hc
    have hmod : (p + 1) % B = 0 := by
      rw [Nat.add_mod, hc, Nat.mod_eq_of_lt (by omega : 1 < B)]
      rw [show B - 1 + 1 = B by omega, Nat.mod_self]
    have h := Nat.mod_add_div (p + 1) B
    simpa [index, hmod] using h
  apply Finset.card_le_card_of_injOn index
  · intro p hp
    have hpr := Finset.mem_filter.mp hp
    have hc := (Finset.mem_filter.mp hpr.2.2).2
    have hd := recover p hp
    have hpprime : p.Prime := hpr.2.1
    have hlt : p ≤ B * K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hpr.1)
    have ha : 1 ≤ p % (B * N) := by
      by_contra! h
      rw [show p % (B * N) = 0 by omega, Nat.zero_mod] at hc
      omega
    have hmodEq : p ≡ p % (B * N) [MOD B * N] := by
      rw [Nat.ModEq, Nat.mod_mod]
    have hmod := (hmodEq.of_dvd (dvd_mul_left N B)).sub hpprime.one_lt.le ha
      (Nat.ModEq.refl 1)
    have hg : Nat.Coprime (p - 1) N := (coprime_of_modEq hmod).2 hc.2.1
    have hgD : Nat.Coprime (p - 1) D := (coprime_of_same_primeFactors
      (by have := hpprime.one_lt; omega) hN hD hfac).1 hg
    have hi0 : 1 ≤ index p := by
      by_contra! h
      rw [show index p = 0 by omega, Nat.mul_zero] at hd
      omega
    have hiK : index p ≤ K := by
      by_contra! h
      have hh := Nat.mul_le_mul_left B (show K + 1 ≤ index p by omega)
      rw [Nat.mul_add, Nat.mul_one, hd] at hh
      omega
    have hy : B * index p - 1 = p := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi0, hiK⟩, by simpa [hy] using And.intro hpprime hgD⟩
  · intro p hp r hr h
    change index p = index r at h
    have h1 := recover p hp
    have h2 := recover r hr
    rw [h] at h1
    omega

/-- A common power of every q ≥ 4 makes a fixed gap below 1 suppress
    x^(β-1)/β. Useful for the bounded-conductor alternative. -/
theorem exceptionalFactor_small_of_gap {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℕ, 12 ≤ C ∧ ∀ q x : ℕ, 4 ≤ q → q ^ C ≤ x →
      ∀ β : ℝ, 4 / 5 ≤ β → β ≤ 1 - δ → x ^ (β - 1) / β ≤ 1 / 4 := by
  obtain ⟨C, hC⟩ := exists_nat_ge (max 12 (Real.log 5 / δ))
  have hC12 : 12 ≤ C := by
    exact_mod_cast (show (12 : ℝ) ≤ C from (le_max_left _ _).trans hC)
  refine ⟨C, hC12, ?_⟩
  intro q x hq hx β hβ hβ'
  have hqR : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hqx : (q : ℝ) ^ C ≤ x := by exact_mod_cast hx
  have hxpos : (0 : ℝ) < x := (pow_pos hqpos C).trans_le hqx
  have hqlog : 1 ≤ Real.log (q : ℝ) := by
    have hlogTwo := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    have hlogFour : Real.log 4 = 2 * Real.log 2 := by
      convert Real.log_pow (2 : ℝ) 2 using 1
      norm_num
    have hlog := Real.log_le_log (show (0 : ℝ) < 4 by norm_num) hqR
    linarith
  have hlogPower := Real.log_le_log (pow_pos hqpos C) hqx
  rw [Real.log_pow] at hlogPower
  have hlogx : (C : ℝ) ≤ Real.log (x : ℝ) := by
    have := mul_le_mul_of_nonneg_left hqlog (Nat.cast_nonneg C : (0 : ℝ) ≤ C)
    linarith
  have hCC : (12 : ℝ) ≤ C := by exact_mod_cast hC12
  have hlogNonneg : 0 ≤ Real.log (x : ℝ) := by linarith
  have hδC := mul_le_mul_of_nonneg_left hlogx hδ.le
  have hchoose := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hC)
  have hβu := mul_le_mul_of_nonneg_right
    (show β - 1 ≤ -δ by linarith) hlogNonneg
  have hE := Real.exp_le_exp.mpr
    (show Real.log (x : ℝ) * (β - 1) ≤ - Real.log 5 by linarith)
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 5)] at hE
  rw [Real.rpow_def_of_pos hxpos]
  apply (div_le_iff₀ (by linarith : 0 < β)).2
  linarith

/-- A uniformly small exceptional term is an alternative to the character mean.
    The input is a relative prime number theorem in the individual classes. -/
theorem primeDensity_of_smallExceptionalFactor {q x : ℕ} (hx : 1 < x)
    (hφ : 0 < (q.totient : ℝ)) (classes : Finset ℕ) (χ : ℕ → ℝ) {α : ℝ}
    (hα : 0 ≤ α) (hα' : α ≤ 1 / 4) (hχ : ∀ a ∈ classes, χ a ≤ 1)
    {ε : ℝ} (hε' : ε ≤ 1 / 2)
    (hestimate : ∀ a ∈ classes,
      |classWeight q x a - (1 - χ a * α) * ((x : ℝ) / q.totient)| ≤
        ((1 - χ a * α) * ((x : ℝ) / q.totient)) * ε) :
    (classes.card : ℝ) / q.totient * x / 4 ≤ totalWeight q x classes ∧
      (classes.card : ℝ) / q.totient * x / (4 * Real.log (x : ℝ)) ≤
        (primesInClasses q x classes).card := by
  set u : ℝ := x / (q.totient : ℝ)
  have hu : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) hφ.le
  have hb : ∀ a ∈ classes, u / 4 ≤ classWeight q x a := by
    intro a ha
    set main := (1 - χ a * α) * u
    have hχα := mul_le_mul_of_nonneg_right (hχ a ha) hα
    have hlo : (3 / 4 : ℝ) * u ≤ main := by
      apply mul_le_mul_of_nonneg_right _ hu
      linarith
    have hm : 0 ≤ main := (mul_nonneg (by norm_num) hu).trans hlo
    have hEst : |classWeight q x a - main| ≤ main * ε := hestimate a ha
    have hh := (abs_le.mp hEst).1
    have hh' := mul_le_mul_of_nonneg_left hε' hm
    linarith
  have hsum := Finset.sum_le_sum hb
  rw [sum_classWeight, Finset.sum_const, nsmul_eq_mul] at hsum
  have heq : (classes.card : ℝ) / q.totient * x = (classes.card : ℝ) * u := by
    dsimp [u]
    ring
  rw [heq]
  have hw : (classes.card : ℝ) * u / 4 ≤ totalWeight q x classes := by linarith
  refine ⟨hw, ?_⟩
  have hc := count_ge_of_weight_ge hx classes _ hw
  rwa [div_div] at hc

/-- At the sampler's cutoff, the prime count immediately supplies the lower
    bound on the number of admissible indices demanded by the Lean RIT pipeline. -/
theorem admissibleDensity_of_primeCount {B N D K : ℕ} (hB : 4 ≤ B)
    (hN : N ≠ 0) (hD : D ≠ 0) (hfac : N.primeFactors = D.primeFactors) {θ : ℝ}
    (hθ : θ * K ≤ (admissibleClasses B N).card / ((B * N).totient : ℝ) * (B * K) /
      (4 * Real.log (B * K))) (hcount :
      (admissibleClasses B N).card / ((B * N).totient : ℝ) * (B * K) /
      (4 * Real.log (B * K)) ≤
        (primesInClasses (B * N) (B * K) (admissibleClasses B N)).card) :
    θ * K ≤ (admissibleIndices B D K).card := by
  exact hθ.trans (hcount.trans (by exact_mod_cast
    countedPrimes_le_admissibleIndices hB hN hD hfac))

end RitPrimeDensity
