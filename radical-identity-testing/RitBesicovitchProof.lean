module

public import RitReduction
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Besicovitch's theorem for primes

This file proves `BesicovitchPrimes`: for a finite set `P` of primes and `D ≥ 1`, the `D ^ |P|`
real numbers `∏_{q ∈ P} q ^ (e_q / D)` (`0 ≤ e_q < D`, positive real roots) are linearly
independent over `ℚ`.

Method (trace argument):
* `real_radical_minpoly`: a real number `α` with `α ^ D ∈ K` (`K` a field with `K → ℝ`) has a
  minimal polynomial over `K` of the form `X ^ r - b`.  The norm `N(α)` satisfies
  `N(α) ^ D = a ^ r`, so `(α ^ r) ^ D = N(α) ^ D` in `ℝ`, hence `α ^ r = ± N(α) ∈ K`.
* `radical_trace_zero`: if moreover `α ∉ ℚ`, then `r > 1` and the trace of `α` in any finite
  real number field containing it is `0`.
* `radical_independent`: nonzero reals `x_i` with `x_i ^ D ∈ ℚ` and pairwise irrational
  quotients are linearly independent over `ℚ` (apply the trace to `∑ c_i x_i / x_j`).
* For prime monomials, a rational quotient would force the exponents to agree modulo `D`
  (comparison of `q`-adic valuations).
-/

@[expose] public section

open Polynomial IntermediateField

namespace Rit

/-- A real `D`-th root of an element of `K` has a binomial minimal polynomial over `K`. -/
theorem real_radical_minpoly (K : Type*) [Field K] [Algebra K ℝ] {α : ℝ} {a : K}
    {D : ℕ} (hD : 0 < D) (ha : α ^ D = algebraMap K ℝ a) :
    ∃ (r : ℕ) (b : K), 0 < r ∧ α ^ r = algebraMap K ℝ b ∧ minpoly K α = X ^ r - C b := by
  have hint : IsIntegral K α := ⟨X ^ D - C a, monic_X_pow_sub_C _ hD.ne', by simp [ha]⟩
  let L := K⟮α⟯
  let gen : L := AdjoinSimple.gen K α
  have : FiniteDimensional K L := adjoin.finiteDimensional hint
  let r := (minpoly K α).natDegree
  have hr : 0 < r := minpoly.natDegree_pos hint
  have hgen : gen ^ D = algebraMap K L a := Subtype.ext ha
  let b := Algebra.norm K gen
  have hbd : b ^ D = a ^ r := calc
    b ^ D = Algebra.norm K (gen ^ D) := (map_pow ..).symm
    _ = a ^ r := by rw [hgen, Algebra.norm_algebraMap, adjoin.finrank hint]
  have eq : (α ^ r) ^ D = (algebraMap K ℝ b) ^ D := calc
    (α ^ r) ^ D = (α ^ D) ^ r := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = (algebraMap K ℝ b) ^ D := by rw [ha, ← map_pow, ← map_pow, hbd]
  have hroot : ∃ β : K, α ^ r = algebraMap K ℝ β := by
    rcases (pow_eq_pow_iff_of_ne_zero hD.ne').mp eq with e | ⟨e, _⟩
    · exact ⟨b, e⟩
    · exact ⟨-b, by simpa using e⟩
  obtain ⟨β, hβ⟩ := hroot
  refine ⟨r, β, hr, hβ, ?_⟩
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (monic_X_pow_sub_C _ hr.ne')
  · exact minpoly.dvd K α (by simp [hβ])
  · rw [natDegree_X_pow_sub_C]

/-- An irrational real radical of a rational number has trace zero in every finite real number
field containing it. -/
theorem radical_trace_zero (L : IntermediateField ℚ ℝ) [FiniteDimensional ℚ L] (y : L)
    {D : ℕ} (hD : 0 < D) {a : ℚ} (hy : (y : ℝ) ^ D = a) (hn : ∀ q : ℚ, (y : ℝ) ≠ q) :
    Algebra.trace ℚ L y = 0 := by
  obtain ⟨r, b, hr, hb, hmin⟩ := real_radical_minpoly ℚ hD hy
  have hr1 : r ≠ 1 := by rintro rfl; exact hn b (by simpa using hb)
  have hr2 : 1 < r := by omega
  have hcoeff : (X ^ r - C b).nextCoeff = 0 := by
    rw [Polynomial.nextCoeff, natDegree_X_pow_sub_C]
    simp [hr.ne', coeff_X_pow, coeff_C, show r - 1 ≠ r by omega, show r - 1 ≠ 0 by omega]
  have hm : minpoly ℚ y = X ^ r - C b :=
    (minpoly.algHom_eq L.val L.val.injective y).symm.trans hmin
  rw [trace_eq_finrank_mul_minpoly_nextCoeff, hm, hcoeff, neg_zero, mul_zero]

/-- Trace pairing inside a finite real number field: nonzero elements with rational `D`-th powers
and pairwise irrational quotients are linearly independent over `ℚ`. -/
theorem radical_independent_in (L : IntermediateField ℚ ℝ) [FiniteDimensional ℚ L]
    {ι : Type*} [Fintype ι] (x : ι → L) (hx : ∀ i, x i ≠ 0) {D : ℕ} (hD : 0 < D)
    (a : ι → ℚ) (hpow : ∀ i, (x i : ℝ) ^ D = a i)
    (sep : ∀ i j, i ≠ j → ∀ q : ℚ, ((x i / x j : L) : ℝ) ≠ q) :
    LinearIndependent ℚ x := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c he j
  have hv : ∑ i, c i • (x i / x j) = 0 := by
    simp_rw [Algebra.smul_def, div_eq_mul_inv, ← mul_assoc]
    rw [← Finset.sum_mul, (show ∑ i, algebraMap ℚ L (c i) * x i = 0 by
      simpa only [Algebra.smul_def] using he), zero_mul]
  have ht := congrArg (Algebra.trace ℚ L) hv
  simp only [map_sum, map_smul, map_zero] at ht
  have off (i) (hij : i ≠ j) : Algebra.trace ℚ L (x i / x j) = 0 := by
    apply radical_trace_zero L _ hD (a := a i / a j) _ (sep i j hij)
    change ((x i : ℝ) / (x j : ℝ)) ^ D = _
    rw [div_pow, hpow, hpow, Rat.cast_div]
  rw [Finset.sum_eq_single j (fun i _ hn => by rw [off i hn, smul_zero]) (by simp),
    div_self (hx j), ← map_one (algebraMap ℚ L), Algebra.trace_algebraMap] at ht
  simpa [smul_eq_mul, Module.finrank_pos.ne'] using ht

/-- Nonzero reals with rational `D`-th powers and pairwise irrational quotients are linearly
independent over `ℚ`. -/
theorem radical_independent {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : ∀ i, x i ≠ 0)
    {D : ℕ} (hD : 0 < D) (a : ι → ℚ) (hpow : ∀ i, x i ^ D = a i)
    (sep : ∀ i j, i ≠ j → ∀ q : ℚ, x i / x j ≠ q) : LinearIndependent ℚ x := by
  classical
  let L := ⨆ i, ℚ⟮x i⟯
  have hint (i) : IsIntegral ℚ (x i) :=
    ⟨X ^ D - C (a i), monic_X_pow_sub_C _ hD.ne', by simp [hpow]⟩
  have inst : ∀ i, FiniteDimensional ℚ ℚ⟮x i⟯ := fun i => adjoin.finiteDimensional (hint i)
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_iSup_of_finite
  let z (i) : L := ⟨x i, le_iSup (fun i => ℚ⟮x i⟯) i (mem_adjoin_simple_self ℚ _)⟩
  have hlin := radical_independent_in L z (fun i he => hx i (congrArg Subtype.val he)) hD a hpow
    sep
  exact hlin.map' L.val.toLinearMap (LinearMap.ker_eq_bot.mpr L.val.injective)

private theorem padicValRat_prod {ι : Type*} (p : ℕ) [Fact p.Prime] (s : Finset ι) (g : ι → ℚ)
    (h : ∀ i ∈ s, g i ≠ 0) :
    padicValRat p (∏ i ∈ s, g i) = ∑ i ∈ s, padicValRat p (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hsub : ∀ j ∈ s, g j ≠ 0 := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      padicValRat.mul (h _ (Finset.mem_insert_self ..)) (Finset.prod_ne_zero_iff.mpr hsub),
      ih hsub]

/-- The `q_j`-adic valuation reads the exponent of `q_j` in a prime monomial. -/
theorem prime_word_valuation {ι : Type*} [Fintype ι] (q : ι → ℕ) (hq : ∀ i, (q i).Prime)
    (distinct : Function.Injective q) (e : ι → ℕ) (j : ι) :
    padicValRat (q j) (∏ i, (q i : ℚ) ^ e i) = e j := by
  classical
  have : Fact (q j).Prime := ⟨hq j⟩
  have hn (i) : (q i : ℚ) ≠ 0 := by exact_mod_cast (hq i).ne_zero
  rw [padicValRat_prod (q j) Finset.univ _ (fun i _ => pow_ne_zero _ (hn i))]
  rw [Finset.sum_eq_single j]
  · rw [padicValRat.pow, padicValRat.self (hq j).one_lt, mul_one]
  · intro i _ hij
    have hnd : ¬ q j ∣ q i := by
      intro hdvd
      have he : q j = q i := ((Nat.dvd_prime (hq i)).mp hdvd).resolve_left (hq j).ne_one
      exact hij (distinct he.symm)
    rw [padicValRat.pow, padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd (by exact_mod_cast hnd)]
    simp
  · simp

/-- **Besicovitch's theorem for distinct primes.** Bounded monomials in real `D`-th roots of
distinct primes are linearly independent over `ℚ`. -/
theorem prime_radical_monomials {ι : Type*} [Fintype ι] (q : ι → ℕ) (hq : ∀ i, (q i).Prime)
    (distinct : Function.Injective q) {D : ℕ} (hD : 0 < D) (α : ι → ℝ)
    (hα : ∀ i, α i ^ D = q i) :
    LinearIndependent ℚ (fun e : ι → Fin D => ∏ i, α i ^ (e i : ℕ)) := by
  classical
  let word (e : ι → Fin D) := ∏ i, α i ^ (e i : ℕ)
  let rad (e : ι → Fin D) := ∏ i, (q i : ℚ) ^ (e i : ℕ)
  have hnon (i) : α i ≠ 0 := by
    intro he; have h := hα i; rw [he, zero_pow hD.ne'] at h
    exact (hq i).ne_zero (by exact_mod_cast h.symm)
  have hword (e) : word e ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hnon i))
  have hrad (e) : rad e ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i _ => pow_ne_zero _ (by exact_mod_cast (hq i).ne_zero))
  have hp (e) : word e ^ D = (rad e : ℝ) := by
    simp only [word, rad, ← Finset.prod_pow, Rat.cast_prod, Rat.cast_pow, Rat.cast_natCast]
    apply Finset.prod_congr rfl
    intro i _
    rw [← hα i, ← pow_mul, ← pow_mul, Nat.mul_comm]
  apply radical_independent word hword hD rad hp
  intro e f hef c h
  have he : (rad e) / (rad f) = c ^ D := by
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_div, Rat.cast_pow, ← hp, ← hp, ← div_pow, h]
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_pow hD.ne', div_eq_zero_iff] at he
    rcases he with h1 | h1
    · exact hrad e h1
    · exact hrad f h1
  apply hef
  funext j
  have : Fact (q j).Prime := ⟨hq j⟩
  have hv := congrArg (padicValRat (q j)) he
  rw [padicValRat.div (hrad e) (hrad f), padicValRat.pow] at hv
  have eh : padicValRat (q j) (rad e) = (e j : ℕ) := prime_word_valuation q hq distinct _ j
  have fh : padicValRat (q j) (rad f) = (f j : ℕ) := prime_word_valuation q hq distinct _ j
  rw [eh, fh] at hv
  have hmod : ((e j : ℕ) : ℤ) ≡ (f j : ℕ) [ZMOD (D : ℤ)] := by
    rw [Int.modEq_iff_dvd]; refine ⟨-padicValRat (q j) c, ?_⟩; linarith
  apply Fin.ext
  have hn := (Int.natCast_modEq_iff.mp hmod)
  simpa [Nat.ModEq, Nat.mod_eq_of_lt (e j).isLt, Nat.mod_eq_of_lt (f j).isLt] using hn

/-- **`BesicovitchPrimes` holds.** -/
theorem besicovitchPrimes : BesicovitchPrimes := by
  intro P D hP hD
  exact prime_radical_monomials (fun q : P => (q : ℕ)) (fun q => hP q q.2) Subtype.val_injective
    hD (fun q => realRoot D q) (fun q => realRoot_pow hD q)

end Rit
