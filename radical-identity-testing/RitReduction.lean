module

public import RitMain
public import Mathlib.Algebra.GCDMonoid.Finset

/-!
# From Besicovitch's theorem for primes to the coherent basis

`BesicovitchPrimes` is the classical external theorem (Besicovitch 1940), stated for an arbitrary
finite set `P` of primes: the real numbers `∏_{q ∈ P} q ^ (e_q / D)`, `0 ≤ e_q < D`, are linearly
independent over `ℚ`.  This file proves the reduction of section 1 of the written proof:
for pairwise coprime bases `b_j` that are not perfect powers, `BesicovitchPrimes` implies
`BesicovitchIndependent m D b`, hence `BesicovitchInjective m D b`.

Method: `β^e = M(e) · ∏_q q^(R(e)_q / D)` with a positive integer `M(e)` and reduced prime
exponents `R(e)_q = (Σ_j v_q(b_j) e_j) mod D`; the map `e ↦ R(e)` is injective because the
supports of the `b_j` are disjoint and the prime exponents of each `b_j` have gcd `1`.
-/

@[expose] public section

namespace Rit

/-- **Named external theorem (Besicovitch 1940), for primes.** -/
def BesicovitchPrimes : Prop :=
  ∀ (P : Finset ℕ) (D : ℕ), (∀ q ∈ P, q.Prime) → 0 < D →
    LinearIndependent ℚ (fun e : P → Fin D => ∏ q : P, realRoot D (q : ℕ) ^ (e q : ℕ))

theorem realRoot_unique {D : ℕ} (hD : 0 < D) (x : ℕ) {y : ℝ} (hy : 0 ≤ y)
    (h : y ^ D = (x : ℝ)) : realRoot D x = y := by
  rw [← pow_left_inj₀ (realRoot_nonneg D x) hy hD.ne', realRoot_pow hD, h]

/-- A base `b > 1` that is not a perfect power has prime exponents with gcd `1`. -/
theorem gcd_factorization_eq_one {b : ℕ} (hb : 1 < b)
    (hnp : ∀ c k : ℕ, c ^ k = b → k = 1) : b.primeFactors.gcd b.factorization = 1 := by
  set g := b.primeFactors.gcd b.factorization with hg
  have hb0 : b ≠ 0 := by omega
  have hg0 : g ≠ 0 := by
    intro h0
    rw [hg, Finset.gcd_eq_zero_iff] at h0
    obtain ⟨q, hq⟩ := Nat.nonempty_primeFactors.mpr hb
    have := h0 q hq
    rw [← Finsupp.notMem_support_iff, Nat.support_factorization] at this
    exact this hq
  apply hnp (∏ q ∈ b.primeFactors, q ^ (b.factorization q / g)) g
  rw [← Finset.prod_pow]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hb0]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun q hq => ?_
  rw [← pow_mul, Nat.div_mul_cancel (Finset.gcd_dvd hq)]

/-- If `f q * x ≡ f q * y (mod D)` for all `q ∈ s`, `gcd_s f = 1`, and `x, y < D`, then `x = y`. -/
theorem eq_of_modEq_of_gcd_eq_one {ι : Type*} (s : Finset ι) (f : ι → ℕ) (hgcd : s.gcd f = 1)
    {D x y : ℕ} (hx : x < D) (hy : y < D) (h : ∀ q ∈ s, f q * x ≡ f q * y [MOD D]) : x = y := by
  have key : ∀ x y : ℕ, x < D → y ≤ x → (∀ q ∈ s, f q * y ≡ f q * x [MOD D]) → x = y := by
    intro x y hx hyx h
    have hdvd : D ∣ s.gcd (fun q => (x - y) * f q) := by
      rw [Finset.dvd_gcd_iff]
      intro q hq
      have := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left (f q) hyx)).mp (h q hq)
      rw [← Nat.mul_sub] at this
      rwa [mul_comm]
    rw [Finset.gcd_mul_left, hgcd, normalize_eq, mul_one] at hdvd
    have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  rcases le_total y x with hyx | hxy
  · exact key x y hx hyx (fun q hq => (h q hq).symm)
  · exact (key y x hy hxy h).symm

section Reduction

variable {m D : ℕ} (b : Fin m → ℕ)

/-- The primes of all bases. -/
noncomputable def basePrimes : Finset ℕ := (∏ j, b j).primeFactors

/-- Total exponent of the prime `q` in `β ^ e`, times `D`. -/
noncomputable def primeExp (e : Fin m → Fin D) (q : ℕ) : ℕ := ∑ j, (b j).factorization q * e j

/-- Reduced prime exponent vector. -/
noncomputable def redPrime (hD : 0 < D) (e : Fin m → Fin D) : basePrimes b → Fin D :=
  fun q => ⟨primeExp b e q % D, Nat.mod_lt _ hD⟩

/-- The integer factor `M(e)`. -/
noncomputable def intFactor (e : Fin m → Fin D) : ℕ :=
  ∏ q : basePrimes b, (q : ℕ) ^ (primeExp b e q / D)

variable {b}

theorem prime_of_mem_basePrimes {q : ℕ} (hq : q ∈ basePrimes b) : q.Prime :=
  Nat.prime_of_mem_primeFactors hq

theorem primeFactors_subset_basePrimes (hpos : ∀ j, b j ≠ 0) (j : Fin m) :
    (b j).primeFactors ⊆ basePrimes b :=
  Nat.primeFactors_mono (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
    (Finset.prod_ne_zero_iff.mpr fun j _ => hpos j)

theorem realRoot_base_eq (hD : 0 < D) (hpos : ∀ j, b j ≠ 0) (j : Fin m) :
    realRoot D (b j) = ∏ q : basePrimes b, realRoot D q ^ ((b j).factorization q) := by
  apply realRoot_unique hD
  · exact Finset.prod_nonneg fun q _ => pow_nonneg (realRoot_nonneg _ _) _
  · rw [← Finset.prod_pow]
    have : ∀ q : basePrimes b, (realRoot D q ^ ((b j).factorization q)) ^ D =
        ((q : ℕ) : ℝ) ^ ((b j).factorization q) := by
      intro q; rw [← pow_mul, mul_comm, pow_mul, realRoot_pow hD]
    rw [Finset.prod_congr rfl (fun q _ => this q)]
    have h2 : ((b j : ℕ) : ℝ) = ∏ q ∈ basePrimes b, ((q : ℕ) : ℝ) ^ ((b j).factorization q) := by
      have hprod := Nat.prod_factorization_pow_eq_self (hpos j)
      rw [Finsupp.prod_of_support_subset _ (s := basePrimes b) ?_ _ (fun _ _ => pow_zero _)]
        at hprod
      · conv_lhs => rw [← hprod]
        rw [Nat.cast_prod]
        simp only [Nat.cast_pow]
      · rw [Nat.support_factorization]; exact primeFactors_subset_basePrimes hpos j
    rw [h2, ← Finset.prod_coe_sort (basePrimes b)]

theorem beta_monomial_eq (hD : 0 < D) (hpos : ∀ j, b j ≠ 0) (e : Fin m → Fin D) :
    ∏ j, realRoot D (b j) ^ (e j : ℕ) =
      (intFactor b e : ℝ) * ∏ q : basePrimes b, realRoot D q ^ (redPrime b hD e q : ℕ) := by
  simp_rw [realRoot_base_eq hD hpos, ← Finset.prod_pow, ← pow_mul]
  rw [Finset.prod_comm]
  simp_rw [Finset.prod_pow_eq_pow_sum]
  rw [intFactor, Nat.cast_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  have hsplit : (∑ j, (b j).factorization q * (e j : ℕ)) =
      D * (primeExp b e q / D) + primeExp b e q % D := (Nat.div_add_mod _ _).symm
  rw [hsplit, pow_add, pow_mul, realRoot_pow hD, Nat.cast_pow]
  rfl

theorem redPrime_injective (hD : 0 < D) (hpos : ∀ j, b j ≠ 0)
    (hcop : Pairwise fun i j => Nat.Coprime (b i) (b j))
    (hgcd : ∀ j, (b j).primeFactors.gcd (b j).factorization = 1) :
    Function.Injective (redPrime b hD) := by
  intro e e' hee'
  funext j
  apply Fin.ext
  apply eq_of_modEq_of_gcd_eq_one (b j).primeFactors (b j).factorization (hgcd j) (e j).isLt
    (e' j).isLt
  intro q hq
  have hqP : q ∈ basePrimes b := primeFactors_subset_basePrimes hpos j hq
  -- only `b j` contributes to the exponent of `q`
  have hsingle : ∀ f : Fin m → Fin D, primeExp b f q = (b j).factorization q * f j := by
    intro f
    rw [primeExp, Finset.sum_eq_single j]
    · intro j' _ hj'
      have hnd : ¬ q ∣ b j' := by
        intro hd
        have hqj : q ∣ b j := Nat.dvd_of_mem_primeFactors hq
        have h1 : q ∣ Nat.gcd (b j) (b j') := Nat.dvd_gcd hqj hd
        rw [hcop (Ne.symm hj')] at h1
        exact (Nat.prime_of_mem_primeFactors hq).one_lt.ne' (Nat.dvd_one.mp h1)
      rw [(Nat.factorization_eq_zero_iff _ _).mpr (Or.inr (Or.inl hnd)), zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h
  have := congrArg (fun g => (g ⟨q, hqP⟩ : ℕ)) hee'
  simp only [redPrime] at this
  rw [hsingle e, hsingle e'] at this
  exact this

/-- **Reduction (section 1 of the written proof).** Besicovitch's theorem for primes implies the
linear independence of the reduced monomials in the coherent basis. -/
theorem besicovitchIndependent_of_primes (hD : 0 < D) (hBes : BesicovitchPrimes)
    (hpos : ∀ j, b j ≠ 0) (hcop : Pairwise fun i j => Nat.Coprime (b i) (b j))
    (hgcd : ∀ j, (b j).primeFactors.gcd (b j).factorization = 1) :
    BesicovitchIndependent m D b := by
  have hP := hBes (basePrimes b) D (fun q hq => prime_of_mem_basePrimes hq) hD
  have h1 := hP.comp (redPrime b hD) (redPrime_injective hD hpos hcop hgcd)
  have hM : ∀ e : Fin m → Fin D, (intFactor b e : ℚ) ≠ 0 := by
    intro e
    rw [intFactor]
    exact_mod_cast Finset.prod_ne_zero_iff.mpr
      (fun (q : basePrimes b) _ => pow_ne_zero _ (prime_of_mem_basePrimes q.2).ne_zero)
  have h2 := h1.units_smul (fun e : Fin m → Fin D => Units.mk0 (intFactor b e : ℚ) (hM e))
  have h3 : LinearIndependent ℚ (fun e : Fin m → Fin D => ∏ j, realRoot D (b j) ^ (e j : ℕ)) := by
    convert h2 using 1
    funext e
    rw [Pi.smul_apply', Function.comp_apply, Units.smul_def, Units.val_mk0, Rat.smul_def,
      Rat.cast_natCast]
    exact beta_monomial_eq hD hpos e
  exact h3.restrict_scalars' ℤ

/-- **Reduction, with the hypotheses of the written proof.** For pairwise coprime bases
`b_j > 1` that are not perfect powers, Besicovitch's theorem for primes implies
`BesicovitchInjective`. -/
theorem besicovitchInjective_of_primes (hD : 0 < D) (hBes : BesicovitchPrimes)
    (hcop : Pairwise fun i j => Nat.Coprime (b i) (b j)) (hb : ∀ j, 1 < b j)
    (hnp : ∀ j, ∀ c k : ℕ, c ^ k = b j → k = 1) :
    BesicovitchInjective m D b hD :=
  besicovitchInjective_of_independent hD (besicovitchIndependent_of_primes hD hBes
    (fun j => by have := hb j; omega) hcop (fun j => gcd_factorization_eq_one (hb j) (hnp j)))

end Reduction

open Pres in
open Classical in
/-- **Top-level theorem with Besicovitch's theorem for primes as the only algebraic external
input.** Same conclusions as `rit_main`, with `BesicovitchInjective` replaced by
`BesicovitchPrimes` and the properties of the coherent basis (pairwise coprime, `> 1`, not perfect
powers). -/
theorem rit_main_primes (s : ℕ) {D0 : ℕ} (hD0 : Odd D0) {m n : ℕ} (b : Fin m → ℕ)
    (hBes : BesicovitchPrimes) (hcop : Pairwise fun i j => Nat.Coprime (b i) (b j))
    (hb : ∀ j, 1 < b j) (hnp : ∀ j, ∀ c k : ℕ, c ^ k = b j → k = 1)
    (C : Circuit n) (c : Fin n → ℤ) (r : Fin n → Fin m → ℕ)
    (K : ℕ) (θ : ℝ) (hdens : DensityHypothesis (progModulus s) D0 K θ)
    (Λ : ℕ) (hΛ : NormSizeBound (circuitClass (D := 2 ^ s * D0) (b := b) C c r) Λ) :
    (realValue (D := 2 ^ s * D0) (b := b) C c r = 0 →
      ∀ (p : ℕ) [Fact p.Prime] (w : Fin m → GaloisField p 2),
        (∀ j, w j ^ (2 ^ s * D0) = (b j : GaloisField p 2)) →
        C.eval (coherentInput m c r w) = 0) ∧
    (∀ k (hk : Admissible (progModulus s) D0 k),
      ∃ w : Fin m → Fp2 (candidate (progModulus s) k) hk.1,
        ∀ j, w j ^ (2 ^ s * D0) = (b j : Fp2 (candidate (progModulus s) k) hk.1)) ∧
    (realValue (D := 2 ^ s * D0) (b := b) C c r ≠ 0 →
      ∀ (z : ∀ k (hk : Admissible (progModulus s) D0 k),
          Fin m → Fp2 (candidate (progModulus s) k) hk.1),
        (∀ k hk j, z k hk j ^ (2 ^ s * D0) =
          (b j : Fp2 (candidate (progModulus s) k) hk.1)) →
        θ * K - Λ ≤ (((Finset.Icc 1 K).filter (fun k => ∃ hk : Admissible (progModulus s) D0 k,
            C.eval (coherentInput m c r (z k hk)) ≠ 0)).card : ℝ) ∧
        (((Finset.Icc 1 K).filter (fun k => ¬ ∃ hk : Admissible (progModulus s) D0 k,
            C.eval (coherentInput m c r (z k hk)) ≠ 0)).card : ℝ) ≤ (1 - θ) * K + Λ) :=
  rit_main s hD0 b C c r
    (besicovitchInjective_of_primes (rootDegree_pos s hD0) hBes hcop hb hnp) K θ hdens Λ hΛ

end Rit
