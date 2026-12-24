module

public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# F4 (abstract part). The norm argument and the count of prime divisors

For a commutative ring `A` that is a free `ℤ`-module of finite rank:

* `dvd_norm_of_map_eq_zero`: if a ring homomorphism `φ : A →+* F` into a field of
  characteristic `p` sends `x` to `0`, then `p ∣ Algebra.norm ℤ x`.
  (No surjectivity of `φ` and no residue-field condition is needed.)
* `norm_ne_zero_of_domain`: if `A` is a domain and `x ≠ 0`, then `Algebra.norm ℤ x ≠ 0`.
* `card_primeFactors_le_log`: a natural number `n` has at most `Nat.log 2 n` (= `⌊log₂ n⌋`)
  distinct prime divisors.
-/

@[expose] public section

namespace Rit

open Matrix

/-- **F4a (norm divisibility).** A ring homomorphism from a finite free `ℤ`-algebra to a field of
characteristic `p` that kills `x` forces `p ∣ N(x)`. -/
theorem dvd_norm_of_map_eq_zero {A : Type*} [CommRing A] [Module.Free ℤ A]
    [Module.Finite ℤ A] {F : Type*} [Field F] (p : ℕ) [CharP F p] (φ : A →+* F) {x : A}
    (hx : φ x = 0) : (p : ℤ) ∣ Algebra.norm ℤ x := by
  classical
  let bs := Module.Free.chooseBasis ℤ A
  let M := Algebra.leftMulMatrix bs x
  have hN : Algebra.norm ℤ x = M.det := Algebra.norm_eq_matrix_det bs x
  let MF := M.map (Int.castRingHom F)
  have hdetF : MF.det = ((Algebra.norm ℤ x : ℤ) : F) := by
    rw [hN]; exact ((Int.castRingHom F).map_det M).symm
  let w := fun i => φ (bs i)
  have hw : w ≠ 0 := by
    intro h
    have h1 : (1 : A) = ∑ i, bs.repr 1 i • bs i := (bs.sum_repr 1).symm
    have h2 := congrArg φ h1
    rw [map_one, map_sum] at h2
    have h3 : ∀ i, φ (bs.repr 1 i • bs i) = 0 := by
      intro i
      rw [zsmul_eq_mul, map_mul]
      have : φ (bs i) = 0 := congrFun h i
      rw [this, mul_zero]
    simp only [h3, Finset.sum_const_zero] at h2
    exact one_ne_zero h2
  have hvec : w ᵥ* MF = 0 := by
    funext j
    have hxj : x * bs j = ∑ i, M i j • bs i := by
      simp only [M, Algebra.leftMulMatrix_eq_repr_mul]
      exact (bs.sum_repr (x * bs j)).symm
    have := congrArg φ hxj
    rw [map_mul, hx, zero_mul, map_sum] at this
    simp only [vecMul, dotProduct, MF, Matrix.map_apply, Pi.zero_apply, w]
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul, map_mul, map_intCast, mul_comm]
    rfl
  have hdet0 : MF.det = 0 := (Matrix.exists_vecMul_eq_zero_iff).mp ⟨w, hw, hvec⟩
  rw [hdetF] at hdet0
  exact (CharP.intCast_eq_zero_iff F p _).mp hdet0

/-- **F4b (norm nonvanishing).** In a finite free `ℤ`-algebra that is a domain, nonzero elements
have nonzero norm. -/
theorem norm_ne_zero_of_domain {A : Type*} [CommRing A] [IsDomain A]
    [Module.Free ℤ A] [Module.Finite ℤ A] {x : A} (hx : x ≠ 0) : Algebra.norm ℤ x ≠ 0 :=
  Algebra.norm_ne_zero_iff.mpr hx

/-- **F4c (counting).** A natural number `n` has at most `⌊log₂ n⌋` distinct prime divisors. -/
theorem card_primeFactors_le_log (n : ℕ) : n.primeFactors.card ≤ Nat.log 2 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  apply Nat.le_log_of_pow_le one_lt_two
  calc 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p :=
        Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

/-- Integer version: a nonzero integer `N` has at most `⌊log₂ |N|⌋` distinct prime divisors. -/
theorem card_primeFactors_natAbs_le_log (N : ℤ) :
    N.natAbs.primeFactors.card ≤ Nat.log 2 N.natAbs :=
  card_primeFactors_le_log _

/-- A prime `p` at which some homomorphism into a field of characteristic `p` kills `x` (with
`N(x) ≠ 0`) is one of the prime factors of `|N(x)|`. -/
theorem mem_primeFactors_of_map_eq_zero {A : Type*} [CommRing A]
    [Module.Free ℤ A] [Module.Finite ℤ A] {F : Type*} [Field F] {p : ℕ} (hp : p.Prime)
    [CharP F p] (φ : A →+* F) {x : A} (hx : φ x = 0) (hN : Algebra.norm ℤ x ≠ 0) :
    p ∈ (Algebra.norm ℤ x).natAbs.primeFactors := by
  rw [Nat.mem_primeFactors]
  refine ⟨hp, ?_, Int.natAbs_ne_zero.mpr hN⟩
  exact Int.natCast_dvd.mp (dvd_norm_of_map_eq_zero p φ hx)

end Rit
