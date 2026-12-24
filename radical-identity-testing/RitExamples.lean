module

public import RitMain
public import RitOrder
public import RitFree
public import RitReduction
public import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete instances: the hypotheses of every main theorem are satisfiable

* F1: `p = 7, t = 3, D0 = 1` (8-th roots) and `p = 11, t = 2, D0 = 3` (12-th roots) in
  `GaloisField p 2`.
* F2: `ℤ[T]/(T^2 - 2) → ZMod 7`, `T ↦ 3`, and the circuit `x * x - 2`.
* F3: `BesicovitchIndependent 1 2 ![2]` is *proved* (irrationality of `√2`), hence
  `BesicovitchInjective 1 2 ![2]`; the zero side for `x * x - 2` at `x = √2`.
* F4: `7 ∣ N(T - 3)` in `ℤ[T]/(T^2 - 2)` (since `3 ^ 2 = 2` in `ZMod 7`), `N(T - 3) ≠ 0`, and
  rank `2`.
* F5: `DensityHypothesis 4 1 5 (4/5)` (candidates 3, 7, 11, 15, 19).
* Top level: all hypotheses of `rit_main` hold for `b = ![2]`, `D = 2`, `B' = 4`, `K = 5`,
  `θ = 4/5`, `Λ = |N(x)|`, for the circuits `x * x - 2` (zero) and `x - 3` (nonzero).
-/

@[expose] public section

namespace Rit.Examples

open Rit Pres Circuit

instance fact_prime_7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance fact_prime_11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-! ### F1 -/

/-- `p = 7`, `t = 3` (`7 ≡ -1 mod 8`), `D0 = 1`, `s = 3`: every residue mod 7 is an 8-th power
in `GaloisField 7 2`. -/
theorem f1_instance_7 (a : ZMod 7) :
    ∃ z : GaloisField 7 2, z ^ (2 ^ 3 * 1) = algebraMap (ZMod 7) (GaloisField 7 2) a :=
  exists_root_galoisField 7 3 (by norm_num) (by norm_num) 1 odd_one (Nat.coprime_one_right _) 3
    le_rfl a

/-- `p = 11`, `t = 2` (`11 ≡ -1 mod 4`), `D0 = 3` (`gcd (10, 3) = 1`), `s = 2`: every residue
mod 11 is a 12-th power in `GaloisField 11 2`. -/
theorem f1_instance_11 (a : ZMod 11) :
    ∃ z : GaloisField 11 2, z ^ (2 ^ 2 * 3) = algebraMap (ZMod 11) (GaloisField 11 2) a :=
  exists_root_galoisField 11 2 le_rfl (by norm_num) 3 (by decide) (by norm_num) 2 le_rfl a

/-- The explicit formula as a ring identity, in `ZMod 5` with `B = 2`, `D0 = 1`, `h = 1`,
`u = 1`, `ε = 1`, `c = 1`, `w = 2` (`2 ^ 2 = -1` in `ZMod 5`). -/
theorem f1b_instance : ((1 : ZMod 5) ^ 1 * 2 ^ 1) ^ (2 * 1) = (-1) ^ 1 * 1 :=
  explicit_root_formula 2 1 1 1 1 odd_one (1 : ZMod 5) 2 (by decide) (by decide) (by decide)

/-- F1c instance: in `GaloisField 7 2` an element `w` with `w ^ 8 = -1` exists. -/
theorem f1c_instance_w : ∃ w : GaloisField 7 2, w ^ (2 ^ 3) = -1 := by
  classical
  let _ : Fintype (GaloisField 7 2) := Fintype.ofFinite _
  refine exists_w (p := 7) ?_ 3 (by norm_num)
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 7 2 two_ne_zero

/-- F1c instance: the algorithm's explicit formula for `p = 7`, `D = 8` (`s = 3`, `D0 = 1`),
`h = 3`, `u = 2` (`8 * 2 ≡ 1 mod 3`) computes an 8-th root of every nonzero residue. -/
theorem f1c_instance (w : GaloisField 7 2) (hw : w ^ (2 ^ 3) = -1) (b : ZMod 7) (hb : b ≠ 0) :
    (algebraMap (ZMod 7) (GaloisField 7 2)
        (((-1) ^ (if b ^ ((7 - 1) / 2) = 1 then 0 else 1) * b) ^ 2) *
        w ^ (if b ^ ((7 - 1) / 2) = 1 then 0 else 1)) ^ (2 ^ 3 * 1) =
      algebraMap (ZMod 7) (GaloisField 7 2) b :=
  algorithm_root_correct (by norm_num) 3 1 odd_one 2 (by decide) w hw b hb

/-! ### F2 -/

/-- The bases: one base `b_0 = 2`. -/
def b2 : Fin 1 → ℕ := ![2]

theorem three_sq_zmod7 : ∀ j : Fin 1, (fun _ => (3 : ZMod 7)) j ^ 2 = ((b2 j : ℕ) : ZMod 7) := by
  intro j; fin_cases j; decide

/-- The circuit `x * x - 2` with one input. -/
def Czero : Circuit 1 := sub (mul (input 0) (input 0)) (const 2)

/-- The circuit `x - 3` with one input. -/
def Cnz : Circuit 1 := sub (input 0) (const 3)

/-- Coherent input data: `c_0 = 1`, `r_00 = 1` (the input is `T_0` itself). -/
def c1 : Fin 1 → ℤ := fun _ => 1
def r1 : Fin 1 → Fin 1 → ℕ := fun _ _ => 1

/-- F2 instance: the homomorphism `ℤ[T]/(T^2 - 2) → ZMod 7`, `T ↦ 3`, exists and sends the
class of `x * x - 2` to `0`. -/
theorem f2_instance :
    lift (D := 2) (b := b2) (fun _ => (3 : ZMod 7)) three_sq_zmod7 (circuitClass Czero c1 r1) = 0 := by
  rw [lift_circuitClass]
  simp only [Czero, Circuit.eval, coherentInput, c1, r1]
  decide

/-- F2/F4 instance: `ℤ[T_0, T_1]/(T_0^3 - 2, T_1^3 - 3)` is free of rank `9`, unconditionally. -/
theorem f2_rank_instance : Module.finrank ℤ (Pres 2 3 ![2, 3]) = 9 := by
  rw [finrank_pres_unconditional (by norm_num)]; rfl

/-! ### F3: the Besicovitch hypothesis holds for `b = ![2]`, `D = 2` -/

/-- `a ^ 2 = 2 * b ^ 2` in `ℤ` forces `b = 0`. -/
theorem int_sq_eq_two_mul_sq {a b : ℤ} (h : a ^ 2 = 2 * b ^ 2) : b = 0 := by
  by_contra hb
  have hA : a.natAbs ^ 2 = 2 * b.natAbs ^ 2 := by
    have := congrArg Int.natAbs h
    simpa [Int.natAbs_pow, Int.natAbs_mul] using this
  have hb' : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb
  have ha' : a.natAbs ≠ 0 := by
    intro ha; rw [ha] at hA; simp at hA; exact hb hA
  have h2 := congrArg (fun n => n.factorization 2) hA
  simp only [Nat.factorization_pow, Nat.factorization_mul two_ne_zero (pow_ne_zero 2 hb'),
    Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul, Nat.prime_two.factorization_self] at h2
  omega

/-- The real number `β = 2 ^ (1/2)`. -/
theorem realRoot_two_sq : realRoot 2 2 ^ 2 = 2 := by
  simpa using realRoot_pow (D := 2) (by norm_num) 2

/-- **Besicovitch for `b = ![2]`, `D = 2`, proved:** `1` and `√2` are `ℤ`-linearly independent. -/
theorem besicovitchIndependent_two : BesicovitchIndependent 1 2 b2 := by
  rw [BesicovitchIndependent, Fintype.linearIndependent_iff]
  intro g hg
  set y := realRoot 2 2 with hy
  let e0 : Fin 1 → Fin 2 := fun _ => 0
  let e1 : Fin 1 → Fin 2 := fun _ => 1
  have hsum : ∑ e : Fin 1 → Fin 2, g e • ∏ j, realRoot 2 (b2 j) ^ (e j : ℕ) =
      (g e0 : ℝ) + (g e1 : ℝ) * y := by
    rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp, Fin.sum_univ_two]
    simp [b2, e0, e1, y, Equiv.funUnique, zsmul_eq_mul]
    rfl
  rw [hsum] at hg
  have h1 : g e1 = 0 := by
    apply int_sq_eq_two_mul_sq (a := g e0)
    have : ((g e0 : ℝ)) ^ 2 = 2 * (g e1 : ℝ) ^ 2 := by
      have hx : (g e0 : ℝ) = - ((g e1 : ℝ) * y) := by linarith
      rw [hx, neg_sq, mul_pow, realRoot_two_sq]; ring
    exact_mod_cast this
  have h0 : g e0 = 0 := by
    rw [h1] at hg; simpa using hg
  intro e
  have he : e = e0 ∨ e = e1 := by
    rcases Fin.exists_fin_two.mp ⟨e 0, rfl⟩ with h | h
    · left; funext i; fin_cases i; exact h
    · right; funext i; fin_cases i; exact h
  rcases he with rfl | rfl
  · exact h0
  · exact h1

theorem besicovitchInjective_two : BesicovitchInjective 1 2 b2 (by norm_num) :=
  besicovitchInjective_of_independent _ besicovitchIndependent_two

/-- F3 instance: the real value of `x * x - 2` at `x = √2` is `0`, so its value is `0` at every
root choice in every commutative ring. -/
theorem f3_instance_real_zero : realValue (D := 2) (b := b2) Czero c1 r1 = 0 := by
  simp only [realValue, Czero, Circuit.eval, coherentInput, c1, r1]
  simp only [Int.cast_one, one_mul, Finset.univ_unique, Finset.prod_singleton, pow_one]
  rw [← pow_two]
  have := realRoot_pow (D := 2) (by norm_num) (b2 default)
  simp only [b2] at this ⊢
  rw [this]; norm_num

theorem f3_instance {S : Type*} [CommRing S] (z : Fin 1 → S) (hz : ∀ j, z j ^ 2 = (b2 j : S)) :
    Czero.eval (coherentInput 1 c1 r1 z) = 0 :=
  zero_side (by norm_num) besicovitchInjective_two Czero c1 r1 f3_instance_real_zero z hz

/-- Reduction instance: for the coherent basis `b = ![2, 3]` (pairwise coprime, `> 1`, not
perfect powers) and `D = 6`, Besicovitch's theorem for primes yields `BesicovitchInjective`. -/
theorem reduction_instance (hBes : BesicovitchPrimes) :
    BesicovitchInjective 2 6 ![2, 3] (by norm_num) := by
  apply besicovitchInjective_of_primes (by norm_num) hBes
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> decide
  · intro j; fin_cases j <;> simp
  · intro j c k h
    fin_cases j
    · exact (Nat.prime_two.pow_eq_iff.mp h).2
    · exact (Nat.prime_three.pow_eq_iff.mp h).2

/-! ### F4 -/

theorem f4_rank : Module.finrank ℤ (Pres 1 2 b2) = 2 := by
  rw [finrank_pres (by norm_num) besicovitchIndependent_two]; rfl

/-- The class of `x - 3` is `T - 3`. -/
theorem realValue_Cnz : realValue (D := 2) (b := b2) Cnz c1 r1 = realRoot 2 2 - 3 := by
  simp [realValue, Cnz, Circuit.eval, coherentInput, c1, r1, b2]

theorem realValue_Cnz_ne_zero : realValue (D := 2) (b := b2) Cnz c1 r1 ≠ 0 := by
  rw [realValue_Cnz, sub_ne_zero]
  intro h
  have := realRoot_two_sq
  rw [h] at this; norm_num at this

/-- F4 instance: `N(T - 3) ≠ 0` and `7 ∣ N(T - 3)` in `ℤ[T]/(T^2 - 2)`. -/
theorem f4_instance :
    Algebra.norm ℤ (circuitClass (D := 2) (b := b2) Cnz c1 r1) ≠ 0 ∧
    (7 : ℤ) ∣ Algebra.norm ℤ (circuitClass (D := 2) (b := b2) Cnz c1 r1) := by
  refine ⟨pres_norm_ne_zero (by norm_num) besicovitchInjective_two
    (class_ne_zero_of_real_ne_zero (by norm_num) Cnz c1 r1 realValue_Cnz_ne_zero), ?_⟩
  have hφ : lift (D := 2) (b := b2) (fun _ => (3 : ZMod 7)) three_sq_zmod7
      (circuitClass Cnz c1 r1) = 0 := by
    rw [lift_circuitClass]
    simp only [Cnz, Circuit.eval, coherentInput, c1, r1]
    decide
  exact_mod_cast pres_dvd_norm (by norm_num) besicovitchInjective_two 7 _ hφ

theorem f4_count_instance : (Nat.primeFactors 30).card ≤ Nat.log 2 30 :=
  card_primeFactors_le_log 30

/-! ### F5 -/

theorem admissibleCount_4_1_5 : admissibleCount 4 1 5 = 4 := by decide

theorem density_instance : DensityHypothesis 4 1 5 (4 / 5) := by
  rw [DensityHypothesis, admissibleCount_4_1_5]; norm_num

theorem f5_instance (Z : ℕ → Prop) [DecidablePred Z]
    (hZ : ∀ k ∈ Finset.Icc 1 5, Admissible 4 1 k → Z k → (candidate 4 k : ℤ) ∣ 7) :
    (((Finset.Icc 1 5).filter (fun k => ¬ Admissible 4 1 k ∨ Z k)).card : ℝ) ≤
      (1 - 4 / 5) * 5 + Nat.log 2 (7 : ℤ).natAbs :=
  count_wrong_zero_le 4 1 5 (by norm_num) (4 / 5) density_instance 7 (by norm_num) Z hZ

/-! ### Top level -/

theorem progModulus_one : progModulus 1 = 4 := rfl

theorem density_instance' : DensityHypothesis (progModulus 1) 1 5 (4 / 5) := density_instance

theorem besicovitchInjective_two' :
    BesicovitchInjective 1 (2 ^ 1 * 1) b2 (rootDegree_pos 1 odd_one) :=
  besicovitchInjective_two

/-- Top-level instance, zero circuit `x * x - 2` at `x = √2`: accepted at every prime and every
root choice. -/
theorem top_instance_zero (p : ℕ) [Fact p.Prime] (w : Fin 1 → GaloisField p 2)
    (hw : ∀ j, w j ^ (2 ^ 1 * 1) = (b2 j : GaloisField p 2)) :
    Czero.eval (coherentInput 1 c1 r1 w) = 0 :=
  (rit_main 1 odd_one b2 Czero c1 r1 besicovitchInjective_two' 5 (4 / 5) density_instance'
    _ (normSizeBound_trivial _)).1 f3_instance_real_zero p w hw

open Classical in
/-- Top-level instance, nonzero circuit `x - 3` at `x = √2`: for every choice of root families at
the admissible candidates `k ∈ [1, 5]`, at least `4 - |N(T - 3)|` of them detect the nonzero
value. (All hypotheses of `rit_main` are discharged.) -/
theorem top_instance_nonzero
    (z : ∀ k (hk : Admissible (progModulus 1) 1 k),
      Fin 1 → Fp2 (candidate (progModulus 1) k) hk.1)
    (hz : ∀ k hk j, z k hk j ^ (2 ^ 1 * 1) = (b2 j : Fp2 (candidate (progModulus 1) k) hk.1)) :
    (4 / 5 : ℝ) * 5 -
        ((Algebra.norm ℤ (circuitClass (D := 2 ^ 1 * 1) (b := b2) Cnz c1 r1)).natAbs : ℕ) ≤
      (((Finset.Icc 1 5).filter (fun k => ∃ hk : Admissible (progModulus 1) 1 k,
        Cnz.eval (coherentInput 1 c1 r1 (z k hk)) ≠ 0)).card : ℝ) :=
  ((rit_main 1 odd_one b2 Cnz c1 r1 besicovitchInjective_two' 5 (4 / 5) density_instance'
    _ (normSizeBound_trivial _)).2.2 realValue_Cnz_ne_zero z hz).1

/-- Root families exist at the admissible candidate `k = 2` (`p = 7`). -/
theorem top_instance_roots (hk : Admissible (progModulus 1) 1 2) :
    ∃ w : Fin 1 → Fp2 (candidate (progModulus 1) 2) hk.1,
      ∀ j, w j ^ (2 ^ 1 * 1) = (b2 j : Fp2 (candidate (progModulus 1) 2) hk.1) :=
  exists_root_family 1 odd_one b2 2 hk

theorem admissible_two : Admissible (progModulus 1) 1 2 := by decide

open Classical in
/-- Top-level instance with the norm of the input order (`rit_main_order`), nonzero circuit
`x - 3`; the height hypothesis is discharged with `Λ = |N|`. -/
theorem top_instance_order_nonzero
    (z : ∀ k (hk : Admissible (progModulus 1) 1 k),
      Fin 1 → Fp2 (candidate (progModulus 1) k) hk.1)
    (hz : ∀ k hk j, z k hk j ^ (2 ^ 1 * 1) = (b2 j : Fp2 (candidate (progModulus 1) k) hk.1)) :
    (4 / 5 : ℝ) * 5 -
        ((Algebra.norm ℤ (orderElem (D := 2 ^ 1 * 1) (b := b2) Cnz c1 r1)).natAbs : ℕ) ≤
      (((Finset.Icc 1 5).filter (fun k => ∃ hk : Admissible (progModulus 1) 1 k,
        Cnz.eval (coherentInput 1 c1 r1 (z k hk)) ≠ 0)).card : ℝ) :=
  ((rit_main_order 1 odd_one b2 Cnz c1 r1 besicovitchInjective_two' 5 (4 / 5) density_instance'
    _ (Nat.lt_two_pow_self).le).2 realValue_Cnz_ne_zero z hz).1

end Rit.Examples
