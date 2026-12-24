module

public import RitCircuit
public import RitNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Algebra.Ring.Hom.InjSurj

/-!
# F3. One-sided error (conditional on the Besicovitch hypothesis) and F4 for the presentation ring

* `realRoot D x = x ^ (1 / D)`, the nonnegative real `D`-th root of a natural number.
* `realEval`: the ring homomorphism `Pres m D b →+* ℝ`, `T_j ↦ b_j ^ (1/D)`.
* `BesicovitchInjective`: named hypothesis, `realEval` is injective.
* `BesicovitchIndependent`: named hypothesis, the `D ^ m` real numbers
  `∏_j (b_j ^ (1/D)) ^ e_j` with `0 ≤ e_j < D` are linearly independent over `ℤ`
  (this is the form in which Besicovitch's theorem is applied to the coherent basis).
  It implies `BesicovitchInjective` (`besicovitchInjective_of_independent`), and also gives
  an explicit `ℤ`-basis of `Pres m D b` of size `D ^ m`.
* One-sided error: `zero_side` (real value zero ⇒ every reduction is zero) and
  `class_ne_zero_of_real_ne_zero`.
* Under `BesicovitchInjective`: `Pres m D b` is a domain, a free and finite `ℤ`-module;
  hence `N(x) ≠ 0` for `x ≠ 0` and `p ∣ N(x)` whenever a homomorphism to a field of
  characteristic `p` kills `x`.
* `coherent_input_real`: the coherent monomial realizes the original input `a_i ^ (1/d_i)`.
-/

@[expose] public section

namespace Rit

open Pres

/-- The nonnegative real `D`-th root of a natural number. -/
noncomputable def realRoot (D : ℕ) (x : ℕ) : ℝ := (x : ℝ) ^ ((D : ℝ)⁻¹)

theorem realRoot_nonneg (D x : ℕ) : 0 ≤ realRoot D x :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem realRoot_pow {D : ℕ} (hD : 0 < D) (x : ℕ) : realRoot D x ^ D = (x : ℝ) :=
  Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hD.ne'

variable (m D : ℕ) (b : Fin m → ℕ)

/-- The real evaluation `Pres m D b →+* ℝ` sending `T_j` to the positive real `D`-th root of
`b_j`. -/
noncomputable def realEval (hD : 0 < D) : Pres m D b →+* ℝ :=
  Pres.lift (fun j => realRoot D (b j)) (fun j => realRoot_pow hD (b j))

@[simp]
theorem realEval_T (hD : 0 < D) (j : Fin m) :
    realEval m D b hD (T m D b j) = realRoot D (b j) := by
  simp [realEval]

/-- **Named hypothesis (Besicovitch, injective form).** The map `Pres m D b → ℝ`,
`T_j ↦ b_j ^ (1/D)`, is injective, i.e. `ℤ[β_j] ≅ ℤ[T]/(T_j^D - b_j)`. -/
def BesicovitchInjective (hD : 0 < D) : Prop :=
  Function.Injective (realEval m D b hD)

/-- **Named hypothesis (Besicovitch, linear independence form).** The `D ^ m` real monomials
`∏_j β_j ^ e_j` (`β_j = b_j ^ (1/D)`, `0 ≤ e_j < D`) are linearly independent over `ℤ`. -/
def BesicovitchIndependent : Prop :=
  LinearIndependent ℤ (fun e : Fin m → Fin D => ∏ j, realRoot D (b j) ^ (e j : ℕ))

variable {m D b}

theorem realEval_redMon (hD : 0 < D) (e : Fin m → Fin D) :
    realEval m D b hD (redMon m D b e) = ∏ j, realRoot D (b j) ^ (e j : ℕ) := by
  simp [redMon, map_prod]

/-- The linear-independence form implies the injective form (using that the reduced monomials
span `Pres m D b`, proved unconditionally in `Pres.span_redMon`). -/
theorem besicovitchInjective_of_independent (hD : 0 < D) (h : BesicovitchIndependent m D b) :
    BesicovitchInjective m D b hD := by
  rw [BesicovitchInjective, injective_iff_map_eq_zero]
  intro x hx
  have hmem : x ∈ Submodule.span ℤ (Set.range (redMon m D b)) := by
    rw [span_redMon hD]; trivial
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
  rw [map_sum] at hx
  simp only [map_zsmul, realEval_redMon] at hx
  have hg := (Fintype.linearIndependent_iff.mp h) g hx
  simp [hg]

/-- Under `BesicovitchIndependent`, the reduced monomials form a `ℤ`-basis of `Pres m D b`. -/
noncomputable def redBasis (hD : 0 < D) (h : BesicovitchIndependent m D b) :
    Module.Basis (Fin m → Fin D) ℤ (Pres m D b) :=
  Module.Basis.mk (v := redMon m D b)
    (LinearIndependent.of_comp (realEval m D b hD).toAddMonoidHom.toIntLinearMap (by
      have : ((realEval m D b hD).toAddMonoidHom.toIntLinearMap ∘ redMon m D b) =
          fun e : Fin m → Fin D => ∏ j, realRoot D (b j) ^ (e j : ℕ) := by
        funext e; exact realEval_redMon hD e
      rw [this]; exact h))
    (by rw [span_redMon hD])

/-- Under `BesicovitchIndependent`, `Pres m D b` is a free `ℤ`-module of rank `D ^ m`. -/
theorem finrank_pres (hD : 0 < D) (h : BesicovitchIndependent m D b) :
    Module.finrank ℤ (Pres m D b) = D ^ m := by
  rw [Module.finrank_eq_card_basis (redBasis hD h), Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

/-! ### Structure of `Pres m D b` under the injective hypothesis -/

theorem pres_finite (hD : 0 < D) : Module.Finite ℤ (Pres m D b) := by
  classical
  refine ⟨⟨Finset.univ.image (redMon m D b), ?_⟩⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, span_redMon hD]

theorem pres_isDomain (hD : 0 < D) (h : BesicovitchInjective m D b hD) :
    IsDomain (Pres m D b) :=
  Function.Injective.isDomain (realEval m D b hD) h

theorem pres_torsionFree (hD : 0 < D) (h : BesicovitchInjective m D b hD) :
    Module.IsTorsionFree ℤ (Pres m D b) :=
  Function.Injective.moduleIsTorsionFree (realEval m D b hD) h (fun r x => map_zsmul _ r x)

theorem pres_free (hD : 0 < D) (h : BesicovitchInjective m D b hD) :
    Module.Free ℤ (Pres m D b) := by
  have := pres_finite (b := b) hD
  have := pres_torsionFree hD h
  exact Module.free_of_finite_type_torsion_free'

/-- **F4 (nonvanishing of the norm in the presentation ring).** -/
theorem pres_norm_ne_zero (hD : 0 < D) (h : BesicovitchInjective m D b hD) {x : Pres m D b}
    (hx : x ≠ 0) : Algebra.norm ℤ x ≠ 0 := by
  have := pres_finite (b := b) hD
  have := pres_free hD h
  have := pres_isDomain hD h
  exact norm_ne_zero_of_domain hx

/-- **F4 (bad primes divide the norm in the presentation ring).** -/
theorem pres_dvd_norm (hD : 0 < D) (h : BesicovitchInjective m D b hD) {F : Type*} [Field F]
    (p : ℕ) [CharP F p] (φ : Pres m D b →+* F) {x : Pres m D b} (hx : φ x = 0) :
    (p : ℤ) ∣ Algebra.norm ℤ x := by
  have := pres_finite (b := b) hD
  have := pres_free hD h
  exact dvd_norm_of_map_eq_zero p φ hx

/-! ### F3. One-sided error -/

/-- The real value of the circuit at the coherent inputs `c_i * ∏_j β_j ^ (r i j)`. -/
noncomputable def realValue {n : ℕ} (C : Circuit n) (c : Fin n → ℤ) (r : Fin n → Fin m → ℕ) :
    ℝ :=
  C.eval (coherentInput m c r (fun j => realRoot D (b j)))

theorem realEval_circuitClass (hD : 0 < D) {n : ℕ} (C : Circuit n) (c : Fin n → ℤ)
    (r : Fin n → Fin m → ℕ) :
    realEval m D b hD (circuitClass C c r) = realValue (D := D) (b := b) C c r := by
  rw [realEval, lift_circuitClass]; rfl

/-- **F3a (zero side).** Under `BesicovitchInjective`, if the real value vanishes, then for
*every* commutative ring `S` and *every* family `z` with `z_j ^ D = b_j`, the circuit
evaluated at the coherent inputs built from `z` vanishes. -/
theorem zero_side (hD : 0 < D) (hB : BesicovitchInjective m D b hD) {n : ℕ} (C : Circuit n)
    (c : Fin n → ℤ) (r : Fin n → Fin m → ℕ) (hreal : realValue (D := D) (b := b) C c r = 0)
    {S : Type*} [CommRing S] (z : Fin m → S) (hz : ∀ j, z j ^ D = (b j : S)) :
    C.eval (coherentInput m c r z) = 0 := by
  have hclass : circuitClass (D := D) (b := b) C c r = 0 := by
    apply hB
    rw [realEval_circuitClass, hreal, map_zero]
  rw [← lift_circuitClass z hz, hclass, map_zero]

/-- **F3b (nonzero side).** If the real value is nonzero, the class in `Pres m D b` is nonzero
(no hypothesis needed). -/
theorem class_ne_zero_of_real_ne_zero (hD : 0 < D) {n : ℕ} (C : Circuit n) (c : Fin n → ℤ)
    (r : Fin n → Fin m → ℕ) (hreal : realValue (D := D) (b := b) C c r ≠ 0) :
    circuitClass (D := D) (b := b) C c r ≠ 0 := by
  intro h
  apply hreal
  rw [← realEval_circuitClass hD, h, map_zero]

/-! ### The coherent monomials realize the original radicals -/

/-- If `a = ∏_j b_j ^ e_j` and `d * r_j = D * e_j` for all `j`, then the nonnegative real
`d`-th root of `a` equals `∏_j (b_j ^ (1/D)) ^ r_j`. -/
theorem coherent_input_real (hD : 0 < D) {d : ℕ} (hd : 0 < d) (a : ℕ) (e r : Fin m → ℕ)
    (ha : a = ∏ j, b j ^ e j) (hr : ∀ j, d * r j = D * e j) :
    (a : ℝ) ^ ((d : ℝ)⁻¹) = ∏ j, realRoot D (b j) ^ r j := by
  have hl : 0 ≤ (a : ℝ) ^ ((d : ℝ)⁻¹) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hr0 : 0 ≤ ∏ j, realRoot D (b j) ^ r j :=
    Finset.prod_nonneg fun j _ => pow_nonneg (realRoot_nonneg _ _) _
  rw [← pow_left_inj₀ hl hr0 hd.ne', Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hd.ne', ha,
    ← Finset.prod_pow, Nat.cast_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← pow_mul, mul_comm (r j) d, hr j, pow_mul, realRoot_pow hD, Nat.cast_pow]

/-- Data of a coherent presentation of the original inputs `a_i ^ (1/d_i)`:
either `a_i = 0` and `c_i = 0`, or `c_i = 1`, `a_i = ∏_j b_j ^ (e i j)` and
`d_i * r i j = D * e i j`. -/
def IsCoherentPresentation {n : ℕ} (a d : Fin n → ℕ) (c : Fin n → ℤ) (e r : Fin n → Fin m → ℕ) :
    Prop :=
  ∀ i, 0 < d i ∧ ((a i = 0 ∧ c i = 0) ∨
    (c i = 1 ∧ a i = ∏ j, b j ^ e i j ∧ ∀ j, d i * r i j = D * e i j))

/-- Under a coherent presentation, the real value at the coherent inputs equals the value of the
circuit at the original inputs `a_i ^ (1/d_i)`. -/
theorem realValue_eq_original (hD : 0 < D) {n : ℕ} (C : Circuit n) {a d : Fin n → ℕ}
    {c : Fin n → ℤ} {e r : Fin n → Fin m → ℕ}
    (hpres : IsCoherentPresentation (D := D) (b := b) a d c e r) :
    C.eval (fun i => (a i : ℝ) ^ ((d i : ℝ)⁻¹)) = realValue (D := D) (b := b) C c r := by
  rw [realValue]
  congr 1
  funext i
  obtain ⟨hd, h | ⟨hc, ha, hr⟩⟩ := hpres i
  · rw [coherentInput, h.1, h.2]
    simp only [Nat.cast_zero, Int.cast_zero, zero_mul]
    exact Real.zero_rpow (inv_ne_zero (by exact_mod_cast hd.ne'))
  · rw [coherentInput, hc, Int.cast_one, one_mul]
    exact coherent_input_real hD hd (a i) (e i) (r i) ha hr

end Rit
