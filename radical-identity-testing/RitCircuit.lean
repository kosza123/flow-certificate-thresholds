module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# F2. Circuits, evaluation, and the presentation ring

* `Circuit n`: division-free integer arithmetic circuits (as expression trees) with
  constants from `ℤ`, inputs indexed by `Fin n`, and gates `add`, `sub`, `mul`.
* `Circuit.eval`: evaluation in any commutative ring; `Circuit.eval_map`: evaluation commutes
  with ring homomorphisms.
* `Circuit.size` (number of nodes) and `Circuit.maxConst` (largest absolute value of a constant).
  In the module-system port these two definitions were moved here verbatim from `RitNormBound`,
  so that they share the matcher of `Circuit.eval` exactly as in the one-file `Challenge`.
* `Pres m D b = ℤ[T_0, …, T_{m-1}] / (T_j ^ D - b_j)`, the presentation ring of the coherent
  radical basis, with `Pres.lift`: any family `z_j` in a commutative ring `S` with
  `z_j ^ D = b_j` gives a ring homomorphism `Pres m D b →+* S` sending `T_j` to `z_j`.
* Coherent inputs: input `i` is realized as `c_i * ∏_j T_j ^ (r i j)` (`c_i = 0` encodes a
  zero radicand, `c_i = 1` otherwise).
* `Pres.span_redMon`: the reduced monomials `∏_j T_j ^ e_j` with `e_j < D` span `Pres m D b`
  as a `ℤ`-module (unconditionally).
-/

@[expose] public section

namespace Rit

/-- Division-free integer arithmetic circuits with `n` inputs, as expression trees.
(A circuit with shared gates evaluates to the same value as its unfolded tree.) -/
inductive Circuit (n : ℕ) : Type where
  | const : ℤ → Circuit n
  | input : Fin n → Circuit n
  | add : Circuit n → Circuit n → Circuit n
  | sub : Circuit n → Circuit n → Circuit n
  | mul : Circuit n → Circuit n → Circuit n

namespace Circuit

variable {n : ℕ}

/-- Evaluation of a circuit in a commutative ring at the input vector `v`. -/
def eval {S : Type*} [CommRing S] (v : Fin n → S) : Circuit n → S
  | const c => (c : S)
  | input i => v i
  | add C₁ C₂ => eval v C₁ + eval v C₂
  | sub C₁ C₂ => eval v C₁ - eval v C₂
  | mul C₁ C₂ => eval v C₁ * eval v C₂

/-- **F2a.** Evaluation commutes with ring homomorphisms. -/
theorem eval_map {S S' : Type*} [CommRing S] [CommRing S'] (f : S →+* S') (v : Fin n → S)
    (C : Circuit n) : f (C.eval v) = C.eval (f ∘ v) := by
  induction C with
  | const c => simp [eval]
  | input i => simp [eval]
  | add C₁ C₂ ih₁ ih₂ => simp [eval, ih₁, ih₂]
  | sub C₁ C₂ ih₁ ih₂ => simp [eval, ih₁, ih₂]
  | mul C₁ C₂ ih₁ ih₂ => simp [eval, ih₁, ih₂]

end Circuit

/-- Number of nodes of a circuit (expression tree). -/
def Circuit.size {n : ℕ} : Circuit n → ℕ
  | .const _ => 1
  | .input _ => 1
  | .add C₁ C₂ => Circuit.size C₁ + Circuit.size C₂ + 1
  | .sub C₁ C₂ => Circuit.size C₁ + Circuit.size C₂ + 1
  | .mul C₁ C₂ => Circuit.size C₁ + Circuit.size C₂ + 1

/-- Largest absolute value of a constant of the circuit (`0` if there is none). -/
def Circuit.maxConst {n : ℕ} : Circuit n → ℕ
  | .const c => c.natAbs
  | .input _ => 0
  | .add C₁ C₂ => max (Circuit.maxConst C₁) (Circuit.maxConst C₂)
  | .sub C₁ C₂ => max (Circuit.maxConst C₁) (Circuit.maxConst C₂)
  | .mul C₁ C₂ => max (Circuit.maxConst C₁) (Circuit.maxConst C₂)

open MvPolynomial

variable (m D : ℕ) (b : Fin m → ℕ)

/-- The ideal `(T_j ^ D - b_j : j)` in `ℤ[T_0, …, T_{m-1}]`. -/
noncomputable def presIdeal : Ideal (MvPolynomial (Fin m) ℤ) :=
  Ideal.span (Set.range fun j => (X j ^ D - C (b j : ℤ) : MvPolynomial (Fin m) ℤ))

/-- The presentation ring `ℤ[T_0, …, T_{m-1}] / (T_j ^ D - b_j : j)`. -/
abbrev Pres : Type := MvPolynomial (Fin m) ℤ ⧸ presIdeal m D b

namespace Pres

/-- The generator `T_j` of the presentation ring. -/
noncomputable def T (j : Fin m) : Pres m D b := Ideal.Quotient.mk _ (X j)

variable {m D b}

theorem T_pow (j : Fin m) : T m D b j ^ D = (b j : Pres m D b) := by
  have hmem : (X j ^ D - C (b j : ℤ) : MvPolynomial (Fin m) ℤ) ∈ presIdeal m D b :=
    Ideal.subset_span ⟨j, rfl⟩
  have := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [map_sub, map_pow, sub_eq_zero] at this
  simpa [T] using this

/-- **F2b.** Universal property of the presentation: any family `z` with `z_j ^ D = b_j`
gives a ring homomorphism from the presentation ring. -/
noncomputable def lift {S : Type*} [CommRing S] (z : Fin m → S) (hz : ∀ j, z j ^ D = (b j : S)) :
    Pres m D b →+* S :=
  Ideal.Quotient.lift _ (eval₂Hom (Int.castRingHom S) z) (by
    intro a ha
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨j, rfl⟩
      rw [map_sub, map_pow, eval₂Hom_X', eval₂Hom_C, hz j]
      simp
    · exact map_zero _
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro r x _ hx; rw [smul_eq_mul, map_mul, hx, mul_zero])

@[simp]
theorem lift_T {S : Type*} [CommRing S] (z : Fin m → S) (hz : ∀ j, z j ^ D = (b j : S))
    (j : Fin m) : lift z hz (T m D b j) = z j := by
  simp [lift, T]

/-- **F2b (existence form).** -/
theorem exists_lift {S : Type*} [CommRing S] (z : Fin m → S) (hz : ∀ j, z j ^ D = (b j : S)) :
    ∃ φ : Pres m D b →+* S, ∀ j, φ (T m D b j) = z j :=
  ⟨lift z hz, lift_T z hz⟩

/-- Ring homomorphisms out of the presentation ring are determined by the images of the `T_j`. -/
theorem hom_ext {S : Type*} [CommRing S] {φ ψ : Pres m D b →+* S}
    (h : ∀ j, φ (T m D b j) = ψ (T m D b j)) : φ = ψ := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r; simp
  · intro j; exact h j

end Pres

/-- Coherent realization of the original inputs: input `i` is `c_i * ∏_j z_j ^ (r i j)`. -/
def coherentInput {S : Type*} [CommRing S] {n : ℕ} (c : Fin n → ℤ) (r : Fin n → Fin m → ℕ)
    (z : Fin m → S) : Fin n → S :=
  fun i => (c i : S) * ∏ j, z j ^ r i j

theorem map_comp_coherentInput {S S' : Type*} [CommRing S] [CommRing S'] (f : S →+* S') {n : ℕ}
    (c : Fin n → ℤ) (r : Fin n → Fin m → ℕ) (z : Fin m → S) :
    f ∘ coherentInput m c r z = coherentInput m c r (f ∘ z) := by
  funext i; simp [coherentInput, map_prod]

namespace Pres

variable {m D b}

/-- The class in the presentation ring of the circuit value at the coherent inputs. -/
noncomputable def circuitClass {n : ℕ} (C : Circuit n) (c : Fin n → ℤ) (r : Fin n → Fin m → ℕ) :
    Pres m D b :=
  C.eval (coherentInput m c r (T m D b))

/-- **F2c.** The homomorphism given by a root family sends the class of the circuit to the
circuit evaluated at the corresponding coherent inputs. -/
theorem lift_circuitClass {S : Type*} [CommRing S] (z : Fin m → S)
    (hz : ∀ j, z j ^ D = (b j : S)) {n : ℕ} (C : Circuit n) (c : Fin n → ℤ)
    (r : Fin n → Fin m → ℕ) :
    lift z hz (circuitClass (b := b) C c r) = C.eval (coherentInput m c r z) := by
  rw [circuitClass, Circuit.eval_map, map_comp_coherentInput]
  congr 2
  funext j; simp

/-! ### Spanning by reduced monomials -/

variable (m D b) in
/-- Reduced monomials `∏_j T_j ^ e_j` with `0 ≤ e_j < D`. -/
noncomputable def redMon (e : Fin m → Fin D) : Pres m D b := ∏ j, T m D b j ^ (e j : ℕ)

theorem prod_T_pow_mem_span (hD : 0 < D) (u : Fin m → ℕ) :
    (∏ j, T m D b j ^ u j) ∈ Submodule.span ℤ (Set.range (redMon m D b)) := by
  have key : (∏ j, T m D b j ^ u j) =
      ((∏ j, b j ^ (u j / D) : ℕ) : ℤ) • redMon m D b (fun j => ⟨u j % D, Nat.mod_lt _ hD⟩) := by
    rw [zsmul_eq_mul, redMon, Int.cast_natCast, Nat.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    conv_lhs => rw [← Nat.div_add_mod (u j) D]
    rw [pow_add, pow_mul, T_pow, Nat.cast_pow]
  rw [key]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- **F2d.** The reduced monomials span the presentation ring over `ℤ`. -/
theorem span_redMon (hD : 0 < D) :
    Submodule.span ℤ (Set.range (redMon m D b)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction q using MvPolynomial.induction_on' with
  | monomial u a =>
    have : (Ideal.Quotient.mk (presIdeal m D b)) (monomial u a) =
        a • ∏ j, T m D b j ^ u j := by
      rw [monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod,
        zsmul_eq_mul]
      congr 1
    rw [this]
    exact Submodule.smul_mem _ _ (prod_T_pow_mem_span hD u)
  | add p q hp hq =>
    rw [map_add]; exact Submodule.add_mem _ hp hq

end Pres

end Rit
