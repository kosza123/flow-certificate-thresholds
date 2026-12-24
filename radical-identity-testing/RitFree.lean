module

public import RitBesicovitch

/-!
# The presentation ring is a free `ℤ`-module of rank `D ^ m` (unconditionally)

The reduced monomials `∏_j T_j ^ e_j` (`0 ≤ e_j < D`) are linearly independent in
`Pres m D b = ℤ[T]/(T_j^D - b_j)` without any hypothesis.  Method: the `ℤ`-linear "reduction"
map `redCoeff : ℤ[T] → ℤ^{[0,D)^m}`, `X^u ↦ (∏_j b_j ^ (u_j / D)) · e_{u mod D}`, kills the ideal
`(T_j^D - b_j)`, and sends a combination of reduced monomials to its coefficient vector.
Together with `Pres.span_redMon` this gives an explicit basis.
-/

@[expose] public section

namespace Rit

open MvPolynomial Pres

variable {m D : ℕ} {b : Fin m → ℕ}

/-- The reduced exponent `u mod D`. -/
def redIdx (hD : 0 < D) (u : Fin m →₀ ℕ) : Fin m → Fin D := fun j => ⟨u j % D, Nat.mod_lt _ hD⟩

variable (D b) in
/-- The factor `∏_j b_j ^ (u_j / D)` produced by reduction. -/
def redFac (u : Fin m →₀ ℕ) : ℤ := ∏ j, (b j : ℤ) ^ (u j / D)

variable (b) in
/-- The reduction map `ℤ[T] → ℤ^{[0,D)^m}`. -/
noncomputable def redCoeff (hD : 0 < D) :
    MvPolynomial (Fin m) ℤ →ₗ[ℤ] ((Fin m → Fin D) →₀ ℤ) :=
  (basisMonomials (Fin m) ℤ).constr ℤ
    (fun u => redFac D b u • Finsupp.single (redIdx hD u) (1 : ℤ))

theorem redCoeff_monomial (hD : 0 < D) (u : Fin m →₀ ℕ) (a : ℤ) :
    redCoeff b hD (monomial u a) = a • (redFac D b u • Finsupp.single (redIdx hD u) (1 : ℤ)) := by
  have h1 : monomial u a = a • (basisMonomials (Fin m) ℤ u) := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h1, map_zsmul, redCoeff, Module.Basis.constr_basis]

theorem redIdx_add_single (hD : 0 < D) (u : Fin m →₀ ℕ) (j : Fin m) :
    redIdx hD (u + Finsupp.single j D) = redIdx hD u := by
  funext i
  ext
  simp only [redIdx, Finsupp.add_apply, Finsupp.single_apply]
  split_ifs <;> simp

theorem redFac_add_single (hD : 0 < D) (u : Fin m →₀ ℕ) (j : Fin m) :
    redFac D b (u + Finsupp.single j D) = (b j : ℤ) * redFac D b u := by
  simp only [redFac]
  have : ∀ i, (b i : ℤ) ^ ((u + Finsupp.single j D) i / D) =
      (if j = i then (b i : ℤ) else 1) * (b i : ℤ) ^ (u i / D) := by
    intro i
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs with h
    · rw [Nat.add_div_right _ hD, pow_succ, mul_comm]
    · simp
  rw [Finset.prod_congr rfl (fun i _ => this i), Finset.prod_mul_distrib, Finset.prod_ite_eq]
  simp

theorem redCoeff_mul_gen (hD : 0 < D) (j : Fin m) (f : MvPolynomial (Fin m) ℤ) :
    redCoeff b hD (f * (X j ^ D - C (b j : ℤ))) = 0 := by
  induction f using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [mul_sub, map_sub, X_pow_eq_monomial, monomial_mul_monomial, mul_one, mul_comm,
      C_mul_monomial, redCoeff_monomial, redCoeff_monomial, redIdx_add_single,
      redFac_add_single hD, sub_eq_zero, smul_smul, smul_smul]
    congr 1
    ring
  | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]

theorem redCoeff_ideal (hD : 0 < D) {x : MvPolynomial (Fin m) ℤ} (hx : x ∈ presIdeal m D b) :
    ∀ f, redCoeff b hD (f * x) = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact fun f => redCoeff_mul_gen hD j f
  | zero => intro f; simp
  | add x y _ _ hx hy => intro f; rw [mul_add, map_add, hx, hy, add_zero]
  | smul r x _ hx => intro f; rw [smul_eq_mul, ← mul_assoc]; exact hx _

theorem mk_monomial (u : Fin m →₀ ℕ) (a : ℤ) :
    (Ideal.Quotient.mk (presIdeal m D b)) (monomial u a) = a • ∏ j, T m D b j ^ u j := by
  rw [monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod,
    zsmul_eq_mul]
  congr 1

/-- **Unconditional linear independence of the reduced monomials.** -/
theorem redMon_linearIndependent (hD : 0 < D) : LinearIndependent ℤ (redMon m D b) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let ex : (Fin m → Fin D) → (Fin m →₀ ℕ) := fun e => Finsupp.equivFunOnFinite.symm
    (fun j => (e j : ℕ))
  let P : MvPolynomial (Fin m) ℤ := ∑ e, monomial (ex e) (g e)
  have hP : Ideal.Quotient.mk (presIdeal m D b) P = ∑ e, g e • redMon m D b e := by
    simp only [P, map_sum, mk_monomial]
    rfl
  have hmem : P ∈ presIdeal m D b := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hP]; exact hg
  have h0 := redCoeff_ideal hD hmem 1
  rw [one_mul] at h0
  have hidx : ∀ e, redIdx hD (ex e) = e := by
    intro e; funext j; ext
    simp [redIdx, ex, Nat.mod_eq_of_lt (e j).isLt]
  have hfac : ∀ e, redFac D b (ex e) = 1 := by
    intro e
    simp only [redFac, ex]
    refine Finset.prod_eq_one (fun j _ => ?_)
    rw [Finsupp.coe_equivFunOnFinite_symm, Nat.div_eq_of_lt (e j).isLt, pow_zero]
  have hcomp : redCoeff b hD P = ∑ e, Finsupp.single e (g e) := by
    simp only [P, map_sum, redCoeff_monomial, hidx, hfac, one_smul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  intro e
  have := congrArg (fun f : (Fin m → Fin D) →₀ ℤ => f e) (hcomp.symm.trans h0)
  simpa [Finsupp.finsetSum_apply, Finsupp.single_apply] using this

/-- **The explicit basis of reduced monomials (unconditional).** -/
noncomputable def presBasis (hD : 0 < D) : Module.Basis (Fin m → Fin D) ℤ (Pres m D b) :=
  Module.Basis.mk (redMon_linearIndependent hD) (by rw [span_redMon hD])

theorem pres_free_unconditional (hD : 0 < D) : Module.Free ℤ (Pres m D b) :=
  Module.Free.of_basis (presBasis hD)

/-- **`Pres m D b` is a free `ℤ`-module of rank `D ^ m`, unconditionally.** -/
theorem finrank_pres_unconditional (hD : 0 < D) : Module.finrank ℤ (Pres m D b) = D ^ m := by
  rw [Module.finrank_eq_card_basis (presBasis (b := b) hD), Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

/-- **F4 (divisibility), unconditional.** Since `Pres m D b` is free of finite rank without any
hypothesis, `p ∣ N(x)` holds for every homomorphism to a field of characteristic `p` that kills
`x`, without the Besicovitch hypothesis.  (The hypothesis is still needed for `N(x) ≠ 0`.) -/
theorem pres_dvd_norm_unconditional (hD : 0 < D) {F : Type*} [Field F] (p : ℕ) [CharP F p]
    (φ : Pres m D b →+* F) {x : Pres m D b} (hx : φ x = 0) : (p : ℤ) ∣ Algebra.norm ℤ x := by
  have := pres_free_unconditional (b := b) hD
  have := pres_finite (b := b) hD
  exact dvd_norm_of_map_eq_zero p φ hx

end Rit
