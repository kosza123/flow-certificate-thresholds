module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/- Module-system port for Palomar. See NOTICE for source and changes. -/
@[expose] public section


/-!
# Stage B: determinant identities for edge moves and vertex splits

`L` is an invertible real matrix (in the application: the reduced Laplacian with the row and column of
the vertex `v` removed) and `K = L⁻¹`.

* (B1) `det_move`: moving an edge `v–a` to `a–b` replaces `L` by
  `L - e_a e_aᵀ + (e_a - e_b)(e_a - e_b)ᵀ`; the determinant is multiplied by
  `1 + (1 - K a a) K b b - 2 K a b + (K a b)²` (for symmetric `L`).
* (B2) `det_bordered`: `det [[L, -β], [-βᵀ, c]] = det L · (c - βᵀ K β)`.
* (B3) `schur_eq_cross`: if `L 𝟙 = β + γ` then `Σ β - βᵀ K β = βᵀ K γ`.
* `split_ratio` combines (B2) and (B3); `cross_eq_sum` writes `βᵀ K γ` as `Σ_{i∈A} Σ_{j∈B} K (u i) (u j)`
  when `β`, `γ` count the edges of the two parts.
-/

open Matrix Finset

namespace Delta5

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- (B1) Determinant after moving an edge `v–a` to `a–b`. -/
theorem det_move (L : Matrix n n ℝ) (hL : IsUnit L.det) (hsym : L.IsSymm)
    (a b : n) :
    (L - vecMulVec (Pi.single a 1) (Pi.single a 1)
        + vecMulVec (Pi.single a 1 - Pi.single b 1) (Pi.single a 1 - Pi.single b 1)).det
      = L.det * (1 + (1 - L⁻¹ a a) * L⁻¹ b b - 2 * L⁻¹ a b + (L⁻¹ a b) ^ 2) := by
  set ea : n → ℝ := Pi.single a 1 with hea
  set eb : n → ℝ := Pi.single b 1 with heb
  set U : Matrix n (Fin 2) ℝ := Matrix.of fun k c => ![(ea - eb) k, ea k] c with hU
  set V : Matrix (Fin 2) n ℝ := Matrix.of fun c k => ![(ea - eb) k, -(ea k)] c with hV
  have hUV : L - vecMulVec ea ea + vecMulVec (ea - eb) (ea - eb) = L + U * V := by
    ext k l
    simp only [hU, hV, Matrix.add_apply, Matrix.sub_apply, vecMulVec_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hUV, det_add_mul U V hL, det_fin_two]
  have hK : (L⁻¹).IsSymm := hsym.inv
  have hba : L⁻¹ b a = L⁻¹ a b := hK.apply a b
  set K := L⁻¹ with hKdef
  -- entries of `V * K * U`
  have hVKU : ∀ c c' : Fin 2, (V * K * U) c c' =
      ∑ k, ∑ l, V c k * K k l * U l c' := by
    intro c c'
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hdot : ∀ x y : n → ℝ, ∑ k, ∑ l, x k * K k l * y l = x ⬝ᵥ (K *ᵥ y) := by
    intro x y
    simp only [dotProduct, mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro l _; ring
  have e00 : (V * K * U) 0 0 = (ea - eb) ⬝ᵥ (K *ᵥ (ea - eb)) := by
    rw [hVKU, ← hdot]; simp [hU, hV]
  have e01 : (V * K * U) 0 1 = (ea - eb) ⬝ᵥ (K *ᵥ ea) := by
    rw [hVKU, ← hdot]; simp [hU, hV]
  have e10 : (V * K * U) 1 0 = -(ea ⬝ᵥ (K *ᵥ (ea - eb))) := by
    rw [hVKU, ← hdot]; simp [hU, hV, Finset.sum_neg_distrib]
  have e11 : (V * K * U) 1 1 = -(ea ⬝ᵥ (K *ᵥ ea)) := by
    rw [hVKU, ← hdot]; simp [hU, hV, Finset.sum_neg_distrib]
  have dK : ∀ p q : n, (Pi.single p (1 : ℝ)) ⬝ᵥ (K *ᵥ Pi.single q 1) = K p q := by
    intro p q
    simp [dotProduct, mulVec, Pi.single_apply]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), e00, e01, e10, e11, mulVec_sub, dotProduct_sub,
    sub_dotProduct, hea, heb, dK, hba]
  ring

/-- (B2) Bordered determinant via the Schur complement. -/
theorem det_bordered (L : Matrix n n ℝ) (hL : IsUnit L.det) (β : n → ℝ) (c : ℝ) :
    (Matrix.fromBlocks L (Matrix.of fun k (_ : Unit) => -β k)
        (Matrix.of fun (_ : Unit) k => -β k) (Matrix.of fun (_ : Unit) (_ : Unit) => c)).det
      = L.det * (c - β ⬝ᵥ (L⁻¹ *ᵥ β)) := by
  let _ : Invertible L := L.invertibleOfIsUnitDet hL
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  congr 1
  rw [Matrix.det_unique]
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, dotProduct, mulVec,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro l _; ring

/-- (B3) If `L 𝟙 = β + γ`, then `Σ β - βᵀ K β = βᵀ K γ`. -/
theorem schur_eq_cross (L : Matrix n n ℝ) (hL : IsUnit L.det) (β γ : n → ℝ)
    (hrow : L *ᵥ (fun _ => (1 : ℝ)) = β + γ) :
    (∑ w, β w) - β ⬝ᵥ (L⁻¹ *ᵥ β) = β ⬝ᵥ (L⁻¹ *ᵥ γ) := by
  have h1 : L⁻¹ *ᵥ (β + γ) = fun _ => (1 : ℝ) := by
    rw [← hrow, mulVec_mulVec, nonsing_inv_mul L hL, one_mulVec]
  rw [mulVec_add] at h1
  have h2 : β ⬝ᵥ (L⁻¹ *ᵥ β + L⁻¹ *ᵥ γ) = ∑ w, β w := by
    rw [h1]; simp [dotProduct]
  rw [dotProduct_add] at h2
  linarith

/-- (B2) + (B3): the vertex-splitting ratio. -/
theorem split_ratio (L : Matrix n n ℝ) (hL : IsUnit L.det) (β γ : n → ℝ)
    (hrow : L *ᵥ (fun _ => (1 : ℝ)) = β + γ) :
    (Matrix.fromBlocks L (Matrix.of fun k (_ : Unit) => -β k)
        (Matrix.of fun (_ : Unit) k => -β k)
        (Matrix.of fun (_ : Unit) (_ : Unit) => ∑ w, β w)).det
      = L.det * (β ⬝ᵥ (L⁻¹ *ᵥ γ)) := by
  rw [det_bordered L hL β, schur_eq_cross L hL β γ hrow]

/-- `βᵀ K γ` for incidence-count vectors of two edge sets. -/
theorem cross_eq_sum (K : Matrix n n ℝ) {d : ℕ} (u : Fin d → n)
    (A B : Finset (Fin d)) :
    (∑ i ∈ A, Pi.single (u i) (1 : ℝ)) ⬝ᵥ (K *ᵥ ∑ j ∈ B, Pi.single (u j) (1 : ℝ))
      = ∑ i ∈ A, ∑ j ∈ B, K (u i) (u j) := by
  rw [mulVec_sum, sum_dotProduct]
  apply Finset.sum_congr rfl; intro i _
  rw [dotProduct_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [mulVec_single_one, single_one_dotProduct]
  simp

end Delta5
