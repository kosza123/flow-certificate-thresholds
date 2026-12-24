module

public import KStruct.Gadget2
public import Mathlib.Analysis.Matrix.PosDef

/- Module-system port for Palomar. See NOTICE for source and changes. -/
@[expose] public section


/-!
# Tools for (U7): signs and integrality of minors, two-row expansion, rewirings

* `det_nonneg_of_posSemidef` : a real positive semidefinite matrix has `det ≥ 0`;
* `det_int_of_int` : a real matrix with integer entries has an integer determinant;
* `pinLap_int` : the pinned Laplacian has integer entries;
* `det_two_rows` : `det (M + a eᵢeᵢᵀ + c eⱼeⱼᵀ + b (eᵢeⱼᵀ + eⱼeᵢᵀ))` as a polynomial in `a, b, c`;
* `rw5`, `sum_rw5`, `pinLap_rw5_rest` : five edges re-assigned to prescribed ends.

Formalisation — Claude sessions.
-/

open Matrix Finset Kenyon Delta5

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace KStruct

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem det_nonneg_of_posSemidef {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) : 0 ≤ A.det := by
  rw [hA.1.det_eq_prod_eigenvalues]
  apply Finset.prod_nonneg
  intro i _
  have := hA.eigenvalues_nonneg i
  simpa using this

theorem det_int_of_int {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ)
    (h : ∀ i j, ∃ z : ℤ, M i j = z) : ∃ z : ℤ, M.det = z := by
  choose Z hZ using h
  refine ⟨(Matrix.of Z).det, ?_⟩
  have hM : M = (Matrix.of Z).map (Int.castRingHom ℝ) := by
    ext i j; simp [hZ]
  rw [hM, Int.cast_det]
  rfl

theorem ev_int (q u w a : V) : ∃ z : ℤ, ev q u w a = z :=
  ⟨if a = q then 0 else (if a = w then 1 else 0) - (if a = u then 1 else 0), by
    unfold ev; split_ifs <;> simp⟩

theorem pinLap_int (src tgt : E → V) (Es : Finset E) (q a b : V) :
    ∃ z : ℤ, pinLap src tgt Es q a b = z := by
  choose Z hZ using fun (e : E) (c : V) => ev_int q (src e) (tgt e) c
  refine ⟨(if a = b then (if a = q then 1 else 0) else 0) + ∑ e ∈ Es, Z e a * Z e b, ?_⟩
  simp only [pinLap, redMat, Matrix.add_apply, one_smul, Matrix.sum_apply, vecMulVec_apply,
    incR_eq_ev, hZ, Matrix.diagonal_apply, Finset.mem_singleton]
  push_cast
  congr 1

/-- **Two-row expansion.** -/
theorem det_two_rows {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) {i j : n}
    (hij : i ≠ j) (a b c : ℝ) :
    (M + a • vecMulVec (Pi.single i 1) (Pi.single i 1) + c • vecMulVec (Pi.single j 1) (Pi.single j 1)
        + b • (vecMulVec (Pi.single i 1) (Pi.single j 1) + vecMulVec (Pi.single j 1) (Pi.single i 1))).det
      = M.det + a * (M.updateRow i (Pi.single i 1)).det + c * (M.updateRow j (Pi.single j 1)).det
        + b * ((M.updateRow i (Pi.single j 1)).det + (M.updateRow j (Pi.single i 1)).det)
        + (a * c - b ^ 2) * ((M.updateRow i (Pi.single i 1)).updateRow j (Pi.single j 1)).det := by
  set ei : n → ℝ := Pi.single i 1 with hei
  set ej : n → ℝ := Pi.single j 1 with hej
  have hmat : M + a • vecMulVec ei ei + c • vecMulVec ej ej + b • (vecMulVec ei ej + vecMulVec ej ei)
      = (M.updateRow i (M i + a • ei + b • ej)).updateRow j (M j + b • ei + c • ej) := by
    ext k l
    by_cases hkj : k = j
    · subst hkj
      simp [hei, hej, vecMulVec_apply, Pi.single_apply, hij, Ne.symm hij] <;> ring
    · by_cases hki : k = i
      · subst hki
        simp [hei, hej, vecMulVec_apply, Pi.single_apply, hij, hkj] <;> ring
      · simp [hei, hej, vecMulVec_apply, Pi.single_apply, hki, hkj, updateRow_ne hkj,
          updateRow_ne hki]
  rw [hmat]
  -- expand row `j`
  rw [det_updateRow_add, det_updateRow_add, det_updateRow_smul, det_updateRow_smul]
  have hX : (M.updateRow i (M i + a • ei + b • ej)).updateRow j (M j)
      = M.updateRow i (M i + a • ei + b • ej) := by
    ext k l; by_cases hkj : k = j
    · subst hkj; simp [updateRow_ne (Ne.symm hij)]
    · simp [updateRow_ne hkj]
  rw [hX]
  -- expand row `i` in each term
  rw [updateRow_comm _ hij, updateRow_comm _ hij]
  rw [det_updateRow_add, det_updateRow_add, det_updateRow_smul, det_updateRow_smul]
  rw [det_updateRow_add, det_updateRow_add, det_updateRow_smul, det_updateRow_smul]
  rw [det_updateRow_add, det_updateRow_add, det_updateRow_smul, det_updateRow_smul]
  have hMi : ∀ v : n → ℝ, (M.updateRow j v) i = M i := fun v => by
    rw [updateRow_ne hij]
  have hself' : ∀ v : n → ℝ, (M.updateRow j v).updateRow i (M i) = M.updateRow j v := fun v => by
    rw [← hMi v, updateRow_eq_self]
  simp only [hMi, hself', updateRow_eq_self]
  -- vanishing and swapped terms
  have z1 : ((M.updateRow j ei).updateRow i ei).det = 0 := by
    apply det_zero_of_row_eq hij; simp [updateRow_ne (Ne.symm hij)]
  have z2 : ((M.updateRow j ej).updateRow i ej).det = 0 := by
    apply det_zero_of_row_eq hij; simp [updateRow_ne (Ne.symm hij)]
  have hsw : ((M.updateRow j ei).updateRow i ej).det
      = -((M.updateRow i ei).updateRow j ej).det := by
    have : (M.updateRow j ei).updateRow i ej
        = ((M.updateRow i ei).updateRow j ej).submatrix (Equiv.swap i j) id := by
      ext k l
      by_cases hki : k = i
      · subst hki; simp [Equiv.swap_apply_left]
      · by_cases hkj : k = j
        · subst hkj; simp [Equiv.swap_apply_right, hij, updateRow_ne hki]
        · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, updateRow_ne hki, updateRow_ne hkj]
    rw [this, det_permute, Equiv.Perm.sign_swap hij]
    simp
  rw [z1, z2, hsw, updateRow_comm M (Ne.symm hij) ej ei]
  ring

/-! ### Re-assigning five edges -/

/-- Five edges with new end values. -/
def rw5 (s : E → V) (e1 e2 e3 e4 e5 : E) (v1 v2 v3 v4 v5 : V) : E → V :=
  Function.update (Function.update (Function.update (Function.update (Function.update s e1 v1)
    e2 v2) e3 v3) e4 v4) e5 v5

section RW

variable {e1 e2 e3 e4 e5 : E}

theorem rw5_of_ne (s : E → V) (v1 v2 v3 v4 v5 : V) {e : E} (h1 : e ≠ e1) (h2 : e ≠ e2)
    (h3 : e ≠ e3) (h4 : e ≠ e4) (h5 : e ≠ e5) : rw5 s e1 e2 e3 e4 e5 v1 v2 v3 v4 v5 e = s e := by
  simp [rw5, Function.update_of_ne, h1, h2, h3, h4, h5]

variable (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) (h14 : e1 ≠ e4) (h15 : e1 ≠ e5) (h23 : e2 ≠ e3)
  (h24 : e2 ≠ e4) (h25 : e2 ≠ e5) (h34 : e3 ≠ e4) (h35 : e3 ≠ e5) (h45 : e4 ≠ e5)
include h12 h13 h14 h15 h23 h24 h25 h34 h35 h45

theorem rw5_vals (s : E → V) (v1 v2 v3 v4 v5 : V) :
    rw5 s e1 e2 e3 e4 e5 v1 v2 v3 v4 v5 e1 = v1 ∧ rw5 s e1 e2 e3 e4 e5 v1 v2 v3 v4 v5 e2 = v2 ∧
    rw5 s e1 e2 e3 e4 e5 v1 v2 v3 v4 v5 e3 = v3 ∧ rw5 s e1 e2 e3 e4 e5 v1 v2 v3 v4 v5 e4 = v4 ∧
    rw5 s e1 e2 e3 e4 e5 v1 v2 v3 v4 v5 e5 = v5 := by
  simp [rw5, Function.update_apply, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45, Ne.symm h12,
    Ne.symm h13, Ne.symm h14, Ne.symm h15, Ne.symm h23, Ne.symm h24, Ne.symm h25, Ne.symm h34,
    Ne.symm h35, Ne.symm h45]

theorem sum_rw5 (s t : E → V) (q : V) (a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : V) :
    ∑ e ∈ ({e1, e2, e3, e4, e5} : Finset E),
        vecMulVec (incR (rw5 s e1 e2 e3 e4 e5 a1 a2 a3 a4 a5) (rw5 t e1 e2 e3 e4 e5 b1 b2 b3 b4 b5) {q} e)
          (incR (rw5 s e1 e2 e3 e4 e5 a1 a2 a3 a4 a5) (rw5 t e1 e2 e3 e4 e5 b1 b2 b3 b4 b5) {q} e)
      = ∑ i : Fin 5, vecMulVec (ev q (![a1, a2, a3, a4, a5] i) (![b1, b2, b3, b4, b5] i))
          (ev q (![a1, a2, a3, a4, a5] i) (![b1, b2, b3, b4, b5] i)) := by
  obtain ⟨sa1, sa2, sa3, sa4, sa5⟩ := rw5_vals h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 s a1 a2 a3 a4 a5
  obtain ⟨tb1, tb2, tb3, tb4, tb5⟩ := rw5_vals h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 t b1 b2 b3 b4 b5
  rw [Finset.sum_insert (by simp [h12, h13, h14, h15]), Finset.sum_insert (by simp [h23, h24, h25]),
    Finset.sum_insert (by simp [h34, h35]), Finset.sum_insert (by simp [h45]), Finset.sum_singleton]
  simp only [incR_eq_ev, sa1, sa2, sa3, sa4, sa5, tb1, tb2, tb3, tb4, tb5, Fin.sum_univ_five]
  simp [add_assoc]

end RW

theorem pinLap_rw5_rest (s t : E → V) (q : V) (e1 e2 e3 e4 e5 : E) (a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : V) :
    pinLap (rw5 s e1 e2 e3 e4 e5 a1 a2 a3 a4 a5) (rw5 t e1 e2 e3 e4 e5 b1 b2 b3 b4 b5)
        (univ \ {e1, e2, e3, e4, e5}) q = pinLap s t (univ \ {e1, e2, e3, e4, e5}) q := by
  apply redMat_congr
  intro e he
  have he' := (Finset.mem_sdiff.1 he).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he'
  obtain ⟨n1, n2, n3, n4, n5⟩ := he'
  exact ⟨rw5_of_ne s _ _ _ _ _ n1 n2 n3 n4 n5, rw5_of_ne t _ _ _ _ _ n1 n2 n3 n4 n5⟩

end KStruct
