module

public import Delta5

/- Module-system port for Palomar. See NOTICE for source and changes. -/
@[expose] public section


/-!
# Concrete spanning-tree counts

Credits: the K_{3,5} path values (2025, 2025, 2112, 2304) come from Filip Majchrzak's work with
GPT (OpenAI); the formalisation is by Claude sessions.

Method: `Delta5.det_pinLap_univ` turns `numTrees` into the determinant of the Laplacian pinned at
the last vertex. That matrix is the real cast of an integer matrix `lapZ`. For an integer
lower-triangular `L` and upper-triangular `U` with `L * lapZ = U` we get
`(∏ L i i) * det lapZ = ∏ U i i`. All integer facts are checked by kernel reduction
(`decide +kernel`, no native code).
-/

open Matrix Finset Kenyon Delta5

namespace KStruct.Numbers

variable {m n : ℕ}

/-- Integer incidence vector. -/
def incZ (src tgt : Fin m → Fin n) (e : Fin m) (a : Fin n) : ℤ :=
  (if tgt e = a then 1 else 0) - (if src e = a then 1 else 0)

/-- Integer Laplacian pinned at `v` (row and column of `v` replaced by those of the identity). -/
def lapZ (src tgt : Fin m → Fin n) (v : Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i = v ∨ j = v then (if i = j then 1 else 0)
    else ∑ e, incZ src tgt e i * incZ src tgt e j

theorem cast_incZ (src tgt : Fin m → Fin n) (e : Fin m) (a : Fin n) :
    ((incZ src tgt e a : ℤ) : ℝ) = inc src tgt e a := by
  unfold incZ inc; push_cast; split_ifs <;> simp

theorem pinLap_eq_lapZ (src tgt : Fin m → Fin n) (v : Fin n) :
    pinLap src tgt univ v = (lapZ src tgt v).map (fun x : ℤ => (x : ℝ)) := by
  ext i j
  simp only [pinLap, redMat, lapZ, map_apply, Matrix.add_apply,
    Matrix.sum_apply, vecMulVec_apply, incR, Finset.mem_singleton, one_smul, diagonal_apply]
  by_cases hi : i = v
  · subst hi; simp
  · by_cases hj : j = v
    · subst hj; simp [hi]
    · simp [hi, hj, cast_incZ]

theorem numTrees_eq_of_LU (src tgt : Fin m → Fin n) (v : Fin n) (N : ℕ)
    (L U : Fin n → Fin n → ℤ) (hLU : Matrix.of L * lapZ src tgt v = Matrix.of U)
    (hL : ∀ i j : Fin n, i < j → L i j = 0) (hU : ∀ i j : Fin n, j < i → U i j = 0)
    (hne : ∏ i, L i i ≠ 0) (hprod : (∏ i, L i i) * N = ∏ i, U i i) :
    numTrees src tgt = N := by
  have hLd : (Matrix.of L).det = ∏ i, L i i :=
    det_of_isLowerTriangular (Matrix.of L) (fun i j h => hL i j h)
  have hUd : (Matrix.of U).det = ∏ i, U i i :=
    det_of_isUpperTriangular (M := Matrix.of U) (fun i j h => hU i j h)
  have hA : (lapZ src tgt v).det = N := by
    have h := congrArg Matrix.det hLU
    rw [det_mul, hLd, hUd, ← hprod] at h
    exact mul_left_cancel₀ hne h
  have h := det_pinLap_univ src tgt v
  rw [pinLap_eq_lapZ, ← Int.cast_det, hA] at h
  exact_mod_cast h.symm

/-- `K_{3,5}`: `a1,a2,a3 = 0,1,2`, `b0,…,b4 = 3,…,7`, edge `5(i-1)+j` joins `a_i` and `b_j`. -/
def K35Src : Fin 15 → Fin 8 := ![0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2]
def K35Tgt : Fin 15 → Fin 8 := ![3, 4, 5, 6, 7, 3, 4, 5, 6, 7, 3, 4, 5, 6, 7]

theorem numTrees_K35 : numTrees K35Src K35Tgt = 2025 :=
  numTrees_eq_of_LU _ _ 7 2025
    ![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![1, 1, 1, 5, 0, 0, 0, 0], ![1, 1, 1, 1, 4, 0, 0, 0], ![1, 1, 1, 1, 1, 3, 0, 0], ![1, 1, 1, 1, 1, 1, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 1]]
    ![![5, 0, 0, -1, -1, -1, -1, 0], ![0, 5, 0, -1, -1, -1, -1, 0], ![0, 0, 5, -1, -1, -1, -1, 0], ![0, 0, 0, 12, -3, -3, -3, 0], ![0, 0, 0, 0, 9, -3, -3, 0], ![0, 0, 0, 0, 0, 6, -3, 0], ![0, 0, 0, 0, 0, 0, 3, 0], ![0, 0, 0, 0, 0, 0, 0, 1]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- `K_{3,5}` after moving edge `a1–b0` to `b0–b1`. -/
def K35move1Src : Fin 15 → Fin 8 := ![4, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2]
def K35move1Tgt : Fin 15 → Fin 8 := ![3, 4, 5, 6, 7, 3, 4, 5, 6, 7, 3, 4, 5, 6, 7]

theorem numTrees_K35move1 : numTrees K35move1Src K35move1Tgt = 2025 :=
  numTrees_eq_of_LU _ _ 7 2025
    ![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 1, 1, 5, 0, 0, 0, 0], ![13, 16, 16, 28, 52, 0, 0, 0], ![1, 1, 1, 1, 1, 3, 0, 0], ![1, 1, 1, 1, 1, 1, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 1]]
    ![![4, 0, 0, 0, -1, -1, -1, 0], ![0, 5, 0, -1, -1, -1, -1, 0], ![0, 0, 5, -1, -1, -1, -1, 0], ![0, 0, 0, 13, -7, -2, -2, 0], ![0, 0, 0, 0, 135, -45, -45, 0], ![0, 0, 0, 0, 0, 6, -3, 0], ![0, 0, 0, 0, 0, 0, 3, 0], ![0, 0, 0, 0, 0, 0, 0, 1]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- `K_{3,5}` after moving `a1–b0` to `b0–b1` and then `a2–b0` to `b0–b2`. -/
def K35move2Src : Fin 15 → Fin 8 := ![4, 0, 0, 0, 0, 5, 1, 1, 1, 1, 2, 2, 2, 2, 2]
def K35move2Tgt : Fin 15 → Fin 8 := ![3, 4, 5, 6, 7, 3, 4, 5, 6, 7, 3, 4, 5, 6, 7]

theorem numTrees_K35move2 : numTrees K35move2Src K35move2Tgt = 2112 :=
  numTrees_eq_of_LU _ _ 7 2112
    ![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 5, 0, 0, 0, 0], ![7, 7, 8, 12, 28, 0, 0, 0], ![14, 14, 16, 24, 17, 39, 0, 0], ![1, 1, 1, 1, 1, 1, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 1]]
    ![![4, 0, 0, 0, -1, -1, -1, 0], ![0, 4, 0, 0, -1, -1, -1, 0], ![0, 0, 5, -1, -1, -1, -1, 0], ![0, 0, 0, 14, -6, -6, -1, 0], ![0, 0, 0, 0, 78, -34, -22, 0], ![0, 0, 0, 0, 0, 88, -44, 0], ![0, 0, 0, 0, 0, 0, 3, 0], ![0, 0, 0, 0, 0, 0, 0, 1]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- `K_{3,5}` after the three cumulative moves `a_k–b0` to `b0–b_k`, `k = 1, 2, 3`. -/
def K35move3Src : Fin 15 → Fin 8 := ![4, 0, 0, 0, 0, 5, 1, 1, 1, 1, 6, 2, 2, 2, 2]
def K35move3Tgt : Fin 15 → Fin 8 := ![3, 4, 5, 6, 7, 3, 4, 5, 6, 7, 3, 4, 5, 6, 7]

theorem numTrees_K35move3 : numTrees K35move3Src K35move3Tgt = 2304 :=
  numTrees_eq_of_LU _ _ 7 2304
    ![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![3, 3, 3, 4, 12, 0, 0, 0], ![12, 12, 12, 16, 13, 35, 0, 0], ![12, 12, 12, 16, 13, 13, 22, 0], ![0, 0, 0, 0, 0, 0, 0, 1]]
    ![![4, 0, 0, 0, -1, -1, -1, 0], ![0, 4, 0, 0, -1, -1, -1, 0], ![0, 0, 4, 0, -1, -1, -1, 0], ![0, 0, 0, 3, -1, -1, -1, 0], ![0, 0, 0, 0, 35, -13, -13, 0], ![0, 0, 0, 0, 0, 88, -52, 0], ![0, 0, 0, 0, 0, 0, 36, 0], ![0, 0, 0, 0, 0, 0, 0, 1]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- Triangle with multiplicities (3,1,1): edges `0–1` (three times), `1–2`, `0–2`. -/
def tri311Src : Fin 5 → Fin 3 := ![0, 0, 0, 1, 0]
def tri311Tgt : Fin 5 → Fin 3 := ![1, 1, 1, 2, 2]

theorem numTrees_tri311 : numTrees tri311Src tri311Tgt = 7 :=
  numTrees_eq_of_LU _ _ 2 7
    ![![1, 0, 0], ![3, 4, 0], ![0, 0, 1]]
    ![![4, -3, 0], ![0, 7, 0], ![0, 0, 1]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- 4-cycle `0-1-2-3-0` with edge `0–1` doubled. -/
def c4dblSrc : Fin 5 → Fin 4 := ![0, 0, 1, 2, 3]
def c4dblTgt : Fin 5 → Fin 4 := ![1, 1, 2, 3, 0]

theorem numTrees_c4dbl : numTrees c4dblSrc c4dblTgt = 7 :=
  numTrees_eq_of_LU _ _ 3 7
    ![![1, 0, 0, 0], ![2, 3, 0, 0], ![2, 3, 5, 0], ![0, 0, 0, 1]]
    ![![3, -2, 0, 0], ![0, 5, -3, 0], ![0, 0, 7, 0], ![0, 0, 0, 1]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- Triangle with multiplicities (2,2,1): edges `0–1` (twice), `1–2` (twice), `0–2`. -/
def tri221Src : Fin 5 → Fin 3 := ![0, 0, 1, 1, 0]
def tri221Tgt : Fin 5 → Fin 3 := ![1, 1, 2, 2, 2]

theorem numTrees_tri221 : numTrees tri221Src tri221Tgt = 8 :=
  numTrees_eq_of_LU _ _ 2 8
    ![![1, 0, 0], ![2, 3, 0], ![0, 0, 1]]
    ![![3, -2, 0], ![0, 8, 0], ![0, 0, 1]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)


end KStruct.Numbers
