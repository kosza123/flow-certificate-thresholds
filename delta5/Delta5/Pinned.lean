module

public import Kenyon.MatrixTree2
public import Kenyon.Contract
public import Delta5.StageB

/- Module-system port for Palomar. See NOTICE for source and changes. -/
@[expose] public section


/-!
# The Laplacian pinned at a vertex, and the matrix-tree theorem as an equality

For a multigraph `src tgt : E → V` and a vertex `v`, `pinLap src tgt Es v` is the Laplacian of the
edge set `Es` with the row and column of `v` replaced by those of the identity (`redMat` of the
Kenyon package with `R = {v}`, `c = 0`, `z = 1`).

* `det_pinLap`             : `det (pinLap Es v) = numForests Es {v}` (both halves of the matrix-tree
  theorem for rooted forests, proved in the Kenyon package);
* `numForests_univ_eq`     : `numForests univ {v} = numTrees`;
* `numForests_erase_eq`    : `numForests (univ.erase e) {v} = numTreesWithout e`;
* `numTrees_two_pos`       : the two-vertex multigraph with parallel edges has a spanning tree;
* `pinLap_isSymm`, `pinLap_mulVec_single`, `pinLap_posSemidef`, `pinLap_erase`.
-/

open Matrix Finset Kenyon

set_option linter.unusedSectionVars false

namespace Delta5

variable {V E : Type} [Fintype V] [DecidableEq V]

/-- The Laplacian of `Es` pinned at `v`. -/
noncomputable abbrev pinLap (src tgt : E → V) (Es : Finset E) (v : V) : Matrix V V ℝ :=
  redMat src tgt Es {v} (fun _ => 0) 1

/-- **Matrix-tree theorem** (rooted forests, equality form). -/
theorem det_pinLap (src tgt : E → V) (Es : Finset E) (v : V) :
    (pinLap src tgt Es v).det = (numForests src tgt Es {v} : ℝ) := by
  have h1 := numForests_le_det src tgt (c := fun _ => (0 : ℝ)) (fun _ => le_refl 0)
    (z := 1) zero_le_one Es.card Es rfl {v}
  have h2 := det_le_numForests src tgt (z := (1 : ℝ)) zero_le_one Es.card Es rfl {v}
  simp only [one_pow, one_mul] at h1 h2
  exact le_antisymm h2 h1

theorem isForest_singleton_iff {src tgt : E → V} (v : V) (F : Finset E) :
    IsForest src tgt {v} F ↔ IsTree src tgt F := by
  constructor
  · rintro ⟨hc, hconn⟩
    refine ⟨by simpa using hc, fun x y => ?_⟩
    obtain ⟨ρ, hρ, hx⟩ := hconn x
    obtain ⟨ρ', hρ', hy⟩ := hconn y
    rw [Finset.mem_singleton] at hρ hρ'
    subst hρ; subst hρ'
    exact hx.trans hy.symm
  · intro h; exact h.isForest v

theorem numForests_univ_eq [Fintype E] (src tgt : E → V) (v : V) :
    numForests src tgt univ {v} = numTrees src tgt := by
  classical
  unfold numForests numTrees
  rw [Finset.powerset_univ]
  congr 1
  ext F
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isForest_singleton_iff]

theorem numForests_erase_eq [Fintype E] [DecidableEq E] (src tgt : E → V) (v : V) (e : E) :
    numForests src tgt (univ.erase e) {v} = numTreesWithout src tgt e := by
  classical
  unfold numForests numTreesWithout IsTreeWithout
  congr 1
  ext F
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_univ, true_and,
    isForest_singleton_iff]
  constructor
  · rintro ⟨hsub, ht⟩
    exact ⟨ht, fun he => by have := hsub he; simp at this⟩
  · rintro ⟨ht, he⟩
    refine ⟨fun x hx => ?_, ht⟩
    rw [Finset.mem_erase]
    exact ⟨fun h => he (h ▸ hx), Finset.mem_univ x⟩

/-- The multigraph with two vertices and every edge joining them has a spanning tree. -/
theorem numTrees_two_pos {E : Type} [Fintype E] (e0 : E) :
    1 ≤ numTrees (fun _ : E => (0 : Fin 2)) (fun _ => (1 : Fin 2)) := by
  classical
  unfold numTrees
  apply Finset.card_pos.mpr
  refine ⟨{e0}, ?_⟩
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, ?_⟩
  · simp
  · have h01 : Conn (fun _ : E => (0 : Fin 2)) (fun _ => (1 : Fin 2)) {e0} 0 1 :=
      Conn.step (Finset.mem_singleton_self e0)
    intro x y
    fin_cases x <;> fin_cases y
    · exact Conn.refl
    · exact h01
    · exact h01.symm
    · exact Conn.refl

theorem pinLap_isSymm (src tgt : E → V) (Es : Finset E) (v : V) :
    (pinLap src tgt Es v).IsSymm := by
  ext a b
  simp only [transpose_apply, redMat, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
    Matrix.sum_apply, vecMulVec_apply, smul_eq_mul]
  congr 1
  · by_cases h : a = b
    · subst h; rfl
    · simp [h, Ne.symm h]
  · congr 1; apply Finset.sum_congr rfl; intro e _; ring

theorem incR_pin (src tgt : E → V) (v : V) (e : E) : incR src tgt {v} e v = 0 := by
  simp [incR]

/-- The column of `v` is the unit vector `e_v`. -/
theorem pinLap_apply_pin (src tgt : E → V) (Es : Finset E) (v x : V) :
    pinLap src tgt Es v x v = if x = v then 1 else 0 := by
  simp only [redMat, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
    Matrix.sum_apply, vecMulVec_apply, incR_pin, mul_zero, Finset.sum_const_zero, smul_zero,
    add_zero, Finset.mem_singleton]
  by_cases h : x = v
  · simp [h]
  · simp [h]

theorem pinLap_mulVec_single (src tgt : E → V) (Es : Finset E) (v : V) :
    pinLap src tgt Es v *ᵥ Pi.single v 1 = Pi.single v 1 := by
  rw [mulVec_single_one]
  funext x
  rw [Matrix.col_apply, pinLap_apply_pin, Pi.single_apply]

theorem pinLap_posSemidef (src tgt : E → V) (Es : Finset E) (v : V) :
    (pinLap src tgt Es v).PosSemidef :=
  redMat_posSemidef src tgt Es {v} (fun _ => le_refl 0) zero_le_one

/-- Deleting an edge subtracts its rank-one term. -/
theorem pinLap_erase [DecidableEq E] (src tgt : E → V) {Es : Finset E} {e : E} (he : e ∈ Es)
    (v : V) :
    pinLap src tgt Es v
      = pinLap src tgt (Es.erase e) v + vecMulVec (incR src tgt {v} e) (incR src tgt {v} e) := by
  simp only [pinLap, redMat]
  rw [← Finset.add_sum_erase Es _ he]
  simp only [one_smul]
  abel

end Delta5
