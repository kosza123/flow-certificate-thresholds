module

public import KStruct.Setup

/- Module-system port for Palomar. See NOTICE for source and changes. -/
@[expose] public section


/-!
# (T1) A maximiser has no cut vertex and no bridge

* `no_cut_vertex` : if `G` is loopless, maximises the number of spanning trees among loopless
  multigraphs with as many edges (`IsMaxTrees`) and has at least three vertices, then for every
  vertex `v`, any two vertices `x, y ≠ v` are joined by a path whose edges avoid `v`
  (`G − v` is connected).
* `no_bridge_conn` : if moreover (or instead) `m ≥ 2`, then for every edge `f`, `G − f` is connected.

Proof of `no_cut_vertex` (matrix form of Marín's argument).  Pin the Laplacian at `v`,
`K = L⁻¹`.  If `x, y` lie in different components of `G − v`, pick edges `e₁ = v–a₁`, `e₂ = v–a₂`
with `a₁` in the component of `x` and `a₂` in that of `y`.  `L` has no entry between the two
components, hence neither has `K`: `K a₁ a₂ = 0`.  Moving `e₁` to `a₁–a₂` multiplies the number of
spanning trees by `1 + (1 - K a₁ a₁) K a₂ a₂ - 2 K a₁ a₂ + K a₁ a₂² = 1 + (1 - K a₁ a₁) K a₂ a₂ > 1`
(`K a₁ a₁ < 1` because `e₁` is not a bridge, `K a₂ a₂ > 0` because `K` is positive definite),
contradicting maximality.  (Equivalently: `τ(G − e + a₁a₂) − τ(G) = τ(G − e) · R_{G₂}(v, a₂) > 0`.)

Credits: Proposition A (no cut vertex) — Carles Marín; reconstruction and formalisation — Claude
sessions.
-/

open Matrix Finset Kenyon Delta5

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace KStruct

/-- An invertible matrix with no entries between a set of indices and its complement has an
inverse with the same property. -/
theorem inv_block_zero {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ)
    (hM : IsUnit M.det) (P : n → Prop) [DecidablePred P]
    (h : ∀ z w, (P z ↔ ¬ P w) → M z w = 0) {z w : n} (hz : P z) (hw : ¬ P w) :
    M⁻¹ z w = 0 := by
  set c : n → ℝ := M⁻¹ *ᵥ Pi.single w 1 with hc
  set c' : n → ℝ := fun i => if P i then 0 else c i with hc'
  have hMc : M *ᵥ c = Pi.single w 1 := by
    rw [hc, mulVec_mulVec, mul_nonsing_inv M hM, one_mulVec]
  have hMc' : M *ᵥ c' = Pi.single w 1 := by
    funext i
    by_cases hi : P i
    · have hiw : i ≠ w := fun h' => hw (h' ▸ hi)
      rw [Pi.single_apply, if_neg hiw]
      simp only [mulVec, dotProduct, hc']
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : P j
      · rw [if_pos hj, mul_zero]
      · rw [h i j ⟨fun _ => hj, fun _ => hi⟩, zero_mul]
    · rw [← hMc]
      simp only [mulVec, dotProduct, hc']
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : P j
      · rw [h i j ⟨fun h' => absurd h' hi, fun h' => absurd hj h'⟩, zero_mul, zero_mul]
      · rw [if_neg hj]
  have hcc : c' = c := by
    have : M⁻¹ *ᵥ (M *ᵥ c') = c' := by
      rw [mulVec_mulVec, nonsing_inv_mul M hM, one_mulVec]
    rw [← this, hMc']
  have hz' : c z = 0 := by
    rw [← hcc]; simp [hc', hz]
  rw [hc, mulVec_single_one] at hz'
  exact hz'

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The edges avoiding `v`. -/
abbrev avoid (src tgt : E → V) (v : V) : Finset E := univ.filter fun e => src e ≠ v ∧ tgt e ≠ v

/-- A path in `G − v` starting away from `v` stays away from `v`. -/
theorem conn_avoid_ne {src tgt : E → V} {v x z : V} (h : Conn src tgt (avoid src tgt v) x z)
    (hx : x ≠ v) : z ≠ v := by
  induction h with
  | refl => exact hx
  | tail _ hbc _ =>
    obtain ⟨e, he, hends⟩ := hbc
    have he' := (Finset.mem_filter.1 he).2
    rcases hends with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2 ▸ he'.2
    · exact h1 ▸ he'.1

/-- A path from `x ≠ v` to `v` reaches a neighbour of `v` inside `G − v`. -/
theorem exists_nbr {src tgt : E → V} {v x : V} (hx : x ≠ v)
    (h : Conn src tgt univ x v) :
    ∃ e ∈ incE src tgt v, Conn src tgt (avoid src tgt v) x (other src tgt v e) := by
  have key : ∀ z, Conn src tgt univ x z → Conn src tgt (avoid src tgt v) x z ∨
      ∃ e ∈ incE src tgt v, Conn src tgt (avoid src tgt v) x (other src tgt v e) := by
    intro z hz
    induction hz with
    | refl => exact Or.inl Conn.refl
    | @tail b c _ hbc ih =>
      rcases ih with ih | ih
      · obtain ⟨e, -, hends⟩ := hbc
        have hb : b ≠ v := conn_avoid_ne ih hx
        by_cases hev : src e ≠ v ∧ tgt e ≠ v
        · exact Or.inl (Relation.ReflTransGen.tail ih
            ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, hev⟩, hends⟩)
        · right
          refine ⟨e, ?_, ?_⟩
          · rw [mem_incE]; tauto
          · have hbo : other src tgt v e = b := by
              unfold other
              rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [if_neg (h1 ▸ hb)]; exact h1
              · by_cases hs : src e = v
                · rw [if_pos hs]; exact h2
                · exfalso
                  have ht : tgt e = v := by tauto
                  exact hb (h2 ▸ ht)
            rw [hbo]; exact ih
      · exact Or.inr ih
  rcases key v h with h' | h'
  · exact absurd rfl (conn_avoid_ne h' hx)
  · exact h'

/-- A maximiser is connected. -/
theorem conn_max (src tgt : E → V) (hmax : IsMaxTrees src tgt) (x y : V) :
    Conn src tgt univ x y := by
  classical
  have h := numTrees_pos_max src tgt hmax
  unfold numTrees at h
  obtain ⟨T, hT⟩ := Finset.card_pos.1 h
  exact Conn.mono (Finset.subset_univ T) ((Finset.mem_filter.1 hT).2.2 x y)

/-- The pinned Laplacian has no entry between a component of `G − v` and the other vertices. -/
theorem pinLap_block {src tgt : E → V} (v a : V) (z w : V)
    (hzw : Conn src tgt (avoid src tgt v) a z ↔ ¬ Conn src tgt (avoid src tgt v) a w) :
    pinLap src tgt univ v z w = 0 := by
  have hne : z ≠ w := by
    intro h; subst h; tauto
  simp only [pinLap, redMat, Matrix.add_apply, Matrix.diagonal_apply_ne _ hne, zero_add, one_smul,
    Matrix.sum_apply, vecMulVec_apply]
  apply Finset.sum_eq_zero
  intro e _
  by_contra hprod
  have hz := left_ne_zero_of_mul hprod
  have hw := right_ne_zero_of_mul hprod
  simp only [incR, inc, Finset.mem_singleton] at hz hw
  by_cases hzv : z = v
  · exact hz (if_pos hzv)
  by_cases hwv : w = v
  · exact hw (if_pos hwv)
  rw [if_neg hzv] at hz
  rw [if_neg hwv] at hw
  have hz' : src e = z ∨ tgt e = z := by
    by_contra hc; push_neg at hc; apply hz; simp [hc.1, hc.2]
  have hw' : src e = w ∨ tgt e = w := by
    by_contra hc; push_neg at hc; apply hw; simp [hc.1, hc.2]
  have hends : (src e = z ∧ tgt e = w) ∨ (src e = w ∧ tgt e = z) := by
    rcases hz' with h1 | h1 <;> rcases hw' with h2 | h2
    · exact absurd (h1.symm.trans h2) hne
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact absurd (h1.symm.trans h2) hne
  have hmem : e ∈ avoid src tgt v := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩ <;> rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [h1, h2] <;> assumption
  have hadj : Conn src tgt (avoid src tgt v) z w :=
    Relation.ReflTransGen.single ⟨e, hmem, hends⟩
  by_cases hz0 : Conn src tgt (avoid src tgt v) a z
  · exact (hzw.1 hz0) (hz0.trans hadj)
  · have hw0 : Conn src tgt (avoid src tgt v) a w := by
      by_contra hc; exact hz0 (hzw.2 hc)
    exact hz0 (hw0.trans hadj.symm)

/-- **(T1) No cut vertex** (Marín's Proposition A). In a loopless maximiser with at least three
vertices, `G − v` is connected for every vertex `v`. -/
theorem no_cut_vertex (src tgt : E → V) (hloop : ∀ e, src e ≠ tgt e) (hmax : IsMaxTrees src tgt)
    (h3 : 3 ≤ Fintype.card V) (v x y : V) (hx : x ≠ v) (hy : y ≠ v) :
    Conn src tgt (avoid src tgt v) x y := by
  classical
  by_contra hxy
  obtain ⟨e1, he1, hx1⟩ := exists_nbr hx (conn_max src tgt hmax x v)
  obtain ⟨e2, he2, hy2⟩ := exists_nbr hy (conn_max src tgt hmax y v)
  set a1 := other src tgt v e1 with ha1
  set a2 := other src tgt v e2 with ha2
  have h12 : ¬ Conn src tgt (avoid src tgt v) a1 a2 := fun h => hxy ((hx1.trans h).trans hy2.symm)
  have hK0 : Kmat src tgt v a1 a2 = 0 :=
    inv_block_zero _ (isUnit_max hmax) (fun z => Conn src tgt (avoid src tgt v) a1 z)
      (fun z w hzw => pinLap_block v a1 z w hzw) Conn.refl h12
  have hmove := K_move hloop hmax (mem_incE.1 he1) (other_ne (hloop e2) (mem_incE.1 he2))
  rw [← ha1, ← ha2, hK0] at hmove
  have hlt := K_diag_lt_one hloop hmax (Or.inl h3) (mem_incE.1 he1)
  rw [← ha1] at hlt
  have hpos := K_diag_pos (v := v) hmax a2
  have : 0 < (1 - Kmat src tgt v a1 a1) * Kmat src tgt v a2 a2 := mul_pos (by linarith) hpos
  linarith

/-- **(T1) No bridge.** In a loopless maximiser with at least two edges (or at least three
vertices), `G − f` is connected for every edge `f`. -/
theorem no_bridge_conn (src tgt : E → V) (hloop : ∀ e, src e ≠ tgt e) (hmax : IsMaxTrees src tgt)
    (hsize : 2 ≤ Fintype.card E ∨ 3 ≤ Fintype.card V) (f : E) (x y : V) :
    Conn src tgt (univ.erase f) x y := by
  classical
  have h := no_bridge src tgt hloop hmax hsize.symm f
  unfold numTreesWithout at h
  obtain ⟨T, hT⟩ := Finset.card_pos.1 h
  have hT' := (Finset.mem_filter.1 hT).2
  refine Conn.mono (fun e he => Finset.mem_erase.2 ⟨fun h' => hT'.2 (h' ▸ he), Finset.mem_univ _⟩)
    (hT'.1.2 x y)

end KStruct
