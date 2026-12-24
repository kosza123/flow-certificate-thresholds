module

public import Delta5.Bridge

/- Module-system port for Palomar. See NOTICE for source and changes. -/
@[expose] public section


/-!
# `T(m)` and the lemma `T(m + 1) ≥ 3/2 · T(m)`

* `Tmax m`: the largest number of spanning trees of a finite loopless multigraph with `m` edges
  (any finite vertex type).  It exists because `numTrees ≤ 2 ^ m`; `le_Tmax`, `exists_Tmax`.
* `numTrees_addPar_ge`: adding a parallel copy of an edge `e` gives at least `2 C + D` trees,
  where `C` (`D`) is the number of trees containing (avoiding) `e`;
* `numTrees_subdiv_ge`: subdividing `e` gives at least `C + 2 D` trees;
* `Tmax_succ`: `3 T(m) ≤ 2 T(m + 1)` for `m ≥ 1`; `Tmax_mono`: `T` is monotone;
* `numTrees_dropLoops`: loops do not change the number of spanning trees (both counts are the same
  determinant: a loop contributes nothing to the Laplacian); `numTrees_le_Tmax_of_card_le`: any finite
  multigraph, loops allowed, with at most `k` edges has at most `T(k)` spanning trees.

The lemma `3/2` and its proof idea (the two operations add up to `3 (C + D)`) come from Filip's
work in a separate chat with GPT (OpenAI); only the inequalities `≥` are needed and proved here.
-/

open Matrix Finset Kenyon

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Delta5

/-! ### `T(m)` -/

/-- The numbers of spanning trees of finite loopless multigraphs with `m` edges. -/
def treeCounts (m : ℕ) : Set ℕ :=
  {n | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (src tgt : E → V),
    Fintype.card E = m ∧ (∀ e, src e ≠ tgt e) ∧ numTrees src tgt = n}

/-- `T(m)`: the largest number of spanning trees of a finite loopless multigraph with `m` edges. -/
noncomputable def Tmax (m : ℕ) : ℕ := sSup (treeCounts m)

theorem numTrees_le_pow {V E : Type} [Fintype V] [Fintype E] (src tgt : E → V) :
    numTrees src tgt ≤ 2 ^ Fintype.card E := by
  classical
  unfold numTrees
  calc _ ≤ (univ : Finset (Finset E)).card := card_filter_le _ _
    _ = 2 ^ Fintype.card E := by rw [card_univ, Fintype.card_finset]

theorem treeCounts_bdd (m : ℕ) : BddAbove (treeCounts m) := by
  refine ⟨2 ^ m, ?_⟩
  rintro n ⟨V, E, _, _, src, tgt, hE, -, rfl⟩
  rw [← hE]; exact numTrees_le_pow src tgt

theorem treeCounts_nonempty (m : ℕ) : (treeCounts m).Nonempty :=
  ⟨_, Fin 2, Fin m, inferInstance, inferInstance, fun _ => 0, fun _ => 1, Fintype.card_fin m,
    fun _ => (by decide : (0 : Fin 2) ≠ 1), rfl⟩

theorem le_Tmax {V E : Type} [Fintype V] [Fintype E] (src tgt : E → V)
    (hloop : ∀ e, src e ≠ tgt e) : numTrees src tgt ≤ Tmax (Fintype.card E) :=
  le_csSup (treeCounts_bdd _) ⟨V, E, inferInstance, inferInstance, src, tgt, rfl, hloop, rfl⟩

theorem exists_Tmax (m : ℕ) : ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (src tgt : E → V),
    Fintype.card E = m ∧ (∀ e, src e ≠ tgt e) ∧ numTrees src tgt = Tmax m :=
  Nat.sSup_mem (treeCounts_nonempty m) (treeCounts_bdd m)

theorem Tmax_zero_le : Tmax 0 ≤ 1 := by
  obtain ⟨V, E, _, _, src, tgt, hE, -, hT⟩ := exists_Tmax 0
  have := numTrees_le_pow src tgt
  rw [hE, hT] at this
  simpa using this

theorem one_le_Tmax {m : ℕ} (hm : 1 ≤ m) : 1 ≤ Tmax m := by
  have h1 := numTrees_two_pos (⟨0, hm⟩ : Fin m)
  have h2 := le_Tmax (fun _ : Fin m => (0 : Fin 2)) (fun _ => 1) (fun _ => by decide)
  rw [Fintype.card_fin] at h2
  omega

/-! ### Connectivity along a vertex map -/

/-- If every edge of `F` is mapped to a path in `F'`, connectivity in `F` transfers to `F'`. -/
theorem conn_map {V V' E E' : Type} {src tgt : E → V} {src' tgt' : E' → V'} {F : Finset E}
    {F' : Finset E'} (φ : V → V') (h : ∀ e ∈ F, Conn src' tgt' F' (φ (src e)) (φ (tgt e)))
    {x y : V} (hc : Conn src tgt F x y) : Conn src' tgt' F' (φ x) (φ y) := by
  unfold Conn at hc
  induction hc with
  | refl => exact Conn.refl
  | @tail b c _ hbc ih =>
    obtain ⟨e, he, hends⟩ := hbc
    have hp := h e he
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hp; exact ih.trans hp
    · rw [h1, h2] at hp; exact ih.trans hp.symm

/-- A set of `|V| - 1` edges joining every vertex to one vertex `z` is a spanning tree. -/
theorem isTree_of_base {V E : Type} [Fintype V] {src tgt : E → V} {T : Finset E} (z : V)
    (hcard : T.card + 1 = Fintype.card V) (hz : ∀ x, Conn src tgt T x z) : IsTree src tgt T :=
  ⟨hcard, fun x y => (hz x).trans (hz y).symm⟩

/-! ### A parallel copy -/

section Par

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Adding a parallel copy of `g` gives at least `numTrees + numTreesWith g` trees (`2 C + D`). -/
theorem numTrees_addPar_ge (src tgt : E → V) (g : E) :
    numTrees src tgt + numTreesWith src tgt g ≤ numTrees (addPar src g) (addPar tgt g) := by
  classical
  unfold numTrees numTreesWith
  set F := (univ : Finset (Finset E)).filter fun T => IsTree src tgt T with hF
  set FW := (univ : Finset (Finset E)).filter fun T => IsTreeWith src tgt g T with hFW
  set fA : Finset E → Finset (Option E) := fun T => T.map Function.Embedding.some with hfA
  set fB : Finset E → Finset (Option E) :=
    fun T => insert none ((T.erase g).map Function.Embedding.some) with hfB
  have hA : (F.image fA).card = F.card := card_image_of_injective _ (map_injective _)
  have hB : (FW.image fB).card = FW.card := by
    apply card_image_of_injOn
    intro T hT S hS hTS
    rw [mem_coe, hFW, mem_filter] at hT hS
    have hn : ∀ X : Finset E, (none : Option E) ∉ X.map Function.Embedding.some := by
      intro X; simp
    have h1 : (T.erase g).map Function.Embedding.some = (S.erase g).map Function.Embedding.some := by
      have := congrArg (fun Y => Y.erase none) hTS
      simp only [hfB, erase_insert (hn _)] at this
      exact this
    have h2 : T.erase g = S.erase g := map_injective _ h1
    rw [← insert_erase hT.2.2, ← insert_erase hS.2.2, h2]
  have hdisj : Disjoint (F.image fA) (FW.image fB) := by
    rw [disjoint_left]
    intro X hX hX'
    obtain ⟨T, -, rfl⟩ := mem_image.1 hX
    obtain ⟨S, -, hS⟩ := mem_image.1 hX'
    have : (none : Option E) ∈ fB S := mem_insert_self _ _
    rw [hS] at this
    simp [hfA] at this
  have hsub : F.image fA ∪ FW.image fB
      ⊆ (univ : Finset (Finset (Option E))).filter
          fun T => IsTree (addPar src g) (addPar tgt g) T := by
    intro X hX
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rcases mem_union.1 hX with hX | hX
    · obtain ⟨T, hT, rfl⟩ := mem_image.1 hX
      rw [hF, mem_filter] at hT
      exact isTree_map_some g hT.2
    · obtain ⟨T, hT, rfl⟩ := mem_image.1 hX
      rw [hFW, mem_filter] at hT
      exact isTree_swap hT.2.1 hT.2.2
  calc F.card + FW.card = (F.image fA ∪ FW.image fB).card := by
        rw [card_union_of_disjoint hdisj, hA, hB]
    _ ≤ _ := card_le_card hsub

end Par

/-! ### Subdivision -/

section Subdiv

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Start of the edges after subdividing `e` by a new vertex `none`: `some e` runs from `src e` to
`none`, the new edge `none` from `none` to `tgt e`. -/
def subSrc (src : E → V) : Option E → Option V := fun o => o.elim none (fun e' => some (src e'))

/-- End of the edges after subdividing `e`. -/
def subTgt (tgt : E → V) (e : E) : Option E → Option V :=
  fun o => o.elim (some (tgt e)) (fun e' => if e' = e then none else some (tgt e'))

theorem subdiv_loopless {src tgt : E → V} (hloop : ∀ e, src e ≠ tgt e) (e : E) :
    ∀ o, subSrc src o ≠ subTgt tgt e o := by
  intro o
  cases o with
  | none => simp [subSrc, subTgt]
  | some e' =>
    by_cases h : e' = e
    · simp [subSrc, subTgt, h]
    · simp [subSrc, subTgt, h, hloop e']

theorem subdiv_step_some {src tgt : E → V} {e f : E} {F : Finset (Option E)} (hf : some f ∈ F)
    (hfe : f ≠ e) : Conn (subSrc src) (subTgt tgt e) F (some (src f)) (some (tgt f)) := by
  have := Conn.step (src := subSrc src) (tgt := subTgt tgt e) hf
  simpa [subSrc, subTgt, hfe] using this

theorem subdiv_step_e {src tgt : E → V} {e : E} {F : Finset (Option E)} (he : some e ∈ F) :
    Conn (subSrc src) (subTgt tgt e) F (some (src e)) none := by
  have := Conn.step (src := subSrc src) (tgt := subTgt tgt e) he
  simpa [subSrc, subTgt] using this

theorem subdiv_step_none {src tgt : E → V} {e : E} {F : Finset (Option E)} (he : none ∈ F) :
    Conn (subSrc src) (subTgt tgt e) F none (some (tgt e)) := by
  have := Conn.step (src := subSrc src) (tgt := subTgt tgt e) he
  simpa [subSrc, subTgt] using this

theorem none_not_mem_map (X : Finset E) : (none : Option E) ∉ X.map Function.Embedding.some := by
  simp

theorem card_option_V : Fintype.card (Option V) = Fintype.card V + 1 := Fintype.card_option

/-- A tree containing `e` gives a tree of the subdivision containing both halves. -/
theorem isTree_subdiv_with {src tgt : E → V} {e : E} {T : Finset E} (hT : IsTree src tgt T)
    (he : e ∈ T) :
    IsTree (subSrc src) (subTgt tgt e) (insert none (T.map Function.Embedding.some)) := by
  set T' := insert none (T.map Function.Embedding.some) with hT'
  refine isTree_of_base (some (src e)) ?_ ?_
  · rw [hT', card_insert_of_notMem (none_not_mem_map T), card_map, Fintype.card_option, ← hT.1]
  · have hmap : ∀ a b, Conn src tgt T a b
        → Conn (subSrc src) (subTgt tgt e) T' (some a) (some b) := by
      intro a b hab
      refine conn_map some (fun f hf => ?_) hab
      have hfT' : some f ∈ T' := mem_insert_of_mem (mem_map_of_mem _ hf)
      by_cases hfe : f = e
      · subst hfe
        exact (subdiv_step_e hfT').trans (subdiv_step_none (mem_insert_self _ _))
      · exact subdiv_step_some hfT' hfe
    intro x
    cases x with
    | none => exact (subdiv_step_e (mem_insert_of_mem (mem_map_of_mem _ he))).symm
    | some a => exact hmap a (src e) (hT.2 a (src e))

/-- A tree avoiding `e`, plus one half of the subdivided edge, is a tree of the subdivision. -/
theorem isTree_subdiv_without {src tgt : E → V} {e : E} {T : Finset E} (hT : IsTree src tgt T)
    (he : e ∉ T) (z : Option E) (hz : z = none ∨ z = some e) :
    IsTree (subSrc src) (subTgt tgt e) (insert z (T.map Function.Embedding.some)) := by
  set T' := insert z (T.map Function.Embedding.some) with hT'
  have hzT : z ∉ T.map Function.Embedding.some := by
    rcases hz with rfl | rfl
    · exact none_not_mem_map T
    · simpa using he
  refine isTree_of_base (some (src e)) ?_ ?_
  · rw [hT', card_insert_of_notMem hzT, card_map, Fintype.card_option, ← hT.1]
  · have hmap : ∀ a b, Conn src tgt T a b
        → Conn (subSrc src) (subTgt tgt e) T' (some a) (some b) := by
      intro a b hab
      refine conn_map some (fun f hf => ?_) hab
      have hfe : f ≠ e := fun h => he (h ▸ hf)
      exact subdiv_step_some (mem_insert_of_mem (mem_map_of_mem _ hf)) hfe
    intro x
    cases x with
    | none =>
      rcases hz with rfl | rfl
      · exact (subdiv_step_none (mem_insert_self _ _)).trans (hmap _ _ (hT.2 _ _))
      · exact (subdiv_step_e (mem_insert_self _ _)).symm
    | some a => exact hmap a (src e) (hT.2 a (src e))

/-- Subdividing `e` gives at least `numTreesWith e + 2 numTreesWithout e` trees (`C + 2 D`). -/
theorem numTrees_subdiv_ge (src tgt : E → V) (e : E) :
    numTreesWith src tgt e + 2 * numTreesWithout src tgt e
      ≤ numTrees (subSrc src) (subTgt tgt e) := by
  classical
  unfold numTrees numTreesWith numTreesWithout
  set FW := (univ : Finset (Finset E)).filter fun T => IsTreeWith src tgt e T with hFW
  set FO := (univ : Finset (Finset E)).filter fun T => IsTreeWithout src tgt e T with hFO
  set f0 : Finset E → Finset (Option E) :=
    fun T => insert none (T.map Function.Embedding.some) with hf0
  set f1 : Finset E → Finset (Option E) :=
    fun T => insert (some e) (T.map Function.Embedding.some) with hf1
  have inj0 : ∀ s : Finset (Finset E), (s.image f0).card = s.card := by
    intro s
    apply card_image_of_injective
    intro T S hTS
    have := congrArg (fun Y => Y.erase none) hTS
    simp only [hf0, erase_insert (none_not_mem_map _)] at this
    exact map_injective _ this
  have inj1 : (FO.image f1).card = FO.card := by
    apply card_image_of_injOn
    intro T hT S hS hTS
    rw [mem_coe, hFO, mem_filter] at hT hS
    have := congrArg (fun Y => Y.erase (some e)) hTS
    simp only [hf1] at this
    rw [erase_insert (by simpa using hT.2.2), erase_insert (by simpa using hS.2.2)] at this
    exact map_injective _ this
  -- the three families are disjoint
  have d01 : Disjoint (FW.image f0) (FO.image f1) := by
    rw [disjoint_left]
    intro X hX hX'
    obtain ⟨T, -, rfl⟩ := mem_image.1 hX
    obtain ⟨S, -, hS⟩ := mem_image.1 hX'
    have : (none : Option E) ∈ f1 S := by rw [hS]; exact mem_insert_self _ _
    simp [hf1] at this
  have d02 : Disjoint (FW.image f0 ∪ FO.image f1) (FO.image f0) := by
    rw [disjoint_left]
    intro X hX hX'
    obtain ⟨S, hS, hSX⟩ := mem_image.1 hX'
    rw [hFO, mem_filter] at hS
    rcases mem_union.1 hX with hX | hX
    · obtain ⟨T, hT, rfl⟩ := mem_image.1 hX
      rw [hFW, mem_filter] at hT
      have : some e ∈ f0 T := mem_insert_of_mem (mem_map_of_mem _ hT.2.2)
      rw [← hSX] at this
      simp only [hf0, mem_insert, mem_map, Function.Embedding.some_apply] at this
      rcases this with h | ⟨a, ha, h⟩
      · exact Option.some_ne_none _ h
      · exact hS.2.2 (Option.some_injective _ h ▸ ha)
    · obtain ⟨T, -, rfl⟩ := mem_image.1 hX
      have : (none : Option E) ∈ f0 S := mem_insert_self _ _
      rw [hSX] at this
      simp [hf1] at this
  have hsub : (FW.image f0 ∪ FO.image f1) ∪ FO.image f0
      ⊆ (univ : Finset (Finset (Option E))).filter
          fun T => IsTree (subSrc src) (subTgt tgt e) T := by
    intro X hX
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rcases mem_union.1 hX with hX | hX
    · rcases mem_union.1 hX with hX | hX
      · obtain ⟨T, hT, rfl⟩ := mem_image.1 hX
        rw [hFW, mem_filter] at hT
        exact isTree_subdiv_with hT.2.1 hT.2.2
      · obtain ⟨T, hT, rfl⟩ := mem_image.1 hX
        rw [hFO, mem_filter] at hT
        exact isTree_subdiv_without hT.2.1 hT.2.2 _ (Or.inr rfl)
    · obtain ⟨T, hT, rfl⟩ := mem_image.1 hX
      rw [hFO, mem_filter] at hT
      exact isTree_subdiv_without hT.2.1 hT.2.2 _ (Or.inl rfl)
  calc FW.card + 2 * FO.card = ((FW.image f0 ∪ FO.image f1) ∪ FO.image f0).card := by
        rw [card_union_of_disjoint d02, card_union_of_disjoint d01, inj0, inj0, inj1]; ring
    _ ≤ _ := card_le_card hsub

end Subdiv

/-! ### `T(m + 1) ≥ 3/2 · T(m)` and monotonicity -/

/-- **Lemma 3/2.** -/
theorem Tmax_succ {m : ℕ} (hm : 1 ≤ m) : 3 * Tmax m ≤ 2 * Tmax (m + 1) := by
  classical
  obtain ⟨V, E, _, _, src, tgt, hE, hloop, hT⟩ := exists_Tmax m
  have hpos : 0 < Fintype.card E := by omega
  obtain ⟨e⟩ := Fintype.card_pos_iff.1 hpos
  have hsplit := numTrees_split src tgt e
  -- the parallel copy
  have hpar := numTrees_addPar_ge src tgt e
  have hloopP : ∀ o, addPar src e o ≠ addPar tgt e o := by
    intro o
    cases o with
    | none => exact hloop e
    | some e' => exact hloop e'
  have hP := le_Tmax (addPar src e) (addPar tgt e) hloopP
  rw [Fintype.card_option, hE] at hP
  -- the subdivision
  have hsub := numTrees_subdiv_ge src tgt e
  have hS := le_Tmax (subSrc src) (subTgt tgt e) (subdiv_loopless hloop e)
  rw [Fintype.card_option, hE] at hS
  omega

theorem Tmax_le_succ (m : ℕ) : Tmax m ≤ Tmax (m + 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Tmax_zero_le.trans (one_le_Tmax le_rfl)
  · have := Tmax_succ hm
    omega

theorem Tmax_mono : Monotone Tmax := monotone_nat_of_le_succ Tmax_le_succ

/-! ### Loops -/

section Loops

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- The edges which are not loops. -/
abbrev NonLoop (src tgt : E → V) := {e : E // src e ≠ tgt e}

theorem incR_loop {src tgt : E → V} (R : Finset V) {e : E} (h : src e = tgt e) :
    incR src tgt R e = 0 := by
  funext a
  simp [incR, inc, h]

theorem pinLap_dropLoops (src tgt : E → V) (v : V) :
    pinLap src tgt univ v
      = pinLap (fun e : NonLoop src tgt => src e.1) (fun e => tgt e.1) univ v := by
  classical
  simp only [pinLap, redMat]
  congr 2
  have h1 : ∑ e : NonLoop src tgt,
        vecMulVec (incR (fun e : NonLoop src tgt => src e.1) (fun e => tgt e.1) {v} e)
          (incR (fun e : NonLoop src tgt => src e.1) (fun e => tgt e.1) {v} e)
      = ∑ e ∈ univ.filter (fun e => src e ≠ tgt e),
          vecMulVec (incR src tgt {v} e) (incR src tgt {v} e) := by
    rw [Finset.sum_subtype (p := fun e => src e ≠ tgt e) (univ.filter fun e => src e ≠ tgt e)
      (by simp)]
    rfl
  rw [h1]
  symm
  apply Finset.sum_filter_of_ne
  intro e _ hne
  by_contra h
  apply hne
  rw [incR_loop _ h]
  simp

/-- Loops do not change the number of spanning trees. -/
theorem numTrees_dropLoops (src tgt : E → V) :
    numTrees src tgt = numTrees (fun e : NonLoop src tgt => src e.1) (fun e => tgt e.1) := by
  classical
  by_cases hV : Nonempty V
  · obtain ⟨v⟩ := hV
    have h1 := det_pinLap src tgt univ v
    have h2 := det_pinLap (fun e : NonLoop src tgt => src e.1) (fun e => tgt e.1) univ v
    rw [numForests_univ_eq] at h1 h2
    rw [← pinLap_dropLoops] at h2
    exact_mod_cast h1.symm.trans h2
  · have hV0 : Fintype.card V = 0 := Fintype.card_eq_zero_iff.2 (not_nonempty_iff.1 hV)
    have z : ∀ {E' : Type} [Fintype E'] (s t : E' → V), numTrees s t = 0 := by
      intro E' _ s t
      unfold numTrees
      rw [card_eq_zero, filter_eq_empty_iff]
      intro T _ hT
      have := hT.1
      omega
    rw [z, z]

/-- Any finite multigraph, loops allowed, with at most `k` edges has at most `T(k)` trees. -/
theorem numTrees_le_Tmax_of_card_le (src tgt : E → V) {k : ℕ} (hk : Fintype.card E ≤ k) :
    numTrees src tgt ≤ Tmax k := by
  classical
  rw [numTrees_dropLoops]
  have h1 := le_Tmax (fun e : NonLoop src tgt => src e.1) (fun e => tgt e.1) (fun e => e.2)
  have h2 : Fintype.card (NonLoop src tgt) ≤ k := (Fintype.card_subtype_le _).trans hk
  exact h1.trans (Tmax_mono h2)

end Loops

end Delta5
