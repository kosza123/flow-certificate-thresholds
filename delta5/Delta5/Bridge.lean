module

public import Delta5.Incident

/- Module-system port for Palomar. See NOTICE for source and changes. -/
@[expose] public section


/-!
# No bridge without a parallel edge in a maximiser

* `numTrees_addPar` : adding a copy of an edge `g` of some spanning tree increases the number of
  spanning trees by at least one;
* `no_bridge_of_max` : in a loopless multigraph that maximises the number of spanning trees among
  loopless multigraphs with the same number of edges, an edge `f` with no parallel edge, and with a
  vertex outside its two ends, lies outside some spanning tree.  Proof: otherwise every tree contains
  `f`, so `τ(G) ≤ τ(G / f)` (Kenyon package); `G / f` is loopless, has `m - 1` edges and a spanning
  tree `T₀` with at least one edge `g`; adding a copy of `g` gives a loopless multigraph with `m`
  edges and at least `τ(G / f) + 1 > τ(G)` spanning trees.
-/

open Finset Kenyon

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Delta5

variable {V E : Type} [Fintype V] [DecidableEq V]

/-- End map with an extra edge `none` parallel to `g`. -/
def addPar (s : E → V) (g : E) : Option E → V := fun o => o.elim (s g) s

/-- Connectivity transfers along a map of edges that keeps the ends. -/
theorem conn_transfer {E' : Type} {src tgt : E → V} {src' tgt' : E' → V} {F : Finset E}
    {F' : Finset E'} (h : ∀ e ∈ F, ∃ e' ∈ F', src' e' = src e ∧ tgt' e' = tgt e) {x y : V}
    (hc : Conn src tgt F x y) : Conn src' tgt' F' x y := by
  unfold Conn at hc ⊢
  induction hc with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨e, he, hends⟩ := hab
    obtain ⟨e', he', hs, ht⟩ := h e he
    refine ih.tail ⟨e', he', ?_⟩
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hs.trans h1, ht.trans h2⟩
    · exact Or.inr ⟨hs.trans h1, ht.trans h2⟩

theorem isTree_map_some {src tgt : E → V} (g : E) {T : Finset E} (hT : IsTree src tgt T) :
    IsTree (addPar src g) (addPar tgt g) (T.map Function.Embedding.some) := by
  refine ⟨by rw [Finset.card_map]; exact hT.1, fun x y => ?_⟩
  refine conn_transfer (fun e he => ⟨some e, Finset.mem_map_of_mem _ he, rfl, rfl⟩) (hT.2 x y)

theorem isTree_swap [DecidableEq E] {src tgt : E → V} {g : E} {T0 : Finset E}
    (hT0 : IsTree src tgt T0) (hg : g ∈ T0) :
    IsTree (addPar src g) (addPar tgt g)
      (insert none ((T0.erase g).map Function.Embedding.some)) := by
  refine ⟨?_, fun x y => ?_⟩
  · have hnone : (none : Option E) ∉ (T0.erase g).map Function.Embedding.some := by
      simp
    rw [Finset.card_insert_of_notMem hnone, Finset.card_map, Finset.card_erase_of_mem hg]
    have h1 := hT0.1
    have hpos : 1 ≤ T0.card := Finset.card_pos.mpr ⟨g, hg⟩
    omega
  · refine conn_transfer (fun e he => ?_) (hT0.2 x y)
    by_cases heg : e = g
    · subst heg
      exact ⟨none, Finset.mem_insert_self _ _, rfl, rfl⟩
    · exact ⟨some e, Finset.mem_insert_of_mem
        (Finset.mem_map_of_mem _ (Finset.mem_erase.2 ⟨heg, he⟩)), rfl, rfl⟩

/-- Adding a copy of an edge of a spanning tree adds at least one spanning tree. -/
theorem numTrees_addPar [Fintype E] [DecidableEq E] (src tgt : E → V) {g : E} {T0 : Finset E}
    (hT0 : IsTree src tgt T0) (hg : g ∈ T0) :
    numTrees src tgt + 1 ≤ numTrees (addPar src g) (addPar tgt g) := by
  classical
  unfold numTrees
  set emb : Finset E ↪ Finset (Option E) :=
    ⟨fun T => T.map Function.Embedding.some, Finset.map_injective _⟩ with hemb
  set T1 : Finset (Option E) := insert none ((T0.erase g).map Function.Embedding.some) with hT1
  have himg : (univ.filter fun T => IsTree src tgt T).map emb
      ⊆ univ.filter fun T => IsTree (addPar src g) (addPar tgt g) T := by
    intro T' hT'
    obtain ⟨T, hT, rfl⟩ := Finset.mem_map.1 hT'
    rw [Finset.mem_filter] at hT ⊢
    exact ⟨Finset.mem_univ _, isTree_map_some g hT.2⟩
  have hT1mem : T1 ∈ univ.filter fun T => IsTree (addPar src g) (addPar tgt g) T := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, isTree_swap hT0 hg⟩
  have hnot : T1 ∉ (univ.filter fun T => IsTree src tgt T).map emb := by
    intro h
    obtain ⟨T, _, hT⟩ := Finset.mem_map.1 h
    have : (none : Option E) ∈ T1 := Finset.mem_insert_self _ _
    rw [← hT] at this
    simp [hemb] at this
  calc (univ.filter fun T => IsTree src tgt T).card + 1
      = ((univ.filter fun T => IsTree src tgt T).map emb).card + 1 := by rw [Finset.card_map]
    _ = (insert T1 ((univ.filter fun T => IsTree src tgt T).map emb)).card :=
        (Finset.card_insert_of_notMem hnot).symm
    _ ≤ (univ.filter fun T => IsTree (addPar src g) (addPar tgt g) T).card :=
        Finset.card_le_card (Finset.insert_subset hT1mem himg)

/-- `G` maximises the number of spanning trees among loopless multigraphs with as many edges. -/
def IsMaxTrees [Fintype E] (src tgt : E → V) : Prop :=
  ∀ (V' E' : Type) [Fintype V'] [Fintype E'] [DecidableEq V'] (src' tgt' : E' → V'),
    Fintype.card E' = Fintype.card E → (∀ e, src' e ≠ tgt' e) →
      numTrees src' tgt' ≤ numTrees src tgt

theorem card_subtype_ne [Fintype E] [DecidableEq E] (f : E) :
    Fintype.card {e' : E // e' ≠ f} = Fintype.card E - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- An edge without a parallel edge, in a maximiser, is avoided by some spanning tree. -/
theorem no_bridge_of_max [Fintype E] [DecidableEq E] (src tgt : E → V)
    (hloop : ∀ e, src e ≠ tgt e) (hmax : IsMaxTrees src tgt) (hpos : 1 ≤ numTrees src tgt)
    {f : E}
    (hpar : ∀ e', e' ≠ f →
      ¬ ((src e' = src f ∧ tgt e' = tgt f) ∨ (src e' = tgt f ∧ tgt e' = src f)))
    (hthird : ∃ w, w ≠ src f ∧ w ≠ tgt f)
    (hwithout : numTreesWithout src tgt f = 0) : False := by
  classical
  set x := src f with hx
  set y := tgt f with hy
  have hxy : x ≠ y := hloop f
  set srcH := cmap src f x y hxy
  set tgtH := cmap tgt f x y hxy
  -- `G / f` is loopless
  have hHloop : ∀ e', srcH e' ≠ tgtH e' := by
    intro e' h
    have hne : e'.1 ≠ f := e'.2
    simp only [srcH, tgtH, cmap, cproj] at h
    by_cases hs : src e'.1 = y <;> by_cases ht : tgt e'.1 = y
    · exact hloop e'.1 (hs.trans ht.symm)
    · rw [dif_pos hs, dif_neg ht] at h
      have := congrArg Subtype.val h
      exact hpar e'.1 hne (Or.inr ⟨hs, this.symm⟩)
    · rw [dif_neg hs, dif_pos ht] at h
      have := congrArg Subtype.val h
      exact hpar e'.1 hne (Or.inl ⟨this, ht⟩)
    · rw [dif_neg hs, dif_neg ht] at h
      exact hloop e'.1 (congrArg Subtype.val h)
  -- `τ(G) ≤ τ(G / f)`
  have hsplit := numTrees_split src tgt f
  have hcon := numTreesWith_le_contract src tgt f x y hxy (Or.inl ⟨rfl, rfl⟩)
  have hGH : numTrees src tgt ≤ numTrees srcH tgtH := by
    rw [hsplit, hwithout, add_zero]; exact hcon
  -- a spanning tree of `G / f` with an edge
  have hHpos : 0 < numTrees srcH tgtH := lt_of_lt_of_le hpos hGH
  unfold numTrees at hHpos
  obtain ⟨T0, hT0⟩ := Finset.card_pos.1 hHpos
  rw [Finset.mem_filter] at hT0
  have hT0t : IsTree srcH tgtH T0 := hT0.2
  have hcardV : 3 ≤ Fintype.card V := by
    obtain ⟨w, hwx, hwy⟩ := hthird
    have : ({x, y, w} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hwy)]
      simp [hxy, Ne.symm hwx]
    rw [← this]; exact Finset.card_le_univ _
  have hcardH : Fintype.card {v : V // v ≠ y} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hT0ne : T0.Nonempty := by
    rw [← Finset.card_pos]
    have := hT0t.1
    omega
  obtain ⟨g, hg⟩ := hT0ne
  -- the multigraph `G / f + g'`
  have hcardE : Fintype.card (Option {e' : E // e' ≠ f}) = Fintype.card E := by
    rw [Fintype.card_option, card_subtype_ne]
    have : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨f⟩
    omega
  have hloop' : ∀ o, addPar srcH g o ≠ addPar tgtH g o := by
    intro o
    cases o with
    | none => exact hHloop g
    | some e' => exact hHloop e'
  have hle := hmax {v : V // v ≠ y} (Option {e' : E // e' ≠ f}) (addPar srcH g) (addPar tgtH g)
    hcardE hloop'
  have hadd := numTrees_addPar srcH tgtH hT0t hg
  omega

end Delta5
