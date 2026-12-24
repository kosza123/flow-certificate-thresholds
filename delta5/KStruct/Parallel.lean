module

public import KStruct.NoCut

/- Module-system port for Palomar. See NOTICE for source and changes. -/
@[expose] public section


/-!
# Parallel edges in a maximiser: (T2) multiplicity `≤ 2`, (T3) a degree-5 vertex has no parallel edge

Notation: pin the Laplacian at `v`, `K = L⁻¹`, and for an edge `e` at `v` let `other v e` be its
other end.  For a vertex `a ≠ v`, `r = K a a` is the effective resistance between `v` and `a`.

* `numForests_subtype` : spanning forests of an edge-deleted multigraph (a subtype of edges) are the
  forests of `G` inside the remaining edges;
* `K_double_ge` : (maximality, subdivision) if two distinct edges join `v` and `a`, then `3 r ≥ 1`.
  Proof: delete one copy `e₂` and subdivide the other `e₁` (a path `v–x–a`).  The new loopless
  multigraph has `m` edges and at least `τ(G − e₂) + τ(G − e₁ − e₂) = τ · ((1 - r) + (1 - 2 r))`
  spanning trees, so `2 - 3 r ≤ 1`.
* `K_copies` : if `k` edges join `v` and `a`, then `k r ≤ 1`, strictly if `v` has another neighbour
  and `r < 1` (row sum `∑_{e at v} K a (other e) = 1`, and each off-copy term is `≥ 0`, resp. `> 0`,
  by the move inequality).
* `mult_le_two` (T2, Marín's Proposition B) : in a loopless maximiser with `m ≥ 4`, at most two
  edges join any two vertices.
* `deg5_no_parallel` (T3) : in a loopless maximiser, the edges at a vertex of degree `5` go to five
  distinct neighbours.  Proof (coordinator's write-up): with `g i j = K (u i) (u j)` on the five
  edges, a double edge `i, i'` gives `g i i' = g i i = g i' i' = r ≥ 1/3`; summing the move
  inequalities over the three other `j` and Cauchy–Schwarz give `(1 - r)(S - 2r) ≤ 2(1 - 2r) - (1 - 2r)²/3`
  with `S = ∑ g j j`, hence `S < 5/3`; the cut weights over the ten 3-sets add up to `3 (5 - S) > 10`,
  so some vertex split increases the number of trees.

Credits: Proposition B (multiplicity `≤ 2`) — Carles Marín; degree-5 / `Δ ≤ 5` route — Filip
Majchrzak's work with GPT (OpenAI); reconstructions and formalisation — Claude sessions.
-/

open Matrix Finset Kenyon Delta5

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace KStruct

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

section Subtype

variable {p : E → Prop} [DecidablePred p]

theorem isForest_subtype_iff (src tgt : E → V) (R : Finset V) (F : Finset (Subtype p)) :
    IsForest (fun e : Subtype p => src e.1) (fun e => tgt e.1) R F
      ↔ IsForest src tgt R (F.map (Function.Embedding.subtype p)) := by
  unfold IsForest
  rw [Finset.card_map]
  constructor
  · rintro ⟨hc, hconn⟩
    refine ⟨hc, fun x => ?_⟩
    obtain ⟨ρ, hρ, h⟩ := hconn x
    exact ⟨ρ, hρ, conn_transfer (fun e he => ⟨e.1, Finset.mem_map_of_mem _ he, rfl, rfl⟩) h⟩
  · rintro ⟨hc, hconn⟩
    refine ⟨hc, fun x => ?_⟩
    obtain ⟨ρ, hρ, h⟩ := hconn x
    refine ⟨ρ, hρ, conn_transfer (fun e he => ?_) h⟩
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.1 he
    exact ⟨e', he', rfl, rfl⟩

/-- Forests of an edge-subtype multigraph. -/
theorem numForests_subtype (src tgt : E → V) (S : Finset (Subtype p)) (R : Finset V) :
    numForests (fun e : Subtype p => src e.1) (fun e => tgt e.1) S R
      = numForests src tgt (S.map (Function.Embedding.subtype p)) R := by
  classical
  unfold numForests
  rw [← Finset.card_map ⟨fun F => F.map (Function.Embedding.subtype p), Finset.map_injective _⟩]
  congr 1
  ext X
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_powerset, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨F, ⟨hFS, hF⟩, rfl⟩
    exact ⟨Finset.map_subset_map.2 hFS, (isForest_subtype_iff src tgt R F).1 hF⟩
  · rintro ⟨hXS, hX⟩
    have hp : ∀ x ∈ X, p x := by
      intro x hx
      obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 (hXS hx)
      exact s.2
    have hmap := Finset.subtype_map_of_mem hp
    refine ⟨X.subtype p, ⟨?_, ?_⟩, hmap⟩
    · intro s hs
      have : s.1 ∈ S.map (Function.Embedding.subtype p) :=
        hXS ((Finset.mem_subtype).1 hs)
      obtain ⟨s', hs', hss⟩ := Finset.mem_map.1 this
      have : s' = s := Subtype.ext hss
      exact this ▸ hs'
    · rw [isForest_subtype_iff, hmap]; exact hX

end Subtype

/-- Rank-one downdate with a scalar. -/
theorem det_sub_smul_vecMulVec_single (M : Matrix V V ℝ) (hM : IsUnit M.det) (a : V) (c : ℝ) :
    (M - c • vecMulVec (Pi.single a 1) (Pi.single a 1)).det = M.det * (1 - c * M⁻¹ a a) := by
  set U : Matrix V Unit ℝ := of fun k _ => -(c * (Pi.single a (1 : ℝ) : V → ℝ) k) with hU
  set W : Matrix Unit V ℝ := of fun _ k => (Pi.single a (1 : ℝ) : V → ℝ) k with hW
  have h : M - c • vecMulVec (Pi.single a 1) (Pi.single a 1) = M + U * W := by
    ext k l
    simp [hU, hW, Matrix.mul_apply, vecMulVec_apply, sub_eq_add_neg]; ring
  rw [h, det_add_mul U W hM]
  congr 1
  rw [det_unique]
  simp [hU, hW, Matrix.mul_apply, Pi.single_apply, sub_eq_add_neg]; ring

section Pinned

variable {src tgt : E → V} {v : V}

/-- **Two parallel edges `v–a` force `3 K a a ≥ 1`** (deleting one copy and subdividing the other
does not increase the number of trees). -/
theorem K_double_ge (hloop : ∀ e, src e ≠ tgt e) (hmax : IsMaxTrees src tgt) {e1 e2 : E}
    (h12 : e1 ≠ e2) (he1 : src e1 = v ∨ tgt e1 = v) (he2 : src e2 = v ∨ tgt e2 = v)
    (hoth : other src tgt v e1 = other src tgt v e2) :
    1 ≤ 3 * Kmat src tgt v (other src tgt v e1) (other src tgt v e1) := by
  classical
  set a := other src tgt v e1 with ha
  set r := Kmat src tgt v a a with hr
  -- `G − e₂`
  let src1 : {e // e ≠ e2} → V := fun e => src e.1
  let tgt1 : {e // e ≠ e2} → V := fun e => tgt e.1
  have hloop1 : ∀ e, src1 e ≠ tgt1 e := fun e => hloop e.1
  set e1' : {e // e ≠ e2} := ⟨e1, h12⟩ with he1'
  -- the subdivided graph has `m` edges and is loopless
  have hcard : Fintype.card (Option {e // e ≠ e2}) = Fintype.card E := by
    rw [Fintype.card_option, card_subtype_ne]
    have : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e1⟩
    omega
  have hle := hmax (Option V) (Option {e // e ≠ e2}) (subSrc src1) (subTgt tgt1 e1') hcard
    (subdiv_loopless hloop1 e1')
  have hsub := numTrees_subdiv_ge src1 tgt1 e1'
  have hsplit := numTrees_split src1 tgt1 e1'
  have hnat : numTrees src1 tgt1 + numTreesWithout src1 tgt1 e1' ≤ numTrees src tgt := by omega
  -- `τ(G − e₂) = τ (1 - r)`
  have hT1 : (numTrees src1 tgt1 : ℝ) = (numTrees src tgt : ℝ) * (1 - r) := by
    have h1 : numTrees src1 tgt1 = numTreesWithout src tgt e2 := by
      rw [← numForests_univ_eq src1 tgt1 v, numForests_subtype, ← numForests_erase_eq src tgt v e2]
      congr 1
      ext e; simp
    rw [h1, K_without hloop hmax he2, ← hoth]
  -- `τ(G − e₁ − e₂) = τ (1 - 2 r)`
  have hT2 : (numTreesWithout src1 tgt1 e1' : ℝ) = (numTrees src tgt : ℝ) * (1 - 2 * r) := by
    have h1 : numTreesWithout src1 tgt1 e1'
        = numForests src tgt ((univ.erase e2).erase e1) {v} := by
      rw [← numForests_erase_eq src1 tgt1 v e1', numForests_subtype]
      congr 1
      ext e
      simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
        Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨fun h => hx (Subtype.ext h), x.2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨e, h2⟩, fun h => h1 (congrArg Subtype.val h), rfl⟩
    have hmem : e1 ∈ univ.erase e2 := Finset.mem_erase.2 ⟨h12, Finset.mem_univ _⟩
    have hL : pinLap src tgt ((univ.erase e2).erase e1) v
        = pinLap src tgt univ v - (2 : ℝ) • vecMulVec (Pi.single a 1) (Pi.single a 1) := by
      have hA := pinLap_erase src tgt (Finset.mem_univ e2) v
      have hB := pinLap_erase src tgt hmem v
      rw [vecMulVec_incR_incident (hloop e2) he2, ← hoth] at hA
      rw [vecMulVec_incR_incident (hloop e1) he1] at hB
      rw [hA, hB, two_smul]
      abel
    rw [h1, ← det_pinLap, hL, det_sub_smul_vecMulVec_single _ (isUnit_max hmax), det_pinLap_univ]
  have hreal : (numTrees src1 tgt1 : ℝ) + numTreesWithout src1 tgt1 e1' ≤ numTrees src tgt := by
    exact_mod_cast hnat
  rw [hT1, hT2] at hreal
  have hpos : (0 : ℝ) < numTrees src tgt := by exact_mod_cast numTrees_pos_max src tgt hmax
  by_contra hc
  have hc := lt_of_not_ge hc
  have : (numTrees src tgt : ℝ) * (1 - 3 * r) > 0 := mul_pos hpos (by linarith)
  nlinarith

/-- **Copies at `v`.** If `f = v–a`, the `k` edges `v–a` satisfy `k r ≤ 1`; strictly if `r < 1`
and `v` has a neighbour other than `a`. -/
theorem K_copies (hloop : ∀ e, src e ≠ tgt e) (hmax : IsMaxTrees src tgt) {f : E}
    (hf : src f = v ∨ tgt f = v) :
    (((incE src tgt v).filter fun e => other src tgt v e = other src tgt v f).card : ℝ)
        * Kmat src tgt v (other src tgt v f) (other src tgt v f) ≤ 1 ∧
      ((∃ e ∈ incE src tgt v, other src tgt v e ≠ other src tgt v f) →
        Kmat src tgt v (other src tgt v f) (other src tgt v f) < 1 →
        (((incE src tgt v).filter fun e => other src tgt v e = other src tgt v f).card : ℝ)
          * Kmat src tgt v (other src tgt v f) (other src tgt v f) < 1) := by
  set a := other src tgt v f with ha
  have hav : a ≠ v := other_ne (hloop f) hf
  have hrow := K_row (v := v) hloop hmax hav
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun e => other src tgt v e = a)] at hrow
  have hcopies : ∑ e ∈ (incE src tgt v).filter (fun e => other src tgt v e = a),
      Kmat src tgt v a (other src tgt v e)
      = (((incE src tgt v).filter fun e => other src tgt v e = a).card : ℝ) * Kmat src tgt v a a := by
    rw [Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_filter.1 he).2]), Finset.sum_const,
      nsmul_eq_mul]
  rw [hcopies] at hrow
  have hle1 := K_diag_le_one hloop hmax hf
  rw [← ha] at hle1
  -- each off-copy term is `≥ 0`, and `> 0` if `r < 1`
  have hterm : ∀ e ∈ (incE src tgt v).filter (fun e => ¬ other src tgt v e = a),
      0 ≤ Kmat src tgt v a (other src tgt v e) ∧
        (Kmat src tgt v a a < 1 → 0 < Kmat src tgt v a (other src tgt v e)) := by
    intro e he
    have heI := (Finset.mem_filter.1 he).1
    have hm := K_move hloop hmax hf (other_ne (hloop e) (mem_incE.1 heI))
    rw [← ha] at hm
    have hbb := K_diag_pos (v := v) hmax (other src tgt v e)
    refine ⟨?_, fun hlt => ?_⟩
    · have h0 : 0 ≤ (1 - Kmat src tgt v a a) * Kmat src tgt v (other src tgt v e) (other src tgt v e) :=
        mul_nonneg (by linarith) hbb.le
      by_contra hc
      have hc := lt_of_not_ge hc
      nlinarith
    · have h0 : 0 < (1 - Kmat src tgt v a a) * Kmat src tgt v (other src tgt v e) (other src tgt v e) :=
        mul_pos (by linarith) hbb
      by_contra hc
      have hc := le_of_not_gt hc
      nlinarith
  have hnn : 0 ≤ ∑ e ∈ (incE src tgt v).filter (fun e => ¬ other src tgt v e = a),
      Kmat src tgt v a (other src tgt v e) := Finset.sum_nonneg fun e he => (hterm e he).1
  refine ⟨by linarith, fun ⟨e, he, hea⟩ hlt => ?_⟩
  have hpos : 0 < ∑ e ∈ (incE src tgt v).filter (fun e => ¬ other src tgt v e = a),
      Kmat src tgt v a (other src tgt v e) :=
    Finset.sum_pos (fun e he => (hterm e he).2 hlt) ⟨e, Finset.mem_filter.2 ⟨he, hea⟩⟩
  linarith

/-- Three or more copies of `v–a` are rigid: exactly three, and `v` has no other neighbour. -/
theorem copies_rigid (hloop : ∀ e, src e ≠ tgt e) (hmax : IsMaxTrees src tgt) {a : V}
    (h3 : 3 ≤ ((incE src tgt v).filter fun e => other src tgt v e = a).card) :
    ((incE src tgt v).filter fun e => other src tgt v e = a).card = 3 ∧
      ∀ e ∈ incE src tgt v, other src tgt v e = a := by
  set C := (incE src tgt v).filter fun e => other src tgt v e = a with hC
  obtain ⟨e1, he1, e2, he2, h12⟩ := Finset.one_lt_card.1 (show 1 < C.card by omega)
  have he1' := Finset.mem_filter.1 he1
  have he2' := Finset.mem_filter.1 he2
  have hge := K_double_ge hloop hmax h12 (mem_incE.1 he1'.1) (mem_incE.1 he2'.1)
    (he1'.2.trans he2'.2.symm)
  obtain ⟨hk, hstrict⟩ := K_copies hloop hmax (mem_incE.1 he1'.1)
  rw [he1'.2] at hge hk hstrict
  rw [← hC] at hk hstrict
  have hk3 : (3 : ℝ) ≤ C.card := by exact_mod_cast h3
  have hr0 := K_diag_pos (v := v) hmax a
  refine ⟨?_, ?_⟩
  · by_contra hne
    have hk4 : (4 : ℝ) ≤ C.card := by
      have : 4 ≤ C.card := by omega
      exact_mod_cast this
    nlinarith
  · intro e he
    by_contra hea
    have := hstrict ⟨e, he, hea⟩ (by nlinarith)
    nlinarith

end Pinned

/-- The edges at `u` with other end `w` are the edges joining `u` and `w`. -/
theorem copies_eq {src tgt : E → V} {u w : V} (huw : u ≠ w) :
    ((incE src tgt u).filter fun e => other src tgt u e = w)
      = univ.filter fun e => (src e = u ∧ tgt e = w) ∨ (src e = w ∧ tgt e = u) := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold other
  by_cases hs : src e = u
  · rw [if_pos hs]
    constructor
    · rintro ⟨-, h⟩; exact Or.inl ⟨hs, h⟩
    · rintro (⟨-, h⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inl hs, h⟩
      · exact absurd (h1.symm.trans hs) (Ne.symm huw)
  · rw [if_neg hs]
    constructor
    · rintro ⟨h1, h2⟩
      exact Or.inr ⟨h2, h1.resolve_left hs⟩
    · rintro (⟨h1, -⟩ | ⟨h1, h2⟩)
      · exact absurd h1 hs
      · exact ⟨Or.inr h2, h1⟩

/-- **(T2) Multiplicity at most two** (Marín's Proposition B). In a loopless maximiser with at
least four edges, at most two edges join any two vertices. -/
theorem mult_le_two (src tgt : E → V) (hloop : ∀ e, src e ≠ tgt e) (hmax : IsMaxTrees src tgt)
    (h4 : 4 ≤ Fintype.card E) (u w : V) :
    (univ.filter fun e => (src e = u ∧ tgt e = w) ∨ (src e = w ∧ tgt e = u)).card ≤ 2 := by
  classical
  set C := univ.filter fun e => (src e = u ∧ tgt e = w) ∨ (src e = w ∧ tgt e = u) with hC
  by_contra hcon
  have h3 : 3 ≤ C.card := by omega
  have huw : u ≠ w := by
    intro h
    subst h
    obtain ⟨e, he⟩ := Finset.card_pos.1 (show 0 < C.card by omega)
    rcases (Finset.mem_filter.1 he).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hloop e (h1.trans h2.symm)
  have hCu := copies_eq (src := src) (tgt := tgt) huw
  have hCw := copies_eq (src := src) (tgt := tgt) (Ne.symm huw)
  have hCw' : (univ.filter fun e => (src e = w ∧ tgt e = u) ∨ (src e = u ∧ tgt e = w)) = C := by
    rw [hC]; ext e; simp [or_comm]
  rw [← hC] at hCu
  rw [hCw'] at hCw
  obtain ⟨hk3, hallu⟩ := copies_rigid (v := u) hloop hmax (by rw [hCu]; exact h3)
  obtain ⟨-, hallw⟩ := copies_rigid (v := w) hloop hmax (by rw [hCw]; exact h3)
  rw [hCu] at hk3
  -- every edge with an end in `{u, w}` joins `u` and `w`
  set R : Finset V := {u, w} with hR
  have hclosed : ∀ e, (src e ∈ R ∨ tgt e ∈ R) → src e ∈ R ∧ tgt e ∈ R := by
    intro e he
    simp only [hR, Finset.mem_insert, Finset.mem_singleton] at he ⊢
    have hu := hallu e
    have hw := hallw e
    simp only [mem_incE, other] at hu hw
    by_cases hsu : src e = u
    · have := hu (Or.inl hsu); rw [if_pos hsu] at this; tauto
    by_cases hsw : src e = w
    · have := hw (Or.inl hsw); rw [if_pos hsw] at this; tauto
    by_cases htu : tgt e = u
    · have := hu (Or.inr htu); rw [if_neg hsu] at this; tauto
    by_cases htw : tgt e = w
    · have := hw (Or.inr htw); rw [if_neg hsw] at this; tauto
    tauto
  -- an edge outside `C`
  obtain ⟨e, -, heC⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := C) (t := univ) (by rw [Finset.card_univ]; omega)
  have hsR : src e ∉ R := by
    intro hs
    obtain ⟨h1, h2⟩ := hclosed e (Or.inl hs)
    apply heC
    rw [hC, Finset.mem_filter]
    simp only [hR, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) (hloop e)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) (hloop e)
  have huR : u ∈ R := by simp [hR]
  obtain ⟨e', -, he'⟩ := exists_crossing (conn_max src tgt hmax (src e) u) hsR huR
  rcases he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h1 (hclosed e' (Or.inr h2)).1
  · exact h1 (hclosed e' (Or.inl h2)).2

/-- **(T3) A vertex of degree five has no parallel edges.** In a loopless maximiser, two distinct
edges at a vertex `v` of degree `5` have distinct other ends. -/
theorem deg5_no_parallel (src tgt : E → V) (hloop : ∀ e, src e ≠ tgt e)
    (hmax : IsMaxTrees src tgt) (v : V) (hdeg : (incE src tgt v).card = 5) {e1 e2 : E}
    (he1 : e1 ∈ incE src tgt v) (he2 : e2 ∈ incE src tgt v) (h12 : e1 ≠ e2) :
    other src tgt v e1 ≠ other src tgt v e2 := by
  classical
  intro hoth
  set I := incE src tgt v with hI
  -- index the five edges at `v`
  have hcardI : Fintype.card {e // e ∈ I} = 5 := by rw [Fintype.card_coe]; exact hdeg
  set σ : Fin 5 ≃ {e // e ∈ I} := (Fintype.equivFinOfCardEq hcardI).symm with hσ
  set ed : Fin 5 → E := fun i => (σ i).1 with hed
  have hedI : ∀ i, ed i ∈ I := fun i => (σ i).2
  have hedinc : ∀ i, src (ed i) = v ∨ tgt (ed i) = v := fun i => mem_incE.1 (hedI i)
  have hedinj : Function.Injective ed := fun i j h => σ.injective (Subtype.ext h)
  have hsumI : ∀ f : E → ℝ, ∑ e ∈ I, f e = ∑ j, f (ed j) := by
    intro f
    rw [← Finset.sum_coe_sort I, ← Equiv.sum_comp σ]
  have hImap : I = univ.map ⟨ed, hedinj⟩ := by
    ext e
    constructor
    · intro he
      refine Finset.mem_map.2 ⟨σ.symm ⟨e, he⟩, Finset.mem_univ _, ?_⟩
      simp [hed]
    · intro he
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 he
      exact hedI i
  set u : Fin 5 → V := fun i => other src tgt v (ed i) with hu
  have huv : ∀ i, u i ≠ v := fun i => other_ne (hloop _) (hedinc i)
  set g : Fin 5 → Fin 5 → ℝ := fun i j => Kmat src tgt v (u i) (u j) with hg
  have hrowg : ∀ i, ∑ j, g i j = 1 := by
    intro i
    have h := K_row (v := v) hloop hmax (huv i)
    rw [hsumI] at h
    exact h
  have hmoveg : ∀ i j, (1 - g i i) * g j j ≤ 2 * g i j - (g i j) ^ 2 :=
    fun i j => K_move hloop hmax (hedinc i) (huv j)
  have hcut : ∀ A : Finset (Fin 5), cut g A ≤ 1 := by
    intro A
    have hS : A.map ⟨ed, hedinj⟩ ⊆ I := by
      intro e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 he
      exact hedI i
    have h := K_split hloop hmax _ hS
    have hdiff : I \ A.map ⟨ed, hedinj⟩ = Aᶜ.map ⟨ed, hedinj⟩ := by
      rw [hImap, ← Finset.map_sdiff, Finset.compl_eq_univ_sdiff]
    rw [hdiff, Finset.sum_map] at h
    unfold cut
    convert h using 2 with i _
    rw [Finset.sum_map]
    rfl
  -- the double edge
  set i := σ.symm ⟨e1, he1⟩ with hi
  set i' := σ.symm ⟨e2, he2⟩ with hi'
  have hedi : ed i = e1 := by simp [hed, hi]
  have hedi' : ed i' = e2 := by simp [hed, hi']
  have hii' : i ≠ i' := fun h => h12 (by rw [← hedi, ← hedi', h])
  have hui : u i' = u i := by simp only [hu, hedi, hedi', hoth]
  set r := g i i with hr
  have hri' : g i' i' = r := by simp only [hr, hg, hui]
  have hrii' : g i i' = r := by simp only [hr, hg, hui]
  have hr3 : 1 ≤ 3 * r := by
    have := K_double_ge hloop hmax h12 (mem_incE.1 he1) (mem_incE.1 he2) hoth
    simpa [hr, hg, hu, hedi] using this
  have hr1 : r ≤ 1 := by
    have := K_diag_le_one hloop hmax (mem_incE.1 he1)
    simpa [hr, hg, hu, hedi] using this
  -- the three remaining edges
  set J := ((univ : Finset (Fin 5)).erase i).erase i' with hJ
  have hJcard : J.card = 3 := by
    rw [hJ, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hii', Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  set S := ∑ k, g k k with hSdef
  have hJdiag : ∑ j ∈ J, g j j = S - 2 * r := by
    have h1 := Finset.add_sum_erase (univ : Finset (Fin 5)) (fun k => g k k) (Finset.mem_univ i)
    have h2 := Finset.add_sum_erase ((univ : Finset (Fin 5)).erase i) (fun k => g k k)
      (Finset.mem_erase.2 ⟨Ne.symm hii', Finset.mem_univ _⟩)
    rw [hri'] at h2
    rw [hJ]; linarith
  have hJrow : ∑ j ∈ J, g i j = 1 - 2 * r := by
    have h1 := Finset.add_sum_erase (univ : Finset (Fin 5)) (fun k => g i k) (Finset.mem_univ i)
    have h2 := Finset.add_sum_erase ((univ : Finset (Fin 5)).erase i) (fun k => g i k)
      (Finset.mem_erase.2 ⟨Ne.symm hii', Finset.mem_univ _⟩)
    rw [hrii'] at h2
    rw [hrowg i] at h1
    rw [hJ]; linarith
  have hsum : ∑ j ∈ J, (1 - r) * g j j ≤ ∑ j ∈ J, (2 * g i j - (g i j) ^ 2) :=
    Finset.sum_le_sum fun j _ => hmoveg i j
  rw [← Finset.mul_sum, hJdiag, Finset.sum_sub_distrib, ← Finset.mul_sum, hJrow] at hsum
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq J (fun j => g i j) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, hJcard] at hcs
  rw [hJrow] at hcs
  -- averaging the cut weight over the ten 3-sets
  have hcutsum := sum_cut_three g hrowg
  have hle : ∑ A ∈ (univ : Finset (Fin 5)).powersetCard 3, cut g A
      ≤ (((univ : Finset (Fin 5)).powersetCard 3).card : ℝ) := by
    calc _ ≤ ∑ A ∈ (univ : Finset (Fin 5)).powersetCard 3, (1 : ℝ) :=
          Finset.sum_le_sum fun A _ => hcut A
      _ = _ := by simp
  rw [hcutsum, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hle
  norm_num [Nat.choose] at hle
  rw [← hSdef] at hle
  set Q := ∑ j ∈ J, g i j ^ 2 with hQ
  have hS53 : 5 / 3 ≤ S := by linarith
  have hQ' : (1 - 2 * r) ^ 2 ≤ 3 * Q := by push_cast at hcs; linarith
  have hprod : (1 - r) * (5 / 3 - 2 * r) ≤ (1 - r) * (S - 2 * r) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith [sq_nonneg (r - 1 / 3)]

end KStruct
