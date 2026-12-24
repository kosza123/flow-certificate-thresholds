module

public import KStruct.Gadget34

/- Module-system port for Palomar. See NOTICE for source and changes. -/
@[expose] public section


/-!
# (U7) Main statements

* `twentyseven_le` : a connected loopless multigraph with `n` vertices, `m ≥ 6` edges and two
  vertices of degrees `3` and `4` joined by exactly two edges has `27 τ(G) + 9 ≤ 25 T(n, m)`
  (so `τ(G) < 25/27 · T(n, m) ≤ 25/27 · T(m)`);
* `double_edge_degrees` : for `m ≥ 6`, in a loopless multigraph attaining `T(m)`, the two ends of
  any parallel pair both have degree `4` (from `mult_le_two`, `no_cut_vertex`,
  `degree_le_five_of_maxTrees`, `deg5_no_parallel`, `eight_tau_le_seven` and `twentyseven_le`).

Credits: Filip Majchrzak's work with GPT (OpenAI) (DOUBLE_EDGE_3_4.md); formalisation — Claude
sessions.
-/

open Matrix Finset Kenyon Delta5

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace KStruct

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

set_option maxHeartbeats 4000000 in
/-- **(U7)** `27 τ(G) + 9 ≤ 25 T(n, m)`. -/
theorem twentyseven_le (src tgt : E → V) (hloop : ∀ e, src e ≠ tgt e) (h6 : 6 ≤ Fintype.card E)
    (hτ : 1 ≤ numTrees src tgt) {x y : V} (hdx : deg src tgt x = 3) (hdy : deg src tgt y = 4)
    (h2 : (univ.filter fun e => (src e = x ∧ tgt e = y) ∨ (src e = y ∧ tgt e = x)).card = 2) :
    27 * numTrees src tgt + 9 ≤ 25 * Tnm (Fintype.card V) (Fintype.card E) := by
  classical
  set C := univ.filter fun e => (src e = x ∧ tgt e = y) ∨ (src e = y ∧ tgt e = x) with hCdef
  have hmemC : ∀ e, e ∈ C ↔ (src e = x ∧ tgt e = y) ∨ (src e = y ∧ tgt e = x) := by
    intro e; simp [hCdef]
  have hxy : x ≠ y := by
    intro h; subst h
    obtain ⟨e, he⟩ := Finset.card_pos.1 (show 0 < C.card by omega)
    rcases (hmemC e).1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hloop e (h1.trans h2.symm)
  obtain ⟨e1, e2, h12, hC⟩ := Finset.card_eq_two.1 h2
  have he1 := (hmemC e1).1 (by rw [hC]; simp)
  have he2 := (hmemC e2).1 (by rw [hC]; simp)
  have hCx : C ⊆ incE src tgt x := by
    intro e he; rw [mem_incE]; rcases (hmemC e).1 he with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  have hCy : C ⊆ incE src tgt y := by
    intro e he; rw [mem_incE]; rcases (hmemC e).1 he with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact Or.inr h2
    · exact Or.inl h1
  -- the other edges at `x` and `y`
  have hx1 : (incE src tgt x \ C).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card hCx
    unfold deg at hdx; omega
  have hy2 : (incE src tgt y \ C).card = 2 := by
    have := Finset.card_sdiff_add_card_eq_card hCy
    unfold deg at hdy; omega
  obtain ⟨eP, hePx⟩ := Finset.card_eq_one.1 hx1
  obtain ⟨eQ, eR, hQR, hQRy⟩ := Finset.card_eq_two.1 hy2
  have mP : eP ∈ incE src tgt x \ C := by rw [hePx]; simp
  have mQ : eQ ∈ incE src tgt y \ C := by rw [hQRy]; simp
  have mR : eR ∈ incE src tgt y \ C := by rw [hQRy]; simp
  set p := other src tgt x eP with hp
  set q := other src tgt y eQ with hq
  set r := other src tgt y eR with hr
  have iP := mem_incE.1 (Finset.mem_sdiff.1 mP).1
  have iQ := mem_incE.1 (Finset.mem_sdiff.1 mQ).1
  have iR := mem_incE.1 (Finset.mem_sdiff.1 mR).1
  have cP := (Finset.mem_sdiff.1 mP).2
  have cQ := (Finset.mem_sdiff.1 mQ).2
  have cR := (Finset.mem_sdiff.1 mR).2
  have orient : ∀ (z : V) (e : E), (src e = z ∨ tgt e = z) →
      (src e = z ∧ tgt e = other src tgt z e) ∨ (src e = other src tgt z e ∧ tgt e = z) := by
    intro z e hz
    simp only [other]
    by_cases hs : src e = z
    · exact Or.inl ⟨hs, by rw [if_pos hs]⟩
    · exact Or.inr ⟨by rw [if_neg hs], hz.resolve_left hs⟩
  have oP := orient x eP iP
  have oQ := orient y eQ iQ
  have oR := orient y eR iR
  have hpx : p ≠ x := other_ne (hloop eP) iP
  have hqy : q ≠ y := other_ne (hloop eQ) iQ
  have hry : r ≠ y := other_ne (hloop eR) iR
  have hpy : p ≠ y := by
    intro h; apply cP; rw [hmemC]; rw [← hp, h] at oP
    rcases oP with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  have hqx : q ≠ x := by
    intro h; apply cQ; rw [hmemC]; rw [← hq, h] at oQ
    rcases oQ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
  have hrx : r ≠ x := by
    intro h; apply cR; rw [hmemC]; rw [← hr, h] at oR
    rcases oR with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
  have m1 : e1 ∈ C := by rw [hC]; simp
  have m2 : e2 ∈ C := by rw [hC]; simp
  have d12 : eP ≠ e1 := fun h => cP (h ▸ m1)
  have d13 : eP ≠ e2 := fun h => cP (h ▸ m2)
  have d24 : e1 ≠ eQ := fun h => cQ (h ▸ m1)
  have d25 : e1 ≠ eR := fun h => cR (h ▸ m1)
  have d34 : e2 ≠ eQ := fun h => cQ (h ▸ m2)
  have d35 : e2 ≠ eR := fun h => cR (h ▸ m2)
  have hxy_edge : ∀ e, (src e = x ∨ tgt e = x) → (src e = y ∨ tgt e = y) → e ∈ C := by
    intro e h1 h2
    rw [hmemC]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.symm.trans h2) hxy
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact absurd (h1.symm.trans h2) hxy
  have d14 : eP ≠ eQ := fun h => cP (hxy_edge eP iP (h ▸ iQ))
  have d15 : eP ≠ eR := fun h => cP (hxy_edge eP iP (h ▸ iR))
  have havoid : ∀ e, e ≠ eP → e ≠ e1 → e ≠ e2 → e ≠ eQ → e ≠ eR →
      src e ≠ x ∧ src e ≠ y ∧ tgt e ≠ x ∧ tgt e ≠ y := by
    intro e n1 n2 n3 n4 n5
    have hnC : e ∉ C := by rw [hC]; simp [n2, n3]
    have hx : ¬ (src e = x ∨ tgt e = x) := by
      intro h
      have : e ∈ incE src tgt x \ C := Finset.mem_sdiff.2 ⟨mem_incE.2 h, hnC⟩
      rw [hePx] at this; exact n1 (Finset.mem_singleton.1 this)
    have hy : ¬ (src e = y ∨ tgt e = y) := by
      intro h
      have : e ∈ incE src tgt y \ C := Finset.mem_sdiff.2 ⟨mem_incE.2 h, hnC⟩
      rw [hQRy, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h' | h'
      · exact n4 h'
      · exact n5 h'
    push_neg at hx hy
    exact ⟨hx.1, hy.1, hx.2, hy.2⟩
  let c : Conf34 src tgt :=
    { x := x, y := y, p := p, q := q, r := r, eP := eP, e1 := e1, e2 := e2, eQ := eQ, eR := eR,
      hxy := hxy, hpx := hpx, hpy := hpy, hqx := hqx, hqy := hqy, hrx := hrx, hry := hry,
      d12 := d12, d13 := d13, d14 := d14, d15 := d15, d23 := h12, d24 := d24, d25 := d25,
      d34 := d34, d35 := d35, d45 := hQR,
      hP := by rcases oP with h | h
               · exact Or.inr h
               · exact Or.inl h,
      h1 := he1, h2 := he2, hQ := oQ, hR := oR, havoid := havoid }
  -- a sixth edge
  obtain ⟨f, -, hfΓ⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := c.Γ) (t := univ) (by
    rw [Finset.card_univ]
    have : c.Γ.card ≤ 5 := by
      unfold Conf34.Γ
      refine (Finset.card_insert_le _ _).trans ?_
      refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
      refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
      refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
      simp
    omega)
  exact c.main hloop hfΓ hτ

/-- A vertex all of whose edges go to `v` is cut off from a third vertex by removing `v`. -/
theorem not_conn_avoid {src tgt : E → V} {u v w : V} (huw : u ≠ w)
    (hall : ∀ e, (src e = u ∨ tgt e = u) → (src e = v ∨ tgt e = v)) :
    ¬ Conn src tgt (avoid src tgt v) u w := by
  intro h
  rcases Relation.ReflTransGen.cases_head h with h0 | ⟨c, hadj, -⟩
  · exact huw h0
  · obtain ⟨e, he, hends⟩ := hadj
    have hav := (Finset.mem_filter.1 he).2
    have hu : src e = u ∨ tgt e = u := by
      rcases hends with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    rcases hall e hu with h | h
    · exact hav.1 h
    · exact hav.2 h

set_option maxHeartbeats 4000000 in
/-- **Corollary.** For `m ≥ 6`, in a loopless multigraph attaining `T(m)`, both ends of a parallel
pair have degree `4`. -/
theorem double_edge_degrees (src tgt : E → V) (hloop : ∀ e, src e ≠ tgt e)
    (h6 : 6 ≤ Fintype.card E) (hT : numTrees src tgt = Tmax (Fintype.card E)) {u v : V}
    (h2 : 2 ≤ mult src tgt u v) : deg src tgt u = 4 ∧ deg src tgt v = 4 := by
  classical
  have hmax := isMaxTrees_of_Tmax hT
  have hτ := numTrees_pos_max src tgt hmax
  have hm2 : mult src tgt u v = 2 := le_antisymm (mult_le_two src tgt hloop hmax (by omega) u v) h2
  have huv : u ≠ v := by intro h; subst h; rw [mult_self hloop] at hm2; omega
  obtain ⟨e1, e2, h12, hC⟩ := Finset.card_eq_two.1 hm2
  have mem1 : e1 ∈ univ.filter fun e => (src e = u ∧ tgt e = v) ∨ (src e = v ∧ tgt e = u) := by
    rw [hC]; simp
  have mem2 : e2 ∈ univ.filter fun e => (src e = u ∧ tgt e = v) ∨ (src e = v ∧ tgt e = u) := by
    rw [hC]; simp
  have he1 := (Finset.mem_filter.1 mem1).2
  have he2 := (Finset.mem_filter.1 mem2).2
  -- degree facts for an end `a` of the pair, with other end `b`
  have key : ∀ a b : V, a ≠ b → mult src tgt a b = 2 →
      deg src tgt a = 3 ∨ deg src tgt a = 4 := by
    intro a b hab hmab
    obtain ⟨f1, f2, hf12, hF⟩ := Finset.card_eq_two.1 hmab
    have mf1 : f1 ∈ univ.filter fun e => (src e = a ∧ tgt e = b) ∨ (src e = b ∧ tgt e = a) := by
      rw [hF]; simp
    have mf2 : f2 ∈ univ.filter fun e => (src e = a ∧ tgt e = b) ∨ (src e = b ∧ tgt e = a) := by
      rw [hF]; simp
    have hf1 := (Finset.mem_filter.1 mf1).2
    have hf2 := (Finset.mem_filter.1 mf2).2
    have i1 : f1 ∈ incE src tgt a := by rw [mem_incE]; rcases hf1 with ⟨h, -⟩ | ⟨-, h⟩ <;> tauto
    have i2 : f2 ∈ incE src tgt a := by rw [mem_incE]; rcases hf2 with ⟨h, -⟩ | ⟨-, h⟩ <;> tauto
    have o1 : other src tgt a f1 = b := by
      simp only [other]; rcases hf1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [if_pos h1, h2]
      · rw [if_neg (fun h => hab (h1.symm.trans h).symm), h1]
    have o2 : other src tgt a f2 = b := by
      simp only [other]; rcases hf2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [if_pos h1, h2]
      · rw [if_neg (fun h => hab (h1.symm.trans h).symm), h1]
    have hle5 : deg src tgt a ≤ 5 := by
      have := degree_le_five_of_maxTrees src tgt hloop hmax a
      unfold deg incE; exact this
    have hge2 : 2 ≤ deg src tgt a := by
      unfold deg
      calc 2 = ({f1, f2} : Finset E).card := (Finset.card_pair hf12).symm
        _ ≤ _ := Finset.card_le_card (by
          intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact i1
          · exact i2)
    have hne5 : deg src tgt a ≠ 5 := by
      intro h5
      exact deg5_no_parallel src tgt hloop hmax a h5 i1 i2 hf12 (o1.trans o2.symm)
    have hne2 : deg src tgt a ≠ 2 := by
      intro hd2
      have hinc : incE src tgt a = {f1, f2} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact i1
          · exact i2
        · rw [Finset.card_pair hf12]; unfold deg at hd2; omega
      have hall : ∀ e, (src e = a ∨ tgt e = a) → (src e = b ∨ tgt e = b) := by
        intro e he
        have : e ∈ incE src tgt a := mem_incE.2 he
        rw [hinc, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · rcases hf1 with ⟨-, h⟩ | ⟨h, -⟩ <;> tauto
        · rcases hf2 with ⟨-, h⟩ | ⟨h, -⟩ <;> tauto
      -- a third vertex exists
      have h3 : 3 ≤ Fintype.card V := by
        by_contra hlt
        push_neg at hlt
        have hV : ∀ z : V, z = a ∨ z = b := by
          intro z
          by_contra hz
          push_neg at hz
          have : ({a, b, z} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hab, Ne.symm hz.1]),
              Finset.card_pair (Ne.symm hz.2)]
          have := Finset.card_le_univ ({a, b, z} : Finset V)
          omega
        have hallE : univ.filter (fun e => (src e = a ∧ tgt e = b) ∨ (src e = b ∧ tgt e = a))
            = univ := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          rcases hV (src e) with hs | hs <;> rcases hV (tgt e) with ht | ht
          · exact absurd (hs.trans ht.symm) (hloop e)
          · exact Or.inl ⟨hs, ht⟩
          · exact Or.inr ⟨hs, ht⟩
          · exact absurd (hs.trans ht.symm) (hloop e)
        unfold mult at hmab
        rw [hallE, Finset.card_univ] at hmab
        omega
      obtain ⟨w, hwa, hwb⟩ : ∃ w, w ≠ a ∧ w ≠ b := by
        by_contra hno
        push_neg at hno
        have : Fintype.card V ≤ 2 := by
          calc Fintype.card V = (univ : Finset V).card := rfl
            _ ≤ ({a, b} : Finset V).card := Finset.card_le_card (by
                intro z _; by_cases hz : z = a
                · simp [hz]
                · simp [hno z hz])
            _ ≤ 2 := Finset.card_le_two
        omega
      exact not_conn_avoid (Ne.symm hwa) hall
        (no_cut_vertex src tgt hloop hmax h3 b a w hab hwb)
    omega
  have hmvu : mult src tgt v u = 2 := by rw [mult_comm]; exact hm2
  have hu := key u v huv hm2
  have hv := key v u (Ne.symm huv) hmvu
  have hτR : 1 ≤ numTrees src tgt := hτ
  -- exclude the (3,3) and (3,4) cases
  have h33 : ¬ (deg src tgt u = 3 ∧ deg src tgt v = 3) := by
    rintro ⟨hu3, hv3⟩
    have := (eight_tau_le_seven src tgt hloop (by omega) hu3 hv3 hm2).2
    rw [← hT] at this; omega
  have h34 : ∀ a b : V, mult src tgt a b = 2 → deg src tgt a = 3 → deg src tgt b = 4 → False := by
    intro a b hmab ha3 hb4
    have h := twentyseven_le src tgt hloop h6 hτ ha3 hb4 hmab
    have hle := Tnm_le_Tmax src tgt hloop
    rw [← hT] at hle
    omega
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact absurd ⟨hu, hv⟩ h33
  · exact (h34 u v hm2 hu hv).elim
  · exact (h34 v u hmvu hv hu).elim
  · exact ⟨hu, hv⟩

end KStruct
