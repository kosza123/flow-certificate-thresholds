module

public import Delta5.StageA
public import Delta5.Bridge

/- Module-system port for Palomar. See NOTICE for source and changes. -/
@[expose] public section


/-!
# `Δ ≤ 5` for loopless multigraphs with the largest number of spanning trees

`degree_le_five_of_maxTrees`: let `src tgt : E → V` be a finite loopless multigraph which maximises
the number of spanning trees (`numTrees`, a count of edge sets) among all finite loopless multigraphs
with the same number of edges (`IsMaxTrees`).  Then every vertex is an end of at most five edges.

All ingredients are proved: the matrix-tree theorem (Kenyon package), the edge-move and vertex-split
identities (`Delta5.Incident`, `Delta5.StageB`), the real inequality (`Delta5.StageA`) and the bridge
argument (`Delta5.Bridge`).
-/

open Matrix Finset Kenyon

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Delta5

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem det_pinLap_univ (src tgt : E → V) (v : V) :
    (pinLap src tgt univ v).det = (numTrees src tgt : ℝ) := by
  rw [det_pinLap, numForests_univ_eq]

theorem numTrees_pos_of_max (src tgt : E → V) (hmax : IsMaxTrees src tgt) (e0 : E) :
    1 ≤ numTrees src tgt := by
  have h1 := numTrees_two_pos e0
  have h2 := hmax (Fin 2) E (fun _ => (0 : Fin 2)) (fun _ => 1) rfl (fun _ => by decide)
  omega

theorem mulVec_sum_single' {d : ℕ} (K : Matrix V V ℝ) (u : Fin d → V) (s : Finset (Fin d))
    (x : V) : (K *ᵥ ∑ j ∈ s, Pi.single (u j) (1 : ℝ)) x = ∑ j ∈ s, K x (u j) := by
  rw [mulVec_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl; intro j _
  rw [mulVec_single_one]; rfl

/-- The other end of an edge parallel to an edge at `v`. -/
theorem other_of_parallel {src tgt : E → V} {v : V} {f e' : E} (hl : src f ≠ tgt f)
    (hv : src f = v ∨ tgt f = v)
    (hp : (src e' = src f ∧ tgt e' = tgt f) ∨ (src e' = tgt f ∧ tgt e' = src f)) :
    (src e' = v ∨ tgt e' = v) ∧ other src tgt v e' = other src tgt v f := by
  unfold other
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hv with hs | ht
  · exact ⟨Or.inl (h1.trans hs), by rw [if_pos (h1.trans hs), if_pos hs, h2]⟩
  · have hs : ¬ src f = v := fun h => hl (h.trans ht.symm)
    have hs' : ¬ src e' = v := fun h => hs (h1 ▸ h)
    exact ⟨Or.inr (h2.trans ht), by rw [if_neg hs', if_neg hs, h1]⟩
  · have ht : ¬ tgt f = v := fun h => hl (hs.trans h.symm)
    have hs' : ¬ src e' = v := fun h => ht (h1 ▸ h)
    exact ⟨Or.inr (h2.trans hs), by rw [if_neg hs', if_pos hs, h1]⟩
  · have hs : ¬ src f = v := fun h => hl (h.trans ht.symm)
    exact ⟨Or.inl (h1.trans ht), by rw [if_pos (h1.trans ht), if_neg hs, h2]⟩

/-- **`Δ ≤ 5`.** In a loopless multigraph maximising the number of spanning trees among loopless
multigraphs with the same number of edges, every vertex has degree at most `5`. -/
theorem degree_le_five_of_maxTrees (src tgt : E → V) (hloop : ∀ e, src e ≠ tgt e)
    (hmax : IsMaxTrees src tgt) (v : V) :
    (univ.filter fun e => src e = v ∨ tgt e = v).card ≤ 5 := by
  classical
  set I := univ.filter fun e => src e = v ∨ tgt e = v with hI
  by_contra hcon
  have hd6 : 6 ≤ I.card := by omega
  set d := I.card with hd
  -- the edges at `v`
  set σ : Fin d ≃ {e // e ∈ I} := I.equivFin.symm with hσ
  set ed : Fin d → E := fun i => (σ i).1 with hed
  have hedI : ∀ i, ed i ∈ I := fun i => (σ i).2
  have hedinc : ∀ i, src (ed i) = v ∨ tgt (ed i) = v := fun i => (Finset.mem_filter.1 (hedI i)).2
  have hedinj : Function.Injective ed := fun i j h => σ.injective (Subtype.ext h)
  have hedsurj : ∀ e ∈ I, ∃ i, ed i = e := fun e he => ⟨σ.symm ⟨e, he⟩, by simp [hed]⟩
  set u : Fin d → V := fun i => other src tgt v (ed i) with hu
  have huv : ∀ i, u i ≠ v := fun i => other_ne (hloop _) (hedinc i)
  have hImap : I = univ.map ⟨ed, hedinj⟩ := by
    ext e
    constructor
    · intro he
      obtain ⟨i, rfl⟩ := hedsurj e he
      exact Finset.mem_map_of_mem _ (Finset.mem_univ i)
    · intro he
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 he
      exact hedI i
  -- the number of trees and the pinned Laplacian
  have hpos : 1 ≤ numTrees src tgt := numTrees_pos_of_max src tgt hmax (ed ⟨0, by omega⟩)
  set M := pinLap src tgt univ v with hM
  have hdetM : M.det = (numTrees src tgt : ℝ) := det_pinLap_univ src tgt v
  have hdetpos : 0 < M.det := by
    rw [hdetM]; exact_mod_cast hpos
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdetpos.ne'
  have hMsym : M.IsSymm := pinLap_isSymm src tgt univ v
  set K := M⁻¹ with hK
  have hKsym : K.IsSymm := hMsym.inv
  set g : Fin d → Fin d → ℝ := fun i j => K (u i) (u j) with hg
  -- `M 𝟙` and `K e_v`
  have hrowM : M *ᵥ (fun _ => (1 : ℝ)) = Pi.single v 1 + ∑ i, Pi.single (u i) 1 := by
    rw [hM, pinLap_mulVec_one src tgt hloop v, ← hI, hImap, Finset.sum_map]
    rfl
  have hKM : K * M = 1 := nonsing_inv_mul M hMu
  have hKv : K *ᵥ Pi.single v 1 = Pi.single v 1 := by
    have h := pinLap_mulVec_single src tgt univ v
    rw [← hM] at h
    calc K *ᵥ Pi.single v 1 = K *ᵥ (M *ᵥ Pi.single v 1) := by rw [h]
      _ = Pi.single v 1 := by rw [mulVec_mulVec, hKM, one_mulVec]
  have hKone : K *ᵥ (Pi.single v 1 + ∑ i, Pi.single (u i) 1) = fun _ => 1 := by
    rw [← hrowM, mulVec_mulVec, hKM, one_mulVec]
  -- (a) unit row sums
  have hrowg : ∀ i, ∑ j, g i j = 1 := by
    intro i
    have h := congrFun hKone (u i)
    rw [mulVec_add, hKv, Pi.add_apply, mulVec_sum_single'] at h
    simpa [Pi.single_apply, huv i, hg] using h
  -- `0 ≤ r_i ≤ 1`
  have hr0 : ∀ i, 0 ≤ g i i := fun i => (pinLap_posSemidef src tgt univ v).inv.diag_nonneg
  have hdel : ∀ i, (numTreesWithout src tgt (ed i) : ℝ) = M.det * (1 - g i i) :=
    fun i => det_delete_incident src tgt hloop v (hedinc i) hMu
  have hr1 : ∀ i, g i i ≤ 1 := by
    intro i
    have h := hdel i
    have h0 : (0 : ℝ) ≤ numTreesWithout src tgt (ed i) := Nat.cast_nonneg _
    by_contra hc
    have hc := lt_of_not_ge hc
    have : M.det * (1 - g i i) < 0 := mul_neg_of_pos_of_neg hdetpos (by linarith)
    linarith
  -- (c) the move inequality, from maximality
  have hmoveg : ∀ i j, i ≠ j → (1 - g i i) * g j j ≤ 2 * g i j - (g i j) ^ 2 := by
    intro i j hij
    by_cases huij : u i = u j
    · have e1 : g i j = g i i := by simp only [hg, huij]
      have e2 : g j j = g i i := by simp only [hg, huij]
      rw [e1, e2]
      have := hr0 i
      nlinarith
    · set src' := Function.update src (ed i) (u i) with hsrc'
      set tgt' := Function.update tgt (ed i) (u j) with htgt'
      have hloop' : ∀ e, src' e ≠ tgt' e := by
        intro e
        by_cases he : e = ed i
        · subst he; simp [hsrc', htgt', huij]
        · simp [hsrc', htgt', Function.update_of_ne he, hloop e]
      have hle := hmax V E src' tgt' rfl hloop'
      have hdet' : (pinLap src' tgt' univ v).det = (numTrees src' tgt' : ℝ) :=
        det_pinLap_univ src' tgt' v
      rw [hsrc', htgt', hu, pinLap_move src tgt hloop v (hedinc i) (huv j), ← hM,
        det_move M hMu hMsym] at hdet'
      have hle' : M.det * (1 + (1 - K (u i) (u i)) * K (u j) (u j) - 2 * K (u i) (u j)
          + (K (u i) (u j)) ^ 2) ≤ M.det := by
        rw [hu, hdet', hdetM]; exact_mod_cast hle
      have hratio : 1 + (1 - K (u i) (u i)) * K (u j) (u j) - 2 * K (u i) (u j)
          + (K (u i) (u j)) ^ 2 ≤ 1 := by
        by_contra hc
        have hc := lt_of_not_ge hc
        have := mul_lt_mul_of_pos_left hc hdetpos
        linarith
      simp only [hg]
      linarith
  by_cases hall : ∀ i, g i i < 1
  · -- all edges at `v` lie outside some spanning tree: a vertex split increases the count
    obtain ⟨A, hA⟩ := exists_cut_gt_one hd6 g hrowg hall hmoveg
    set S := Aᶜ.map ⟨ed, hedinj⟩ with hS
    have hSinc : ∀ e ∈ S, src e = v ∨ tgt e = v := by
      intro e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 he
      exact hedinc i
    have hloopS := splitEnd_loopless hloop v S
    have hle := hmax (V ⊕ Unit) E (splitEnd S src v) (splitEnd S tgt v) rfl hloopS
    have hdetS : (pinLap (splitEnd S src v) (splitEnd S tgt v) univ (Sum.inl v)).det
        = (numTrees (splitEnd S src v) (splitEnd S tgt v) : ℝ) := det_pinLap_univ _ _ _
    rw [pinLap_split src tgt hloop v S hSinc, ← hM] at hdetS
    set β : V → ℝ := ∑ e ∈ S, Pi.single (other src tgt v e) (1 : ℝ) with hβ
    rw [det_bordered M hMu β] at hdetS
    set γ : V → ℝ := ∑ j ∈ A, Pi.single (u j) (1 : ℝ) with hγ
    have hβ' : β = ∑ j ∈ Aᶜ, Pi.single (u j) (1 : ℝ) := by
      rw [hβ, hS, Finset.sum_map]; rfl
    have hsplitsum : ∑ i, Pi.single (u i) (1 : ℝ) = β + γ := by
      rw [hβ', hγ, add_comm, Finset.sum_add_sum_compl]
    have hB3 : (∑ w, β w) - β ⬝ᵥ (K *ᵥ β) = β ⬝ᵥ (K *ᵥ γ) := by
      have h1 := hKone
      rw [hsplitsum, mulVec_add, mulVec_add, hKv] at h1
      have h2 : β ⬝ᵥ (Pi.single v 1 + (K *ᵥ β + K *ᵥ γ)) = ∑ w, β w := by
        rw [h1]; simp [dotProduct]
      rw [dotProduct_add, dotProduct_add, dotProduct_single_one] at h2
      have hβv : β v = 0 := by
        rw [hβ', Finset.sum_apply]
        apply Finset.sum_eq_zero
        intro j _
        simp [Pi.single_apply, Ne.symm (huv j)]
      rw [hβv] at h2
      linarith
    have hcross : β ⬝ᵥ (K *ᵥ γ) = ∑ i ∈ A, ∑ j ∈ Aᶜ, g i j := by
      rw [hβ', hγ, cross_eq_sum K u Aᶜ A, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
      simp only [hg]
      exact hKsym.apply (u i) (u j)
    rw [hB3, hcross] at hdetS
    have hgt : M.det < M.det * ∑ i ∈ A, ∑ j ∈ Aᶜ, g i j := by
      have := mul_lt_mul_of_pos_left hA hdetpos
      linarith
    have hle' : (numTrees (splitEnd S src v) (splitEnd S tgt v) : ℝ) ≤ numTrees src tgt := by
      exact_mod_cast hle
    rw [← hdetS, ← hdetM] at hle'
    linarith
  · -- some edge `f` at `v` lies in every spanning tree; it has no parallel edge
    push_neg at hall
    obtain ⟨i, hi⟩ := hall
    have hri : g i i = 1 := le_antisymm (hr1 i) hi
    have hzero : ∀ j, j ≠ i → g i j = 0 := by
      have hsum : ∑ j ∈ univ.erase i, (1 - g i i) * g j j
          ≤ ∑ j ∈ univ.erase i, (2 * g i j - (g i j) ^ 2) :=
        Finset.sum_le_sum fun j hj => hmoveg i j (Finset.ne_of_mem_erase hj).symm
      have hrow' : ∑ j ∈ univ.erase i, g i j = 1 - g i i := by
        have := Finset.add_sum_erase (univ : Finset (Fin d)) (fun j => g i j) (Finset.mem_univ i)
        rw [hrowg i] at this; linarith
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hrow', hri] at hsum
      simp only [sub_self, zero_mul, Finset.sum_const_zero, mul_zero, zero_sub] at hsum
      have hsq : ∑ j ∈ univ.erase i, (g i j) ^ 2 = 0 := by
        have hnn : 0 ≤ ∑ j ∈ univ.erase i, (g i j) ^ 2 :=
          Finset.sum_nonneg fun j _ => sq_nonneg _
        linarith
      intro j hji
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (g i j))).1 hsq j
        (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    have hdist : ∀ j, j ≠ i → u j ≠ u i := by
      intro j hji h
      have := hzero j hji
      simp only [hg, h] at this
      rw [show K (u i) (u i) = g i i from rfl, hri] at this
      exact one_ne_zero this
    set f := ed i with hf
    have hpar : ∀ e', e' ≠ f →
        ¬ ((src e' = src f ∧ tgt e' = tgt f) ∨ (src e' = tgt f ∧ tgt e' = src f)) := by
      intro e' hne hp
      obtain ⟨hinc', hoth⟩ := other_of_parallel (hloop f) (hedinc i) hp
      have he'I : e' ∈ I := Finset.mem_filter.2 ⟨Finset.mem_univ _, hinc'⟩
      obtain ⟨j, rfl⟩ := hedsurj e' he'I
      have hji : j ≠ i := fun h => hne (by rw [h])
      exact hdist j hji hoth
    have hthird : ∃ w, w ≠ src f ∧ w ≠ tgt f := by
      obtain ⟨j, hji⟩ : ∃ j : Fin d, j ≠ i := by
        by_cases h0 : i = ⟨0, by omega⟩
        · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
        · exact ⟨⟨0, by omega⟩, fun h => h0 h.symm⟩
      refine ⟨u j, ?_, ?_⟩
      · intro h
        rcases hedinc i with hs | ht
        · exact huv j (h.trans hs)
        · have hs : ¬ src f = v := fun h' => hloop f (h'.trans ht.symm)
          have : u i = src f := by simp only [hu, other, ← hf, if_neg hs]
          exact hdist j hji (h.trans this.symm)
      · intro h
        rcases hedinc i with hs | ht
        · have : u i = tgt f := by simp only [hu, other, ← hf, if_pos hs]
          exact hdist j hji (h.trans this.symm)
        · exact huv j (h.trans ht)
    have hwithout : numTreesWithout src tgt f = 0 := by
      have h := hdel i
      rw [hri, sub_self, mul_zero] at h
      exact_mod_cast h
    exact no_bridge_of_max src tgt hloop hmax hpos hpar hthird hwithout

end Delta5
