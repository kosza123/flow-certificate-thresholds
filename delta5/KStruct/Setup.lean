module

public import Delta5

/- Module-system port for Palomar. See NOTICE for source and changes. -/
@[expose] public section


/-!
# Common setup: the inverse pinned Laplacian of a maximiser, indexed by edges

Let `src tgt : E → V` be a loopless multigraph maximising the number of spanning trees among
loopless multigraphs with as many edges (`Delta5.IsMaxTrees`), `v` a vertex,
`L = pinLap src tgt univ v` and `K = L⁻¹` (`L` is invertible by the matrix-tree theorem since
`numTrees ≥ 1`).  For an edge `e` at `v` write `other v e` for its other end.

* `numTrees_pos_max`  : a maximiser has a spanning tree (also when there are no edges);
* `K_symm`, `K_pin`   : `K` is symmetric and `K a v = 0` for `a ≠ v`;
* `K_row`             : `∑_{e at v} K a (other v e) = 1` for `a ≠ v`;
* `K_diag_pos`        : `K a a > 0` for every vertex (`L` is positive definite);
* `K_without`         : `numTreesWithout e = τ · (1 - K a a)` for `e = v–a`;
* `K_move`            : (maximality, edge move) `(1 - K a a) K b b ≤ 2 K a b - (K a b)²`;
* `K_split`           : (maximality, vertex split) `∑_{e ∈ S} ∑_{e' at v, ∉ S} K (other e) (other e') ≤ 1`;
* `K_diag_lt_one`     : (no bridge at `v`) `K a a < 1`, if `|V| ≥ 3` or `|E| ≥ 2`.

All of this reuses the matrix machinery of the `Delta5` package (`det_move`, `det_bordered`,
`pinLap_move`, `pinLap_split`, `det_delete_incident`, `no_bridge_of_max`).

Credits: the `Δ ≤ 5` route (edge move, vertex split) — Filip Majchrzak's work with GPT (OpenAI);
reconstruction and formalisation — Claude sessions.
-/

open Matrix Finset Kenyon Delta5

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace KStruct

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The edges at `v`. -/
abbrev incE (src tgt : E → V) (v : V) : Finset E := univ.filter fun e => src e = v ∨ tgt e = v

theorem mem_incE {src tgt : E → V} {v : V} {e : E} :
    e ∈ incE src tgt v ↔ src e = v ∨ tgt e = v := by simp [incE]

/-- A maximiser has a spanning tree. -/
theorem numTrees_pos_max (src tgt : E → V) (hmax : IsMaxTrees src tgt) : 1 ≤ numTrees src tgt := by
  classical
  by_cases hE : Nonempty E
  · obtain ⟨e0⟩ := hE
    exact numTrees_pos_of_max src tgt hmax e0
  · have hE' : IsEmpty E := not_nonempty_iff.1 hE
    have hle := hmax Unit E (fun _ => ()) (fun _ => ()) rfl (fun e => (hE'.false e).elim)
    have h1 : 1 ≤ numTrees (fun _ : E => ()) (fun _ => ()) := by
      unfold numTrees
      apply Finset.card_pos.mpr
      refine ⟨∅, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, by simp, fun x y => ?_⟩
      rw [Subsingleton.elim x y]; exact Conn.refl
    omega

section Pinned

variable (src tgt : E → V) (v : V)

/-- The inverse pinned Laplacian. -/
noncomputable abbrev Kmat : Matrix V V ℝ := (pinLap src tgt univ v)⁻¹

variable {src tgt v}

theorem det_pos_max (hmax : IsMaxTrees src tgt) : 0 < (pinLap src tgt univ v).det := by
  rw [det_pinLap_univ]
  have := numTrees_pos_max src tgt hmax
  exact_mod_cast this

theorem isUnit_max (hmax : IsMaxTrees src tgt) : IsUnit (pinLap src tgt univ v).det :=
  isUnit_iff_ne_zero.mpr (det_pos_max hmax).ne'

theorem K_symm (a b : V) : Kmat src tgt v a b = Kmat src tgt v b a :=
  ((pinLap_isSymm src tgt univ v).inv).apply b a

theorem K_mulVec_pin (hmax : IsMaxTrees src tgt) :
    Kmat src tgt v *ᵥ Pi.single v 1 = Pi.single v 1 := by
  have h := pinLap_mulVec_single src tgt univ v
  have hKM : Kmat src tgt v * pinLap src tgt univ v = 1 :=
    nonsing_inv_mul _ (isUnit_max hmax)
  calc Kmat src tgt v *ᵥ Pi.single v 1
      = Kmat src tgt v *ᵥ (pinLap src tgt univ v *ᵥ Pi.single v 1) := by rw [h]
    _ = Pi.single v 1 := by rw [mulVec_mulVec, hKM, one_mulVec]

theorem K_pin (hmax : IsMaxTrees src tgt) {a : V} (ha : a ≠ v) : Kmat src tgt v a v = 0 := by
  have h := congrFun (K_mulVec_pin (v := v) hmax) a
  rw [mulVec_single_one] at h
  simpa [Pi.single_apply, ha] using h

theorem K_mulVec_sum (K : Matrix V V ℝ) (u : E → V) (s : Finset E) (x : V) :
    (K *ᵥ ∑ e ∈ s, Pi.single (u e) (1 : ℝ)) x = ∑ e ∈ s, K x (u e) := by
  rw [mulVec_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl; intro j _
  rw [mulVec_single_one]; rfl

/-- `K (L 𝟙) = 𝟙`. -/
theorem K_one (hloop : ∀ e, src e ≠ tgt e) (hmax : IsMaxTrees src tgt) :
    Kmat src tgt v *ᵥ (Pi.single v 1 + ∑ e ∈ incE src tgt v, Pi.single (other src tgt v e) 1)
      = fun _ => 1 := by
  have hKM : Kmat src tgt v * pinLap src tgt univ v = 1 :=
    nonsing_inv_mul _ (isUnit_max hmax)
  rw [← pinLap_mulVec_one src tgt hloop v, mulVec_mulVec, hKM, one_mulVec]

/-- Unit row sums. -/
theorem K_row (hloop : ∀ e, src e ≠ tgt e) (hmax : IsMaxTrees src tgt) {a : V} (ha : a ≠ v) :
    ∑ e ∈ incE src tgt v, Kmat src tgt v a (other src tgt v e) = 1 := by
  have h := congrFun (K_one (v := v) hloop hmax) a
  rw [mulVec_add, K_mulVec_pin hmax, Pi.add_apply, K_mulVec_sum] at h
  simpa [Pi.single_apply, ha] using h

theorem K_posDef (hmax : IsMaxTrees src tgt) : (Kmat src tgt v).PosDef := by
  have hps := pinLap_posSemidef src tgt univ v
  have hpd : (pinLap src tgt univ v).PosDef :=
    (hps.posDef_iff_det_ne_zero).2 (det_pos_max hmax).ne'
  exact hpd.inv

theorem K_diag_pos (hmax : IsMaxTrees src tgt) (a : V) : 0 < Kmat src tgt v a a :=
  (K_posDef hmax).diag_pos

theorem K_without (hloop : ∀ e, src e ≠ tgt e) (hmax : IsMaxTrees src tgt) {e : E}
    (he : src e = v ∨ tgt e = v) :
    (numTreesWithout src tgt e : ℝ)
      = (numTrees src tgt : ℝ) * (1 - Kmat src tgt v (other src tgt v e) (other src tgt v e)) := by
  rw [det_delete_incident src tgt hloop v he (isUnit_max hmax), det_pinLap_univ]

theorem K_diag_le_one (hloop : ∀ e, src e ≠ tgt e) (hmax : IsMaxTrees src tgt) {e : E}
    (he : src e = v ∨ tgt e = v) :
    Kmat src tgt v (other src tgt v e) (other src tgt v e) ≤ 1 := by
  have h := K_without hloop hmax he
  have h0 : (0 : ℝ) ≤ numTreesWithout src tgt e := Nat.cast_nonneg _
  have hpos : (0 : ℝ) < numTrees src tgt := by exact_mod_cast numTrees_pos_max src tgt hmax
  by_contra hc
  have : (numTrees src tgt : ℝ) * (1 - Kmat src tgt v (other src tgt v e) (other src tgt v e)) < 0 :=
    mul_neg_of_pos_of_neg hpos (by linarith)
  linarith

/-- **Edge move.** Moving the edge `e = v–a` to `a–b` does not increase the number of trees. -/
theorem K_move (hloop : ∀ e, src e ≠ tgt e) (hmax : IsMaxTrees src tgt) {e : E}
    (he : src e = v ∨ tgt e = v) {b : V} (hb : b ≠ v) :
    (1 - Kmat src tgt v (other src tgt v e) (other src tgt v e)) * Kmat src tgt v b b
      ≤ 2 * Kmat src tgt v (other src tgt v e) b - (Kmat src tgt v (other src tgt v e) b) ^ 2 := by
  set a := other src tgt v e with ha
  set K := Kmat src tgt v with hK
  by_cases hab : a = b
  · rw [← hab]
    have := K_diag_pos (v := v) hmax a
    nlinarith
  · set src' := Function.update src e a with hsrc'
    set tgt' := Function.update tgt e b with htgt'
    have hloop' : ∀ e', src' e' ≠ tgt' e' := by
      intro e'
      by_cases he' : e' = e
      · subst he'; simp [hsrc', htgt', hab]
      · simp [hsrc', htgt', Function.update_of_ne he', hloop e']
    have hle := hmax V E src' tgt' rfl hloop'
    have hdet' : (pinLap src' tgt' univ v).det = (numTrees src' tgt' : ℝ) :=
      det_pinLap_univ src' tgt' v
    rw [hsrc', htgt', ha, pinLap_move src tgt hloop v he hb,
      det_move _ (isUnit_max hmax) (pinLap_isSymm src tgt univ v)] at hdet'
    have hdetpos := det_pos_max (v := v) hmax
    have hdetM := det_pinLap_univ src tgt v
    have hle' : (pinLap src tgt univ v).det * (1 + (1 - K a a) * K b b - 2 * K a b
        + (K a b) ^ 2) ≤ (pinLap src tgt univ v).det := by
      rw [hK, ha, hdet', hdetM]; exact_mod_cast hle
    have hratio : 1 + (1 - K a a) * K b b - 2 * K a b + (K a b) ^ 2 ≤ 1 := by
      by_contra hc
      have hc := lt_of_not_ge hc
      have := mul_lt_mul_of_pos_left hc hdetpos
      linarith
    linarith

/-- **Vertex split.** Moving the `v`-ends of the edges of `S ⊆ incE v` to a new vertex does not
increase the number of trees: the cross sum of `K` is at most `1`. -/
theorem K_split (hloop : ∀ e, src e ≠ tgt e) (hmax : IsMaxTrees src tgt) (S : Finset E)
    (hS : S ⊆ incE src tgt v) :
    ∑ e ∈ S, ∑ e' ∈ incE src tgt v \ S,
      Kmat src tgt v (other src tgt v e) (other src tgt v e') ≤ 1 := by
  set K := Kmat src tgt v with hK
  set M := pinLap src tgt univ v with hM
  have hSinc : ∀ e ∈ S, src e = v ∨ tgt e = v := fun e he => mem_incE.1 (hS he)
  have hloopS := splitEnd_loopless hloop v S
  have hle := hmax (V ⊕ Unit) E (splitEnd S src v) (splitEnd S tgt v) rfl hloopS
  have hdetS : (pinLap (splitEnd S src v) (splitEnd S tgt v) univ (Sum.inl v)).det
      = (numTrees (splitEnd S src v) (splitEnd S tgt v) : ℝ) := det_pinLap_univ _ _ _
  rw [pinLap_split src tgt hloop v S hSinc, ← hM] at hdetS
  set β : V → ℝ := ∑ e ∈ S, Pi.single (other src tgt v e) (1 : ℝ) with hβ
  rw [det_bordered M (isUnit_max hmax) β] at hdetS
  set γ : V → ℝ := ∑ e ∈ incE src tgt v \ S, Pi.single (other src tgt v e) (1 : ℝ) with hγ
  have hsplitsum : ∑ e ∈ incE src tgt v, Pi.single (other src tgt v e) (1 : ℝ) = β + γ := by
    rw [hβ, hγ, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS]
  have hother : ∀ e ∈ incE src tgt v, other src tgt v e ≠ v :=
    fun e he => other_ne (hloop e) (mem_incE.1 he)
  have hB3 : (∑ w, β w) - β ⬝ᵥ (K *ᵥ β) = β ⬝ᵥ (K *ᵥ γ) := by
    have h1 := K_one (v := v) hloop hmax
    rw [hsplitsum, mulVec_add, mulVec_add, K_mulVec_pin hmax] at h1
    have h2 : β ⬝ᵥ (Pi.single v 1 + (K *ᵥ β + K *ᵥ γ)) = ∑ w, β w := by
      rw [h1]; simp [dotProduct]
    rw [dotProduct_add, dotProduct_add, dotProduct_single_one] at h2
    have hβv : β v = 0 := by
      rw [hβ, Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro j hj
      simp [Pi.single_apply, Ne.symm (hother j (hS hj))]
    rw [hβv] at h2
    linarith
  have hcross : β ⬝ᵥ (K *ᵥ γ)
      = ∑ e ∈ S, ∑ e' ∈ incE src tgt v \ S, K (other src tgt v e) (other src tgt v e') := by
    rw [hβ, hγ, mulVec_sum, sum_dotProduct]
    apply Finset.sum_congr rfl; intro e' _
    rw [dotProduct_sum]
    apply Finset.sum_congr rfl; intro e _
    rw [mulVec_single_one, single_one_dotProduct]
    simp
  rw [hB3, hcross] at hdetS
  have hdetpos := det_pos_max (v := v) hmax
  have hle' : (numTrees (splitEnd S src v) (splitEnd S tgt v) : ℝ) ≤ numTrees src tgt := by
    exact_mod_cast hle
  rw [← hdetS, ← det_pinLap_univ src tgt v] at hle'
  by_contra hc
  have hc := lt_of_not_ge hc
  have := mul_lt_mul_of_pos_left hc hdetpos
  rw [← hM] at hle'
  linarith

/-- If `K a a = 1` for an edge `f = v–a`, then `K a b = 0` for every other edge `v–b`, and `f` has
no parallel edge. -/
theorem K_diag_eq_one (hloop : ∀ e, src e ≠ tgt e) (hmax : IsMaxTrees src tgt) {f : E}
    (hf : src f = v ∨ tgt f = v)
    (h1 : Kmat src tgt v (other src tgt v f) (other src tgt v f) = 1) :
    ∀ e ∈ incE src tgt v, e ≠ f → Kmat src tgt v (other src tgt v f) (other src tgt v e) = 0 := by
  set a := other src tgt v f with ha
  have hav : a ≠ v := other_ne (hloop f) hf
  have hrow := K_row (v := v) hloop hmax hav
  have hfI : f ∈ incE src tgt v := mem_incE.2 hf
  rw [← Finset.add_sum_erase _ _ hfI, ← ha] at hrow
  rw [h1] at hrow
  have hrest : ∑ e ∈ (incE src tgt v).erase f, Kmat src tgt v a (other src tgt v e) = 0 := by linarith
  have hnn : ∀ e ∈ (incE src tgt v).erase f, 0 ≤ Kmat src tgt v a (other src tgt v e) := by
    intro e he
    have hm := K_move hloop hmax hf (other_ne (hloop e) (mem_incE.1 (Finset.mem_of_mem_erase he)))
    rw [← ha, h1, sub_self, zero_mul] at hm
    by_contra hc
    have hc := lt_of_not_ge hc
    nlinarith
  intro e he hef
  exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hrest e (Finset.mem_erase.2 ⟨hef, he⟩)

/-- **No bridge at `v`.** For an edge `f = v–a` of a maximiser with `|V| ≥ 3` or `|E| ≥ 2`,
`K a a < 1`, i.e. some spanning tree avoids `f`. -/
theorem K_diag_lt_one (hloop : ∀ e, src e ≠ tgt e) (hmax : IsMaxTrees src tgt)
    (hsize : 3 ≤ Fintype.card V ∨ 2 ≤ Fintype.card E) {f : E} (hf : src f = v ∨ tgt f = v) :
    Kmat src tgt v (other src tgt v f) (other src tgt v f) < 1 := by
  set a := other src tgt v f with ha
  have hle := K_diag_le_one hloop hmax hf
  rcases lt_or_eq_of_le hle with h | h1
  · exact h
  exfalso
  have hzero := K_diag_eq_one hloop hmax hf h1
  -- `f` has no parallel edge
  have hpar : ∀ e', e' ≠ f →
      ¬ ((src e' = src f ∧ tgt e' = tgt f) ∨ (src e' = tgt f ∧ tgt e' = src f)) := by
    intro e' hne hp
    obtain ⟨hinc', hoth⟩ := other_of_parallel (hloop f) hf hp
    have := hzero e' (mem_incE.2 hinc') hne
    rw [hoth, ← ha, h1] at this
    exact one_ne_zero this
  have hwithout : numTreesWithout src tgt f = 0 := by
    have h := K_without hloop hmax hf
    rw [← ha, h1, sub_self, mul_zero] at h
    exact_mod_cast h
  have hthird : ∃ w, w ≠ src f ∧ w ≠ tgt f := by
    by_contra hno
    push_neg at hno
    have hV : ∀ w, w = src f ∨ w = tgt f := by
      intro w; by_cases h : w = src f
      · exact Or.inl h
      · exact Or.inr (hno w h)
    rcases hsize with h3 | h2
    · have : Fintype.card V ≤ 2 := by
        calc Fintype.card V = (univ : Finset V).card := rfl
          _ ≤ ({src f, tgt f} : Finset V).card := by
            apply Finset.card_le_card; intro w _; rcases hV w with h | h <;> simp [h]
          _ ≤ 2 := Finset.card_le_two
      omega
    · obtain ⟨e', he'⟩ : ∃ e', e' ≠ f := by
        by_contra hno'
        push_neg at hno'
        have : Fintype.card E ≤ 1 := Fintype.card_le_one_iff.2 (fun x y => (hno' x).trans (hno' y).symm)
        omega
      apply hpar e' he'
      rcases hV (src e') with hs | hs <;> rcases hV (tgt e') with ht | ht
      · exact absurd (hs.trans ht.symm) (hloop e')
      · exact Or.inl ⟨hs, ht⟩
      · exact Or.inr ⟨hs, ht⟩
      · exact absurd (hs.trans ht.symm) (hloop e')
  exact no_bridge_of_max src tgt hloop hmax (numTrees_pos_max src tgt hmax) hpar hthird hwithout

end Pinned

/-- **No bridge** (`m ≥ 2`, or at least three vertices): every edge of a maximiser is avoided by
some spanning tree. -/
theorem no_bridge (src tgt : E → V) (hloop : ∀ e, src e ≠ tgt e) (hmax : IsMaxTrees src tgt)
    (hsize : 3 ≤ Fintype.card V ∨ 2 ≤ Fintype.card E) (f : E) :
    0 < numTreesWithout src tgt f := by
  have hf : src f = src f ∨ tgt f = src f := Or.inl rfl
  have h := K_without hloop hmax hf
  have hlt := K_diag_lt_one hloop hmax hsize hf
  have hpos : (0 : ℝ) < numTrees src tgt := by exact_mod_cast numTrees_pos_max src tgt hmax
  have : (0 : ℝ) < numTreesWithout src tgt f := by rw [h]; exact mul_pos hpos (by linarith)
  exact_mod_cast this

end KStruct
