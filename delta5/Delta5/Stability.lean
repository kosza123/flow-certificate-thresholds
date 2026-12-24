module

public import Delta5.Final
public import Delta5.StabReal
public import Delta5.Tmax

/- Module-system port for Palomar. See NOTICE for source and changes. -/
@[expose] public section


/-!
# Stability of `Δ ≤ 5`

Let `T(m) = Tmax m` be the largest number of spanning trees of a finite loopless multigraph with `m`
edges, and `τ(G) = numTrees`.

* `degree_le_five_of_poly` (core): if `8 T(m)² + 18 T(m) τ(G) - 27 τ(G)² < 0`, i.e.
  `τ(G) > (3 + √33)/9 · T(m)`, then every vertex of `G` has degree at most `5`;
* `degree_le_five_of_near` (S1): if `36 τ(G) ≥ 35 T(m)`, every vertex has degree at most `5`;
* `numTrees_lt_of_six_le_degree` (S2, sharp form): a vertex of degree `≥ 6` forces
  `τ(G) < (3 + √33)/9 · T(m) ≈ 0.971618 · T(m)`;
* `degree_le_five_of_maxTrees'`: the earlier theorem `degree_le_five_of_maxTrees` again, now as a
  special case of S1.

Credit: the lemma `T(m + 1) ≥ 3/2 · T(m)` and the stability statement (with the constants `35/36` and
`(3 + √33)/9`) come from Filip's work in a separate chat with GPT (OpenAI); the reconstruction of the
argument (moves summed before dividing, splits, contraction and deletion bounds) was sent by the
coordinating Claude session.  This file checks it.  The argument for all `d ≥ 6` at once (3-element splits plus the contraction bound,
`Delta5.StabReal`) is new here; the deletion bound turns out to be unnecessary.

Ingredients from the graph: for `d ≥ 6` edges at `v` with other ends `u_i`, `K = M⁻¹` for the pinned
Laplacian `M`, `g i j = K (u i) (u j)` and `ρ = T(m) / τ(G)`:
* moves:       `τ · (1 + (1 - g i i) g j j - 2 g i j + g i j²) = τ(G')` for a loopless `G'` with `m`
  edges, hence `≤ ρ` (when `u i = u j` the left side is `1 - g i i ≤ 1 ≤ ρ`);
* splits:      `τ · cut A = τ(G'')` for a loopless `G''` with `m` edges, hence `cut A ≤ ρ`;
* contraction: `τ · g i i = #trees through v–u_i ≤ τ(G / e) ≤ T(m - 1) ≤ 2/3 · T(m)`.
-/

open Matrix Finset Kenyon

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Delta5

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **Core of the stability theorem.** -/
theorem degree_le_five_of_poly (src tgt : E → V) (hloop : ∀ e, src e ≠ tgt e)
    (hpoly : 8 * (Tmax (Fintype.card E) : ℝ) ^ 2
      + 18 * (Tmax (Fintype.card E) : ℝ) * (numTrees src tgt : ℝ)
      - 27 * (numTrees src tgt : ℝ) ^ 2 < 0) (v : V) :
    (univ.filter fun e => src e = v ∨ tgt e = v).card ≤ 5 := by
  have hpos : 1 ≤ numTrees src tgt := by
    by_contra h0
    have h0 : numTrees src tgt = 0 := by omega
    rw [h0] at hpoly
    push_cast at hpoly
    nlinarith [sq_nonneg (Tmax (Fintype.card E) : ℝ)]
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
  -- `ρ = T(m) / τ(G)`
  set τ : ℝ := (numTrees src tgt : ℝ) with hτ
  set T : ℝ := (Tmax (Fintype.card E) : ℝ) with hT
  have hτpos : 0 < τ := by rw [hτ]; exact_mod_cast hpos
  have hTτ : τ ≤ T := by rw [hτ, hT]; exact_mod_cast le_Tmax src tgt hloop
  set ρ := T / τ with hρdef
  have hρ1 : 1 ≤ ρ := (one_le_div hτpos).2 hTτ
  have hρ : 8 * ρ ^ 2 + 18 * ρ - 27 < 0 := by
    have e : 8 * ρ ^ 2 + 18 * ρ - 27 = (8 * T ^ 2 + 18 * T * τ - 27 * τ ^ 2) / τ ^ 2 := by
      rw [hρdef]; field_simp
    rw [e]; exact div_neg_of_neg_of_pos hpoly (by positivity)
  have hbound : ∀ x : ℝ, M.det * x ≤ T → x ≤ ρ := by
    intro x hx
    rw [hρdef, le_div_iff₀ hτpos]
    rw [hdetM] at hx; linarith
  have hloopT : ∀ {V' : Type} [Fintype V'] (src' tgt' : E → V'), (∀ e, src' e ≠ tgt' e) →
      (numTrees src' tgt' : ℝ) ≤ T := by
    intro V' _ src' tgt' hl
    rw [hT]; exact_mod_cast le_Tmax src' tgt' hl
  -- moves
  have hmoveg : ∀ i j, i ≠ j → 1 + (1 - g i i) * g j j - 2 * g i j + (g i j) ^ 2 ≤ ρ := by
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
      have hle := hloopT src' tgt' hloop'
      have hdet' : (pinLap src' tgt' univ v).det = (numTrees src' tgt' : ℝ) :=
        det_pinLap_univ src' tgt' v
      rw [hsrc', htgt', hu, pinLap_move src tgt hloop v (hedinc i) (huv j), ← hM,
        det_move M hMu hMsym] at hdet'
      apply hbound
      simp only [hg]
      rw [hu, hdet']
      exact hle
  -- contraction: `3 g i i ≤ 2 ρ`
  have hm6 : 6 ≤ Fintype.card E := le_trans hd6 (Finset.card_le_univ I)
  have hT32 : 3 * (Tmax (Fintype.card E - 1) : ℝ) ≤ 2 * T := by
    have h := Tmax_succ (m := Fintype.card E - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card E)] at h
    rw [hT]; exact_mod_cast h
  have hcon : ∀ i, 3 * g i i ≤ 2 * ρ := by
    intro i
    set f := ed i with hf
    have hsplit := numTrees_split src tgt f
    have hwith : (numTreesWith src tgt f : ℝ) = M.det * g i i := by
      have h1 : (numTrees src tgt : ℝ) = numTreesWith src tgt f + numTreesWithout src tgt f := by
        exact_mod_cast hsplit
      have h2 := hdel i
      rw [← hf] at h2
      have h1' : M.det = numTreesWith src tgt f + numTreesWithout src tgt f := by
        rw [hdetM, hτ]; exact h1
      linarith
    have hcontr := numTreesWith_le_contract src tgt f (src f) (tgt f) (hloop f) (Or.inl ⟨rfl, rfl⟩)
    have hH := numTrees_le_Tmax_of_card_le (cmap src f (src f) (tgt f) (hloop f))
      (cmap tgt f (src f) (tgt f) (hloop f)) (k := Fintype.card E - 1)
      (by rw [card_subtype_ne])
    have h3 : (numTreesWith src tgt f : ℝ) ≤ Tmax (Fintype.card E - 1) := by
      exact_mod_cast hcontr.trans hH
    have h4 : M.det * (3 / 2 * g i i) ≤ T := by
      rw [hwith] at h3; nlinarith
    have := hbound _ h4
    linarith
  -- splits: `cut A ≤ ρ`
  have hsplitg : ∀ A : Finset (Fin d), cut g A ≤ ρ := by
    intro A
    set S := Aᶜ.map ⟨ed, hedinj⟩ with hS
    have hSinc : ∀ e ∈ S, src e = v ∨ tgt e = v := by
      intro e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 he
      exact hedinc i
    have hloopS := splitEnd_loopless hloop v S
    have hle := hloopT (splitEnd S src v) (splitEnd S tgt v) hloopS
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
    apply hbound
    unfold cut
    rw [hdetS]
    exact hle
  exact stab_real hd6 g hrowg ρ hρ1 hρ hmoveg hcon hsplitg

/-- **Stability, S1.** If `36 τ(G) ≥ 35 T(m)`, every vertex has degree at most `5`. -/
theorem degree_le_five_of_near (src tgt : E → V) (hloop : ∀ e, src e ≠ tgt e)
    (hnear : 35 * Tmax (Fintype.card E) ≤ 36 * numTrees src tgt) (v : V) :
    (univ.filter fun e => src e = v ∨ tgt e = v).card ≤ 5 := by
  by_contra hcon
  have hd : 6 ≤ (univ.filter fun e => src e = v ∨ tgt e = v).card := by omega
  have hm : 1 ≤ Fintype.card E := le_trans (by omega) (le_trans hd (Finset.card_le_univ _))
  have hT1 := one_le_Tmax hm
  have hτ1 : 1 ≤ numTrees src tgt := by omega
  have hnear' : 35 * (Tmax (Fintype.card E) : ℝ) ≤ 36 * (numTrees src tgt : ℝ) := by
    exact_mod_cast hnear
  have hτ1' : (1 : ℝ) ≤ numTrees src tgt := by exact_mod_cast hτ1
  have hT0 : (0 : ℝ) ≤ Tmax (Fintype.card E) := Nat.cast_nonneg _
  have hpoly : 8 * (Tmax (Fintype.card E) : ℝ) ^ 2
      + 18 * (Tmax (Fintype.card E) : ℝ) * (numTrees src tgt : ℝ)
      - 27 * (numTrees src tgt : ℝ) ^ 2 < 0 := by
    nlinarith [mul_le_mul hnear' hnear' (by positivity) (by positivity),
      mul_le_mul_of_nonneg_right hnear' (by positivity : (0 : ℝ) ≤ numTrees src tgt)]
  exact hcon (degree_le_five_of_poly src tgt hloop hpoly v)

theorem not_isSquare_33 : ¬ IsSquare 33 := by
  rintro ⟨r, hr⟩
  have : r ≤ 6 := by nlinarith
  interval_cases r <;> omega

/-- **Stability, S2 (sharp form).** A vertex of degree at least `6` forces
`τ(G) < (3 + √33)/9 · T(m)`. -/
theorem numTrees_lt_of_six_le_degree (src tgt : E → V) (hloop : ∀ e, src e ≠ tgt e) (v : V)
    (hdeg : 6 ≤ (univ.filter fun e => src e = v ∨ tgt e = v).card) :
    (numTrees src tgt : ℝ) < (3 + Real.sqrt 33) / 9 * Tmax (Fintype.card E) := by
  by_contra hcon
  have hle := le_of_not_gt hcon
  have hm : 1 ≤ Fintype.card E := le_trans (by omega) (le_trans hdeg (Finset.card_le_univ _))
  have hT1 : (1 : ℝ) ≤ Tmax (Fintype.card E) := by exact_mod_cast one_le_Tmax hm
  set T : ℝ := (Tmax (Fintype.card E) : ℝ) with hT
  set τ : ℝ := (numTrees src tgt : ℝ) with hτ
  set s := Real.sqrt 33 with hs
  have hs2 : s ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs3 : 3 < s := by nlinarith
  have hτ0 : 0 ≤ τ := Nat.cast_nonneg _
  -- `8 T + 9 τ ≤ 3 √33 τ`, hence `8 T² + 18 T τ - 27 τ² ≤ 0`
  have h1 : (3 + s) * T ≤ 9 * τ := by linarith
  have h2 : 8 * T + 9 * τ ≤ 3 * s * τ := by
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ s - 3)
    nlinarith
  have h3 : 8 * T ^ 2 + 18 * T * τ - 27 * τ ^ 2 ≤ 0 := by
    have h0 : 0 ≤ 8 * T + 9 * τ := by linarith
    have := mul_le_mul h2 h2 h0 (by positivity)
    nlinarith
  -- equality is impossible: `√33` is irrational
  have h4 : 8 * T ^ 2 + 18 * T * τ - 27 * τ ^ 2 ≠ 0 := by
    intro heq
    have hτpos : 0 < τ := by
      rcases hτ0.lt_or_eq with h | h
      · exact h
      · rw [← h] at heq; nlinarith
    have hirr : Irrational (Real.sqrt 33) := by
      have := irrational_sqrt_natCast_iff.2 not_isSquare_33
      simpa using this
    set x : ℝ := (8 * T + 9 * τ) / (3 * τ) with hx
    have hx0 : 0 ≤ x := by positivity
    have hx2 : x ^ 2 = 33 := by
      rw [hx, div_pow]
      field_simp
      nlinarith
    have hsx : Real.sqrt 33 = x := by rw [← hx2, Real.sqrt_sq hx0]
    apply hirr.ne_rat ((8 * (Tmax (Fintype.card E) : ℚ) + 9 * (numTrees src tgt : ℚ))
      / (3 * (numTrees src tgt : ℚ)))
    rw [hsx, hx, hT, hτ]
    push_cast
    rfl
  exact absurd (degree_le_five_of_poly src tgt hloop (lt_of_le_of_ne h3 h4) v) (by omega)

/-- A maximiser has `T(m)` spanning trees. -/
theorem Tmax_le_of_max (src tgt : E → V) (hmax : IsMaxTrees src tgt) :
    Tmax (Fintype.card E) ≤ numTrees src tgt := by
  classical
  obtain ⟨V', E', _, _, s, t, hE, hl, hTm⟩ := exists_Tmax (Fintype.card E)
  rw [← hTm]
  exact hmax V' E' s t hE hl

/-- The earlier theorem `degree_le_five_of_maxTrees` as a special case of S1. -/
theorem degree_le_five_of_maxTrees' (src tgt : E → V) (hloop : ∀ e, src e ≠ tgt e)
    (hmax : IsMaxTrees src tgt) (v : V) :
    (univ.filter fun e => src e = v ∨ tgt e = v).card ≤ 5 :=
  degree_le_five_of_near src tgt hloop (by have := Tmax_le_of_max src tgt hmax; omega) v

end Delta5
