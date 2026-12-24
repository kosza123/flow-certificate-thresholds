module

public import KStruct.Gadget
public import KStruct.Numbers

/- Module-system port for Palomar. See NOTICE for source and changes. -/
@[expose] public section


/-!
# (U2) `T(5) = 8` and (U3) `T(4, 5) = 8`

* `pinLap_entry` : for a loopless multigraph and vertices `u, w ≠ r`, the pinned Laplacian has
  `deg u` on the diagonal and `−mult u w` off it;
* `deg_eq_sum_mult`, `sum_deg` : `deg u = ∑_w mult u w`, `∑_v deg v = 2 m`;
* `numTrees_le_choose` : `τ ≤ C(m, n − 1)` (a spanning tree has `n − 1` edges);
* `numTrees_three`, `numTrees_four` : `τ` as a `2 × 2`, resp. `3 × 3`, determinant in the
  multiplicities (pin one vertex);
* `numTrees_le_eight_of_five` : every loopless multigraph with five edges has at most `8` spanning
  trees.  `n ≤ 2` or `n ≥ 5`: `C(5, n − 1) ≤ 5`; `n = 3`: `ab + bc + ca ≤ 8` when `a + b + c = 5`;
  `n = 4`: the `3 × 3` determinant is at most `8` on the 252 multiplicity vectors with sum `5`
  (checked by `decide +kernel`; the real maximum on the simplex is about `9.25`, so integrality
  is needed);
* `Tmax_five : Tmax 5 = 8`, `Tnm_four_five : Tnm 4 5 = 8` (`K₄ − e` attains it);
* sharpness: `8 τ = 7 T(5)` for the triangle `(3,1,1)` and for `C₄` with a doubled edge, and
  `8 τ = 7 T(4, 5)` for the latter (equality case of `eight_tau_le_seven`).

Credits: `T(5) = 8` and the sharpness examples — Filip Majchrzak's work with GPT (OpenAI);
formalisation (a different route for `n = 3, 4`: determinant formulas and a finite check) — Claude
sessions.
-/

open Matrix Finset Kenyon Delta5

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace KStruct

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Number of edges joining `u` and `w`. -/
def mult (src tgt : E → V) (u w : V) : ℕ :=
  (univ.filter fun e => (src e = u ∧ tgt e = w) ∨ (src e = w ∧ tgt e = u)).card

/-- Degree (with multiplicity). -/
def deg (src tgt : E → V) (u : V) : ℕ := (incE src tgt u).card

theorem mult_comm (src tgt : E → V) (u w : V) : mult src tgt u w = mult src tgt w u := by
  unfold mult; congr 1; ext e; simp [or_comm]

theorem mult_self {src tgt : E → V} (hloop : ∀ e, src e ≠ tgt e) (u : V) : mult src tgt u u = 0 := by
  unfold mult
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro e - (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact hloop e (h1.trans h2.symm)

/-- Entries of the pinned Laplacian away from the pinned vertex. -/
theorem pinLap_entry {src tgt : E → V} (hloop : ∀ e, src e ≠ tgt e) (r : V) {u w : V}
    (hu : u ≠ r) (hw : w ≠ r) :
    pinLap src tgt univ r u w = if u = w then (deg src tgt u : ℝ) else -(mult src tgt u w : ℝ) := by
  simp only [pinLap, redMat, Matrix.add_apply, one_smul, Matrix.sum_apply, vecMulVec_apply,
    incR_eq_ev]
  by_cases huw : u = w
  · subst huw
    rw [if_pos rfl, Matrix.diagonal_apply_eq]
    simp only [Finset.mem_singleton, hu, if_false, zero_add]
    unfold deg incE
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro e _
    simp only [ev, hu, if_false]
    have := hloop e
    by_cases h1 : u = tgt e <;> by_cases h2 : u = src e
    · exact absurd (h2.symm.trans h1) this
    · simp [h1, h2, Ne.symm h2, this, Ne.symm this]
    · simp [h1, h2, this, Ne.symm this]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  · rw [if_neg huw, Matrix.diagonal_apply_ne _ huw, zero_add]
    unfold mult
    rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro e _
    simp only [ev, hu, hw, if_false]
    have := hloop e
    by_cases h1 : src e = u <;> by_cases h2 : tgt e = w <;> by_cases h3 : src e = w <;>
      by_cases h4 : tgt e = u <;> simp_all [eq_comm]

/-- `deg u = ∑_w mult u w`. -/
theorem deg_eq_sum_mult {src tgt : E → V} (hloop : ∀ e, src e ≠ tgt e) (u : V) :
    deg src tgt u = ∑ w, mult src tgt u w := by
  unfold deg mult incE
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have key : ∀ w, ((src e = u ∧ tgt e = w) ∨ (src e = w ∧ tgt e = u))
      ↔ ((src e = u ∨ tgt e = u) ∧ w = other src tgt u e) := by
    intro w
    unfold other
    by_cases hs : src e = u
    · simp only [hs, if_true, true_or, true_and]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact h.symm
        · exact absurd (hs.trans h2.symm) (hloop e)
      · intro h; exact Or.inl h.symm
    · simp only [hs, if_false, false_and, false_or]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1.symm⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2.symm, h1⟩
  simp_rw [key]
  by_cases hP : src e = u ∨ tgt e = u
  · simp [hP]
  · simp [hP]

/-- Handshake: `∑_v deg v = 2 m`. -/
theorem sum_deg {src tgt : E → V} (hloop : ∀ e, src e ≠ tgt e) :
    ∑ v, deg src tgt v = 2 * Fintype.card E := by
  unfold deg incE
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have h2 : ∀ e : E, (∑ v : V, if src e = v ∨ tgt e = v then 1 else 0) = 2 := by
    intro e
    rw [← Finset.card_filter]
    have : (univ.filter fun v => src e = v ∨ tgt e = v) = {src e, tgt e} := by
      ext v; simp [eq_comm]
    rw [this, Finset.card_pair (hloop e)]
  simp only [h2, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- A spanning tree has `n − 1` edges: `τ ≤ C(m, n − 1)`. -/
theorem numTrees_le_choose (src tgt : E → V) :
    numTrees src tgt ≤ (Fintype.card E).choose (Fintype.card V - 1) := by
  classical
  unfold numTrees
  calc _ ≤ ((univ : Finset E).powersetCard (Fintype.card V - 1)).card := by
        apply Finset.card_le_card
        intro T hT
        rw [Finset.mem_filter] at hT
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, by have := hT.2.1; omega⟩
    _ = _ := by rw [Finset.card_powersetCard, Finset.card_univ]

theorem pinLap_row_pin (src tgt : E → V) (r x : V) :
    pinLap src tgt univ r r x = if x = r then 1 else 0 := by
  rw [(pinLap_isSymm src tgt univ r).apply x r, pinLap_apply_pin]

/-- `τ` of a multigraph on three vertices, pinned at `σ 0`. -/
theorem numTrees_three {src tgt : E → V} (hloop : ∀ e, src e ≠ tgt e) (σ : Fin 3 ≃ V) :
    (numTrees src tgt : ℝ)
      = (deg src tgt (σ 1) : ℝ) * deg src tgt (σ 2) - (mult src tgt (σ 1) (σ 2) : ℝ) ^ 2 := by
  rw [← det_pinLap_univ src tgt (σ 0), ← Matrix.det_submatrix_equiv_self σ,
    Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have h0 : ∀ j : Fin 2, (pinLap src tgt univ (σ 0)).submatrix σ σ 0 j.succ = 0 := by
    intro j
    simp only [Matrix.submatrix_apply, pinLap_row_pin]
    rw [if_neg (fun h => Fin.succ_ne_zero j (σ.injective h))]
  simp only [h0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Matrix.submatrix_apply,
    pinLap_row_pin, if_pos rfl, Fin.val_zero, pow_zero, one_mul, Matrix.det_fin_two]
  have hne : ∀ i : Fin 2, σ i.succ ≠ σ 0 := fun i h => Fin.succ_ne_zero i (σ.injective h)
  simp only [Matrix.submatrix_apply, Function.comp_apply, Fin.succAbove_zero]
  rw [pinLap_entry hloop _ (hne 0) (hne 0), pinLap_entry hloop _ (hne 1) (hne 1),
    pinLap_entry hloop _ (hne 0) (hne 1), pinLap_entry hloop _ (hne 1) (hne 0)]
  have h01 : σ (0 : Fin 2).succ ≠ σ (1 : Fin 2).succ := fun h => by
    have := σ.injective h; exact absurd this (by decide)
  simp only [if_pos rfl, if_neg h01, if_neg (Ne.symm h01), mult_comm src tgt (σ (1 : Fin 2).succ)]
  have e1 : (0 : Fin 2).succ = 1 := rfl
  have e2 : (1 : Fin 2).succ = 2 := rfl
  rw [e1, e2]
  simp only [ite_true, if_true]
  ring

/-- `τ` of a multigraph on four vertices, pinned at `σ 0`. -/
theorem numTrees_four {src tgt : E → V} (hloop : ∀ e, src e ≠ tgt e) (σ : Fin 4 ≃ V) :
    (numTrees src tgt : ℝ)
      = Matrix.det !![(deg src tgt (σ 1) : ℝ), -(mult src tgt (σ 1) (σ 2) : ℝ),
            -(mult src tgt (σ 1) (σ 3) : ℝ);
          -(mult src tgt (σ 1) (σ 2) : ℝ), (deg src tgt (σ 2) : ℝ), -(mult src tgt (σ 2) (σ 3) : ℝ);
          -(mult src tgt (σ 1) (σ 3) : ℝ), -(mult src tgt (σ 2) (σ 3) : ℝ), (deg src tgt (σ 3) : ℝ)] := by
  rw [← det_pinLap_univ src tgt (σ 0), ← Matrix.det_submatrix_equiv_self σ,
    Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have h0 : ∀ j : Fin 3, (pinLap src tgt univ (σ 0)).submatrix σ σ 0 j.succ = 0 := by
    intro j
    simp only [Matrix.submatrix_apply, pinLap_row_pin]
    rw [if_neg (fun h => Fin.succ_ne_zero j (σ.injective h))]
  simp only [h0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Matrix.submatrix_apply,
    pinLap_row_pin, if_pos rfl, Fin.val_zero, pow_zero, one_mul, ite_true, if_true]
  congr 1
  have hne : ∀ i : Fin 3, σ i.succ ≠ σ 0 := fun i h => Fin.succ_ne_zero i (σ.injective h)
  ext i j
  simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
  rw [pinLap_entry hloop _ (hne i) (hne j)]
  fin_cases i <;> fin_cases j <;>
    simp [σ.injective.eq_iff, mult_comm src tgt (σ 2) (σ 1), mult_comm src tgt (σ 3) (σ 1),
      mult_comm src tgt (σ 3) (σ 2)]

/-- The finite check behind `n = 4` (252 multiplicity vectors). -/
theorem four_le_aux : ∀ a ≤ 5, ∀ b ≤ 5 - a, ∀ c ≤ 5 - a - b, ∀ p ≤ 5 - a - b - c,
    ∀ q ≤ 5 - a - b - c - p,
    (p + a + b) * (q + a + c) * ((5 - a - b - c - p - q) + b + c) ≤ 8 + 2 * a * b * c
      + (p + a + b) * c ^ 2 + (q + a + c) * b ^ 2 + ((5 - a - b - c - p - q) + b + c) * a ^ 2 := by
  decide +kernel

/-- **Five edges, at most eight spanning trees.** -/
theorem numTrees_le_eight_of_five (src tgt : E → V) (hloop : ∀ e, src e ≠ tgt e)
    (h5 : Fintype.card E = 5) : numTrees src tgt ≤ 8 := by
  classical
  have hch := numTrees_le_choose src tgt
  rw [h5] at hch
  have hsum := sum_deg hloop (src := src) (tgt := tgt)
  rw [h5] at hsum
  by_cases h3 : Fintype.card V = 3
  · set σ : Fin 3 ≃ V := (Fintype.equivFinOfCardEq h3).symm
    have hτ := numTrees_three hloop σ
    have hdeg : ∀ i, deg src tgt (σ i) = ∑ j : Fin 3, mult src tgt (σ i) (σ j) := by
      intro i; rw [deg_eq_sum_mult hloop, ← Equiv.sum_comp σ]
    have hs : ∑ v, deg src tgt v = ∑ i : Fin 3, deg src tgt (σ i) := (Equiv.sum_comp σ _).symm
    rw [hs] at hsum
    have d0 := hdeg 0; have d1 := hdeg 1; have d2 := hdeg 2
    simp only [Fin.sum_univ_three, mult_self hloop, mult_comm src tgt (σ 1) (σ 0),
      mult_comm src tgt (σ 2) (σ 0), mult_comm src tgt (σ 2) (σ 1), zero_add, add_zero]
      at d0 d1 d2 hsum
    rw [d1, d2] at hτ
    set x := mult src tgt (σ 0) (σ 1)
    set y := mult src tgt (σ 0) (σ 2)
    set z := mult src tgt (σ 1) (σ 2)
    rw [d0, d1, d2] at hsum
    have hxyz : x + y + z = 5 := by omega
    have hnat : (numTrees src tgt : ℝ) = (x * y + x * z + y * z : ℕ) := by
      rw [hτ]; push_cast; ring
    have hb : x * y + x * z + y * z ≤ 8 := by
      have : (x + y + z) ^ 2 = 25 := by rw [hxyz]; norm_num
      nlinarith [sq_nonneg ((x : ℤ) - y), sq_nonneg ((x : ℤ) - z), sq_nonneg ((y : ℤ) - z)]
    have : numTrees src tgt = x * y + x * z + y * z := by exact_mod_cast hnat
    omega
  by_cases h4 : Fintype.card V = 4
  · set σ : Fin 4 ≃ V := (Fintype.equivFinOfCardEq h4).symm
    have hτ := numTrees_four hloop σ
    have hdeg : ∀ i, deg src tgt (σ i) = ∑ j : Fin 4, mult src tgt (σ i) (σ j) := by
      intro i; rw [deg_eq_sum_mult hloop, ← Equiv.sum_comp σ]
    have hs : ∑ v, deg src tgt v = ∑ i : Fin 4, deg src tgt (σ i) := (Equiv.sum_comp σ _).symm
    rw [hs] at hsum
    have d0 := hdeg 0; have d1 := hdeg 1; have d2 := hdeg 2; have d3 := hdeg 3
    simp only [Fin.sum_univ_four, mult_self hloop, mult_comm src tgt (σ 1) (σ 0),
      mult_comm src tgt (σ 2) (σ 0), mult_comm src tgt (σ 3) (σ 0), mult_comm src tgt (σ 2) (σ 1),
      mult_comm src tgt (σ 3) (σ 1), mult_comm src tgt (σ 3) (σ 2), zero_add, add_zero]
      at d0 d1 d2 d3 hsum
    rw [d0, d1, d2, d3] at hsum
    rw [d1, d2, d3, Matrix.det_fin_three] at hτ
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.head_fin_const] at hτ
    simp only [Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ] at hτ
    set p := mult src tgt (σ 0) (σ 1)
    set q := mult src tgt (σ 0) (σ 2)
    set r := mult src tgt (σ 0) (σ 3)
    set a := mult src tgt (σ 1) (σ 2)
    set b := mult src tgt (σ 1) (σ 3)
    set c := mult src tgt (σ 2) (σ 3)
    have hs5 : a + b + c + p + q + r = 5 := by omega
    have hr : r = 5 - a - b - c - p - q := by omega
    have haux := four_le_aux a (by omega) b (by omega) c (by omega) p (by omega) q (by omega)
    rw [← hr] at haux
    have hreal : ((p + a + b) * (q + a + c) * (r + b + c) : ℕ) ≤ ((8 + 2 * a * b * c
        + (p + a + b) * c ^ 2 + (q + a + c) * b ^ 2 + (r + b + c) * a ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast haux
    push_cast at hreal
    have hτ8 : (numTrees src tgt : ℝ) ≤ 8 := by rw [hτ]; push_cast; nlinarith [hreal]
    exact_mod_cast hτ8
  -- other numbers of vertices: `C(5, n − 1) ≤ 5`
  have : (5 : ℕ).choose (Fintype.card V - 1) ≤ 5 := by
    rcases Nat.lt_or_ge (Fintype.card V - 1) 6 with h | h
    · have : Fintype.card V - 1 ≠ 2 := by omega
      have : Fintype.card V - 1 ≠ 3 := by omega
      interval_cases (Fintype.card V - 1) <;> simp_all [Nat.choose]
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; omega
  omega

/-- **`T(5) = 8`.** -/
theorem Tmax_five : Tmax 5 = 8 := by
  apply le_antisymm
  · refine csSup_le (treeCounts_nonempty 5) ?_
    rintro n ⟨V', E', _, _, s, t, hE, hl, rfl⟩
    classical
    exact numTrees_le_eight_of_five s t hl hE
  · have h := le_Tmax Numbers.tri221Src Numbers.tri221Tgt (by decide)
    rw [Numbers.numTrees_tri221, Fintype.card_fin] at h
    exact h

/-- **`T(4, 5) = 8`.** -/
theorem Tnm_four_five : Tnm 4 5 = 8 := by
  apply le_antisymm
  · refine csSup_le ⟨_, Fin 4, Fin 5, inferInstance, inferInstance, Numbers.c4dblSrc,
      Numbers.c4dblTgt, rfl, rfl, by decide, rfl⟩ ?_
    rintro n ⟨V', E', _, _, s, t, -, hE, hl, rfl⟩
    classical
    exact numTrees_le_eight_of_five s t hl hE
  · -- `K₄ − e` (missing edge `0–3`)
    let s : Fin 5 → Fin 4 := ![0, 0, 1, 1, 2]
    let t : Fin 5 → Fin 4 := ![1, 2, 2, 3, 3]
    have hl : ∀ e, s e ≠ t e := by decide
    have hτ := numTrees_four hl (Equiv.refl _)
    have hd1 : deg s t 1 = 3 := by decide
    have hd2 : deg s t 2 = 3 := by decide
    have hd3 : deg s t 3 = 2 := by decide
    have hm12 : mult s t 1 2 = 1 := by decide
    have hm13 : mult s t 1 3 = 1 := by decide
    have hm23 : mult s t 2 3 = 1 := by decide
    simp only [Equiv.refl_apply, hd1, hd2, hd3, hm12, hm13, hm23, Matrix.det_fin_three] at hτ
    simp at hτ
    norm_num at hτ
    have h8 : numTrees s t = 8 := by exact_mod_cast hτ
    have h := le_Tnm s t hl
    rw [h8] at h
    simpa using h

/-- Sharpness of the `7/8` bounds. -/
theorem sharp_tri311 : 8 * numTrees Numbers.tri311Src Numbers.tri311Tgt = 7 * Tmax 5 := by
  rw [Numbers.numTrees_tri311, Tmax_five]

theorem sharp_c4dbl : 8 * numTrees Numbers.c4dblSrc Numbers.c4dblTgt = 7 * Tmax 5 ∧
    8 * numTrees Numbers.c4dblSrc Numbers.c4dblTgt = 7 * Tnm 4 5 := by
  rw [Numbers.numTrees_c4dbl, Tmax_five, Tnm_four_five]; decide

end KStruct
