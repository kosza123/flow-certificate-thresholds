module

public import Wheatstone.Lattice

/-!
# Lemma 9.34 (the candidates `C_1` and `C_{-1}`)

Paper, Lemma 9.34: *Let `A` be Wheatstone-balanced and `0 < t < 1/2`. All currents of `C_1` are
admissible unless `t ∈ {ρ/R_xa, ρ/R_by}`, and all currents of `C_{-1}` are admissible unless
`t ∈ {ρ/R_xb, ρ/R_ay}`.*

The proof does not use balance, so the formal statements below do not assume it.  We also prove the
converse ("the currents vanish exactly for these `t`"), which the paper's proof shows.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Wheatstone

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The positive side current `(s t + ρ) / L` through a chain of resistance `r`, `L = r + s`. -/
theorem adm_pos_side {r s t ρ L : K} (hr : ChainRes r) (hs : ChainRes s) (hL : L = r + s)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    Adm r ((s * t + ρ) / L) := by
  have hs0 := hs.pos
  have hr0 := hr.pos
  have hLpos : 0 < L := by rw [hL]; linarith
  have hpos : 0 < (s * t + ρ) / L := div_pos (by positivity) hLpos
  rcases hr with hr | hr
  · apply adm_light hr
    apply not_isInt_of_pos_lt_one hpos
    rw [div_lt_one hLpos, hL, hr]; nlinarith
  · apply adm_of_pos_lt_half (Or.inr hr) hpos
    rw [div_lt_iff₀ hLpos, hL]; nlinarith

/-- The small side current `(r t - ρ) / L` through a chain of resistance `s`, `L = r + s`. -/
theorem adm_neg_side {r s t ρ L : K} (hr : ChainRes r) (hs : ChainRes s) (hL : L = r + s)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ht0 : 0 < t) (ht1 : t < 1 / 2) (hne : r * t ≠ ρ) :
    Adm s ((r * t - ρ) / L) := by
  have hs1 := hs.one_le
  have hr1 := hr.one_le
  have hLpos : 0 < L := by rw [hL]; linarith
  apply adm_of_bounds hs (div_ne_zero (sub_ne_zero.mpr hne) hLpos.ne')
  · rw [lt_div_iff₀ hLpos, hL]; nlinarith
  · rw [div_lt_iff₀ hLpos, hL]; nlinarith

namespace Piece

variable {P : Piece K}

/-- The bridge current `±1/T` of `C_{±1}` is admissible. -/
theorem adm_bridge_one_div_T (hv : P.Valid) : Adm P.Rab (1 / P.T) := by
  have hT := hv.T_pos
  rcases hv.2.2.1 with h | h
  · apply adm_light h
    apply not_isInt_of_pos_lt_one (by positivity)
    rw [div_lt_one hT]; linarith [hv.two_le_T]
  · apply adm_of_pos_lt_half (Or.inr h) (by positivity)
    rw [div_lt_iff₀ hT]; linarith [hv.four_le_T h]

theorem Ck_one (t : K) : P.Ck t 1 = P.J t P.ρ P.ρ := by simp [Ck]

theorem Ck_neg_one (t : K) : P.Ck t (-1) = P.J t (-P.ρ) (-P.ρ) := by simp [Ck]

theorem eq_div_iff_mul_eq' {t ρ R : K} (hR : 0 < R) : t = ρ / R ↔ R * t = ρ := by
  rw [eq_div_iff hR.ne', mul_comm]

/-- **Lemma 9.34, `C_1`.**  For `0 < t < 1/2`, all currents of `C_1` are admissible unless
`t ∈ {ρ/R_xa, ρ/R_by}`. -/
theorem lemma_9_34_C1 (hv : P.Valid) {t : K} (ht0 : 0 < t) (ht1 : t < 1 / 2)
    (h1 : t ≠ P.ρ / P.Rxa) (h2 : t ≠ P.ρ / P.Rby) : P.AllAdm (P.Ck t 1) := by
  obtain ⟨hxa, hxb, hab, hay, hby⟩ := id hv
  have hρ0 := hv.ρ_pos; have hρ1 := hv.ρ_lt_one
  rw [Ne, eq_div_iff_mul_eq' hxa.pos] at h1
  rw [Ne, eq_div_iff_mul_eq' hby.pos] at h2
  have hjab : (P.Ck t 1).jab = 1 / P.T := by rw [Ck_jab hv]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Ck_one]; exact adm_pos_side hxa hxb rfl hρ0 hρ1 ht0 ht1
  · rw [Ck_one]; exact adm_neg_side hxa hxb rfl hρ0 hρ1 ht0 ht1 h1
  · rw [hjab]; exact adm_bridge_one_div_T hv
  · rw [Ck_one]; exact adm_neg_side hby hay (add_comm _ _) hρ0 hρ1 ht0 ht1 h2
  · rw [Ck_one]; exact adm_pos_side hby hay (add_comm _ _) hρ0 hρ1 ht0 ht1

/-- **Lemma 9.34, `C_{-1}`.**  For `0 < t < 1/2`, all currents of `C_{-1}` are admissible unless
`t ∈ {ρ/R_xb, ρ/R_ay}`. -/
theorem lemma_9_34_Cm1 (hv : P.Valid) {t : K} (ht0 : 0 < t) (ht1 : t < 1 / 2)
    (h1 : t ≠ P.ρ / P.Rxb) (h2 : t ≠ P.ρ / P.Ray) : P.AllAdm (P.Ck t (-1)) := by
  obtain ⟨hxa, hxb, hab, hay, hby⟩ := id hv
  have hρ0 := hv.ρ_pos; have hρ1 := hv.ρ_lt_one
  rw [Ne, eq_div_iff_mul_eq' hxb.pos] at h1
  rw [Ne, eq_div_iff_mul_eq' hay.pos] at h2
  have hjab : (P.Ck t (-1)).jab = -(1 / P.T) := by rw [Ck_jab hv]; simp [neg_div]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Ck_neg_one]; simp only [J, ← sub_eq_add_neg]
    exact adm_neg_side hxb hxa (add_comm _ _) hρ0 hρ1 ht0 ht1 h1
  · rw [Ck_neg_one]; simp only [J, sub_neg_eq_add]
    exact adm_pos_side hxb hxa (add_comm _ _) hρ0 hρ1 ht0 ht1
  · rw [hjab]; exact (adm_bridge_one_div_T hv).neg
  · rw [Ck_neg_one]; simp only [J, sub_neg_eq_add]
    exact adm_pos_side hay hby rfl hρ0 hρ1 ht0 ht1
  · rw [Ck_neg_one]; simp only [J, ← sub_eq_add_neg]
    exact adm_neg_side hay hby rfl hρ0 hρ1 ht0 ht1 h2

theorem not_adm_zero {r : K} : ¬ Adm r 0 := by
  rintro (⟨-, h⟩ | ⟨-, h, -⟩)
  · exact h isInt_zero
  · simp at h

/-- Converse of Lemma 9.34 for `C_1`: the two exceptional values are really exceptional. -/
theorem lemma_9_34_C1_iff (hv : P.Valid) {t : K} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    P.AllAdm (P.Ck t 1) ↔ t ≠ P.ρ / P.Rxa ∧ t ≠ P.ρ / P.Rby := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => lemma_9_34_C1 hv ht0 ht1 h.1 h.2⟩
  · intro he
    rw [eq_div_iff_mul_eq' hv.1.pos] at he
    have h2 := h.2.1
    rw [Ck_one] at h2; simp only [J, he, sub_self, zero_div] at h2
    exact not_adm_zero h2
  · intro he
    rw [eq_div_iff_mul_eq' hv.2.2.2.2.pos] at he
    have h2 := h.2.2.2.1
    rw [Ck_one] at h2; simp only [J, he, sub_self, zero_div] at h2
    exact not_adm_zero h2

/-- Converse of Lemma 9.34 for `C_{-1}`. -/
theorem lemma_9_34_Cm1_iff (hv : P.Valid) {t : K} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    P.AllAdm (P.Ck t (-1)) ↔ t ≠ P.ρ / P.Rxb ∧ t ≠ P.ρ / P.Ray := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => lemma_9_34_Cm1 hv ht0 ht1 h.1 h.2⟩
  · intro he
    rw [eq_div_iff_mul_eq' hv.2.1.pos] at he
    have h2 := h.1
    rw [Ck_neg_one] at h2; simp only [J, he, ← sub_eq_add_neg, sub_self, zero_div] at h2
    exact not_adm_zero h2
  · intro he
    rw [eq_div_iff_mul_eq' hv.2.2.2.1.pos] at he
    have h2 := h.2.2.2.2
    rw [Ck_neg_one] at h2; simp only [J, he, ← sub_eq_add_neg, sub_self, zero_div] at h2
    exact not_adm_zero h2

end Piece

end Wheatstone
