module

public import Wheatstone.Cpm

/-!
# Theorem 9.35 (Wheatstone-balanced pieces), arithmetic core

Paper, Theorem 9.35: *Let `A` be a Wheatstone-balanced piece such that every piece of its five
chains has (R1). Then `A` has (R1). This includes the plain diamond.*

By Lemma 9.32 (assembly, not formalised) it suffices to find chain currents `J_e ∈ Adm(N_e)`
satisfying (K), (C), (O) for every `t` with `0 < |t| < 1/2`.  The paper's proof finds them among
the currents (J) at a point of the resonance lattice.  This file formalises exactly that
arithmetic statement (`theorem_9_35`), following the paper's case analysis:
`C_{±1}` (Lemma 9.34); otherwise the coincidence types (a)–(d), reduced to (a) and (c) by the
symmetries `x ↔ y` and `a ↔ b`; configuration E1; (a-i) `C_2`; (a-ii) E2 / `C_3`;
(c-i) `C_2`; (c-ii) `C_3`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Wheatstone

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Admissibility of a quotient -/

theorem adm_div {r N D : K} (hr : ChainRes r) (hD : 0 < D) (hN : N ≠ 0) (h1 : -D < 2 * N)
    (h2 : 2 * N < D) : Adm r (N / D) := by
  apply adm_of_bounds hr (div_ne_zero hN hD.ne')
  · rw [lt_div_iff₀ hD]; linarith
  · rw [div_lt_iff₀ hD]; linarith

theorem adm_div_light {r N D : K} (hr : r = 1) (hD : 0 < D) (hN : N ≠ 0) (h1 : -D < N)
    (h2 : N < D) : Adm r (N / D) := by
  apply adm_light hr
  apply not_isInt_of_ne_zero_abs_lt_one (div_ne_zero hN hD.ne')
  rw [abs_div, abs_of_pos hD, div_lt_one hD, abs_lt]; exact ⟨h1, h2⟩

namespace Piece

variable {P : Piece K}

/-! ### The bridge current and `T` -/

theorem IsPlainDiamond.ρ_eq (h : P.IsPlainDiamond) : P.ρ = 1 / 2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only [ρ, T, R', Lx, Ly, h1, h2, h3, h4, h5]; norm_num

/-- `T > 2` except for the plain diamond. -/
theorem Valid.two_lt_T (hv : P.Valid) (h : ¬ P.IsPlainDiamond) : 2 < P.T := by
  rcases hv.2.2.1 with hab | hab
  · have : ¬ (P.Rxa = 1 ∧ P.Rxb = 1 ∧ P.Ray = 1 ∧ P.Rby = 1) := by
      rintro ⟨h1, h2, h4, h5⟩; exact h ⟨h1, h2, hab, h4, h5⟩
    have := hv.one_lt_R' this
    unfold T; linarith
  · linarith [hv.four_le_T hab]

/-- `T > 4` for a heavy bridge, except in configuration E1. -/
theorem Valid.four_lt_T (hv : P.Valid) (hab : 3 ≤ P.Rab)
    (h : ¬ (P.Rxa = 1 ∧ P.Rxb = 1 ∧ P.Ray = 1 ∧ P.Rby = 1 ∧ P.Rab = 3)) : 4 < P.T := by
  by_cases hs : P.Rxa = 1 ∧ P.Rxb = 1 ∧ P.Ray = 1 ∧ P.Rby = 1
  · have h3 : P.Rab ≠ 3 := fun h3 => h ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, h3⟩
    have : 3 < P.Rab := lt_of_le_of_ne hab (Ne.symm h3)
    unfold T; linarith [hv.one_le_R']
  · have := hv.one_lt_R' hs
    unfold T; linarith

/-- The bridge current `2/T` of `C_2` is admissible (outside the plain diamond and E1). -/
theorem adm_bridge_two_div_T (hv : P.Valid) (hpd : ¬ P.IsPlainDiamond)
    (hE1 : ¬ (P.Rxa = 1 ∧ P.Rxb = 1 ∧ P.Ray = 1 ∧ P.Rby = 1 ∧ P.Rab = 3)) :
    Adm P.Rab (2 / P.T) := by
  have hT := hv.T_pos
  rcases hv.2.2.1 with h | h
  · exact adm_div_light h hT two_ne_zero (by linarith) (hv.two_lt_T hpd)
  · exact adm_div (Or.inr h) hT two_ne_zero (by linarith) (by linarith [hv.four_lt_T h hE1])

end Piece

open Piece

/-! ### Type (a): `R_xa = R_xb = θ`, `R_ay = R_by = θ'` -/

/-- The piece of type (a). -/
abbrev pA (θ θ' r : K) : Piece K := ⟨θ, θ, r, θ', θ'⟩

section TypeA

variable {θ θ' r t : K}

theorem pA_valid (hθ : ChainRes θ) (hθ' : ChainRes θ') (hr : ChainRes r) : (pA θ θ' r).Valid :=
  ⟨hθ, hθ, hr, hθ', hθ'⟩

theorem pA_balanced : (pA θ θ' r).Balanced := by simp [Balanced]

theorem pA_R' (hθ : 0 < θ) (hθ' : 0 < θ') : (pA θ θ' r).R' * (θ + θ') = 2 * θ * θ' := by
  simp only [R', Lx, Ly]
  field_simp
  ring

/-- With `t = ρ/θ`: `t (R_ab (θ + θ') + 2θθ') = 2θ'`. -/
theorem pA_key (hθ : ChainRes θ) (hθ' : ChainRes θ') (hr : ChainRes r)
    (ht : t * θ = (pA θ θ' r).ρ) : t * (r * (θ + θ') + 2 * θ * θ') = 2 * θ' := by
  have hv := pA_valid hθ hθ' hr
  have hθ0 := hθ.pos
  have hR := pA_R' (r := r) hθ0 hθ'.pos
  have hρT : (pA θ θ' r).ρ * (pA θ θ' r).T = (pA θ θ' r).R' := div_mul_cancel₀ _ hv.T_pos.ne'
  rw [← ht] at hρT
  have e1 : t * θ * (r + (pA θ θ' r).R') = (pA θ θ' r).R' := hρT
  have e2 : θ * (t * (r * (θ + θ') + 2 * θ * θ') - 2 * θ') = 0 := by
    linear_combination (θ + θ') * e1 - (t * θ - 1) * hR
  rcases mul_eq_zero.mp e2 with h | h
  · exact absurd h hθ0.ne'
  · linarith

/-- The side currents of `C_k` in type (a), with `t = ρ/θ`. -/
theorem pA_Ck (hθ : 0 < θ) (hθ' : 0 < θ') (ht : t * θ = (pA θ θ' r).ρ) (k : ℤ) :
    ((pA θ θ' r).Ck t k).jxa = (1 + k) * t / 2 ∧ ((pA θ θ' r).Ck t k).jxb = (1 - k) * t / 2 ∧
    ((pA θ θ' r).Ck t k).jay = (θ' - k * θ) * t / (2 * θ') ∧
    ((pA θ θ' r).Ck t k).jby = (θ' + k * θ) * t / (2 * θ') := by
  simp only [Ck]; rw [← ht]; simp only [J, Lx, Ly]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem pA_not_plainDiamond (ht1 : t < 1 / 2) (ht : t * θ = (pA θ θ' r).ρ) :
    ¬ (pA θ θ' r).IsPlainDiamond := by
  intro h
  have h1 := h.ρ_eq
  have : θ = 1 := h.1
  rw [h1, this] at ht; linarith

/-- (a-i): `θ' ≠ 2θ`, not E1: `C_2` is admissible. -/
theorem typeA_i (hθ : ChainRes θ) (hθ' : ChainRes θ') (hr : ChainRes r) (ht0 : 0 < t)
    (ht1 : t < 1 / 2) (ht : t * θ = (pA θ θ' r).ρ) (hne : θ' ≠ 2 * θ)
    (hE1 : ¬ (θ = 1 ∧ θ' = 1 ∧ r = 3)) : (pA θ θ' r).AllAdm ((pA θ θ' r).Ck t 2) := by
  have hv := pA_valid hθ hθ' hr
  have hθ0 := hθ.pos; have hθ'0 := hθ'.pos; have hθ1 := hθ.one_le; have hθ'1 := hθ'.one_le
  have hr1 := hr.one_le
  have hρ1 : t * θ < 1 := ht ▸ hv.ρ_lt_one
  have key := pA_key hθ hθ' hr ht
  obtain ⟨e1, e2, e4, e5⟩ := pA_Ck (r := r) hθ0 hθ'0 ht 2
  have e3 := Ck_jab hv t 2
  push_cast at e1 e2 e3 e4 e5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `J_xa = 3t/2`
    rw [e1]
    rcases hθ with h | h
    · exact adm_div_light h two_pos (by positivity) (by nlinarith) (by nlinarith)
    · exact adm_div (Or.inr h) two_pos (by positivity) (by nlinarith) (by nlinarith)
  · -- `J_xb = -t/2`
    rw [e2]
    exact adm_div hθ two_pos (by nlinarith) (by nlinarith) (by nlinarith)
  · -- `J_ab = 2/T`
    rw [e3]
    exact adm_bridge_two_div_T hv (pA_not_plainDiamond ht1 ht)
      (fun h => hE1 ⟨h.1, h.2.2.1, h.2.2.2.2⟩)
  · -- `J_ay = (θ' - 2θ) t / (2θ')`
    rw [e4]
    have hN : (θ' - 2 * θ) * t ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hne) ht0.ne'
    rcases hθ' with h | h
    · subst h
      exact adm_div_light rfl (by norm_num) hN (by nlinarith) (by nlinarith)
    · exact adm_div (Or.inr h) (by positivity) hN (by nlinarith) (by nlinarith)
  · -- `J_by = (θ' + 2θ) t / (2θ')`
    rw [e5]
    rcases hθ' with h | h
    · subst h
      apply adm_light rfl
      have hJ0 : 0 < (1 + 2 * θ) * t / (2 * 1) := by positivity
      apply not_isInt_of_pos_lt_two_ne_one hJ0
      · rw [div_lt_iff₀ (by norm_num)]; nlinarith
      · intro h1
        rw [div_eq_one_iff_eq (by norm_num)] at h1
        -- then `r (θ + 1) = 1`, impossible
        have : t * (r * (θ + 1) - 1) = 0 := by linear_combination key - h1
        rcases mul_eq_zero.mp this with h2 | h2
        · linarith
        · nlinarith
    · have hD : 0 < 2 * θ' := by positivity
      have hN : 0 < (θ' + 2 * θ) * t := by positivity
      apply adm_div (Or.inr h) hD hN.ne' (by linarith)
      rcases hθ with h' | h'
      · subst h'; nlinarith
      · nlinarith

/-- (a-ii) with a heavy bridge: `θ' = 2θ`, `R_ab ≥ 3`, `C_3` is admissible. -/
theorem typeA_ii_C3 (hθ : 3 ≤ θ) (hr : 3 ≤ r) (ht0 : 0 < t) (ht1 : t < 1 / 2)
    (ht : t * θ = (pA θ (2 * θ) r).ρ) :
    (pA θ (2 * θ) r).AllAdm ((pA θ (2 * θ) r).Ck t 3) := by
  have hθc : ChainRes θ := Or.inr hθ
  have hθ'c : ChainRes (2 * θ) := Or.inr (by linarith)
  have hrc : ChainRes r := Or.inr hr
  have hv := pA_valid hθc hθ'c hrc
  have hθ0 : 0 < θ := by linarith
  have hθ'0 : 0 < 2 * θ := by linarith
  have key := pA_key hθc hθ'c hrc ht
  have key' : t * (3 * r + 4 * θ) = 4 := by
    have : θ * (t * (3 * r + 4 * θ) - 4) = 0 := by linear_combination key
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have ht21 : 21 * t ≤ 4 := by nlinarith
  obtain ⟨e1, e2, e4, e5⟩ := pA_Ck (r := r) hθ0 hθ'0 ht 3
  have e3 := Ck_jab hv t 3
  push_cast at e1 e2 e3 e4 e5
  have hR := pA_R' (r := r) hθ0 hθ'0
  have hR' : 3 * (pA θ (2 * θ) r).R' = 4 * θ := by
    have : θ * (3 * (pA θ (2 * θ) r).R' - 4 * θ) = 0 := by linear_combination hR
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hT : 7 ≤ (pA θ (2 * θ) r).T := by
    show 7 ≤ r + (pA θ (2 * θ) r).R'
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]; exact adm_div hθc two_pos (by positivity) (by nlinarith) (by nlinarith)
  · rw [e2]
    exact adm_div hθc two_pos (mul_ne_zero (by norm_num) ht0.ne') (by nlinarith) (by nlinarith)
  · rw [e3]; exact adm_div hrc (by linarith) (by norm_num) (by linarith) (by linarith)
  · rw [e4]
    exact adm_div hθ'c (by positivity) (mul_ne_zero (by linarith) ht0.ne') (by nlinarith)
      (by nlinarith)
  · rw [e5]; exact adm_div hθ'c (by positivity) (by positivity) (by nlinarith) (by nlinarith)

/-- (a-ii) with a light bridge: `θ' = 2θ`, `R_ab = 1`, the lattice point E2
(`D = 4θ + 3`, `(A_x, A_y) = (2/D, -(8θ+4)/D)`, `d = 2`, `m = 0`) is good. -/
theorem typeA_ii_E2 (hθ : 3 ≤ θ) (ht0 : 0 < t) (ht1 : t < 1 / 2)
    (ht : t * θ = (pA θ (2 * θ) 1).ρ) :
    (pA θ (2 * θ) 1).Good t (2 / (4 * θ + 3)) (-(8 * θ + 4) / (4 * θ + 3)) := by
  have hθc : ChainRes θ := Or.inr hθ
  have hθ'c : ChainRes (2 * θ) := Or.inr (by linarith)
  have hrc : ChainRes (1 : K) := Or.inl rfl
  have hv := pA_valid hθc hθ'c hrc
  have hb : (pA θ (2 * θ) (1 : K)).Balanced := pA_balanced
  have hθ0 : 0 < θ := by linarith
  have hD : 0 < 4 * θ + 3 := by linarith
  have key := pA_key hθc hθ'c hrc ht
  have key' : t * (4 * θ + 3) = 4 := by
    have : θ * (t * (4 * θ + 3) - 4) = 0 := by linear_combination key
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have htD : t = 4 / (4 * θ + 3) := by rw [eq_div_iff hD.ne']; exact key'
  subst htD
  have hθD : 0 < θ * (4 * θ + 3) := by positivity
  have ejxa : ((pA θ (2 * θ) 1).J (4 / (4 * θ + 3)) (2 / (4 * θ + 3))
      (-(8 * θ + 4) / (4 * θ + 3))).jxa = (2 * θ + 1) / (θ * (4 * θ + 3)) := by
    simp only [J, Lx]; field_simp; ring
  have ejxb : ((pA θ (2 * θ) 1).J (4 / (4 * θ + 3)) (2 / (4 * θ + 3))
      (-(8 * θ + 4) / (4 * θ + 3))).jxb = (2 * θ - 1) / (θ * (4 * θ + 3)) := by
    simp only [J, Lx]; field_simp; ring
  have ejab : ((pA θ (2 * θ) 1).J (4 / (4 * θ + 3)) (2 / (4 * θ + 3))
      (-(8 * θ + 4) / (4 * θ + 3))).jab = -2 / (4 * θ + 3) := by
    simp only [J, Lx, Ly]; field_simp; ring
  have ejay : ((pA θ (2 * θ) 1).J (4 / (4 * θ + 3)) (2 / (4 * θ + 3))
      (-(8 * θ + 4) / (4 * θ + 3))).jay = (4 * θ + 1) / (θ * (4 * θ + 3)) := by
    simp only [J, Ly]; field_simp; ring
  have ejby : ((pA θ (2 * θ) 1).J (4 / (4 * θ + 3)) (2 / (4 * θ + 3))
      (-(8 * θ + 4) / (4 * θ + 3))).jby = -1 / (θ * (4 * θ + 3)) := by
    simp only [J, Ly]; field_simp; ring
  apply good_of_lattice hv hb
  · exact ⟨2, by push_cast; field_simp; ring⟩
  · rw [ejab]; exact ⟨0, by push_cast; field_simp; ring⟩
  · exact ⟨1, by simp only [w', Lx]; push_cast; field_simp; ring⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [ejxa]; exact adm_div hθc hθD (by positivity) (by nlinarith) (by nlinarith)
    · rw [ejxb]; exact adm_div hθc hθD (by nlinarith) (by nlinarith) (by nlinarith)
    · rw [ejab]; exact adm_div_light rfl hD (by norm_num) (by linarith) (by linarith)
    · rw [ejay]; exact adm_div hθ'c hθD (by positivity) (by nlinarith) (by nlinarith)
    · rw [ejby]; exact adm_div hθ'c hθD (by norm_num) (by nlinarith) (by nlinarith)

end TypeA

/-! ### Configuration E1: all four side chains light, `R_ab = 3` -/

/-- E1: `T = 4`, `ρ = 1/4`, `t = 1/4`; the lattice point `(3/4, -5/4)` (`d = 2`, `m = 0`). -/
theorem configE1 {t : K} (ht : t * 1 = (pA (1 : K) 1 3).ρ) :
    (pA (1 : K) 1 3).Good t (3 / 4) (-5 / 4) := by
  have hv : (pA (1 : K) 1 3).Valid := pA_valid (Or.inl rfl) (Or.inl rfl) (Or.inr le_rfl)
  have hb : (pA (1 : K) 1 3).Balanced := pA_balanced
  have hρ : (pA (1 : K) 1 3).ρ = 1 / 4 := by simp only [ρ, T, R', Lx, Ly]; norm_num
  rw [hρ, mul_one] at ht
  subst ht
  apply good_of_lattice hv hb
  · exact ⟨2, by norm_num⟩
  · exact ⟨0, by simp only [J, Lx, Ly]; norm_num⟩
  · exact ⟨1, by simp only [w', Lx]; norm_num⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- `J_xa = 1/2`, light
      apply adm_light rfl
      simp only [J, Lx]; norm_num
      exact not_isInt_of_pos_lt_one (by norm_num) (by norm_num)
    · -- `J_xb = -1/4`, light
      apply adm_light rfl
      simp only [J, Lx]; norm_num
      exact not_isInt_of_neg_gt_neg_one (by norm_num) (by norm_num)
    · -- `J_ab = -1/4`, heavy
      apply adm_heavy le_rfl
      · simp only [J, Lx, Ly]; norm_num
      · simp only [J, Lx, Ly]; norm_num [abs_of_neg]
    · -- `J_ay = 3/4`, light
      apply adm_light rfl
      simp only [J, Ly]; norm_num
      exact not_isInt_of_pos_lt_one (by norm_num) (by norm_num)
    · -- `J_by = -1/2`, light
      apply adm_light rfl
      simp only [J, Ly]; norm_num
      exact not_isInt_of_neg_gt_neg_one (by norm_num) (by norm_num)

section TypeA'

variable {θ θ' r t : K}

/-- **Type (a)**: `R_xa = R_xb = θ`, `R_ay = R_by = θ'`, `t = ρ/θ`. -/
theorem typeA (hθ : ChainRes θ) (hθ' : ChainRes θ') (hr : ChainRes r) (ht0 : 0 < t)
    (ht1 : t < 1 / 2) (ht : t * θ = (pA θ θ' r).ρ) : ∃ Ax Ay, (pA θ θ' r).Good t Ax Ay := by
  have hv := pA_valid hθ hθ' hr
  have hb : (pA θ θ' r).Balanced := pA_balanced
  by_cases hne : θ' = 2 * θ
  · subst hne
    have hθ3 : 3 ≤ θ := by
      rcases hθ with h | h
      · subst h; exact absurd (by norm_num) hθ'.ne_two
      · exact h
    rcases hr with h | h
    · subst h; exact ⟨_, _, typeA_ii_E2 hθ3 ht0 ht1 ht⟩
    · exact ⟨_, _, good_Ck hv hb (typeA_ii_C3 hθ3 h ht0 ht1 ht)⟩
  · by_cases hE1 : θ = 1 ∧ θ' = 1 ∧ r = 3
    · obtain ⟨h1, h2, h3⟩ := hE1
      subst h1 h2 h3
      exact ⟨_, _, configE1 ht⟩
    · exact ⟨_, _, good_Ck hv hb (typeA_i hθ hθ' hr ht0 ht1 ht hne hE1)⟩

end TypeA'

/-! ### Type (c): `R_xa = R_ay = θ`, `R_xb = R_by = θ'` -/

/-- The piece of type (c). -/
abbrev pC (θ θ' r : K) : Piece K := ⟨θ, θ', r, θ, θ'⟩

section TypeC

variable {θ θ' r t : K}

theorem pC_valid (hθ : ChainRes θ) (hθ' : ChainRes θ') (hr : ChainRes r) : (pC θ θ' r).Valid :=
  ⟨hθ, hθ', hr, hθ, hθ'⟩

theorem pC_balanced : (pC θ θ' r).Balanced := by simp [Balanced, mul_comm]

theorem pC_R' (hθ : 0 < θ) (hθ' : 0 < θ') : 2 * (pC θ θ' r).R' = θ + θ' := by
  simp only [R', Lx, Ly]
  field_simp
  ring

/-- With `t = ρ/θ` and `L = θ + θ'`: `t θ (2 R_ab + L) = L`. -/
theorem pC_key (hθ : ChainRes θ) (hθ' : ChainRes θ') (hr : ChainRes r)
    (ht : t * θ = (pC θ θ' r).ρ) : t * θ * (2 * r + (θ + θ')) = θ + θ' := by
  have hv := pC_valid hθ hθ' hr
  have hR := pC_R' (r := r) hθ.pos hθ'.pos
  have hρT : (pC θ θ' r).ρ * (pC θ θ' r).T = (pC θ θ' r).R' := div_mul_cancel₀ _ hv.T_pos.ne'
  rw [← ht] at hρT
  have e1 : t * θ * (r + (pC θ θ' r).R') = (pC θ θ' r).R' := hρT
  linear_combination 2 * e1 - (t * θ - 1) * hR

/-- The side currents of `C_k` in type (c), with `t = ρ/θ`. -/
theorem pC_Ck (hθ : 0 < θ) (hθ' : 0 < θ') (ht : t * θ = (pC θ θ' r).ρ) (k : ℤ) :
    ((pC θ θ' r).Ck t k).jxa = (θ' + k * θ) * t / (θ + θ') ∧
    ((pC θ θ' r).Ck t k).jxb = (1 - k) * θ * t / (θ + θ') ∧
    ((pC θ θ' r).Ck t k).jay = (θ' - k * θ) * t / (θ + θ') ∧
    ((pC θ θ' r).Ck t k).jby = (1 + k) * θ * t / (θ + θ') := by
  simp only [Ck]; rw [← ht]; simp only [J, Lx, Ly]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp

theorem pC_not_plainDiamond (ht1 : t < 1 / 2) (ht : t * θ = (pC θ θ' r).ρ) :
    ¬ (pC θ θ' r).IsPlainDiamond := by
  intro h
  have h1 := h.ρ_eq
  have : θ = 1 := h.1
  rw [h1, this] at ht; linarith

/-- (c-i): `θ' ≠ 2θ`, not E1: `C_2` is admissible. -/
theorem typeC_i (hθ : ChainRes θ) (hθ' : ChainRes θ') (hr : ChainRes r) (ht0 : 0 < t)
    (ht1 : t < 1 / 2) (ht : t * θ = (pC θ θ' r).ρ) (hne : θ' ≠ 2 * θ)
    (hE1 : ¬ (θ = 1 ∧ θ' = 1 ∧ r = 3)) : (pC θ θ' r).AllAdm ((pC θ θ' r).Ck t 2) := by
  have hv := pC_valid hθ hθ' hr
  have hθ0 := hθ.pos; have hθ'0 := hθ'.pos; have hθ1 := hθ.one_le; have hθ'1 := hθ'.one_le
  have hr1 := hr.one_le
  have hρ1 : t * θ < 1 := ht ▸ hv.ρ_lt_one
  have key := pC_key hθ hθ' hr ht
  have hL : 0 < θ + θ' := by linarith
  obtain ⟨e1, e2, e4, e5⟩ := pC_Ck (r := r) hθ0 hθ'0 ht 2
  have e3 := Ck_jab hv t 2
  push_cast at e1 e2 e3 e4 e5
  have h4θt : 4 * θ * t < θ + θ' := by
    rcases hθ with h | h
    · subst h; linarith
    · nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `J_xa = (θ' + 2θ) t / L`
    rw [e1]
    rcases hθ with h | h
    · subst h
      exact adm_div_light rfl hL (by positivity) (by nlinarith) (by nlinarith)
    · have k1 : 2 * (θ' + 2 * θ) < θ * (θ + θ' + 2) := by nlinarith
      have k2 : t * θ * (2 + (θ + θ')) ≤ θ + θ' := by nlinarith
      exact adm_div (Or.inr h) hL (by positivity) (by nlinarith)
        (by nlinarith [mul_lt_mul_of_pos_left k1 ht0])
  · -- `J_xb = -θ t / L`
    rw [e2]
    exact adm_div hθ' hL (mul_ne_zero (mul_ne_zero (by norm_num) hθ0.ne') ht0.ne')
      (by nlinarith) (by nlinarith)
  · -- `J_ab = 2/T`
    rw [e3]
    exact adm_bridge_two_div_T hv (pC_not_plainDiamond ht1 ht)
      (fun h => hE1 ⟨h.1, h.2.1, h.2.2.2.2⟩)
  · -- `J_ay = (θ' - 2θ) t / L`
    rw [e4]
    exact adm_div hθ hL (mul_ne_zero (sub_ne_zero.mpr hne) ht0.ne') (by nlinarith)
      (by nlinarith)
  · -- `J_by = 3 θ t / L`
    rw [e5]
    rcases hθ' with h | h
    · subst h
      exact adm_div_light rfl hL (by positivity) (by nlinarith)
        (by rcases hθ with h' | h' <;> [(subst h'; nlinarith); nlinarith])
    · apply adm_div (Or.inr h) hL (by positivity) (by nlinarith)
      rcases hθ with h' | h'
      · subst h'; nlinarith
      · nlinarith

/-- (c-ii): `θ' = 2θ`: `C_3` is admissible. -/
theorem typeC_ii (hθ : 3 ≤ θ) (hr : ChainRes r) (ht0 : 0 < t) (ht1 : t < 1 / 2)
    (ht : t * θ = (pC θ (2 * θ) r).ρ) :
    (pC θ (2 * θ) r).AllAdm ((pC θ (2 * θ) r).Ck t 3) := by
  have hθc : ChainRes θ := Or.inr hθ
  have hθ'c : ChainRes (2 * θ) := Or.inr (by linarith)
  have hv := pC_valid hθc hθ'c hr
  have hθ0 : 0 < θ := by linarith
  have hθ'0 : 0 < 2 * θ := by linarith
  have hr1 := hr.one_le
  have key := pC_key hθc hθ'c hr ht
  have key' : t * (2 * r + 3 * θ) = 3 := by
    have : θ * (t * (2 * r + 3 * θ) - 3) = 0 := by linear_combination key
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have ht11 : 11 * t ≤ 3 := by nlinarith
  have hL : 0 < θ + 2 * θ := by linarith
  obtain ⟨e1, e2, e4, e5⟩ := pC_Ck (r := r) hθ0 hθ'0 ht 3
  have e3 := Ck_jab hv t 3
  push_cast at e1 e2 e3 e4 e5
  have hR := pC_R' (r := r) hθ0 hθ'0
  have hT : (pC θ (2 * θ) r).T = r + (pC θ (2 * θ) r).R' := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]; exact adm_div hθc hL (by positivity) (by nlinarith) (by nlinarith)
  · rw [e2]
    exact adm_div hθ'c hL (mul_ne_zero (mul_ne_zero (by norm_num) hθ0.ne') ht0.ne')
      (by nlinarith) (by nlinarith)
  · rw [e3]
    rcases hr with h | h
    · subst h
      exact adm_div_light rfl (by linarith) (by norm_num) (by linarith) (by linarith)
    · exact adm_div (Or.inr h) (by linarith) (by norm_num) (by linarith) (by linarith)
  · rw [e4]
    exact adm_div hθc hL (mul_ne_zero (by linarith) ht0.ne') (by nlinarith) (by nlinarith)
  · rw [e5]; exact adm_div hθ'c hL (by positivity) (by nlinarith) (by nlinarith)

/-- **Type (c)**: `R_xa = R_ay = θ`, `R_xb = R_by = θ'`, `t = ρ/θ`. -/
theorem typeC (hθ : ChainRes θ) (hθ' : ChainRes θ') (hr : ChainRes r) (ht0 : 0 < t)
    (ht1 : t < 1 / 2) (ht : t * θ = (pC θ θ' r).ρ) : ∃ Ax Ay, (pC θ θ' r).Good t Ax Ay := by
  have hv := pC_valid hθ hθ' hr
  have hb : (pC θ θ' r).Balanced := pC_balanced
  by_cases hne : θ' = 2 * θ
  · subst hne
    have hθ3 : 3 ≤ θ := by
      rcases hθ with h | h
      · subst h; exact absurd (by norm_num) hθ'.ne_two
      · exact h
    exact ⟨_, _, good_Ck hv hb (typeC_ii hθ3 hr ht0 ht1 ht)⟩
  · by_cases hE1 : θ = 1 ∧ θ' = 1 ∧ r = 3
    · obtain ⟨h1, h2, h3⟩ := hE1
      subst h1 h2 h3
      exact ⟨_, _, configE1 ht⟩
    · exact ⟨_, _, good_Ck hv hb (typeC_i hθ hθ' hr ht0 ht1 ht hne hE1)⟩

end TypeC

/-! ### Theorem 9.35 -/

namespace Piece

/-- Type (a) for a general piece: `R_xb = R_xa`, `R_by = R_ay`, `t R_xa = ρ`. -/
theorem good_of_typeA (P : Piece K) (hv : P.Valid) {t : K} (ht0 : 0 < t) (ht1 : t < 1 / 2)
    (h1 : P.Rxb = P.Rxa) (h2 : P.Rby = P.Ray) (ht : t * P.Rxa = P.ρ) :
    ∃ Ax Ay : K, P.Good t Ax Ay := by
  obtain ⟨a, b, r, c, d⟩ := P
  obtain ⟨hxa, -, hab, hay, -⟩ := hv
  simp only at h1 h2 hxa hab hay ht
  subst h1 h2
  exact typeA hxa hay hab ht0 ht1 ht

/-- Type (c) for a general piece: `R_ay = R_xa`, `R_by = R_xb`, `t R_xa = ρ`. -/
theorem good_of_typeC (P : Piece K) (hv : P.Valid) {t : K} (ht0 : 0 < t) (ht1 : t < 1 / 2)
    (h1 : P.Ray = P.Rxa) (h2 : P.Rby = P.Rxb) (ht : t * P.Rxa = P.ρ) :
    ∃ Ax Ay : K, P.Good t Ax Ay := by
  obtain ⟨a, b, r, c, d⟩ := P
  obtain ⟨hxa, hxb, hab, -, -⟩ := hv
  simp only at h1 h2 hxa hxb hab ht
  subst h1 h2
  exact typeC hxa hxb hab ht0 ht1 ht

/-- **Theorem 9.35, arithmetic core, for `0 < t < 1/2`** (the case treated in the paper's proof).
For every valid Wheatstone-balanced piece (the plain diamond included) there are offsets
`A_x, A_y` such that the currents (J) satisfy (K), (C), (O) and are all admissible. -/
theorem theorem_9_35_pos (P : Piece K) (hv : P.Valid) (hb : P.Balanced) {t : K} (ht0 : 0 < t)
    (ht1 : t < 1 / 2) : ∃ Ax Ay : K, P.Good t Ax Ay := by
  -- `C_1` or `C_{-1}` (Lemma 9.34)
  by_cases hC1 : t ≠ P.ρ / P.Rxa ∧ t ≠ P.ρ / P.Rby
  · exact ⟨_, _, good_Ck hv hb (lemma_9_34_C1 hv ht0 ht1 hC1.1 hC1.2)⟩
  by_cases hCm1 : t ≠ P.ρ / P.Rxb ∧ t ≠ P.ρ / P.Ray
  · exact ⟨_, _, good_Ck hv hb (lemma_9_34_Cm1 hv ht0 ht1 hCm1.1 hCm1.2)⟩
  -- otherwise `θ = ρ/t ∈ {R_xa, R_by} ∩ {R_xb, R_ay}`
  simp only [not_and_or, not_not] at hC1 hCm1
  obtain ⟨hxa, hxb, hab, hay, hby⟩ := id hv
  rw [eq_div_iff_mul_eq' hxa.pos, eq_div_iff_mul_eq' hby.pos] at hC1
  rw [eq_div_iff_mul_eq' hxb.pos, eq_div_iff_mul_eq' hay.pos] at hCm1
  have cancel : ∀ {u v : K}, u * t = P.ρ → v * t = P.ρ → u = v := fun h1 h2 =>
    mul_right_cancel₀ ht0.ne' (h1.trans h2.symm)
  unfold Balanced at hb
  rcases hC1 with h1 | h1 <;> rcases hCm1 with h2 | h2
  · -- type (a): `R_xa = R_xb = θ`, hence `R_ay = R_by` by balance
    have e1 : P.Rxb = P.Rxa := (cancel h1 h2).symm
    have e2 : P.Rby = P.Ray := mul_left_cancel₀ hxa.pos.ne' (by rw [hb, e1])
    exact good_of_typeA P hv ht0 ht1 e1 e2 (by rw [mul_comm]; exact h1)
  · -- type (c): `R_xa = R_ay = θ`, hence `R_xb = R_by` by balance
    have e1 : P.Ray = P.Rxa := (cancel h1 h2).symm
    have e2 : P.Rby = P.Rxb := mul_left_cancel₀ hxa.pos.ne' (by rw [hb, e1, mul_comm])
    exact good_of_typeC P hv ht0 ht1 e1 e2 (by rw [mul_comm]; exact h1)
  · -- type (d): `R_xb = R_by = θ`, `R_xa = R_ay`; exchange the names of `a` and `b`
    have e1 : P.Rby = P.Rxb := cancel h1 h2
    have e2 : P.Ray = P.Rxa := mul_left_cancel₀ hxb.pos.ne' (by linear_combination -hb + P.Rxa * e1)
    obtain ⟨Ax, Ay, h⟩ := good_of_typeC P.swapAB hv.swapAB ht0 ht1 e1 e2
      (by rw [ρ_swapAB, mul_comm]; exact h2)
    exact ⟨_, _, good_swapAB h⟩
  · -- type (b): `R_ay = R_by = θ`, `R_xa = R_xb`; exchange the names of `x` and `y`
    have e1 : P.Rby = P.Ray := cancel h1 h2
    have e2 : P.Rxb = P.Rxa := mul_right_cancel₀ hay.pos.ne' (by rw [← hb, e1])
    obtain ⟨Ax, Ay, h⟩ := good_of_typeA P.swapXY hv.swapXY ht0 ht1 e1 e2
      (by rw [ρ_swapXY, mul_comm]; exact h2)
    exact ⟨_, _, good_swapXY h⟩

/-- **Theorem 9.35, arithmetic core.**  Let `A` be a piece whose five chain resistances are each
`1` or `≥ 3` and which is Wheatstone-balanced (the plain diamond included).  For every `t` with
`0 < |t| < 1/2` there are `A_x, A_y` such that the currents (J) satisfy (K), (C), (O) of
Lemma 9.32 and every current is admissible for its chain. -/
theorem theorem_9_35 (P : Piece K) (hv : P.Valid) (hb : P.Balanced) {t : K} (ht0 : 0 < |t|)
    (ht1 : |t| < 1 / 2) :
    ∃ Ax Ay : K, P.AllAdm (P.J t Ax Ay) ∧ CondK t (P.J t Ax Ay) ∧ P.CondC (P.J t Ax Ay) ∧
      P.CondO t (P.J t Ax Ay) := by
  rcases lt_trichotomy t 0 with h | h | h
  · rw [abs_of_neg h] at ht1
    obtain ⟨Ax, Ay, hg⟩ := theorem_9_35_pos P hv hb (t := -t) (by linarith) ht1
    exact ⟨-Ax, -Ay, good_neg hg⟩
  · simp [h] at ht0
  · rw [abs_of_pos h] at ht1
    exact theorem_9_35_pos P hv hb h ht1

/-- **Theorem 9.35, in the form needed by Lemma 9.32 (assembly).**  There are chain currents
`J_e ∈ Adm(N_e)` satisfying (K), (C) and (O). -/
theorem theorem_9_35_assembly (P : Piece K) (hv : P.Valid) (hb : P.Balanced) {t : K}
    (ht0 : 0 < |t|) (ht1 : |t| < 1 / 2) : ∃ c : Currents K, P.AssemblyHyp t c := by
  obtain ⟨Ax, Ay, h⟩ := theorem_9_35 P hv hb ht0 ht1
  exact ⟨_, h⟩

end Piece

end Wheatstone
