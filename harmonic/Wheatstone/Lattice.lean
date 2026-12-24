module

public import Wheatstone.Piece

/-!
# Lemma 9.33 (resonance lattice)

Paper, Lemma 9.33: *Let `A` be Wheatstone-balanced, `t ∈ ℝ`, and define the currents by (J).
Then (K) holds for all `A_x, A_y`. Condition (C) holds if and only if `A_x - A_y ∈ ℤ` and
`A_x + R_ab J_ab ∈ ℤ`; conditions (C) and (O) hold if and only if, in addition, `w'(A_x - A_y) ∈ ℤ`.
[...] they are the pairs `(A_x, A_x - d)` with `d ∈ ℤ`, `w'd ∈ ℤ` and `A_x = ρ(m + R_ab d / L_y)`,
`m ∈ ℤ`. For `d = 0` and `m = k` we obtain the candidate
`C_k : A_x = A_y = kρ, J_ab = k/T, A_x + R_ab J_ab = k`.*

The claim that these pairs form a lattice of rank 2 (which uses that the resistances are rational)
is not formalised; the parametrisation by `(d, m)` is.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Wheatstone

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace Piece

variable {P : Piece K}

/-- By balance, `w = R_xb / L_x = R_by / L_y`. -/
theorem Valid.w_eq (hv : P.Valid) (hb : P.Balanced) : P.Rxb / P.Lx = P.Rby / P.Ly := by
  rw [div_eq_div_iff hv.lx_pos.ne' hv.ly_pos.ne']
  unfold Lx Ly; unfold Balanced at hb; linear_combination -hb

/-- By balance, `w' = R_xa / L_x = R_ay / L_y`. -/
theorem Valid.w'_eq (hv : P.Valid) (hb : P.Balanced) : P.Rxa / P.Lx = P.Ray / P.Ly := by
  rw [div_eq_div_iff hv.lx_pos.ne' hv.ly_pos.ne']
  unfold Lx Ly; unfold Balanced at hb; linear_combination hb

/-- `R_A = w w' (L_x + L_y)` for a balanced piece (as stated in the paper). -/
theorem Valid.RA_eq (hv : P.Valid) (hb : P.Balanced) : P.RA = P.w * P.w' * (P.Lx + P.Ly) := by
  have h1 := hv.w_eq hb; have h2 := hv.w'_eq hb
  have hx := hv.lx_pos.ne'; have hy := hv.ly_pos.ne'
  unfold RA w w'
  have e1 : P.Rxa * P.Rxb / P.Lx = P.Rxb / P.Lx * (P.Rxa / P.Lx) * P.Lx := by field_simp
  have e2 : P.Ray * P.Rby / P.Ly = P.Rby / P.Ly * (P.Ray / P.Ly) * P.Ly := by field_simp
  rw [e1, e2, ← h1, ← h2]; ring

/-- Lemma 9.33, first claim: (K) holds for all `A_x, A_y`. -/
theorem lattice_condK (hv : P.Valid) (hb : P.Balanced) (t Ax Ay : K) :
    CondK t (P.J t Ax Ay) := by
  have hx := hv.lx_pos.ne'
  have hw := hv.w_eq hb; have hw' := hv.w'_eq hb
  refine ⟨?_, ?_, ?_⟩
  · simp only [J]; rw [← add_div, div_eq_iff hx]; unfold Lx; ring
  · simp only [J]; linear_combination t * hw
  · simp only [J]; linear_combination t * hw'

theorem J_first_cycle (hv : P.Valid) (t Ax Ay : K) :
    P.Rxa * (P.J t Ax Ay).jxa + P.Rab * (P.J t Ax Ay).jab - P.Rxb * (P.J t Ax Ay).jxb
      = Ax + P.Rab * (P.J t Ax Ay).jab := by
  have hx := hv.lx_pos.ne'
  have e : P.Rxa * ((P.Rxb * t + Ax) / P.Lx) - P.Rxb * ((P.Rxa * t - Ax) / P.Lx) = Ax := by
    field_simp; unfold Lx; ring
  simp only [J]; linear_combination e

theorem J_second_cycle (hv : P.Valid) (t Ax Ay : K) :
    P.Rab * (P.J t Ax Ay).jab + P.Rby * (P.J t Ax Ay).jby - P.Ray * (P.J t Ax Ay).jay
      = P.Rab * (P.J t Ax Ay).jab + Ay := by
  have hy := hv.ly_pos.ne'
  have e : P.Rby * ((P.Ray * t + Ay) / P.Ly) - P.Ray * ((P.Rby * t - Ay) / P.Ly) = Ay := by
    field_simp; unfold Ly; ring
  simp only [J]; linear_combination e

theorem J_port (hv : P.Valid) (hb : P.Balanced) (t Ax Ay : K) :
    P.Rxa * (P.J t Ax Ay).jxa + P.Ray * (P.J t Ax Ay).jay - P.RA * t = P.w' * (Ax - Ay) := by
  have hw' := hv.w'_eq hb
  simp only [J, RA, w']; linear_combination Ay * hw'

/-- Text before Lemma 9.33: "For `A_x = A_y = 0` these are the real currents of the flow `t` from
`x` to `y`": they satisfy Kirchhoff's current law (K), Kirchhoff's voltage law on the two cycles
`x a b` and `a y b` (no integer offsets), the bridge carries no current, and the port drop is
`R_A t`.  (That this makes `R_A` the effective resistance uses uniqueness of electrical flows,
which is not formalised.) -/
theorem real_flow (hv : P.Valid) (hb : P.Balanced) (t : K) :
    CondK t (P.J t 0 0) ∧ (P.J t 0 0).jab = 0 ∧
      P.Rxa * (P.J t 0 0).jxa + P.Rab * (P.J t 0 0).jab - P.Rxb * (P.J t 0 0).jxb = 0 ∧
      P.Rab * (P.J t 0 0).jab + P.Rby * (P.J t 0 0).jby - P.Ray * (P.J t 0 0).jay = 0 ∧
      P.Rxa * (P.J t 0 0).jxa + P.Ray * (P.J t 0 0).jay = P.RA * t := by
  have hab : (P.J t 0 0).jab = 0 := by simp [J]
  refine ⟨lattice_condK hv hb t 0 0, hab, ?_, ?_, ?_⟩
  · rw [J_first_cycle hv, hab]; ring
  · rw [J_second_cycle hv, hab]; ring
  · linear_combination J_port hv hb t 0 0

/-- Lemma 9.33: (C) holds iff `A_x - A_y ∈ ℤ` and `A_x + R_ab J_ab ∈ ℤ`. -/
theorem lattice_condC_iff (hv : P.Valid) (t Ax Ay : K) :
    P.CondC (P.J t Ax Ay) ↔ IsInt (Ax - Ay) ∧ IsInt (Ax + P.Rab * (P.J t Ax Ay).jab) := by
  unfold CondC
  rw [J_first_cycle hv, J_second_cycle hv]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(h1.sub h2).of_eq (by ring), h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, (h2.sub h1).of_eq (by ring)⟩

/-- Lemma 9.33: (C) and (O) hold iff, in addition, `w'(A_x - A_y) ∈ ℤ`. -/
theorem lattice_condC_condO_iff (hv : P.Valid) (hb : P.Balanced) (t Ax Ay : K) :
    P.CondC (P.J t Ax Ay) ∧ P.CondO t (P.J t Ax Ay) ↔
      IsInt (Ax - Ay) ∧ IsInt (Ax + P.Rab * (P.J t Ax Ay).jab) ∧ IsInt (P.w' * (Ax - Ay)) := by
  rw [lattice_condC_iff hv]
  unfold CondO
  rw [J_port hv hb]
  tauto

/-- The identity behind the parametrisation: `A_x + R_ab J_ab = A_x / ρ - R_ab d / L_y`
with `d = A_x - A_y`, written without division by `ρ`. -/
theorem offset_identity (hv : P.Valid) (t Ax Ay : K) :
    P.ρ * (Ax + P.Rab * (P.J t Ax Ay).jab + P.Rab * (Ax - Ay) / P.Ly) = Ax := by
  have hx := hv.lx_pos.ne'; have hy := hv.ly_pos.ne'
  have hxy : P.Lx + P.Ly ≠ 0 := by linarith [hv.lx_pos, hv.ly_pos]
  have hR := hv.R'_pos.ne'; have hT := hv.T_pos.ne'
  have h1 : 1 / P.Lx + 1 / P.Ly = 1 / P.R' := by
    unfold R'; field_simp; ring
  have h2 : P.ρ * (1 + P.Rab / P.R') = 1 := by
    unfold ρ; field_simp; unfold T; ring
  simp only [J]
  linear_combination (P.ρ * P.Rab * Ax) * h1 + Ax * h2

/-- Lemma 9.33: the pairs satisfying (C) and (O) are exactly the pairs `(A_x, A_x - d)` with
`d ∈ ℤ`, `w'd ∈ ℤ` and `A_x = ρ(m + R_ab d / L_y)`, `m ∈ ℤ`. -/
theorem lattice_param (hv : P.Valid) (hb : P.Balanced) (t Ax Ay : K) :
    P.CondC (P.J t Ax Ay) ∧ P.CondO t (P.J t Ax Ay) ↔
      ∃ d m : ℤ, IsInt (P.w' * d) ∧ Ax = P.ρ * (m + P.Rab * d / P.Ly) ∧ Ay = Ax - d := by
  rw [lattice_condC_condO_iff hv hb]
  have key := offset_identity hv t Ax Ay
  constructor
  · rintro ⟨⟨d, hd⟩, ⟨m, hm⟩, hw⟩
    refine ⟨d, m, hw.of_eq (by rw [hd]), ?_, by linear_combination -hd⟩
    rw [hm, hd] at key; exact key.symm
  · rintro ⟨d, m, hw, hAx, hAy⟩
    have hd : Ax - Ay = d := by rw [hAy]; ring
    refine ⟨⟨d, hd⟩, ⟨m, ?_⟩, hw.of_eq (by rw [hd])⟩
    have hρ := hv.ρ_pos.ne'
    rw [hd] at key
    have := key.trans hAx
    have := mul_left_cancel₀ hρ this
    linear_combination this

/-- Lemma 9.33, the candidate `C_k`: `J_ab = k / T`. -/
theorem Ck_jab (hv : P.Valid) (t : K) (k : ℤ) : (P.Ck t k).jab = k / P.T := by
  have hx := hv.lx_pos.ne'; have hy := hv.ly_pos.ne'
  have hxy : P.Lx + P.Ly ≠ 0 := by linarith [hv.lx_pos, hv.ly_pos]
  have hT := hv.T_pos.ne'
  simp only [Ck, J, ρ, R']
  field_simp
  ring

/-- Lemma 9.33, the candidate `C_k`: `A_x + R_ab J_ab = k`. -/
theorem Ck_offset (hv : P.Valid) (t : K) (k : ℤ) : k * P.ρ + P.Rab * (P.Ck t k).jab = k := by
  rw [Ck_jab hv]
  have hT := hv.T_pos.ne'
  unfold ρ; field_simp; unfold T; ring

/-- Lemma 9.33: `C_k` satisfies (K), (C) and (O). -/
theorem Ck_condK_condC_condO (hv : P.Valid) (hb : P.Balanced) (t : K) (k : ℤ) :
    CondK t (P.Ck t k) ∧ P.CondC (P.Ck t k) ∧ P.CondO t (P.Ck t k) := by
  refine ⟨lattice_condK hv hb _ _ _, (lattice_condC_condO_iff hv hb _ _ _).mpr ?_⟩
  refine ⟨⟨0, by simp⟩, ⟨k, Ck_offset hv t k⟩, ⟨0, by simp⟩⟩

/-- A lattice point with admissible currents is a good offset. -/
theorem good_of_lattice (hv : P.Valid) (hb : P.Balanced) {t Ax Ay : K}
    (h1 : IsInt (Ax - Ay)) (h2 : IsInt (Ax + P.Rab * (P.J t Ax Ay).jab))
    (h3 : IsInt (P.w' * (Ax - Ay))) (hA : P.AllAdm (P.J t Ax Ay)) : P.Good t Ax Ay :=
  ⟨hA, lattice_condK hv hb _ _ _, (lattice_condC_condO_iff hv hb _ _ _).mpr ⟨h1, h2, h3⟩⟩

/-- If the currents of `C_k` are admissible, `C_k` is a good offset. -/
theorem good_Ck (hv : P.Valid) (hb : P.Balanced) {t : K} {k : ℤ} (hA : P.AllAdm (P.Ck t k)) :
    P.Good t (k * P.ρ) (k * P.ρ) :=
  ⟨hA, Ck_condK_condC_condO hv hb t k⟩

end Piece

end Wheatstone
