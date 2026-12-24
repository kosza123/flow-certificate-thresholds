module

public import Wheatstone.Balanced

/-!
# The Wheatstone formula for an arbitrary piece, and the unit current

Paper, §9.8–9.9.  For the resistances `R_e` of the five chains of a piece (an element
`P : Piece K` of the existing file `Piece.lean`) we define

* the closed Wheatstone (Kirchhoff) formula `P.Reff = P.Num / P.Den` for the effective resistance
  of the weighted `K_4 - xy` between `x` and `y`, where (with `L_x = R_xa + R_xb`, `L_y = R_ay + R_by`)
  `Den = L_x L_y + R_ab (L_x + L_y)` and
  `Num = R_xa R_xb L_y + R_ay R_by L_x + R_ab (R_xa + R_ay)(R_xb + R_by)`;
* the unit current `P.W` from `x` to `y` (closed formulas obtained from Kirchhoff's laws).

We prove that `P.W` satisfies Kirchhoff's current law with source `1`, Kirchhoff's voltage law on
the two cycles `xabx`, `abya`, and has port drop `P.Reff`; that it is the *only* such current
(`W_unique`), so `P.Reff` is indeed the effective resistance; that `P.Reff = P.RA` for balanced
pieces; that `P.Reff ≥ 1` when all `R_e ≥ 1` (the paper uses Rayleigh monotonicity here); and the
bounds `0 < w_xa, w_xb, w_ay, w_by < 1`, `|w_ab| < 1`, `w_ab ≠ 0 ↔ unbalanced` used in the (R1) half
of Lemma 9.26.

Finally `assembly_exists`: for every valid piece and every `0 < |t| < 1/2` there are admissible
chain currents satisfying (K), (C) and (O) of Lemma 9.32 with `R_A = Reff`
(balanced: Theorem 9.35; unbalanced: `J_e = t w_e`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Wheatstone

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Currents scaled by `t`. -/
def Currents.smul (t : K) (c : Currents K) : Currents K :=
  ⟨t * c.jxa, t * c.jxb, t * c.jab, t * c.jay, t * c.jby⟩

namespace Piece

variable (P : Piece K)

/-- All five resistances are positive. -/
def Pos : Prop := 0 < P.Rxa ∧ 0 < P.Rxb ∧ 0 < P.Rab ∧ 0 < P.Ray ∧ 0 < P.Rby

/-- All five resistances are at least `1`. -/
def OneLe : Prop := 1 ≤ P.Rxa ∧ 1 ≤ P.Rxb ∧ 1 ≤ P.Rab ∧ 1 ≤ P.Ray ∧ 1 ≤ P.Rby

/-- Denominator of the Wheatstone formula: `L_x L_y + R_ab (L_x + L_y)`. -/
def Den : K := P.Lx * P.Ly + P.Rab * (P.Lx + P.Ly)

/-- Numerator of the Wheatstone formula:
`R_xa R_xb L_y + R_ay R_by L_x + R_ab (R_xa + R_ay)(R_xb + R_by)`. -/
def Num : K :=
  P.Rxa * P.Rxb * P.Ly + P.Ray * P.Rby * P.Lx + P.Rab * (P.Rxa + P.Ray) * (P.Rxb + P.Rby)

/-- The effective resistance between `x` and `y` of `K_4 - xy` with resistances
`R_xa, R_xb, R_ab, R_ay, R_by` (Wheatstone formula). -/
def Reff : K := P.Num / P.Den

/-- The unit current from `x` to `y` (closed formulas from Kirchhoff's laws). -/
def W : Currents K where
  jxa := (P.Rxb * P.Ly + P.Rab * (P.Rxb + P.Rby)) / P.Den
  jxb := (P.Rxa * P.Ly + P.Rab * (P.Rxa + P.Ray)) / P.Den
  jab := (P.Rxb * P.Ray - P.Rxa * P.Rby) / P.Den
  jay := (P.Rby * P.Lx + P.Rab * (P.Rxb + P.Rby)) / P.Den
  jby := (P.Ray * P.Lx + P.Rab * (P.Rxa + P.Ray)) / P.Den

/-- Condition (O) of Lemma 9.32 with `R_A` the effective resistance `Reff`. -/
def CondOeff (t : K) (c : Currents K) : Prop :=
  IsInt (P.Rxa * c.jxa + P.Ray * c.jay - P.Reff * t)

variable {P}

theorem OneLe.pos (h : P.OneLe) : P.Pos := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem Valid.oneLe (hv : P.Valid) : P.OneLe :=
  ⟨hv.1.one_le, hv.2.1.one_le, hv.2.2.1.one_le, hv.2.2.2.1.one_le, hv.2.2.2.2.one_le⟩

theorem Valid.pos (hv : P.Valid) : P.Pos := hv.oneLe.pos

theorem Pos.den_pos (h : P.Pos) : 0 < P.Den := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold Den Lx Ly
  have := mul_pos (add_pos h1 h2) (add_pos h4 h5)
  have := mul_pos h3 (add_pos (add_pos h1 h2) (add_pos h4 h5))
  linarith

theorem Pos.den_ne (h : P.Pos) : P.Den ≠ 0 := h.den_pos.ne'

theorem Pos.lx_pos (h : P.Pos) : 0 < P.Lx := add_pos h.1 h.2.1

theorem Pos.ly_pos (h : P.Pos) : 0 < P.Ly := add_pos h.2.2.2.1 h.2.2.2.2

/-! ### The Wheatstone formula -/

/-- For a Wheatstone-balanced piece the Wheatstone formula reduces to the paper's closed formula
`R_A = R_xa R_xb / L_x + R_ay R_by / L_y`.  The key identity is
`Num · L_x L_y - (R_xa R_xb L_y + R_ay R_by L_x) · Den = R_ab (R_xa R_by - R_xb R_ay)^2`. -/
theorem Pos.reff_eq_RA (h : P.Pos) (hb : P.Balanced) : P.Reff = P.RA := by
  unfold Reff RA
  rw [div_add_div _ _ h.lx_pos.ne' h.ly_pos.ne', div_eq_div_iff h.den_ne
    (mul_ne_zero h.lx_pos.ne' h.ly_pos.ne')]
  unfold Balanced at hb
  unfold Num Den Lx Ly
  linear_combination (P.Rab * (P.Rxa * P.Rby - P.Rxb * P.Ray)) * hb

theorem Pos.reff_pos (h : P.Pos) : 0 < P.Reff := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hD := Pos.den_pos ⟨h1, h2, h3, h4, h5⟩
  unfold Reff
  apply div_pos _ hD
  unfold Num Lx Ly
  have := mul_pos (mul_pos h1 h2) (add_pos h4 h5)
  have := mul_pos (mul_pos h4 h5) (add_pos h1 h2)
  have := mul_pos (mul_pos h3 (add_pos h1 h4)) (add_pos h2 h5)
  linarith

/-- `R(A) ≥ 1` when all five chain resistances are `≥ 1` (the paper: Rayleigh monotonicity; here
directly from the closed formula). -/
theorem OneLe.one_le_reff (h : P.OneLe) : 1 ≤ P.Reff := by
  have hD := h.pos.den_pos
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold Reff
  rw [le_div_iff₀ hD, one_mul]
  have e1 : 0 ≤ 2 * P.Rxa * P.Rxb - P.Rxa - P.Rxb := by nlinarith
  have e2 : 0 ≤ 2 * P.Ray * P.Rby - P.Ray - P.Rby := by nlinarith
  have e3 : 0 ≤ (P.Rxa + P.Ray - 1) * (P.Rxb + P.Rby - 1) - 1 := by nlinarith
  have key : P.Num - P.Den = (P.Ray + P.Rby) * (2 * P.Rxa * P.Rxb - P.Rxa - P.Rxb) / 2 +
      (P.Rxa + P.Rxb) * (2 * P.Ray * P.Rby - P.Ray - P.Rby) / 2 +
      P.Rab * ((P.Rxa + P.Ray - 1) * (P.Rxb + P.Rby - 1) - 1) := by
    unfold Num Den Lx Ly; ring
  have f1 := mul_nonneg (by linarith : (0 : K) ≤ P.Ray + P.Rby) e1
  have f2 := mul_nonneg (by linarith : (0 : K) ≤ P.Rxa + P.Rxb) e2
  have f3 := mul_nonneg (by linarith : (0 : K) ≤ P.Rab) e3
  linarith

/-- The Wheatstone formula is monotone: `Reff ≥ 1` for valid pieces. -/
theorem Valid.one_le_reff (hv : P.Valid) : 1 ≤ P.Reff := hv.oneLe.one_le_reff

/-! ### The unit current -/

/-- Kirchhoff's current law at `x`, `a`, `b` with unit source at `x`. -/
theorem Pos.W_condK (h : P.Pos) : CondK 1 P.W := by
  have hD := h.den_ne
  refine ⟨?_, ?_, ?_⟩ <;> simp only [W] <;> field_simp <;> simp only [Den, Lx, Ly] <;> ring

/-- Kirchhoff's voltage law on the cycle `x a b x`. -/
theorem Pos.W_cycle1 (h : P.Pos) : P.Rxa * P.W.jxa + P.Rab * P.W.jab - P.Rxb * P.W.jxb = 0 := by
  have hD := h.den_ne
  simp only [W]; field_simp; simp only [Den, Lx, Ly]; ring

/-- Kirchhoff's voltage law on the cycle `a b y a`. -/
theorem Pos.W_cycle2 (h : P.Pos) : P.Rab * P.W.jab + P.Rby * P.W.jby - P.Ray * P.W.jay = 0 := by
  have hD := h.den_ne
  simp only [W]; field_simp; simp only [Den, Lx, Ly]; ring

/-- The port drop of the unit current is `Reff`. -/
theorem Pos.W_port (h : P.Pos) : P.Rxa * P.W.jxa + P.Ray * P.W.jay = P.Reff := by
  have hD := h.den_ne
  simp only [W, Reff]; field_simp; simp only [Num, Lx, Ly]; ring

/-- Uniqueness: any currents satisfying Kirchhoff's current law with unit source and Kirchhoff's
voltage law on both cycles equal `P.W`.  Hence `Reff` is the effective resistance. -/
theorem Pos.W_unique (h : P.Pos) (c : Currents K) (hK : CondK 1 c)
    (h1 : P.Rxa * c.jxa + P.Rab * c.jab - P.Rxb * c.jxb = 0)
    (h2 : P.Rab * c.jab + P.Rby * c.jby - P.Ray * c.jay = 0) : c = P.W := by
  have hD := h.den_ne
  obtain ⟨k1, k2, k3⟩ := hK
  have exa : c.jxa * P.Den = P.Rxb * P.Ly + P.Rab * (P.Rxb + P.Rby) := by
    unfold Den Lx Ly
    linear_combination (P.Rab + P.Ray + P.Rby) * h1 - P.Rab * h2 +
      (P.Rxb * (P.Rab + P.Ray + P.Rby) + P.Rab * P.Rby) * k1 +
      (P.Rab * P.Ray) * k2 - (P.Rab * P.Rby) * k3
  have exab : c.jab * P.Den = P.Rxb * P.Ray - P.Rxa * P.Rby := by
    unfold Den Lx Ly
    linear_combination (P.Ray + P.Rby) * h1 + (P.Rxa + P.Rxb) * h2 +
      (P.Rxb * (P.Ray + P.Rby) - P.Rby * (P.Rxa + P.Rxb)) * k1 -
      (P.Ray * (P.Rxa + P.Rxb)) * k2 + (P.Rby * (P.Rxa + P.Rxb)) * k3
  have hxa : c.jxa = P.W.jxa := by
    simp only [W]; rw [eq_div_iff hD]; exact exa
  have hab : c.jab = P.W.jab := by
    simp only [W]; rw [eq_div_iff hD]; exact exab
  obtain ⟨w1, w2, w3⟩ := h.W_condK
  cases c
  simp only at k1 k2 k3 hxa hab ⊢
  rw [Currents.mk.injEq]
  refine ⟨hxa, by linarith, hab, by linarith, by linarith⟩

/-- Kirchhoff's current law at `y`: `w_ay + w_by = 1`. -/
theorem Pos.W_port_y (h : P.Pos) : P.W.jay + P.W.jby = 1 := by
  obtain ⟨k1, k2, k3⟩ := h.W_condK; linarith

theorem Pos.W_jxa_pos (h : P.Pos) : 0 < P.W.jxa := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hD := Pos.den_pos ⟨h1, h2, h3, h4, h5⟩
  simp only [W]; apply div_pos _ hD; unfold Ly; positivity

theorem Pos.W_jxb_pos (h : P.Pos) : 0 < P.W.jxb := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hD := Pos.den_pos ⟨h1, h2, h3, h4, h5⟩
  simp only [W]; apply div_pos _ hD; unfold Ly; positivity

theorem Pos.W_jay_pos (h : P.Pos) : 0 < P.W.jay := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hD := Pos.den_pos ⟨h1, h2, h3, h4, h5⟩
  simp only [W]; apply div_pos _ hD; unfold Lx; positivity

theorem Pos.W_jby_pos (h : P.Pos) : 0 < P.W.jby := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hD := Pos.den_pos ⟨h1, h2, h3, h4, h5⟩
  simp only [W]; apply div_pos _ hD; unfold Lx; positivity

theorem Pos.W_jxa_lt_one (h : P.Pos) : P.W.jxa < 1 := by
  obtain ⟨k1, -, -⟩ := h.W_condK; linarith [h.W_jxb_pos]

theorem Pos.W_jxb_lt_one (h : P.Pos) : P.W.jxb < 1 := by
  obtain ⟨k1, -, -⟩ := h.W_condK; linarith [h.W_jxa_pos]

theorem Pos.W_jay_lt_one (h : P.Pos) : P.W.jay < 1 := by
  linarith [h.W_port_y, h.W_jby_pos]

theorem Pos.W_jby_lt_one (h : P.Pos) : P.W.jby < 1 := by
  linarith [h.W_port_y, h.W_jay_pos]

theorem Pos.abs_W_jab_lt_one (h : P.Pos) : |P.W.jab| < 1 := by
  obtain ⟨-, k2, -⟩ := h.W_condK
  have := h.W_jxa_pos; have := h.W_jxa_lt_one; have := h.W_jay_pos; have := h.W_jay_lt_one
  rw [abs_lt]; constructor <;> linarith

/-- The bridge carries no unit current exactly for balanced pieces. -/
theorem Pos.W_jab_eq_zero_iff (h : P.Pos) : P.W.jab = 0 ↔ P.Balanced := by
  simp only [W, Balanced, div_eq_zero_iff, h.den_ne, or_false]
  constructor <;> intro e <;> linarith

theorem Pos.W_jab_ne_zero (h : P.Pos) (hu : ¬ P.Balanced) : P.W.jab ≠ 0 :=
  fun e => hu (h.W_jab_eq_zero_iff.mp e)

/-! ### The scaled unit current `J_e = t w_e` -/

theorem condK_smul {c : Currents K} (hc : CondK 1 c) (t : K) : CondK t (c.smul t) := by
  obtain ⟨k1, k2, k3⟩ := hc
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Currents.smul]
  · rw [← mul_add, k1, mul_one]
  · rw [k2]; ring
  · rw [← mul_add, k3]

theorem Pos.W_smul_condC (h : P.Pos) (t : K) : P.CondC (P.W.smul t) := by
  refine ⟨isInt_zero.of_eq ?_, isInt_zero.of_eq ?_⟩ <;> simp only [Currents.smul]
  · linear_combination (-t) * h.W_cycle1
  · linear_combination (-t) * h.W_cycle2

theorem Pos.W_smul_condOeff (h : P.Pos) (t : K) : P.CondOeff t (P.W.smul t) := by
  refine isInt_zero.of_eq ?_
  simp only [Currents.smul]
  linear_combination (-t) * h.W_port

/-- A current `t w` with `0 < |w| < 1` and `0 < |t| < 1/2` is admissible for every chain. -/
theorem adm_mul {r t w : K} (hr : ChainRes r) (ht0 : 0 < |t|) (ht1 : |t| < 1 / 2) (hw0 : w ≠ 0)
    (hw1 : |w| < 1) : Adm r (t * w) := by
  apply adm_of_abs_lt_half hr (mul_ne_zero (abs_pos.mp ht0) hw0)
  rw [abs_mul]
  have : |t| * |w| ≤ |t| * 1 := mul_le_mul_of_nonneg_left hw1.le (abs_nonneg t)
  linarith

theorem abs_lt_one_of_pos_lt_one {w : K} (h0 : 0 < w) (h1 : w < 1) : |w| < 1 := by
  rw [abs_of_pos h0]; exact h1

/-- Lemma 9.26 (unbalanced nesting), (R1) half, arithmetic form: for an unbalanced valid piece and
`0 < |t| < 1/2`, the currents `J_e = t w_e` are admissible and satisfy (K), (C), (O) with
`R_A = Reff`. -/
theorem lemma_9_26_R1 (hv : P.Valid) (hu : ¬ P.Balanced) {t : K} (ht0 : 0 < |t|)
    (ht1 : |t| < 1 / 2) :
    P.AllAdm (P.W.smul t) ∧ CondK t (P.W.smul t) ∧ P.CondC (P.W.smul t) ∧
      P.CondOeff t (P.W.smul t) := by
  have h := hv.pos
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, condK_smul h.W_condK t, h.W_smul_condC t, h.W_smul_condOeff t⟩
  · exact adm_mul hv.1 ht0 ht1 h.W_jxa_pos.ne' (abs_lt_one_of_pos_lt_one h.W_jxa_pos h.W_jxa_lt_one)
  · exact adm_mul hv.2.1 ht0 ht1 h.W_jxb_pos.ne'
      (abs_lt_one_of_pos_lt_one h.W_jxb_pos h.W_jxb_lt_one)
  · exact adm_mul hv.2.2.1 ht0 ht1 (h.W_jab_ne_zero hu) h.abs_W_jab_lt_one
  · exact adm_mul hv.2.2.2.1 ht0 ht1 h.W_jay_pos.ne'
      (abs_lt_one_of_pos_lt_one h.W_jay_pos h.W_jay_lt_one)
  · exact adm_mul hv.2.2.2.2 ht0 ht1 h.W_jby_pos.ne'
      (abs_lt_one_of_pos_lt_one h.W_jby_pos h.W_jby_lt_one)

/-- Theorem 9.35 restated with `R_A = Reff` in (O). -/
theorem theorem_9_35_eff (hv : P.Valid) (hb : P.Balanced) {t : K} (ht0 : 0 < |t|)
    (ht1 : |t| < 1 / 2) :
    ∃ c : Currents K, P.AllAdm c ∧ CondK t c ∧ P.CondC c ∧ P.CondOeff t c := by
  obtain ⟨c, hA, hK, hC, hO⟩ := theorem_9_35_assembly P hv hb ht0 ht1
  refine ⟨c, hA, hK, hC, ?_⟩
  unfold CondOeff; rw [hv.pos.reff_eq_RA hb]; exact hO

/-- One level of Corollary 9.36: every valid piece (balanced or not) admits, for `0 < |t| < 1/2`,
admissible chain currents satisfying (K), (C), (O) of Lemma 9.32 with `R_A = Reff`. -/
theorem assembly_exists (hv : P.Valid) {t : K} (ht0 : 0 < |t|) (ht1 : |t| < 1 / 2) :
    ∃ c : Currents K, P.AllAdm c ∧ CondK t c ∧ P.CondC c ∧ P.CondOeff t c := by
  by_cases hb : P.Balanced
  · exact theorem_9_35_eff hv hb ht0 ht1
  · exact ⟨_, lemma_9_26_R1 hv hb ht0 ht1⟩

end Piece

end Wheatstone
