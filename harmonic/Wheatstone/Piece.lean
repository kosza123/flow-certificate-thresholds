module

public import Wheatstone.Basic

/-!
# Pieces, the currents (J), and the conditions (K), (C), (O)

Paper, §9.9.  A piece `A = K(N_xa, N_xb, N_ab, N_ay, N_by)` enters only through the resistances
`R_e = R(N_e)` of its five chains (ports `x, y`, middle vertices `a, b`).  The graph-theoretic part
(chains, witnesses, the port set `Π(A)`) is *not* formalised; see the README.

Definitions, as in the paper (text before Lemma 9.33):
`L_x = R_xa + R_xb`, `L_y = R_ay + R_by`, `R' = L_x L_y / (L_x + L_y)`, `T = R_ab + R'`,
`ρ = R' / T`, `w' = R_xa / L_x`, `w = R_xb / L_x`, and `R_A = R_xa R_xb / L_x + R_ay R_by / L_y`
(the paper's closed formula for the effective resistance of a balanced piece).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Wheatstone

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The resistances of the five chains of a piece `K(N_xa, N_xb, N_ab, N_ay, N_by)`. -/
structure Piece (K : Type*) where
  Rxa : K
  Rxb : K
  Rab : K
  Ray : K
  Rby : K

/-- Currents through the five chains; `jxa` is the current through `N_xa` from `x` to `a`, etc. -/
structure Currents (K : Type*) where
  jxa : K
  jxb : K
  jab : K
  jay : K
  jby : K

/-- Condition (K) of Lemma 9.32 (Kirchhoff's current law at `x`, `a`, `b`). -/
def CondK (t : K) (c : Currents K) : Prop :=
  c.jxa + c.jxb = t ∧ c.jxa = c.jab + c.jay ∧ c.jxb + c.jab = c.jby

/-- Componentwise negation of currents. -/
def Currents.neg (c : Currents K) : Currents K := ⟨-c.jxa, -c.jxb, -c.jab, -c.jay, -c.jby⟩

namespace Piece

variable (P : Piece K)

/-- Every chain resistance is `1` (light) or `≥ 3` (heavy). -/
def Valid : Prop :=
  ChainRes P.Rxa ∧ ChainRes P.Rxb ∧ ChainRes P.Rab ∧ ChainRes P.Ray ∧ ChainRes P.Rby

/-- Wheatstone balance `R_xa R_by = R_xb R_ay`. -/
def Balanced : Prop := P.Rxa * P.Rby = P.Rxb * P.Ray

/-- The plain diamond: all five chains are single wires. -/
def IsPlainDiamond : Prop :=
  P.Rxa = 1 ∧ P.Rxb = 1 ∧ P.Rab = 1 ∧ P.Ray = 1 ∧ P.Rby = 1

def Lx : K := P.Rxa + P.Rxb
def Ly : K := P.Ray + P.Rby
/-- `R' = L_x L_y / (L_x + L_y)`. -/
def R' : K := P.Lx * P.Ly / (P.Lx + P.Ly)
def T : K := P.Rab + P.R'
def ρ : K := P.R' / P.T
def w' : K := P.Rxa / P.Lx
def w : K := P.Rxb / P.Lx
/-- `R_A = R_xa R_xb / L_x + R_ay R_by / L_y`. -/
def RA : K := P.Rxa * P.Rxb / P.Lx + P.Ray * P.Rby / P.Ly

/-- The currents of equation (J) of the paper, for port current `t` and offsets `A_x, A_y`. -/
def J (t Ax Ay : K) : Currents K where
  jxa := (P.Rxb * t + Ax) / P.Lx
  jxb := (P.Rxa * t - Ax) / P.Lx
  jab := Ax / P.Lx + Ay / P.Ly
  jay := (P.Rby * t - Ay) / P.Ly
  jby := (P.Ray * t + Ay) / P.Ly

/-- Condition (C) of Lemma 9.32 (the two cycles close modulo 1). -/
def CondC (c : Currents K) : Prop :=
  IsInt (P.Rxa * c.jxa + P.Rab * c.jab - P.Rxb * c.jxb) ∧
    IsInt (P.Rab * c.jab + P.Rby * c.jby - P.Ray * c.jay)

/-- Condition (O) of Lemma 9.32 (the port drop is `R_A t` modulo 1). -/
def CondO (t : K) (c : Currents K) : Prop :=
  IsInt (P.Rxa * c.jxa + P.Ray * c.jay - P.RA * t)

/-- All five currents are admissible: `J_e ∈ Adm(N_e)`. -/
def AllAdm (c : Currents K) : Prop :=
  Adm P.Rxa c.jxa ∧ Adm P.Rxb c.jxb ∧ Adm P.Rab c.jab ∧ Adm P.Ray c.jay ∧ Adm P.Rby c.jby

/-- The full hypothesis of Lemma 9.32 (assembly) for port current `t` and chain currents `c`. -/
def AssemblyHyp (t : K) (c : Currents K) : Prop :=
  P.AllAdm c ∧ CondK t c ∧ P.CondC c ∧ P.CondO t c

/-- `(A_x, A_y)` is a good resonance offset at port current `t`: the currents (J) satisfy
(K), (C), (O) and are all admissible. -/
def Good (t Ax Ay : K) : Prop := P.AssemblyHyp t (P.J t Ax Ay)

/-- The candidate `C_k : A_x = A_y = k ρ` of Lemma 9.33. -/
def Ck (t : K) (k : ℤ) : Currents K := P.J t (k * P.ρ) (k * P.ρ)

/-- Exchange the names of `x` and `y` (reversing the five chains):
resistances `(R_ay, R_by, R_ab, R_xa, R_xb)` in the order `(xa, xb, ab, ay, by)`. -/
def swapXY : Piece K := ⟨P.Ray, P.Rby, P.Rab, P.Rxa, P.Rxb⟩

/-- Exchange the names of `a` and `b` (reversing `N_ab`):
resistances `(R_xb, R_xa, R_ab, R_by, R_ay)`. -/
def swapAB : Piece K := ⟨P.Rxb, P.Rxa, P.Rab, P.Rby, P.Ray⟩

/-! ### Basic inequalities for valid pieces -/

variable {P}

theorem Valid.lx_ge_two (hv : P.Valid) : 2 ≤ P.Lx := by
  have := hv.1.one_le; have := hv.2.1.one_le; unfold Lx; linarith

theorem Valid.ly_ge_two (hv : P.Valid) : 2 ≤ P.Ly := by
  have := hv.2.2.2.1.one_le; have := hv.2.2.2.2.one_le; unfold Ly; linarith

theorem Valid.lx_pos (hv : P.Valid) : 0 < P.Lx := by linarith [hv.lx_ge_two]

theorem Valid.ly_pos (hv : P.Valid) : 0 < P.Ly := by linarith [hv.ly_ge_two]

theorem Valid.one_le_R' (hv : P.Valid) : 1 ≤ P.R' := by
  have h1 := hv.lx_ge_two; have h2 := hv.ly_ge_two
  unfold R'; rw [le_div_iff₀ (by linarith)]; nlinarith

theorem Valid.R'_pos (hv : P.Valid) : 0 < P.R' := by linarith [hv.one_le_R']

/-- `R' > 1` unless all four side chains are light. -/
theorem Valid.one_lt_R' (hv : P.Valid)
    (h : ¬ (P.Rxa = 1 ∧ P.Rxb = 1 ∧ P.Ray = 1 ∧ P.Rby = 1)) : 1 < P.R' := by
  have h1 := hv.lx_ge_two; have h2 := hv.ly_ge_two
  have h3 : 4 ≤ P.Lx ∨ 4 ≤ P.Ly := by
    obtain ⟨ha, hb, -, hc, hd⟩ := hv
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    obtain ⟨hx, hy⟩ := hcon
    unfold Lx at hx; unfold Ly at hy
    apply h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases ha with ha | ha
      · exact ha
      · linarith [hb.one_le]
    · rcases hb with hb | hb
      · exact hb
      · linarith [ha.one_le]
    · rcases hc with hc | hc
      · exact hc
      · linarith [hd.one_le]
    · rcases hd with hd | hd
      · exact hd
      · linarith [hc.one_le]
  unfold R'; rw [lt_div_iff₀ (by linarith)]
  rcases h3 with h3 | h3 <;> nlinarith

theorem Valid.rab_pos (hv : P.Valid) : 0 < P.Rab := hv.2.2.1.pos

theorem Valid.T_pos (hv : P.Valid) : 0 < P.T := by
  unfold T; linarith [hv.R'_pos, hv.rab_pos]

theorem Valid.two_le_T (hv : P.Valid) : 2 ≤ P.T := by
  unfold T; linarith [hv.one_le_R', hv.2.2.1.one_le]

theorem Valid.four_le_T (hv : P.Valid) (h : 3 ≤ P.Rab) : 4 ≤ P.T := by
  unfold T; linarith [hv.one_le_R']

theorem Valid.ρ_pos (hv : P.Valid) : 0 < P.ρ := div_pos hv.R'_pos hv.T_pos

theorem Valid.ρ_lt_one (hv : P.Valid) : P.ρ < 1 := by
  unfold ρ; rw [div_lt_one hv.T_pos]; unfold T; linarith [hv.rab_pos]

/-! ### Symmetries: `t ↦ -t`, `x ↔ y`, `a ↔ b`

These are the arithmetic shadows of the remarks in the paper that `Π(A)` is invariant under
`(U, I) ↦ (-U, -I)` and that pieces may be traversed in either direction (used at the start of the
proof of Theorem 9.35 and for the reductions (b) → (a), (d) → (c)). -/

theorem J_neg (t Ax Ay : K) : P.J t (-Ax) (-Ay) = (P.J (-t) Ax Ay).neg := by
  simp only [J, Currents.neg, Currents.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

theorem assemblyHyp_neg {t : K} {c : Currents K} (h : P.AssemblyHyp (-t) c) :
    P.AssemblyHyp t c.neg := by
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨k1, k2, k3⟩, ⟨c1, c2⟩, o⟩ := h
  refine ⟨⟨a1.neg, a2.neg, a3.neg, a4.neg, a5.neg⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · simp only [Currents.neg]; linarith
  · simp only [Currents.neg]; linarith
  · simp only [Currents.neg]; linarith
  · exact c1.neg.of_eq (by simp only [Currents.neg]; ring)
  · exact c2.neg.of_eq (by simp only [Currents.neg]; ring)
  · exact o.neg.of_eq (by simp only [Currents.neg]; ring)

theorem good_neg {t Ax Ay : K} (h : P.Good (-t) Ax Ay) : P.Good t (-Ax) (-Ay) := by
  unfold Good; rw [J_neg]; exact assemblyHyp_neg h

/-- Currents of `A` read off from currents of `A` with `x` and `y` exchanged. -/
def _root_.Wheatstone.Currents.swapXY (c : Currents K) : Currents K :=
  ⟨c.jay, c.jby, -c.jab, c.jxa, c.jxb⟩

/-- Currents of `A` read off from currents of `A` with `a` and `b` exchanged. -/
def _root_.Wheatstone.Currents.swapAB (c : Currents K) : Currents K :=
  ⟨c.jxb, c.jxa, -c.jab, c.jby, c.jay⟩

theorem J_swapXY (t Ax Ay : K) : P.J t (-Ay) (-Ax) = (P.swapXY.J t Ax Ay).swapXY := by
  simp only [J, swapXY, Currents.swapXY, Lx, Ly, Currents.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

theorem J_swapAB (t Ax Ay : K) : P.J t (-Ax) (-Ay) = (P.swapAB.J t Ax Ay).swapAB := by
  simp only [J, swapAB, Currents.swapAB, Lx, Ly, Currents.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

theorem RA_swapXY : P.swapXY.RA = P.RA := by
  simp only [RA, swapXY, Lx, Ly]; ring

theorem RA_swapAB : P.swapAB.RA = P.RA := by
  simp only [RA, swapAB, Lx, Ly]; ring

theorem ρ_swapXY : P.swapXY.ρ = P.ρ := by
  simp only [ρ, T, R', swapXY, Lx, Ly]; ring

theorem ρ_swapAB : P.swapAB.ρ = P.ρ := by
  simp only [ρ, T, R', swapAB, Lx, Ly]; ring

theorem Valid.swapXY (hv : P.Valid) : P.swapXY.Valid :=
  ⟨hv.2.2.2.1, hv.2.2.2.2, hv.2.2.1, hv.1, hv.2.1⟩

theorem Valid.swapAB (hv : P.Valid) : P.swapAB.Valid :=
  ⟨hv.2.1, hv.1, hv.2.2.1, hv.2.2.2.2, hv.2.2.2.1⟩

theorem Balanced.swapXY (hb : P.Balanced) : P.swapXY.Balanced := by
  unfold Balanced at *; simp only [Piece.swapXY]; linear_combination -hb

theorem Balanced.swapAB (hb : P.Balanced) : P.swapAB.Balanced := by
  unfold Balanced at *; simp only [Piece.swapAB]; linear_combination -hb

theorem assemblyHyp_swapXY {t : K} {c : Currents K} (h : P.swapXY.AssemblyHyp t c) :
    P.AssemblyHyp t c.swapXY := by
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨k1, k2, k3⟩, ⟨c1, c2⟩, o⟩ := h
  simp only [swapXY] at a1 a2 a3 a4 a5 c1 c2
  refine ⟨⟨a4, a5, a3.neg, a1, a2⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · simp only [Currents.swapXY]; linarith
  · simp only [Currents.swapXY]; linarith
  · simp only [Currents.swapXY]; linarith
  · exact c2.neg.of_eq (by simp only [Currents.swapXY]; ring)
  · exact c1.neg.of_eq (by simp only [Currents.swapXY]; ring)
  · unfold CondO at o ⊢; rw [RA_swapXY] at o; simp only [swapXY] at o
    exact o.of_eq (by simp only [Currents.swapXY]; ring)

theorem assemblyHyp_swapAB {t : K} {c : Currents K} (h : P.swapAB.AssemblyHyp t c) :
    P.AssemblyHyp t c.swapAB := by
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨k1, k2, k3⟩, ⟨c1, c2⟩, o⟩ := h
  simp only [swapAB] at a1 a2 a3 a4 a5 c1 c2
  refine ⟨⟨a2, a1, a3.neg, a5, a4⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · simp only [Currents.swapAB]; linarith
  · simp only [Currents.swapAB]; linarith
  · simp only [Currents.swapAB]; linarith
  · exact c1.neg.of_eq (by simp only [Currents.swapAB]; ring)
  · exact c2.neg.of_eq (by simp only [Currents.swapAB]; ring)
  · unfold CondO at o ⊢; rw [RA_swapAB] at o; simp only [swapAB] at o
    exact (o.sub (c1.sub c2)).of_eq (by simp only [Currents.swapAB]; ring)

theorem good_swapXY {t Ax Ay : K} (h : P.swapXY.Good t Ax Ay) : P.Good t (-Ay) (-Ax) := by
  unfold Good; rw [J_swapXY]; exact assemblyHyp_swapXY h

theorem good_swapAB {t Ax Ay : K} (h : P.swapAB.Good t Ax Ay) : P.Good t (-Ax) (-Ay) := by
  unfold Good; rw [J_swapAB]; exact assemblyHyp_swapAB h

end Piece

end Wheatstone
