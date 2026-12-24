module

public import KStruct.Gadget34Base

/- Module-system port for Palomar. See NOTICE for source and changes. -/
@[expose] public section


/-!
# (U7) A double edge joining degrees 3 and 4: `27 τ(G) + 9 ≤ 25 T(n, m)` (`m ≥ 6`)

Configuration (`Conf34`): `x, y` joined by exactly the two edges `e₁, e₂`; the other edges at
`x, y` are `e_P = p x`, `e_Q = y q`, `e_R = y r` (`p, q, r ∉ {x, y}`, possibly equal); all other
edges avoid `x, y`.  `R` is the rest.  All competitors are rewirings on the same vertex and edge
types (same `n`, `m`), reusing `x, y` as internal vertices:

* `Tri a u w` : `a x, a y, x y, u x, w y` (the triangle replacements `S_p, S_q, S_r` and, with
  `u = w = t`, the `K₄ − e` replacement on `p, t`);
* `Q12 f` : a fifth edge `f = a b` of `R` and the five local edges become `a x, a y, b x, b y, x y, x y`
  (`K₄ − e` with doubled middle edge on `a, b`), `τ = 12 τ(R)`.

Pin at `p` and take the Schur complement on `{x, y}` (`det_gadget`): with `N` the pinned Laplacian
of `R` (rows `x, y` removed) and `h_v` the unit vector at `v` (zero if `v = p`):
`τ(G) = 8 det(N + h_q h_qᵀ + h_r h_rᵀ − (3/8)(h_q + h_r)(h_q + h_r)ᵀ)`, and similarly for `Tri`,
`τ(Q12) = 12 det N`.  The case analysis (`p, q, r` distinct; two equal; all equal) then uses the
two-row expansion, the identity `s_p + 10 s_q + 10 s_r + 4 τ(Q12) = 27 τ(G) + 9 W`, and
`W ≥ 1` (`W` is a principal minor of the positive definite pinned Laplacian of `G`, with integer
entries).

Credits: statement and proof (gadgets, identity, case analysis) — Filip Majchrzak's work with GPT
(OpenAI) (DOUBLE_EDGE_3_4.md); determinant formalisation — Claude sessions.
-/

open Matrix Finset Kenyon Delta5

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace KStruct

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The local configuration around a double edge `x = y` with `deg x = 3`, `deg y = 4`. -/
structure Conf34 (src tgt : E → V) where
  x : V
  y : V
  p : V
  q : V
  r : V
  eP : E
  e1 : E
  e2 : E
  eQ : E
  eR : E
  hxy : x ≠ y
  hpx : p ≠ x
  hpy : p ≠ y
  hqx : q ≠ x
  hqy : q ≠ y
  hrx : r ≠ x
  hry : r ≠ y
  d12 : eP ≠ e1
  d13 : eP ≠ e2
  d14 : eP ≠ eQ
  d15 : eP ≠ eR
  d23 : e1 ≠ e2
  d24 : e1 ≠ eQ
  d25 : e1 ≠ eR
  d34 : e2 ≠ eQ
  d35 : e2 ≠ eR
  d45 : eQ ≠ eR
  hP : (src eP = p ∧ tgt eP = x) ∨ (src eP = x ∧ tgt eP = p)
  h1 : (src e1 = x ∧ tgt e1 = y) ∨ (src e1 = y ∧ tgt e1 = x)
  h2 : (src e2 = x ∧ tgt e2 = y) ∨ (src e2 = y ∧ tgt e2 = x)
  hQ : (src eQ = y ∧ tgt eQ = q) ∨ (src eQ = q ∧ tgt eQ = y)
  hR : (src eR = y ∧ tgt eR = r) ∨ (src eR = r ∧ tgt eR = y)
  havoid : ∀ e, e ≠ eP → e ≠ e1 → e ≠ e2 → e ≠ eQ → e ≠ eR →
    src e ≠ x ∧ src e ≠ y ∧ tgt e ≠ x ∧ tgt e ≠ y

namespace Conf34

variable {src tgt : E → V} (c : Conf34 src tgt)

/-- The five local edges. -/
def Γ : Finset E := {c.eP, c.e1, c.e2, c.eQ, c.eR}

theorem not_mem_Γ {e : E} (he : e ∉ c.Γ) : e ≠ c.eP ∧ e ≠ c.e1 ∧ e ≠ c.e2 ∧ e ≠ c.eQ ∧ e ≠ c.eR := by
  simp only [Γ, Finset.mem_insert, Finset.mem_singleton, not_or] at he; exact he

/-- The pinned Laplacian of `R` (at `p`). -/
noncomputable def P : Matrix V V ℝ := pinLap src tgt (univ \ c.Γ) c.p

/-- Its block away from `x, y`. -/
noncomputable def N : Matrix (Wx c.x c.y) (Wx c.x c.y) ℝ := of fun w w' => c.P w.1 w'.1

/-- Unit vector at `v` (zero if `v = p`). -/
def h (v : V) : Wx c.x c.y → ℝ := hat c.x c.y c.p v

theorem P_zero_x (a : V) : c.P a c.x = 0 ∧ c.P c.x a = 0 :=
  pinLap_zero (Ne.symm c.hpx) (fun e he => by
    obtain ⟨n1, n2, n3, n4, n5⟩ := c.not_mem_Γ (Finset.mem_sdiff.1 he).2
    obtain ⟨h1, -, h3, -⟩ := c.havoid e n1 n2 n3 n4 n5
    exact ⟨h1, h3⟩) a

theorem P_zero_y (a : V) : c.P a c.y = 0 ∧ c.P c.y a = 0 :=
  pinLap_zero (Ne.symm c.hpy) (fun e he => by
    obtain ⟨n1, n2, n3, n4, n5⟩ := c.not_mem_Γ (Finset.mem_sdiff.1 he).2
    obtain ⟨-, h2, -, h4⟩ := c.havoid e n1 n2 n3 n4 n5
    exact ⟨h2, h4⟩) a

/-- The pinned Laplacian of `G`. -/
theorem pinLap_G :
    pinLap src tgt univ c.p = c.P + ∑ i : Fin 5,
      vecMulVec (![ev c.p c.p c.x, ev c.p c.x c.y, ev c.p c.x c.y, ev c.p c.y c.q, ev c.p c.y c.r] i)
        (![ev c.p c.p c.x, ev c.p c.x c.y, ev c.p c.x c.y, ev c.p c.y c.q, ev c.p c.y c.r] i) := by
  rw [pinLap_decomp src tgt c.p c.Γ]
  congr 1
  rw [Γ, Finset.sum_insert (by simp [c.d12, c.d13, c.d14, c.d15]),
    Finset.sum_insert (by simp [c.d23, c.d24, c.d25]), Finset.sum_insert (by simp [c.d34, c.d35]),
    Finset.sum_insert (by simp [c.d45]), Finset.sum_singleton,
    vm_of_ends c.p c.hP, vm_of_ends c.p c.h1, vm_of_ends c.p c.h2, vm_of_ends c.p c.hQ,
    vm_of_ends c.p c.hR]
  simp [Fin.sum_univ_five, add_assoc]

set_option maxHeartbeats 4000000 in
/-- **`τ(G)` via the Schur complement.** -/
theorem tau_G :
    (numTrees src tgt : ℝ) = 8 * (c.N + vecMulVec (c.h c.q) (c.h c.q) + vecMulVec (c.h c.r) (c.h c.r)
      - (3 / 8 : ℝ) • vecMulVec (c.h c.q + c.h c.r) (c.h c.q + c.h c.r)).det := by
  have fx1 : c.x ≠ c.p := Ne.symm c.hpx
  have fy1 : c.y ≠ c.p := Ne.symm c.hpy
  have fx2 : c.x ≠ c.q := Ne.symm c.hqx
  have fy2 : c.y ≠ c.q := Ne.symm c.hqy
  have fx3 : c.x ≠ c.r := Ne.symm c.hrx
  have fy3 : c.y ≠ c.r := Ne.symm c.hry
  have fyx : c.y ≠ c.x := Ne.symm c.hxy
  set g : Fin 5 → V → ℝ :=
    ![ev c.p c.p c.x, ev c.p c.x c.y, ev c.p c.x c.y, ev c.p c.y c.q, ev c.p c.y c.r] with hg
  have g0 : g 0 = ev c.p c.p c.x := rfl
  have g1 : g 1 = ev c.p c.x c.y := rfl
  have g2 : g 2 = ev c.p c.x c.y := rfl
  have g3 : g 3 = ev c.p c.y c.q := rfl
  have g4 : g 4 = ev c.p c.y c.r := rfl
  have hD : (of fun l l' => ∑ i, g i (![c.x, c.y] l) * g i (![c.x, c.y] l')) = !![3, -2; -2, 4] := by
    ext l l'; fin_cases l <;> fin_cases l' <;>
      simp [Fin.sum_univ_five, g0, g1, g2, g3, g4, ev, fx1, fy1, fx2, fy2, fx3, fy3, c.hxy, fyx] <;>
      norm_num
  rw [← det_pinLap_univ src tgt c.p, c.pinLap_G, ← hg,
    det_gadget c.x c.y c.hxy c.P g c.P_zero_x c.P_zero_y !![1 / 2, 1 / 4; 1 / 4, 3 / 8]
      (by rw [hD]; ext l l'; fin_cases l <;> fin_cases l' <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num),
    hD, Matrix.det_fin_two_of]
  congr 1
  · norm_num
  · congr 1
    ext w w'
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_five, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, N, h,
      Pi.add_apply]
    simp only [g0, g1, g2, g3, g4, ev_W, hat_x, hat_y, hat_q]
    simp [ev, fx1, fy1, fx2, fy2, fx3, fy3, c.hxy, fyx]
    ring

/-! ### The triangle replacements -/

/-- `a x, a y, x y, u x, w y` on `e_P, e₁, e₂, e_Q, e_R`. -/
def triSrc (a u w : V) : E → V := rw5 src c.eP c.e1 c.e2 c.eQ c.eR a a c.x u w
def triTgt (a u w : V) : E → V := rw5 tgt c.eP c.e1 c.e2 c.eQ c.eR c.x c.y c.y c.x c.y

theorem tri_loopless (hloop : ∀ e, src e ≠ tgt e) {a u w : V} (hax : a ≠ c.x) (hay : a ≠ c.y)
    (hux : u ≠ c.x) (hwy : w ≠ c.y) : ∀ e, c.triSrc a u w e ≠ c.triTgt a u w e := by
  intro e
  obtain ⟨s1, s2, s3, s4, s5⟩ := rw5_vals c.d12 c.d13 c.d14 c.d15 c.d23 c.d24 c.d25 c.d34 c.d35 c.d45
    src a a c.x u w
  obtain ⟨t1, t2, t3, t4, t5⟩ := rw5_vals c.d12 c.d13 c.d14 c.d15 c.d23 c.d24 c.d25 c.d34 c.d35 c.d45
    tgt c.x c.y c.y c.x c.y
  by_cases h1 : e = c.eP
  · subst h1; simp only [triSrc, triTgt, s1, t1]; exact hax
  by_cases h2 : e = c.e1
  · subst h2; simp only [triSrc, triTgt, s2, t2]; exact hay
  by_cases h3 : e = c.e2
  · subst h3; simp only [triSrc, triTgt, s3, t3]; exact c.hxy
  by_cases h4 : e = c.eQ
  · subst h4; simp only [triSrc, triTgt, s4, t4]; exact hux
  by_cases h5 : e = c.eR
  · subst h5; simp only [triSrc, triTgt, s5, t5]; exact hwy
  simp only [triSrc, triTgt, rw5_of_ne src _ _ _ _ _ h1 h2 h3 h4 h5,
    rw5_of_ne tgt _ _ _ _ _ h1 h2 h3 h4 h5]
  exact hloop e

set_option maxHeartbeats 4000000 in
/-- **`τ(Tri a u w)` via the Schur complement.** -/
theorem tau_tri {a u w : V} (hax : a ≠ c.x) (hay : a ≠ c.y) (hux : u ≠ c.x) (huy : u ≠ c.y)
    (hwx : w ≠ c.x) (hwy : w ≠ c.y) :
    (numTrees (c.triSrc a u w) (c.triTgt a u w) : ℝ)
      = 8 * (c.N + (2 : ℝ) • vecMulVec (c.h a) (c.h a) + vecMulVec (c.h u) (c.h u)
          + vecMulVec (c.h w) (c.h w)
          - (1 / 8 : ℝ) • ((3 : ℝ) • vecMulVec (c.h a + c.h u) (c.h a + c.h u)
              + (3 : ℝ) • vecMulVec (c.h a + c.h w) (c.h a + c.h w)
              + vecMulVec (c.h a + c.h u) (c.h a + c.h w)
              + vecMulVec (c.h a + c.h w) (c.h a + c.h u))).det := by
  have fx1 : c.x ≠ c.p := Ne.symm c.hpx
  have fy1 : c.y ≠ c.p := Ne.symm c.hpy
  have fyx : c.y ≠ c.x := Ne.symm c.hxy
  have fxa : c.x ≠ a := Ne.symm hax
  have fya : c.y ≠ a := Ne.symm hay
  have fxu : c.x ≠ u := Ne.symm hux
  have fyu : c.y ≠ u := Ne.symm huy
  have fxw : c.x ≠ w := Ne.symm hwx
  have fyw : c.y ≠ w := Ne.symm hwy
  set g : Fin 5 → V → ℝ := fun i => ev c.p (![a, a, c.x, u, w] i) (![c.x, c.y, c.y, c.x, c.y] i)
    with hg
  have g0 : g 0 = ev c.p a c.x := rfl
  have g1 : g 1 = ev c.p a c.y := rfl
  have g2 : g 2 = ev c.p c.x c.y := rfl
  have g3 : g 3 = ev c.p u c.x := rfl
  have g4 : g 4 = ev c.p w c.y := rfl
  have hL : pinLap (c.triSrc a u w) (c.triTgt a u w) univ c.p = c.P + ∑ i, vecMulVec (g i) (g i) := by
    rw [pinLap_decomp _ _ c.p c.Γ, triSrc, triTgt, Γ, pinLap_rw5_rest,
      sum_rw5 c.d12 c.d13 c.d14 c.d15 c.d23 c.d24 c.d25 c.d34 c.d35 c.d45]
    rfl
  have hD : (of fun l l' => ∑ i, g i (![c.x, c.y] l) * g i (![c.x, c.y] l')) = !![3, -1; -1, 3] := by
    ext l l'; fin_cases l <;> fin_cases l' <;>
      simp [Fin.sum_univ_five, g0, g1, g2, g3, g4, ev, fx1, fy1, c.hxy, fyx, fxa, fya, fxu, fyu, fxw,
        fyw] <;> norm_num
  rw [← det_pinLap_univ _ _ c.p, hL,
    det_gadget c.x c.y c.hxy c.P g c.P_zero_x c.P_zero_y !![3 / 8, 1 / 8; 1 / 8, 3 / 8]
      (by rw [hD]; ext l l'; fin_cases l <;> fin_cases l' <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num),
    hD, Matrix.det_fin_two_of]
  congr 1
  · norm_num
  · congr 1
    ext z z'
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_five, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, N, h,
      Pi.add_apply]
    simp only [g0, g1, g2, g3, g4, ev_W, hat_x, hat_y, hat_q]
    simp [ev, fx1, fy1, c.hxy, fyx, fxa, fya, fxu, fyu, fxw, fyw]
    ring

/-! ### The balanced six-edge insertion `Q12` -/

/-- `a x, a y, x y, b x, b y` on the local edges and `x y` on `f = a b`. -/
def qSrc (f : E) : E → V :=
  Function.update (rw5 src c.eP c.e1 c.e2 c.eQ c.eR (src f) (src f) c.x (tgt f) (tgt f)) f c.x
def qTgt (f : E) : E → V :=
  Function.update (rw5 tgt c.eP c.e1 c.e2 c.eQ c.eR c.x c.y c.y c.x c.y) f c.y

theorem q_loopless (hloop : ∀ e, src e ≠ tgt e) {f : E} (hf : f ∉ c.Γ) :
    ∀ e, c.qSrc f e ≠ c.qTgt f e := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := c.not_mem_Γ hf
  obtain ⟨hax, hay, hbx, hby⟩ := c.havoid f n1 n2 n3 n4 n5
  intro e
  by_cases hef : e = f
  · subst hef; simp [qSrc, qTgt, c.hxy]
  obtain ⟨s1, s2, s3, s4, s5⟩ := rw5_vals c.d12 c.d13 c.d14 c.d15 c.d23 c.d24 c.d25 c.d34 c.d35 c.d45
    src (src f) (src f) c.x (tgt f) (tgt f)
  obtain ⟨t1, t2, t3, t4, t5⟩ := rw5_vals c.d12 c.d13 c.d14 c.d15 c.d23 c.d24 c.d25 c.d34 c.d35 c.d45
    tgt c.x c.y c.y c.x c.y
  simp only [qSrc, qTgt, Function.update_of_ne hef]
  by_cases h1 : e = c.eP
  · subst h1; rw [s1, t1]; exact hax
  by_cases h2 : e = c.e1
  · subst h2; rw [s2, t2]; exact hay
  by_cases h3 : e = c.e2
  · subst h3; rw [s3, t3]; exact c.hxy
  by_cases h4 : e = c.eQ
  · subst h4; rw [s4, t4]; exact hbx
  by_cases h5 : e = c.eR
  · subst h5; rw [s5, t5]; exact hby
  rw [rw5_of_ne src _ _ _ _ _ h1 h2 h3 h4 h5, rw5_of_ne tgt _ _ _ _ _ h1 h2 h3 h4 h5]
  exact hloop e

set_option maxHeartbeats 4000000 in
/-- **`τ(Q12) = 12 det N`.** -/
theorem tau_q {f : E} (hf : f ∉ c.Γ) : (numTrees (c.qSrc f) (c.qTgt f) : ℝ) = 12 * c.N.det := by
  classical
  obtain ⟨n1, n2, n3, n4, n5⟩ := c.not_mem_Γ hf
  obtain ⟨hax, hay, hbx, hby⟩ := c.havoid f n1 n2 n3 n4 n5
  set a := src f with ha
  set b := tgt f with hb
  have fx1 : c.x ≠ c.p := Ne.symm c.hpx
  have fy1 : c.y ≠ c.p := Ne.symm c.hpy
  have fyx : c.y ≠ c.x := Ne.symm c.hxy
  have fxa : c.x ≠ a := Ne.symm hax
  have fya : c.y ≠ a := Ne.symm hay
  have fxb : c.x ≠ b := Ne.symm hbx
  have fyb : c.y ≠ b := Ne.symm hby
  set Γ6 : Finset E := insert f c.Γ with hΓ6
  set PQ := pinLap src tgt (univ \ Γ6) c.p with hPQ
  have hnot6 : ∀ e, e ∉ Γ6 → e ≠ f ∧ e ∉ c.Γ := by
    intro e he; simp only [hΓ6, Finset.mem_insert] at he
    exact ⟨fun h => he (Or.inl h), fun h => he (Or.inr h)⟩
  have hPQx : ∀ v, PQ v c.x = 0 ∧ PQ c.x v = 0 := fun v =>
    pinLap_zero (Ne.symm c.hpx) (fun e he => by
      obtain ⟨-, hn⟩ := hnot6 e (Finset.mem_sdiff.1 he).2
      obtain ⟨m1, m2, m3, m4, m5⟩ := c.not_mem_Γ hn
      obtain ⟨h1, -, h3, -⟩ := c.havoid e m1 m2 m3 m4 m5
      exact ⟨h1, h3⟩) v
  have hPQy : ∀ v, PQ v c.y = 0 ∧ PQ c.y v = 0 := fun v =>
    pinLap_zero (Ne.symm c.hpy) (fun e he => by
      obtain ⟨-, hn⟩ := hnot6 e (Finset.mem_sdiff.1 he).2
      obtain ⟨m1, m2, m3, m4, m5⟩ := c.not_mem_Γ hn
      obtain ⟨-, h2, -, h4⟩ := c.havoid e m1 m2 m3 m4 m5
      exact ⟨h2, h4⟩) v
  have hPPQ : c.P = PQ + vecMulVec (ev c.p a b) (ev c.p a b) := by
    have hfmem : f ∈ univ \ c.Γ := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hf⟩
    rw [P, pinLap_erase src tgt hfmem c.p, incR_eq_ev]
    congr 2
    ext e; simp [hΓ6]
  set g : Fin 6 → V → ℝ := ![ev c.p c.x c.y, ev c.p a c.x, ev c.p a c.y, ev c.p c.x c.y,
    ev c.p b c.x, ev c.p b c.y] with hg
  have g0 : g 0 = ev c.p c.x c.y := rfl
  have g1 : g 1 = ev c.p a c.x := rfl
  have g2 : g 2 = ev c.p a c.y := rfl
  have g3 : g 3 = ev c.p c.x c.y := rfl
  have g4 : g 4 = ev c.p b c.x := rfl
  have g5 : g 5 = ev c.p b c.y := rfl
  have hL : pinLap (c.qSrc f) (c.qTgt f) univ c.p = PQ + ∑ i, vecMulVec (g i) (g i) := by
    rw [pinLap_decomp _ _ c.p Γ6]
    have hcong : pinLap (c.qSrc f) (c.qTgt f) (univ \ Γ6) c.p = PQ := by
      rw [hPQ]; apply redMat_congr
      intro e he
      obtain ⟨hef, hn⟩ := hnot6 e (Finset.mem_sdiff.1 he).2
      obtain ⟨m1, m2, m3, m4, m5⟩ := c.not_mem_Γ hn
      simp only [qSrc, qTgt, Function.update_of_ne hef]
      exact ⟨rw5_of_ne src _ _ _ _ _ m1 m2 m3 m4 m5, rw5_of_ne tgt _ _ _ _ _ m1 m2 m3 m4 m5⟩
    rw [hcong]
    congr 1
    rw [hΓ6, Finset.sum_insert hf]
    have hrest : ∑ e ∈ c.Γ, vecMulVec (incR (c.qSrc f) (c.qTgt f) {c.p} e)
        (incR (c.qSrc f) (c.qTgt f) {c.p} e)
        = ∑ e ∈ c.Γ, vecMulVec
            (incR (rw5 src c.eP c.e1 c.e2 c.eQ c.eR a a c.x b b)
              (rw5 tgt c.eP c.e1 c.e2 c.eQ c.eR c.x c.y c.y c.x c.y) {c.p} e)
            (incR (rw5 src c.eP c.e1 c.e2 c.eQ c.eR a a c.x b b)
              (rw5 tgt c.eP c.e1 c.e2 c.eQ c.eR c.x c.y c.y c.x c.y) {c.p} e) := by
      apply Finset.sum_congr rfl
      intro e he
      have hef : e ≠ f := fun h => hf (h ▸ he)
      simp only [incR_eq_ev, qSrc, qTgt, Function.update_of_ne hef]
      rfl
    rw [hrest, Γ, sum_rw5 c.d12 c.d13 c.d14 c.d15 c.d23 c.d24 c.d25 c.d34 c.d35 c.d45]
    simp only [incR_eq_ev, qSrc, qTgt, Function.update_self]
    simp [Fin.sum_univ_five, Fin.sum_univ_six, hg, add_assoc]
  have hD : (of fun l l' => ∑ i, g i (![c.x, c.y] l) * g i (![c.x, c.y] l')) = !![4, -2; -2, 4] := by
    ext l l'; fin_cases l <;> fin_cases l' <;>
      simp [Fin.sum_univ_six, g0, g1, g2, g3, g4, g5, ev, fx1, fy1, c.hxy, fyx, fxa, fya, fxb,
        fyb] <;> norm_num
  rw [← det_pinLap_univ _ _ c.p, hL,
    det_gadget c.x c.y c.hxy PQ g hPQx hPQy !![1 / 3, 1 / 6; 1 / 6, 1 / 3]
      (by rw [hD]; ext l l'; fin_cases l <;> fin_cases l' <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num),
    hD, Matrix.det_fin_two_of]
  congr 1
  · norm_num
  · congr 1
    ext z z'
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_six, N, hPPQ, Matrix.add_apply, vecMulVec_apply]
    simp only [g0, g1, g2, g3, g4, g5, ev_W, hat_x, hat_y, hat_q]
    simp [ev, fx1, fy1, c.hxy, fyx, fxa, fya, fxb, fyb]
    ring

/-! ### Unit vectors, minors -/

theorem h_p : c.h c.p = 0 := by funext z; exact hat_q c.x c.y c.p z

theorem h_single {v : V} (hvx : v ≠ c.x) (hvy : v ≠ c.y) (hvp : v ≠ c.p) :
    c.h v = Pi.single ⟨v, hvx, hvy⟩ 1 := by
  funext z
  simp only [h, hat, Pi.single_apply]
  by_cases h1 : z.1 = c.p
  · have : z ≠ ⟨v, hvx, hvy⟩ := fun hz => hvp (by rw [← h1, hz])
    simp [h1, this]
  · by_cases h2 : z.1 = v
    · have : z = ⟨v, hvx, hvy⟩ := Subtype.ext h2
      simp [h1, h2, this, hvp]
    · have : z ≠ ⟨v, hvx, hvy⟩ := fun hz => h2 (by rw [hz])
      simp [h1, h2, this]

theorem N_int (z z' : Wx c.x c.y) : ∃ k : ℤ, c.N z z' = k := pinLap_int src tgt _ c.p z.1 z'.1

theorem N_psd : c.N.PosSemidef := (pinLap_posSemidef src tgt (univ \ c.Γ) c.p).submatrix Subtype.val

/-- `det N` is a nonnegative integer. -/
theorem d0_nat : ∃ k : ℕ, c.N.det = k := by
  obtain ⟨z, hz⟩ := det_int_of_int c.N c.N_int
  have h0 : (0 : ℝ) ≤ z := hz ▸ det_nonneg_of_posSemidef c.N_psd
  exact ⟨z.toNat, by rw [hz]; exact_mod_cast (Int.toNat_of_nonneg (by exact_mod_cast h0)).symm⟩

/-- `det (N with row v replaced by the unit vector)` is a nonnegative integer. -/
theorem dv_nat (v : Wx c.x c.y) : ∃ k : ℕ, (c.N.updateRow v (Pi.single v 1)).det = k := by
  rw [det_updateRow_single]
  have hpsd : (c.N.submatrix (Subtype.val : {i // i ≠ v} → _) Subtype.val).PosSemidef :=
    c.N_psd.submatrix _
  obtain ⟨z, hz⟩ := det_int_of_int (c.N.submatrix (Subtype.val : {i // i ≠ v} → _) Subtype.val)
    (fun i j => c.N_int i.1 j.1)
  have h0 : (0 : ℝ) ≤ z := hz ▸ det_nonneg_of_posSemidef hpsd
  exact ⟨z.toNat, by rw [hz]; exact_mod_cast (Int.toNat_of_nonneg (by exact_mod_cast h0)).symm⟩

theorem updateRow_single_submatrix {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) {a b : n}
    (hab : a ≠ b) :
    (M.updateRow a (Pi.single a 1)).submatrix (Subtype.val : {i // i ≠ b} → n) Subtype.val
      = (M.submatrix (Subtype.val : {i // i ≠ b} → n) Subtype.val).updateRow (⟨a, hab⟩ : {i // i ≠ b})
          (Pi.single (⟨a, hab⟩ : {i // i ≠ b}) 1) := by
  ext i j
  by_cases hi : i = ⟨a, hab⟩
  · subst hi; simp [Pi.single_apply, Subtype.ext_iff]
  · have : i.1 ≠ a := fun h => hi (Subtype.ext h)
    simp [updateRow_ne this, updateRow_ne hi]

/-- **`W ≥ 1`** for three distinct terminals: the three-rooted minor is a principal minor of the
positive definite pinned Laplacian of `G`, with integer entries. -/
theorem W_pos (hτ : 1 ≤ numTrees src tgt) (hpq : c.p ≠ c.q) (hpr : c.p ≠ c.r) (hqr : c.q ≠ c.r) :
    1 ≤ ((c.N.updateRow ⟨c.q, c.hqx, c.hqy⟩ (Pi.single ⟨c.q, c.hqx, c.hqy⟩ 1)).updateRow
      ⟨c.r, c.hrx, c.hry⟩ (Pi.single ⟨c.r, c.hrx, c.hry⟩ 1)).det := by
  set qh : Wx c.x c.y := ⟨c.q, c.hqx, c.hqy⟩ with hqh
  set rh : Wx c.x c.y := ⟨c.r, c.hrx, c.hry⟩ with hrh
  have hqr' : qh ≠ rh := fun h => hqr (congrArg Subtype.val h)
  rw [det_updateRow_single, updateRow_single_submatrix _ hqr', det_updateRow_single]
  set T := {j : {i : Wx c.x c.y // i ≠ rh} // j ≠ ⟨qh, hqr'⟩}
  set ι : T → V := fun j => j.1.1.1 with hι
  have hιinj : Function.Injective ι := by
    intro j j' h; exact Subtype.ext (Subtype.ext (Subtype.ext h))
  have hιx : ∀ j, ι j ≠ c.x := fun j => j.1.1.2.1
  have hιy : ∀ j, ι j ≠ c.y := fun j => j.1.1.2.2
  have hιr : ∀ j, ι j ≠ c.r := fun j h => j.1.2 (Subtype.ext h)
  have hιq : ∀ j, ι j ≠ c.q := fun j h => j.2 (Subtype.ext (Subtype.ext h))
  -- the minor is a principal submatrix of `L_G`
  have hA : ((c.N.submatrix (Subtype.val : {i // i ≠ rh} → _) Subtype.val).submatrix
      (Subtype.val : T → _) Subtype.val) = (pinLap src tgt univ c.p).submatrix ι ι := by
    ext j j'
    simp only [Matrix.submatrix_apply, N, Matrix.of_apply, c.pinLap_G, Matrix.add_apply,
      Matrix.sum_apply, vecMulVec_apply, Fin.sum_univ_five]
    have hjx := hιx j; have hjy := hιy j; have hjq := hιq j; have hjr := hιr j
    have e0 : ev c.p c.p c.x (ι j) = 0 := by unfold ev; split_ifs <;> simp_all
    have e1 : ev c.p c.x c.y (ι j) = 0 := by unfold ev; split_ifs <;> simp_all
    have e3 : ev c.p c.y c.q (ι j) = 0 := by unfold ev; split_ifs <;> simp_all
    have e4 : ev c.p c.y c.r (ι j) = 0 := by unfold ev; split_ifs <;> simp_all
    simp [e0, e1, e3, e4]
    rfl
  rw [hA]
  have hpd : (pinLap src tgt univ c.p).PosDef := by
    apply (pinLap_posSemidef src tgt univ c.p).posDef_iff_det_ne_zero.2
    rw [det_pinLap_univ]; exact_mod_cast (show numTrees src tgt ≠ 0 by omega)
  have hpos := (hpd.submatrix hιinj).det_pos
  obtain ⟨z, hz⟩ := det_int_of_int ((pinLap src tgt univ c.p).submatrix ι ι)
    (fun i j => pinLap_int src tgt univ c.p (ι i) (ι j))
  rw [hz] at hpos ⊢
  have : (0 : ℤ) < z := by exact_mod_cast hpos
  exact_mod_cast (show (1 : ℤ) ≤ z by omega)

set_option maxHeartbeats 8000000 in
/-- **(U7) core.** -/
theorem main (hloop : ∀ e, src e ≠ tgt e) {f : E} (hf : f ∉ c.Γ) (hτ : 1 ≤ numTrees src tgt) :
    27 * numTrees src tgt + 9 ≤ 25 * Tnm (Fintype.card V) (Fintype.card E) := by
  set M := Tnm (Fintype.card V) (Fintype.card E) with hM
  have hτG := c.tau_G
  have hQ := c.tau_q hf
  have hQM : (numTrees (c.qSrc f) (c.qTgt f) : ℝ) ≤ M := by
    exact_mod_cast le_Tnm _ _ (c.q_loopless hloop hf)
  have triM : ∀ a u w : V, a ≠ c.x → a ≠ c.y → u ≠ c.x → u ≠ c.y → w ≠ c.x → w ≠ c.y →
      (numTrees (c.triSrc a u w) (c.triTgt a u w) : ℝ) ≤ M := by
    intro a u w h1 h2 h3 h4 h5 h6
    exact_mod_cast le_Tnm _ _ (c.tri_loopless hloop h1 h2 h3 h6)
  obtain ⟨k0, hk0⟩ := c.d0_nat
  have hτR : (1 : ℝ) ≤ numTrees src tgt := by exact_mod_cast hτ
  suffices h : (27 * (numTrees src tgt : ℝ) + 9) ≤ 25 * M by exact_mod_cast h
  set N := c.N with hN
  by_cases hpq : c.p = c.q
  · by_cases hpr : c.p = c.r
    · -- one terminal
      have hq0 : c.h c.q = 0 := by rw [← hpq]; exact c.h_p
      have hr0 : c.h c.r = 0 := by rw [← hpr]; exact c.h_p
      rw [hq0, hr0] at hτG
      simp only [vecMulVec_zero, add_zero, sub_zero, smul_zero] at hτG
      rw [hk0] at hτG hQ
      have : (1 : ℝ) ≤ k0 := by
        have : (0 : ℝ) < k0 := by linarith
        exact_mod_cast (show 1 ≤ k0 by exact_mod_cast this)
      linarith
    · -- `p = q ≠ r`
      have hq0 : c.h c.q = 0 := by rw [← hpq]; exact c.h_p
      set rh : Wx c.x c.y := ⟨c.r, c.hrx, c.hry⟩
      have hr1 : c.h c.r = Pi.single rh 1 := c.h_single c.hrx c.hry (Ne.symm hpr)
      have hG' : N + vecMulVec (c.h c.q) (c.h c.q) + vecMulVec (c.h c.r) (c.h c.r)
          - (3 / 8 : ℝ) • vecMulVec (c.h c.q + c.h c.r) (c.h c.q + c.h c.r)
          = N + (5 / 8 : ℝ) • vecMulVec (Pi.single rh 1) (Pi.single rh 1) := by
        rw [hq0, hr1]; ext i j; simp [vecMulVec_apply]; ring
      rw [hG', det_add_smul_single] at hτG
      have hS := c.tau_tri (a := c.p) (u := c.r) (w := c.r) c.hpx c.hpy c.hrx c.hry c.hrx c.hry
      have hS' : N + (2 : ℝ) • vecMulVec (c.h c.p) (c.h c.p) + vecMulVec (c.h c.r) (c.h c.r)
          + vecMulVec (c.h c.r) (c.h c.r)
          - (1 / 8 : ℝ) • ((3 : ℝ) • vecMulVec (c.h c.p + c.h c.r) (c.h c.p + c.h c.r)
              + (3 : ℝ) • vecMulVec (c.h c.p + c.h c.r) (c.h c.p + c.h c.r)
              + vecMulVec (c.h c.p + c.h c.r) (c.h c.p + c.h c.r)
              + vecMulVec (c.h c.p + c.h c.r) (c.h c.p + c.h c.r))
          = N + (1 : ℝ) • vecMulVec (Pi.single rh 1) (Pi.single rh 1) := by
        rw [c.h_p, hr1]; ext i j; simp [vecMulVec_apply]; ring
      rw [hS', det_add_smul_single] at hS
      have hSM := triM c.p c.r c.r c.hpx c.hpy c.hrx c.hry c.hrx c.hry
      obtain ⟨kr, hkr⟩ := c.dv_nat rh
      rw [hk0, hkr] at hτG hS
      rw [hk0] at hQ
      rcases Nat.eq_zero_or_pos k0 with h0 | h0
      · rw [h0] at hτG hS hQ
        push_cast at hτG hS
        have : (1 : ℝ) ≤ kr := by
          have : (0 : ℝ) < kr := by nlinarith
          exact_mod_cast (show 1 ≤ kr by exact_mod_cast this)
        nlinarith
      · have : (1 : ℝ) ≤ k0 := by exact_mod_cast h0
        nlinarith
  · by_cases hpr : c.p = c.r
    · -- `p = r ≠ q`
      have hr0 : c.h c.r = 0 := by rw [← hpr]; exact c.h_p
      set qh : Wx c.x c.y := ⟨c.q, c.hqx, c.hqy⟩
      have hq1 : c.h c.q = Pi.single qh 1 := c.h_single c.hqx c.hqy (Ne.symm hpq)
      have hG' : N + vecMulVec (c.h c.q) (c.h c.q) + vecMulVec (c.h c.r) (c.h c.r)
          - (3 / 8 : ℝ) • vecMulVec (c.h c.q + c.h c.r) (c.h c.q + c.h c.r)
          = N + (5 / 8 : ℝ) • vecMulVec (Pi.single qh 1) (Pi.single qh 1) := by
        rw [hr0, hq1]; ext i j; simp [vecMulVec_apply]; ring
      rw [hG', det_add_smul_single] at hτG
      have hS := c.tau_tri (a := c.p) (u := c.q) (w := c.q) c.hpx c.hpy c.hqx c.hqy c.hqx c.hqy
      have hS' : N + (2 : ℝ) • vecMulVec (c.h c.p) (c.h c.p) + vecMulVec (c.h c.q) (c.h c.q)
          + vecMulVec (c.h c.q) (c.h c.q)
          - (1 / 8 : ℝ) • ((3 : ℝ) • vecMulVec (c.h c.p + c.h c.q) (c.h c.p + c.h c.q)
              + (3 : ℝ) • vecMulVec (c.h c.p + c.h c.q) (c.h c.p + c.h c.q)
              + vecMulVec (c.h c.p + c.h c.q) (c.h c.p + c.h c.q)
              + vecMulVec (c.h c.p + c.h c.q) (c.h c.p + c.h c.q))
          = N + (1 : ℝ) • vecMulVec (Pi.single qh 1) (Pi.single qh 1) := by
        rw [c.h_p, hq1]; ext i j; simp [vecMulVec_apply]; ring
      rw [hS', det_add_smul_single] at hS
      have hSM := triM c.p c.q c.q c.hpx c.hpy c.hqx c.hqy c.hqx c.hqy
      obtain ⟨kq, hkq⟩ := c.dv_nat qh
      rw [hk0, hkq] at hτG hS
      rw [hk0] at hQ
      rcases Nat.eq_zero_or_pos k0 with h0 | h0
      · rw [h0] at hτG hS hQ
        push_cast at hτG hS
        have : (1 : ℝ) ≤ kq := by
          have : (0 : ℝ) < kq := by nlinarith
          exact_mod_cast (show 1 ≤ kq by exact_mod_cast this)
        nlinarith
      · have : (1 : ℝ) ≤ k0 := by exact_mod_cast h0
        nlinarith
    · set qh : Wx c.x c.y := ⟨c.q, c.hqx, c.hqy⟩
      have hq1 : c.h c.q = Pi.single qh 1 := c.h_single c.hqx c.hqy (Ne.symm hpq)
      by_cases hqr : c.q = c.r
      · -- `q = r ≠ p`
        have hr1 : c.h c.r = Pi.single qh 1 := by rw [← hqr]; exact hq1
        have hG' : N + vecMulVec (c.h c.q) (c.h c.q) + vecMulVec (c.h c.r) (c.h c.r)
            - (3 / 8 : ℝ) • vecMulVec (c.h c.q + c.h c.r) (c.h c.q + c.h c.r)
            = N + (1 / 2 : ℝ) • vecMulVec (Pi.single qh 1) (Pi.single qh 1) := by
          rw [hr1, hq1]; ext i j; simp [vecMulVec_apply]; ring
        rw [hG', det_add_smul_single] at hτG
        have hS := c.tau_tri (a := c.p) (u := c.q) (w := c.q) c.hpx c.hpy c.hqx c.hqy c.hqx c.hqy
        have hS' : N + (2 : ℝ) • vecMulVec (c.h c.p) (c.h c.p) + vecMulVec (c.h c.q) (c.h c.q)
            + vecMulVec (c.h c.q) (c.h c.q)
            - (1 / 8 : ℝ) • ((3 : ℝ) • vecMulVec (c.h c.p + c.h c.q) (c.h c.p + c.h c.q)
                + (3 : ℝ) • vecMulVec (c.h c.p + c.h c.q) (c.h c.p + c.h c.q)
                + vecMulVec (c.h c.p + c.h c.q) (c.h c.p + c.h c.q)
                + vecMulVec (c.h c.p + c.h c.q) (c.h c.p + c.h c.q))
            = N + (1 : ℝ) • vecMulVec (Pi.single qh 1) (Pi.single qh 1) := by
          rw [c.h_p, hq1]; ext i j; simp [vecMulVec_apply]; ring
        rw [hS', det_add_smul_single] at hS
        have hSM := triM c.p c.q c.q c.hpx c.hpy c.hqx c.hqy c.hqx c.hqy
        obtain ⟨kq, hkq⟩ := c.dv_nat qh
        rw [hk0, hkq] at hτG hS
        rw [hk0] at hQ
        rcases Nat.eq_zero_or_pos k0 with h0 | h0
        · rw [h0] at hτG hS hQ
          push_cast at hτG hS
          have : (1 : ℝ) ≤ kq := by
            have : (0 : ℝ) < kq := by nlinarith
            exact_mod_cast (show 1 ≤ kq by exact_mod_cast this)
          nlinarith
        · have : (1 : ℝ) ≤ k0 := by exact_mod_cast h0
          nlinarith
      · -- three distinct terminals
        set rh : Wx c.x c.y := ⟨c.r, c.hrx, c.hry⟩
        have hr1 : c.h c.r = Pi.single rh 1 := c.h_single c.hrx c.hry (Ne.symm hpr)
        have hqr' : qh ≠ rh := fun h => hqr (congrArg Subtype.val h)
        have tp := c.tau_tri (a := c.p) (u := c.q) (w := c.r) c.hpx c.hpy c.hqx c.hqy c.hrx c.hry
        have tq := c.tau_tri (a := c.q) (u := c.p) (w := c.r) c.hqx c.hqy c.hpx c.hpy c.hrx c.hry
        have tr := c.tau_tri (a := c.r) (u := c.p) (w := c.q) c.hrx c.hry c.hpx c.hpy c.hqx c.hqy
        have nG : (numTrees src tgt : ℝ) = 8 * (N + (5 / 8 : ℝ) • vecMulVec (Pi.single qh 1) (Pi.single qh 1)
            + (5 / 8 : ℝ) • vecMulVec (Pi.single rh 1) (Pi.single rh 1)
            + (-3 / 8 : ℝ) • (vecMulVec (Pi.single qh 1) (Pi.single rh 1)
              + vecMulVec (Pi.single rh 1) (Pi.single qh 1))).det :=
          hτG.trans (by rw [hq1, hr1]; congr 2; ext i j; simp [vecMulVec_apply]; ring)
        have np : (numTrees (c.triSrc c.p c.q c.r) (c.triTgt c.p c.q c.r) : ℝ)
            = 8 * (N + (5 / 8 : ℝ) • vecMulVec (Pi.single qh 1) (Pi.single qh 1)
            + (5 / 8 : ℝ) • vecMulVec (Pi.single rh 1) (Pi.single rh 1)
            + (-1 / 8 : ℝ) • (vecMulVec (Pi.single qh 1) (Pi.single rh 1)
              + vecMulVec (Pi.single rh 1) (Pi.single qh 1))).det :=
          tp.trans (by rw [c.h_p, hq1, hr1]; congr 2; ext i j; simp [vecMulVec_apply]; ring)
        have nq : (numTrees (c.triSrc c.q c.p c.r) (c.triTgt c.q c.p c.r) : ℝ)
            = 8 * (N + (1 : ℝ) • vecMulVec (Pi.single qh 1) (Pi.single qh 1)
            + (5 / 8 : ℝ) • vecMulVec (Pi.single rh 1) (Pi.single rh 1)
            + (-1 / 2 : ℝ) • (vecMulVec (Pi.single qh 1) (Pi.single rh 1)
              + vecMulVec (Pi.single rh 1) (Pi.single qh 1))).det :=
          tq.trans (by rw [c.h_p, hq1, hr1]; congr 2; ext i j; simp [vecMulVec_apply]; ring)
        have nr : (numTrees (c.triSrc c.r c.p c.q) (c.triTgt c.r c.p c.q) : ℝ)
            = 8 * (N + (5 / 8 : ℝ) • vecMulVec (Pi.single qh 1) (Pi.single qh 1)
            + (1 : ℝ) • vecMulVec (Pi.single rh 1) (Pi.single rh 1)
            + (-1 / 2 : ℝ) • (vecMulVec (Pi.single qh 1) (Pi.single rh 1)
              + vecMulVec (Pi.single rh 1) (Pi.single qh 1))).det :=
          tr.trans (by rw [c.h_p, hq1, hr1]; congr 2; ext i j; simp [vecMulVec_apply]; ring)
        rw [det_two_rows N hqr'] at nG np nq nr
        have mp := triM c.p c.q c.r c.hpx c.hpy c.hqx c.hqy c.hrx c.hry
        have mq := triM c.q c.p c.r c.hqx c.hqy c.hpx c.hpy c.hrx c.hry
        have mr := triM c.r c.p c.q c.hrx c.hry c.hpx c.hpy c.hqx c.hqy
        have hW := c.W_pos hτ hpq hpr hqr
        -- the identity `s_p + 10 s_q + 10 s_r + 4 q = 27 t + 9 W`
        linarith

end Conf34

end KStruct
