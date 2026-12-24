module

public import KStruct.Parallel

/- Module-system port for Palomar. See NOTICE for source and changes. -/
@[expose] public section


/-!
# (T6) Two degree-3 vertices joined by a double edge: `8 τ(G) ≤ 7 T(n, m)`

Setting: a loopless multigraph `G` with two vertices `x, y` joined by exactly two parallel edges
`e₁, e₂`, a third edge `e_x = x–p` at `x`, a third edge `e_y = y–q` at `y`, all other edges avoiding
`x, y` (this is what "`x, y` have degree 3 and are joined by exactly two edges" means, see
`deg3_structure`), and one more edge `f = a–b` (it exists when `m ≥ 5`).

Two rewirings of `G` on the same vertex and edge types (so with the same `n` and `m`):
* `S`: the edges `e_x, e₁, e₂, e_y` become the 4-cycle `p–x–q`, `p–y–q`;
* `C`: the edges `e_x, e₁, e₂, e_y, f` become `K₄ − e` on `a, x, b, y` with `a, b` non-adjacent:
  `a–x, a–y, b–x, b–y, x–y`.

`numTrees_gadget_identity` : `8 τ(G) = 4 τ(S) + 3 τ(C)`.

Proof (matrix form of the coordinator's reconstruction `τ(G) = 5A + 2B`, `τ(S) = 4A + 4B`,
`τ(C) = 8A`).  Pin the three Laplacians at `q`.  In each, `x, y` touch only gadget edges; the Schur
complement onto the other vertices is `N + c e_p e_pᵀ` (`N` the pinned Laplacian of the rest of `G`,
`e_p` the unit vector at `p`, zero if `p = q`) with `(det D, c) = (5, 2/5), (4, 1)` for `G`, `S`,
and `N` itself, with `det D = 8`, for `C` (there the gadget's Schur complement restores the deleted
edge `f`).  `c ↦ det (N + c e_p e_pᵀ)` is affine, and `4·4(α + β) + 3·8 α = 8·5 (α + 2β/5)`.

`eight_tau_le_seven_Tnm` : hence `8 τ(G) ≤ 7 T(n, m)`, where `T(n, m)` (`Tnm`) is the largest number of
spanning trees of a loopless multigraph with exactly `n` vertices and `m` edges, and also
`8 τ(G) ≤ 7 T(m)`.

Credits: the statement and the gadget argument — Filip Majchrzak's work with GPT (OpenAI);
reconstruction (coordinating Claude session) and formalisation — Claude sessions.
-/

open Matrix Finset Kenyon Delta5

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace KStruct

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-! ### Incidence vectors and the decomposition of the pinned Laplacian -/

/-- Incidence vector of an edge `u → w`, pinned at `q`. -/
def ev (q u w : V) : V → ℝ := fun a =>
  if a = q then 0 else (if a = w then 1 else 0) - (if a = u then 1 else 0)

theorem incR_eq_ev (src tgt : E → V) (q : V) (e : E) :
    incR src tgt {q} e = ev q (src e) (tgt e) := by
  funext a
  simp only [incR, inc, ev, Finset.mem_singleton]
  simp only [@eq_comm _ (tgt e) a, @eq_comm _ (src e) a]

theorem vm_swap (q u w : V) :
    vecMulVec (ev q w u) (ev q w u) = vecMulVec (ev q u w) (ev q u w) := by
  have : ev q w u = -ev q u w := by
    funext a; simp only [ev, Pi.neg_apply]; split_ifs <;> ring
  rw [this, vecMulVec_neg_neg]

theorem vm_of_ends {src tgt : E → V} {e : E} {u w : V} (q : V)
    (h : (src e = u ∧ tgt e = w) ∨ (src e = w ∧ tgt e = u)) :
    vecMulVec (incR src tgt {q} e) (incR src tgt {q} e) = vecMulVec (ev q u w) (ev q u w) := by
  rw [incR_eq_ev]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, vm_swap]

theorem pinLap_decomp (src tgt : E → V) (q : V) (Γ : Finset E) :
    pinLap src tgt univ q
      = pinLap src tgt (univ \ Γ) q
        + ∑ e ∈ Γ, vecMulVec (incR src tgt {q} e) (incR src tgt {q} e) := by
  simp only [pinLap, redMat, one_smul]
  rw [← Finset.sum_sdiff (Finset.subset_univ Γ)]
  abel

/-- A vertex `z ≠ q` touched by no edge of `Es` has a zero row and column. -/
theorem pinLap_zero {src tgt : E → V} {q z : V} {Es : Finset E} (hz : z ≠ q)
    (h : ∀ e ∈ Es, src e ≠ z ∧ tgt e ≠ z) (a : V) :
    pinLap src tgt Es q a z = 0 ∧ pinLap src tgt Es q z a = 0 := by
  have hinc : ∀ e ∈ Es, incR src tgt {q} e z = 0 := by
    intro e he
    rw [incR_eq_ev]
    simp [ev, hz, Ne.symm (h e he).1, Ne.symm (h e he).2]
  have hd : ∀ b : V, (Matrix.diagonal fun c => if c ∈ ({q} : Finset V) then (1 : ℝ) else 0) b z = 0
      ∧ (Matrix.diagonal fun c => if c ∈ ({q} : Finset V) then (1 : ℝ) else 0) z b = 0 := by
    intro b
    by_cases hb : b = z
    · subst hb; simp [hz]
    · simp [Matrix.diagonal_apply_ne _ hb, Matrix.diagonal_apply_ne _ (Ne.symm hb)]
  refine ⟨?_, ?_⟩
  · simp only [pinLap, redMat, Matrix.add_apply, one_smul, Matrix.sum_apply, vecMulVec_apply]
    rw [(hd a).1, Finset.sum_eq_zero (fun e he => by rw [hinc e he, mul_zero]), add_zero]
  · simp only [pinLap, redMat, Matrix.add_apply, one_smul, Matrix.sum_apply, vecMulVec_apply]
    rw [(hd a).2, Finset.sum_eq_zero (fun e he => by rw [hinc e he, zero_mul]), add_zero]

/-! ### Schur complement on two vertices -/

/-- The vertices other than `x, y`. -/
abbrev Wx (x y : V) := {v : V // v ≠ x ∧ v ≠ y}

/-- `V ≃ (V − {x, y}) ⊕ {x, y}`. -/
def eV (x y : V) (hxy : x ≠ y) : Wx x y ⊕ Fin 2 ≃ V where
  toFun := Sum.elim Subtype.val ![x, y]
  invFun v := if hx : v = x then Sum.inr 0 else if hy : v = y then Sum.inr 1 else Sum.inl ⟨v, hx, hy⟩
  left_inv := by
    rintro (w | k)
    · simp [w.2.1, w.2.2]
    · fin_cases k
      · simp
      · simp [Ne.symm hxy]
  right_inv := by
    intro v
    by_cases hx : v = x
    · subst hx; simp
    · by_cases hy : v = y
      · subst hy; simp [hx]
      · simp [hx, hy]

/-- **Two-vertex gadget lemma.** If `P` vanishes on the rows and columns of `x, y`, the determinant
of `P + ∑ gᵢ gᵢᵀ` is `det D` times the determinant of the Schur complement. -/
theorem det_gadget {k : ℕ} (x y : V) (hxy : x ≠ y) (P : Matrix V V ℝ) (g : Fin k → V → ℝ)
    (hPx : ∀ a, P a x = 0 ∧ P x a = 0) (hPy : ∀ a, P a y = 0 ∧ P y a = 0)
    (Dinv : Matrix (Fin 2) (Fin 2) ℝ)
    (hD : (of fun l l' => ∑ i, g i (![x, y] l) * g i (![x, y] l')) * Dinv = 1) :
    (P + ∑ i, vecMulVec (g i) (g i)).det
      = (of fun l l' => ∑ i, g i (![x, y] l) * g i (![x, y] l')).det *
        ((of fun w w' : Wx x y => P w.1 w'.1 + ∑ i, g i w.1 * g i w'.1)
          - (of fun (w : Wx x y) l => ∑ i, g i w.1 * g i (![x, y] l)) * Dinv
            * (of fun l (w : Wx x y) => ∑ i, g i (![x, y] l) * g i w.1)).det := by
  set D : Matrix (Fin 2) (Fin 2) ℝ := of fun l l' => ∑ i, g i (![x, y] l) * g i (![x, y] l')
    with hDdef
  let _ : Invertible D := invertibleOfRightInverse D Dinv hD
  rw [← Matrix.det_submatrix_equiv_self (eV x y hxy)]
  have hblk : (P + ∑ i, vecMulVec (g i) (g i)).submatrix (eV x y hxy) (eV x y hxy)
      = fromBlocks (of fun w w' : Wx x y => P w.1 w'.1 + ∑ i, g i w.1 * g i w'.1)
          (of fun (w : Wx x y) l => ∑ i, g i w.1 * g i (![x, y] l))
          (of fun l (w : Wx x y) => ∑ i, g i (![x, y] l) * g i w.1) D := by
    ext (w | l) (w' | l')
    · simp [eV, Matrix.add_apply, Matrix.sum_apply, vecMulVec_apply]
    · fin_cases l' <;> simp [eV, Matrix.add_apply, Matrix.sum_apply, vecMulVec_apply, hPx, hPy]
    · fin_cases l <;> simp [eV, Matrix.add_apply, Matrix.sum_apply, vecMulVec_apply, hPx, hPy]
    · fin_cases l <;> fin_cases l' <;>
        simp [eV, hDdef, Matrix.add_apply, Matrix.sum_apply, vecMulVec_apply, hPx, hPy]
  rw [hblk, det_fromBlocks₂₂]
  rfl

/-- Determinant of a diagonal rank-one update is affine in the coefficient. -/
theorem det_add_smul_single {n : Type} [Fintype n] [DecidableEq n] (N : Matrix n n ℝ) (j : n)
    (c : ℝ) :
    (N + c • vecMulVec (Pi.single j 1) (Pi.single j 1)).det
      = N.det + c * (N.updateRow j (Pi.single j 1)).det := by
  have h : N + c • vecMulVec (Pi.single j 1) (Pi.single j 1)
      = N.updateRow j (N j + c • Pi.single j 1) := by
    ext i l
    by_cases hij : i = j
    · subst hij; simp [vecMulVec_apply, Pi.single_apply]
    · simp [updateRow_ne hij, vecMulVec_apply, Pi.single_apply, hij]
  rw [h, det_updateRow_add, det_updateRow_smul, updateRow_eq_self]

/-- Unit vector at `u` on `V − {x, y}`, zero if `u = q`. -/
def hat (x y q u : V) : Wx x y → ℝ := fun w => if w.1 = q then 0 else if w.1 = u then 1 else 0

theorem det_hat_affine (x y q u : V) (hux : u ≠ x) (huy : u ≠ y) (N : Matrix (Wx x y) (Wx x y) ℝ) :
    ∃ β : ℝ, ∀ c : ℝ, (N + c • vecMulVec (hat x y q u) (hat x y q u)).det = N.det + c * β := by
  by_cases huq : u = q
  · refine ⟨0, fun c => ?_⟩
    have : hat x y q u = 0 := by
      funext w; simp only [hat, Pi.zero_apply]; split_ifs with h1 h2 <;> simp_all
    rw [this]; simp
  · have : hat x y q u = Pi.single ⟨u, hux, huy⟩ 1 := by
      funext w
      simp only [hat, Pi.single_apply]
      by_cases h1 : w.1 = q
      · have : w ≠ ⟨u, hux, huy⟩ := fun h => huq (by rw [← h1, h])
        simp [h1, this]
      · by_cases h2 : w.1 = u
        · have : w = ⟨u, hux, huy⟩ := Subtype.ext h2
          simp [h1, h2, this, huq]
        · have : w ≠ ⟨u, hux, huy⟩ := fun h => h2 (by rw [h])
          simp [h1, h2, this]
    refine ⟨(N.updateRow ⟨u, hux, huy⟩ (Pi.single ⟨u, hux, huy⟩ 1)).det, fun c => ?_⟩
    rw [this, det_add_smul_single]

theorem ev_W (x y q u v : V) (w : Wx x y) : ev q u v w.1 = hat x y q v w - hat x y q u w := by
  simp only [ev, hat]; split_ifs <;> ring

theorem hat_x (x y q : V) (w : Wx x y) : hat x y q x w = 0 := by simp [hat, w.2.1]
theorem hat_y (x y q : V) (w : Wx x y) : hat x y q y w = 0 := by simp [hat, w.2.2]
theorem hat_q (x y q : V) (w : Wx x y) : hat x y q q w = 0 := by simp [hat]

/-! ### The three multigraphs -/

section Main

open Function

/-- `S`: `e_x, e₁, e₂, e_y` become `p→x, x→q, p→y, y→q`. -/
def srcS (src : E → V) (ex e1 e2 ey : E) (x y p : V) : E → V :=
  update (update (update (update src ex p) e1 x) e2 p) ey y

def tgtS (tgt : E → V) (ex e1 e2 ey : E) (x y q : V) : E → V :=
  update (update (update (update tgt ex x) e1 q) e2 y) ey q

/-- `C`: `f, e_x, e₁, e₂, e_y` become `x→y, a→x, a→y, b→x, b→y` (`K₄ − e`, `a, b` non-adjacent). -/
def srcC (src : E → V) (ex e1 e2 ey f : E) (x a b : V) : E → V :=
  update (update (update (update (update src ex a) e1 a) e2 b) ey b) f x

def tgtC (tgt : E → V) (ex e1 e2 ey f : E) (x y : V) : E → V :=
  update (update (update (update (update tgt ex x) e1 y) e2 x) ey y) f y

variable {src tgt : E → V} {x y p q : V} {ex e1 e2 ey f : E}

set_option maxHeartbeats 4000000 in
/-- **Gadget identity** `8 τ(G) = 4 τ(S) + 3 τ(C)`. -/
theorem numTrees_gadget_identity (hloop : ∀ e, src e ≠ tgt e)
    (hxy : x ≠ y) (hpx : p ≠ x) (hpy : p ≠ y) (hqx : q ≠ x) (hqy : q ≠ y)
    (hx1 : ex ≠ e1) (hx2 : ex ≠ e2) (hxy' : ex ≠ ey) (h12 : e1 ≠ e2) (h1y : e1 ≠ ey)
    (h2y : e2 ≠ ey) (hfx : f ≠ ex) (hf1 : f ≠ e1) (hf2 : f ≠ e2) (hfy : f ≠ ey)
    (hex : (src ex = x ∧ tgt ex = p) ∨ (src ex = p ∧ tgt ex = x))
    (he1 : (src e1 = x ∧ tgt e1 = y) ∨ (src e1 = y ∧ tgt e1 = x))
    (he2 : (src e2 = x ∧ tgt e2 = y) ∨ (src e2 = y ∧ tgt e2 = x))
    (hey : (src ey = y ∧ tgt ey = q) ∨ (src ey = q ∧ tgt ey = y))
    (havoid : ∀ e, e ≠ ex → e ≠ e1 → e ≠ e2 → e ≠ ey →
      src e ≠ x ∧ src e ≠ y ∧ tgt e ≠ x ∧ tgt e ≠ y) :
    8 * (numTrees src tgt : ℝ)
      = 4 * numTrees (srcS src ex e1 e2 ey x y p) (tgtS tgt ex e1 e2 ey x y q)
        + 3 * numTrees (srcC src ex e1 e2 ey f x (src f) (tgt f))
            (tgtC tgt ex e1 e2 ey f x y) := by
  classical
  set a := src f with ha
  set b := tgt f with hb
  obtain ⟨hax, hay, hbx, hby⟩ := havoid f hfx hf1 hf2 hfy
  have hab : a ≠ b := hloop f
  set Γ : Finset E := {ex, e1, e2, ey} with hΓ
  have hnotΓ : ∀ e, e ∉ Γ → e ≠ ex ∧ e ≠ e1 ∧ e ≠ e2 ∧ e ≠ ey := by
    intro e he; simp only [hΓ, Finset.mem_insert, Finset.mem_singleton] at he; tauto
  have hfΓ : f ∉ Γ := by simp only [hΓ, Finset.mem_insert, Finset.mem_singleton]; tauto
  set P := pinLap src tgt (univ \ Γ) q with hP
  have hPx : ∀ c, P c x = 0 ∧ P x c = 0 := fun c =>
    pinLap_zero (Ne.symm hqx) (fun e he => by
      obtain ⟨h1, h2, h3, h4⟩ := (fun h => havoid e h.1 h.2.1 h.2.2.1 h.2.2.2)
        (hnotΓ e (Finset.mem_sdiff.1 he).2)
      exact ⟨h1, h3⟩) c
  have hPy : ∀ c, P c y = 0 ∧ P y c = 0 := fun c =>
    pinLap_zero (Ne.symm hqy) (fun e he => by
      obtain ⟨h1, h2, h3, h4⟩ := (fun h => havoid e h.1 h.2.1 h.2.2.1 h.2.2.2)
        (hnotΓ e (Finset.mem_sdiff.1 he).2)
      exact ⟨h2, h4⟩) c
  -- facts for the evaluations
  have fx1 : x ≠ q := Ne.symm hqx
  have fy1 : y ≠ q := Ne.symm hqy
  have fx2 : x ≠ p := Ne.symm hpx
  have fy2 : y ≠ p := Ne.symm hpy
  have fyx : y ≠ x := Ne.symm hxy
  have fxa : x ≠ a := Ne.symm hax
  have fya : y ≠ a := Ne.symm hay
  have fxb : x ≠ b := Ne.symm hbx
  have fyb : y ≠ b := Ne.symm hby
  set N : Matrix (Wx x y) (Wx x y) ℝ := of fun w w' => P w.1 w'.1 with hN
  set hp := hat x y q p with hhp
  obtain ⟨β, hβ⟩ := det_hat_affine x y q p hpx hpy N
  ------------------------------------------------------------------ G
  set gG : Fin 4 → V → ℝ := ![ev q x p, ev q x y, ev q x y, ev q y q] with hgG
  have gG0 : gG 0 = ev q x p := rfl
  have gG1 : gG 1 = ev q x y := rfl
  have gG2 : gG 2 = ev q x y := rfl
  have gG3 : gG 3 = ev q y q := rfl
  have hLG : pinLap src tgt univ q = P + ∑ i, vecMulVec (gG i) (gG i) := by
    have hsum : ∑ e ∈ Γ, vecMulVec (incR src tgt {q} e) (incR src tgt {q} e)
        = ∑ i, vecMulVec (gG i) (gG i) := by
      rw [hΓ, Finset.sum_insert (by simp [hx1, hx2, hxy']), Finset.sum_insert (by simp [h12, h1y]),
        Finset.sum_insert (by simp [h2y]), Finset.sum_singleton,
        vm_of_ends q hex, vm_of_ends q he1, vm_of_ends q he2, vm_of_ends q hey]
      simp [Fin.sum_univ_four, hgG, add_assoc]
    rw [pinLap_decomp src tgt q Γ, hsum]
  have hDG : (of fun l l' => ∑ i, gG i (![x, y] l) * gG i (![x, y] l')) = !![3, -2; -2, 3] := by
    ext l l'; fin_cases l <;> fin_cases l' <;>
      simp [hgG, ev, Fin.sum_univ_four, fx1, fy1, fx2, fy2, hxy, fyx] <;> norm_num
  have hτG : (numTrees src tgt : ℝ) = 5 * (N + (2 / 5 : ℝ) • vecMulVec hp hp).det := by
    rw [← det_pinLap_univ src tgt q, hLG,
      det_gadget x y hxy P gG hPx hPy !![3 / 5, 2 / 5; 2 / 5, 3 / 5]
        (by rw [hDG]; ext l l'; fin_cases l <;> fin_cases l' <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num),
      hDG, Matrix.det_fin_two_of]
    congr 1
    · norm_num
    · congr 1
      ext w w'
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_four, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, hN,
        hhp]
      simp only [gG0, gG1, gG2, gG3, ev_W, hat_x, hat_y, hat_q]
      simp [ev, fx1, fy1, fx2, fy2, fxa, fya, fxb, fyb, hxy, fyx]
      ring
  ------------------------------------------------------------------ S
  set sS := srcS src ex e1 e2 ey x y p with hsS
  set tS := tgtS tgt ex e1 e2 ey x y q with htS
  set gS : Fin 4 → V → ℝ := ![ev q p x, ev q x q, ev q p y, ev q y q] with hgS
  have gS0 : gS 0 = ev q p x := rfl
  have gS1 : gS 1 = ev q x q := rfl
  have gS2 : gS 2 = ev q p y := rfl
  have gS3 : gS 3 = ev q y q := rfl
  have hLS : pinLap sS tS univ q = P + ∑ i, vecMulVec (gS i) (gS i) := by
    rw [pinLap_decomp sS tS q Γ]
    have hcong : pinLap sS tS (univ \ Γ) q = P := by
      rw [hP]
      apply redMat_congr
      intro e he
      obtain ⟨n1, n2, n3, n4⟩ := hnotΓ e (Finset.mem_sdiff.1 he).2
      simp [hsS, htS, srcS, tgtS, Function.update_of_ne, n1, n2, n3, n4]
    rw [hcong]
    congr 1
    rw [hΓ, Finset.sum_insert (by simp [hx1, hx2, hxy']), Finset.sum_insert (by simp [h12, h1y]),
      Finset.sum_insert (by simp [h2y]), Finset.sum_singleton]
    simp only [incR_eq_ev, hsS, htS, srcS, tgtS]
    simp [Function.update_apply, hx1, hx2, hxy', h12, h1y, h2y, Ne.symm hx1, Ne.symm hx2,
      Ne.symm hxy', Ne.symm h12, Ne.symm h1y, Ne.symm h2y, Fin.sum_univ_four, hgS, add_assoc]
  have hDS : (of fun l l' => ∑ i, gS i (![x, y] l) * gS i (![x, y] l')) = !![2, 0; 0, 2] := by
    ext l l'; fin_cases l <;> fin_cases l' <;>
      simp [hgS, ev, Fin.sum_univ_four, fx1, fy1, fx2, fy2, hxy, fyx] <;> norm_num
  have hτS : (numTrees sS tS : ℝ) = 4 * (N + (1 : ℝ) • vecMulVec hp hp).det := by
    rw [← det_pinLap_univ sS tS q, hLS,
      det_gadget x y hxy P gS hPx hPy !![1 / 2, 0; 0, 1 / 2]
        (by rw [hDS]; ext l l'; fin_cases l <;> fin_cases l' <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two]),
      hDS, Matrix.det_fin_two_of]
    congr 1
    · norm_num
    · congr 1
      ext w w'
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_four, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, hN,
        hhp]
      simp only [gS0, gS1, gS2, gS3, ev_W, hat_x, hat_y, hat_q]
      simp [ev, fx1, fy1, fx2, fy2, fxa, fya, fxb, fyb, hxy, fyx]
      ring
  ------------------------------------------------------------------ C
  set sC := srcC src ex e1 e2 ey f x a b with hsC
  set tC := tgtC tgt ex e1 e2 ey f x y with htC
  set Γ5 : Finset E := insert f Γ with hΓ5
  set PC := pinLap src tgt (univ \ Γ5) q with hPC
  have hnotΓ5 : ∀ e, e ∉ Γ5 → e ≠ f ∧ e ∉ Γ := by
    intro e he; simp only [hΓ5, Finset.mem_insert] at he
    exact ⟨fun h => he (Or.inl h), fun h => he (Or.inr h)⟩
  have hPCx : ∀ c, PC c x = 0 ∧ PC x c = 0 := fun c =>
    pinLap_zero (Ne.symm hqx) (fun e he => by
      have h := hnotΓ e (hnotΓ5 e (Finset.mem_sdiff.1 he).2).2
      obtain ⟨h1, h2, h3, h4⟩ := havoid e h.1 h.2.1 h.2.2.1 h.2.2.2
      exact ⟨h1, h3⟩) c
  have hPCy : ∀ c, PC c y = 0 ∧ PC y c = 0 := fun c =>
    pinLap_zero (Ne.symm hqy) (fun e he => by
      have h := hnotΓ e (hnotΓ5 e (Finset.mem_sdiff.1 he).2).2
      obtain ⟨h1, h2, h3, h4⟩ := havoid e h.1 h.2.1 h.2.2.1 h.2.2.2
      exact ⟨h2, h4⟩) c
  have hPPC : P = PC + vecMulVec (ev q a b) (ev q a b) := by
    have hfmem : f ∈ univ \ Γ := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hfΓ⟩
    rw [hP, pinLap_erase src tgt hfmem q, incR_eq_ev]
    congr 2
    ext e; simp [hΓ5]
  set gC : Fin 5 → V → ℝ := ![ev q x y, ev q a x, ev q a y, ev q b x, ev q b y] with hgC
  have gC0 : gC 0 = ev q x y := rfl
  have gC1 : gC 1 = ev q a x := rfl
  have gC2 : gC 2 = ev q a y := rfl
  have gC3 : gC 3 = ev q b x := rfl
  have gC4 : gC 4 = ev q b y := rfl
  have hLC : pinLap sC tC univ q = PC + ∑ i, vecMulVec (gC i) (gC i) := by
    rw [pinLap_decomp sC tC q Γ5]
    have hcong : pinLap sC tC (univ \ Γ5) q = PC := by
      rw [hPC]
      apply redMat_congr
      intro e he
      obtain ⟨n0, hn⟩ := hnotΓ5 e (Finset.mem_sdiff.1 he).2
      obtain ⟨n1, n2, n3, n4⟩ := hnotΓ e hn
      simp [hsC, htC, srcC, tgtC, Function.update_of_ne, n0, n1, n2, n3, n4]
    rw [hcong]
    congr 1
    rw [hΓ5, hΓ, Finset.sum_insert (by simp [hfx, hf1, hf2, hfy]),
      Finset.sum_insert (by simp [hx1, hx2, hxy']), Finset.sum_insert (by simp [h12, h1y]),
      Finset.sum_insert (by simp [h2y]), Finset.sum_singleton]
    simp only [incR_eq_ev, hsC, htC, srcC, tgtC]
    simp [Function.update_apply, hx1, hx2, hxy', h12, h1y, h2y, Ne.symm hx1, Ne.symm hx2,
      Ne.symm hxy', Ne.symm h12, Ne.symm h1y, Ne.symm h2y, hfx, hf1, hf2, hfy, Ne.symm hfx,
      Ne.symm hf1, Ne.symm hf2, Ne.symm hfy, Fin.sum_univ_five, hgC, add_assoc]
  have hDC : (of fun l l' => ∑ i, gC i (![x, y] l) * gC i (![x, y] l')) = !![3, -1; -1, 3] := by
    ext l l'; fin_cases l <;> fin_cases l' <;>
      simp [hgC, ev, Fin.sum_univ_five, fx1, fy1, fxa, fya, fxb, fyb, hxy, fyx] <;> norm_num
  have hτC : (numTrees sC tC : ℝ) = 8 * (N + (0 : ℝ) • vecMulVec hp hp).det := by
    rw [← det_pinLap_univ sC tC q, hLC,
      det_gadget x y hxy PC gC hPCx hPCy !![3 / 8, 1 / 8; 1 / 8, 3 / 8]
        (by rw [hDC]; ext l l'; fin_cases l <;> fin_cases l' <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num),
      hDC, Matrix.det_fin_two_of]
    congr 1
    · norm_num
    · congr 1
      ext w w'
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_five, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, hN,
        hPPC, zero_mul, add_zero]
      simp only [gC0, gC1, gC2, gC3, gC4, ev_W, hat_x, hat_y, hat_q]
      simp [ev, fx1, fy1, fx2, fy2, fxa, fya, fxb, fyb, hxy, fyx]
      ring
  rw [hτG, hτS, hτC, hβ, hβ, hβ]
  ring

theorem loopless_S (hloop : ∀ e, src e ≠ tgt e) (hpx : p ≠ x) (hqx : q ≠ x) (hpy : p ≠ y)
    (hqy : q ≠ y) (hx1 : ex ≠ e1) (hx2 : ex ≠ e2) (hxy' : ex ≠ ey) (h12 : e1 ≠ e2)
    (h1y : e1 ≠ ey) (h2y : e2 ≠ ey) :
    ∀ e, srcS src ex e1 e2 ey x y p e ≠ tgtS tgt ex e1 e2 ey x y q e := by
  intro e
  by_cases hy : e = ey
  · subst hy; simp [srcS, tgtS, Ne.symm hqy]
  by_cases h2 : e = e2
  · subst h2; simp [srcS, tgtS, h2y, hpy]
  by_cases h1 : e = e1
  · subst h1; simp [srcS, tgtS, h1y, h12, Ne.symm hqx]
  by_cases hx : e = ex
  · subst hx; simp [srcS, tgtS, hxy', hx2, hx1, hpx]
  simp [srcS, tgtS, hy, h2, h1, hx, hloop e]

theorem loopless_C (hloop : ∀ e, src e ≠ tgt e) (hxy : x ≠ y) (hax : src f ≠ x)
    (hay : src f ≠ y) (hbx : tgt f ≠ x) (hby : tgt f ≠ y) (hx1 : ex ≠ e1) (hx2 : ex ≠ e2)
    (hxy' : ex ≠ ey) (h12 : e1 ≠ e2) (h1y : e1 ≠ ey) (h2y : e2 ≠ ey) (hfx : f ≠ ex)
    (hf1 : f ≠ e1) (hf2 : f ≠ e2) (hfy : f ≠ ey) :
    ∀ e, srcC src ex e1 e2 ey f x (src f) (tgt f) e ≠ tgtC tgt ex e1 e2 ey f x y e := by
  intro e
  by_cases hf : e = f
  · subst hf; simp [srcC, tgtC, hxy]
  by_cases hy : e = ey
  · subst hy; simp [srcC, tgtC, Ne.symm hfy, hby]
  by_cases h2 : e = e2
  · subst h2; simp [srcC, tgtC, Ne.symm hf2, h2y, hbx]
  by_cases h1 : e = e1
  · subst h1; simp [srcC, tgtC, Ne.symm hf1, h1y, h12, hay]
  by_cases hx : e = ex
  · subst hx; simp [srcC, tgtC, Ne.symm hfx, hxy', hx2, hx1, hax]
  simp [srcC, tgtC, hf, hy, h2, h1, hx, hloop e]

end Main

/-! ### `T(n, m)` and the inequality -/

/-- The numbers of spanning trees of loopless multigraphs with `n` vertices and `m` edges. -/
def treeCountsNM (n m : ℕ) : Set ℕ :=
  {k | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (src tgt : E → V),
    Fintype.card V = n ∧ Fintype.card E = m ∧ (∀ e, src e ≠ tgt e) ∧ numTrees src tgt = k}

/-- `T(n, m)`: the largest number of spanning trees of a loopless multigraph with exactly `n`
vertices and `m` edges (`0` if there is none). -/
noncomputable def Tnm (n m : ℕ) : ℕ := sSup (treeCountsNM n m)

theorem treeCountsNM_bdd (n m : ℕ) : BddAbove (treeCountsNM n m) := by
  refine ⟨2 ^ m, ?_⟩
  rintro k ⟨V, E, _, _, src, tgt, -, hE, -, rfl⟩
  rw [← hE]; exact numTrees_le_pow src tgt

theorem le_Tnm {V E : Type} [Fintype V] [Fintype E] (src tgt : E → V)
    (hloop : ∀ e, src e ≠ tgt e) : numTrees src tgt ≤ Tnm (Fintype.card V) (Fintype.card E) :=
  le_csSup (treeCountsNM_bdd _ _) ⟨V, E, inferInstance, inferInstance, src, tgt, rfl, rfl, hloop, rfl⟩

theorem Tnm_le_Tmax {V E : Type} [Fintype V] [Fintype E] (src tgt : E → V)
    (hloop : ∀ e, src e ≠ tgt e) : Tnm (Fintype.card V) (Fintype.card E) ≤ Tmax (Fintype.card E) := by
  refine csSup_le ⟨numTrees src tgt, V, E, inferInstance, inferInstance, src, tgt, rfl, rfl, hloop,
    rfl⟩ ?_
  rintro k ⟨V', E', _, _, s, t, -, hE, hl, rfl⟩
  rw [← hE]; exact le_Tmax s t hl

/-- **(T6) Main theorem.** Let `G` be a loopless multigraph with `m ≥ 5` edges and two vertices
`x, y` of degree `3` joined by exactly two parallel edges.  Then `8 τ(G) ≤ 7 T(n, m)` and
`8 τ(G) ≤ 7 T(m)`. -/
theorem eight_tau_le_seven (src tgt : E → V) (hloop : ∀ e, src e ≠ tgt e)
    (h5 : 5 ≤ Fintype.card E) {x y : V} (hdx : (incE src tgt x).card = 3)
    (hdy : (incE src tgt y).card = 3)
    (h2 : (univ.filter fun e => (src e = x ∧ tgt e = y) ∨ (src e = y ∧ tgt e = x)).card = 2) :
    8 * numTrees src tgt ≤ 7 * Tnm (Fintype.card V) (Fintype.card E) ∧
      8 * numTrees src tgt ≤ 7 * Tmax (Fintype.card E) := by
  classical
  set C := univ.filter fun e => (src e = x ∧ tgt e = y) ∨ (src e = y ∧ tgt e = x) with hCdef
  have hmemC : ∀ e, e ∈ C ↔ (src e = x ∧ tgt e = y) ∨ (src e = y ∧ tgt e = x) := by
    intro e; simp [hCdef]
  have hxy : x ≠ y := by
    intro h; subst h
    obtain ⟨e, he⟩ := Finset.card_pos.1 (show 0 < C.card by omega)
    rcases (hmemC e).1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hloop e (h1.trans h2.symm)
  obtain ⟨e1, e2, h12, hC⟩ := Finset.card_eq_two.1 h2
  have he1 := (hmemC e1).1 (by rw [hC]; simp)
  have he2 := (hmemC e2).1 (by rw [hC]; simp)
  have hCx : C ⊆ incE src tgt x := by
    intro e he; rw [mem_incE]; rcases (hmemC e).1 he with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  have hCy : C ⊆ incE src tgt y := by
    intro e he; rw [mem_incE]; rcases (hmemC e).1 he with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact Or.inr h2
    · exact Or.inl h1
  -- the third edge at `x` and at `y`
  have hthird : ∀ z, C ⊆ incE src tgt z → (incE src tgt z).card = 3 →
      ∃ ez, incE src tgt z \ C = {ez} := by
    intro z hz hdz
    have := Finset.card_sdiff_add_card_eq_card hz
    exact Finset.card_eq_one.1 (by omega)
  obtain ⟨ex, hex⟩ := hthird x hCx hdx
  obtain ⟨ey, hey⟩ := hthird y hCy hdy
  have hexm : ex ∈ incE src tgt x \ C := by rw [hex]; simp
  have heym : ey ∈ incE src tgt y \ C := by rw [hey]; simp
  set p := other src tgt x ex with hp
  set q := other src tgt y ey with hq
  have hexI := mem_incE.1 (Finset.mem_sdiff.1 hexm).1
  have heyI := mem_incE.1 (Finset.mem_sdiff.1 heym).1
  have hexC := (Finset.mem_sdiff.1 hexm).2
  have heyC := (Finset.mem_sdiff.1 heym).2
  have hexe : (src ex = x ∧ tgt ex = p) ∨ (src ex = p ∧ tgt ex = x) := by
    simp only [hp, other]
    by_cases hs : src ex = x
    · exact Or.inl ⟨hs, by rw [if_pos hs]⟩
    · exact Or.inr ⟨by rw [if_neg hs], hexI.resolve_left hs⟩
  have heye : (src ey = y ∧ tgt ey = q) ∨ (src ey = q ∧ tgt ey = y) := by
    simp only [hq, other]
    by_cases hs : src ey = y
    · exact Or.inl ⟨hs, by rw [if_pos hs]⟩
    · exact Or.inr ⟨by rw [if_neg hs], heyI.resolve_left hs⟩
  have hpx : p ≠ x := other_ne (hloop ex) hexI
  have hqy : q ≠ y := other_ne (hloop ey) heyI
  have hpy : p ≠ y := by
    intro h; apply hexC; rw [hmemC]; rw [h] at hexe; exact hexe
  have hqx : q ≠ x := by
    intro h; apply heyC; rw [hmemC]; rw [h] at heye
    rcases heye with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
  have he1C : e1 ∈ C := by rw [hC]; simp
  have he2C : e2 ∈ C := by rw [hC]; simp
  have hx1 : ex ≠ e1 := fun h => hexC (h ▸ he1C)
  have hx2 : ex ≠ e2 := fun h => hexC (h ▸ he2C)
  have hy1 : ey ≠ e1 := fun h => heyC (h ▸ he1C)
  have hy2 : ey ≠ e2 := fun h => heyC (h ▸ he2C)
  have hxy' : ex ≠ ey := by
    intro h
    rw [← h] at heyI
    rcases hexe with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases heyI with h3 | h3
    · exact hxy (h1.symm.trans h3)
    · exact hpy (h2.symm.trans h3)
    · exact hpy (h1.symm.trans h3)
    · exact hxy (h2.symm.trans h3)
  -- the other edges avoid `x` and `y`
  have havoid : ∀ e, e ≠ ex → e ≠ e1 → e ≠ e2 → e ≠ ey →
      src e ≠ x ∧ src e ≠ y ∧ tgt e ≠ x ∧ tgt e ≠ y := by
    intro e n1 n2 n3 n4
    have hnC : e ∉ C := by rw [hC]; simp [n2, n3]
    have hx : ¬ (src e = x ∨ tgt e = x) := by
      intro h
      have : e ∈ incE src tgt x \ C := Finset.mem_sdiff.2 ⟨mem_incE.2 h, hnC⟩
      rw [hex] at this; exact n1 (Finset.mem_singleton.1 this)
    have hy : ¬ (src e = y ∨ tgt e = y) := by
      intro h
      have : e ∈ incE src tgt y \ C := Finset.mem_sdiff.2 ⟨mem_incE.2 h, hnC⟩
      rw [hey] at this; exact n4 (Finset.mem_singleton.1 this)
    push_neg at hx hy
    exact ⟨hx.1, hy.1, hx.2, hy.2⟩
  -- a fifth edge
  obtain ⟨f, -, hfΓ⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({ex, e1, e2, ey} : Finset E)) (t := univ) (by
      rw [Finset.card_univ]
      have : ({ex, e1, e2, ey} : Finset E).card ≤ 4 := by
        refine (Finset.card_insert_le _ _).trans ?_
        refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
        refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
        simp
      omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hfΓ
  obtain ⟨hfx, hf1, hf2, hfy⟩ := hfΓ
  obtain ⟨hax, hay, hbx, hby⟩ := havoid f hfx hf1 hf2 hfy
  have hid := numTrees_gadget_identity (f := f) hloop hxy hpx hpy hqx hqy hx1 hx2 hxy' h12
    (Ne.symm hy1) (Ne.symm hy2) hfx hf1 hf2 hfy hexe he1 he2 heye havoid
  have hS := le_Tnm _ _ (loopless_S hloop hpx hqx hpy hqy hx1 hx2 hxy' h12 (Ne.symm hy1)
    (Ne.symm hy2) (src := src) (tgt := tgt))
  have hCC := le_Tnm _ _ (loopless_C hloop hxy hax hay hbx hby hx1 hx2 hxy' h12 (Ne.symm hy1)
    (Ne.symm hy2) hfx hf1 hf2 hfy)
  have hid' : 8 * numTrees src tgt
      = 4 * numTrees (srcS src ex e1 e2 ey x y p) (tgtS tgt ex e1 e2 ey x y q)
        + 3 * numTrees (srcC src ex e1 e2 ey f x (src f) (tgt f)) (tgtC tgt ex e1 e2 ey f x y) := by
    exact_mod_cast hid
  have h1 : 8 * numTrees src tgt ≤ 7 * Tnm (Fintype.card V) (Fintype.card E) := by omega
  exact ⟨h1, h1.trans (Nat.mul_le_mul_left 7 (Tnm_le_Tmax src tgt hloop))⟩

end KStruct
