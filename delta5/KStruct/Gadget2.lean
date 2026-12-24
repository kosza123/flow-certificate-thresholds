module

public import KStruct.Lex

/- Module-system port for Palomar. See NOTICE for source and changes. -/
@[expose] public section


/-!
# (U4) A double edge `u = v` with a common neighbour `w` of degree `2`: `8 τ(G) ≤ 7 T(m)`

Setting: `u, v` joined by exactly two edges `e₁, e₂`; a vertex `w` with exactly two edges
`f₁ = u–w`, `f₂ = w–v`; `m ≥ 5` (no degree condition on `u, v`).  Let `R` be `G` without `w` and the
four gadget edges.

* `S` (one more vertex `t`): `e₁, e₂, f₁, f₂` become the 4-cycle `u–w–v–t–u`;
* `C` (same vertex set): every other edge has its `v`-ends moved to `u` (`R/uv`), and the edges
  `g` (any fifth edge), `e₁, e₂, f₁, f₂` become `K₄ − e` on `a', w, b', v` (`a'`, `b'` the ends of
  `g` in `R/uv`, `w–v` the middle edge).

`numTrees_gadget2_identity : 8 τ(G) = 4 τ(S) + 3 τ(C)`.  Pin at `u`; with
`f(c) = det(N + c e_v e_vᵀ) = α + c β` (`N` the pinned Laplacian of `R` without the row of `w`):
`τ(G) = 2 f(5/2)` (Schur complement on `w`), `τ(S) = 4 f(1)` (on `w, t`), `τ(C) = 8 β` (on `w, v`,
where `β = det` of the Laplacian of `R/uv`, pinned at the merged vertex).

`eight_tau_le_seven_dw` : the inequality `8 τ(G) ≤ 7 T(m)` from the combinatorial hypotheses.

Credits: statement and gadget argument — Filip Majchrzak's work with GPT (OpenAI)
(DOUBLE_EDGE_DEGREE3.md); formalisation — Claude sessions.
-/

open Matrix Finset Kenyon Delta5

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace KStruct

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-! ### Matrix lemmas -/

/-- `V ≃ (V − {x}) ⊕ Unit`. -/
def eV1 (x : V) : {z : V // z ≠ x} ⊕ Unit ≃ V where
  toFun := Sum.elim Subtype.val (fun _ => x)
  invFun z := if h : z = x then Sum.inr () else Sum.inl ⟨z, h⟩
  left_inv := by
    rintro (w | ⟨⟩)
    · simp [w.2]
    · simp
  right_inv := by
    intro z; by_cases h : z = x
    · subst h; simp
    · simp [h]

/-- **One-vertex gadget lemma.** -/
theorem det_gadget1 {k : ℕ} (x : V) (P : Matrix V V ℝ) (g : Fin k → V → ℝ)
    (hPx : ∀ a, P a x = 0 ∧ P x a = 0) (hD : (∑ i, g i x * g i x) ≠ 0) :
    (P + ∑ i, vecMulVec (g i) (g i)).det
      = (∑ i, g i x * g i x) *
        (of fun w w' : {z : V // z ≠ x} => P w.1 w'.1 + ∑ i, g i w.1 * g i w'.1
          - (∑ i, g i w.1 * g i x) * (∑ i, g i x * g i w'.1) / (∑ i, g i x * g i x)).det := by
  set d := ∑ i, g i x * g i x with hd
  set D : Matrix Unit Unit ℝ := of fun _ _ => d with hDdef
  set Dinv : Matrix Unit Unit ℝ := of fun _ _ => d⁻¹ with hDinv
  have hDD : D * Dinv = 1 := by
    ext a b; simp [hDdef, hDinv, Matrix.mul_apply, hD]
  let _ : Invertible D := invertibleOfRightInverse D Dinv hDD
  rw [← Matrix.det_submatrix_equiv_self (eV1 x)]
  have hblk : (P + ∑ i, vecMulVec (g i) (g i)).submatrix (eV1 x) (eV1 x)
      = fromBlocks (of fun w w' : {z : V // z ≠ x} => P w.1 w'.1 + ∑ i, g i w.1 * g i w'.1)
          (of fun (w : {z : V // z ≠ x}) (_ : Unit) => ∑ i, g i w.1 * g i x)
          (of fun (_ : Unit) (w : {z : V // z ≠ x}) => ∑ i, g i x * g i w.1) D := by
    ext (w | ⟨⟩) (w' | ⟨⟩) <;>
      simp [eV1, hDdef, hd, Matrix.add_apply, Matrix.sum_apply, vecMulVec_apply, hPx]
  rw [hblk, det_fromBlocks₂₂]
  have hinvOf : ⅟D = Dinv := rfl
  rw [hinvOf]
  congr 1
  · rw [det_unique]; rfl
  · congr 1
    ext w w'
    simp [hDinv, Matrix.mul_apply, Matrix.sub_apply, div_eq_mul_inv]
    ring

/-- A row equal to a unit vector: the determinant is that of the complementary minor. -/
theorem det_updateRow_single {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) (j : n) :
    (M.updateRow j (Pi.single j 1)).det
      = (M.submatrix (Subtype.val : {i // i ≠ j} → n) Subtype.val).det := by
  have : Unique {i : n // ¬ i ≠ j} :=
    ⟨⟨⟨j, by simp⟩⟩, fun i => Subtype.ext (not_not.1 i.2)⟩
  rw [← Matrix.det_submatrix_equiv_self (Equiv.sumCompl fun i => i ≠ j)]
  have hblk : (M.updateRow j (Pi.single j 1)).submatrix (Equiv.sumCompl fun i => i ≠ j)
      (Equiv.sumCompl fun i => i ≠ j)
      = fromBlocks (M.submatrix (Subtype.val : {i // i ≠ j} → n) Subtype.val)
          (of fun (i : {i // i ≠ j}) (k : {i : n // ¬ i ≠ j}) => M i.1 k.1) 0
          (of fun _ _ => 1) := by
    ext (i | i) (k | k)
    · simp [updateRow_ne i.2]
    · simp [updateRow_ne i.2]
    · have hi : i.1 = j := not_not.1 i.2
      simp [hi, Pi.single_apply, k.2]
    · have hi : i.1 = j := not_not.1 i.2
      have hk : k.1 = j := not_not.1 k.2
      simp [hi, hk]
  have h1 : (of fun _ _ => (1 : ℝ) : Matrix {i : n // ¬ i ≠ j} {i : n // ¬ i ≠ j} ℝ).det = 1 := by
    rw [det_unique]; rfl
  rw [hblk, det_fromBlocks_zero₂₁, h1, mul_one]

/-! ### Entries under the operations -/

/-- Contraction of `v` into `u` on one end map. -/
def contr (s : E → V) (u v : V) : E → V := fun e => if s e = v then u else s e

theorem pinLap_contr_entry (src tgt : E → V) (Es : Finset E) (u v : V) {a b : V} (ha : a ≠ v)
    (hb : b ≠ v) :
    pinLap (contr src u v) (contr tgt u v) Es u a b = pinLap src tgt Es u a b := by
  simp only [pinLap, redMat, Matrix.add_apply, one_smul, Matrix.sum_apply, vecMulVec_apply,
    incR_eq_ev]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  have key : ∀ c, c ≠ v → ev u (contr src u v e) (contr tgt u v e) c = ev u (src e) (tgt e) c := by
    intro c hc
    simp only [ev, contr]
    by_cases hcu : c = u
    · simp [hcu]
    · by_cases h1 : src e = v <;> by_cases h2 : tgt e = v <;>
        simp [h1, h2, hcu, hc, Ne.symm hc]
  rw [key a ha, key b hb]

theorem pinLap_inl_entry (src tgt : E → V) (Es : Finset E) (u a b : V) :
    pinLap (fun e => (Sum.inl (src e) : V ⊕ Unit)) (fun e => Sum.inl (tgt e)) Es (Sum.inl u)
        (Sum.inl a) (Sum.inl b) = pinLap src tgt Es u a b := by
  simp only [pinLap, redMat, Matrix.add_apply, one_smul, Matrix.sum_apply, vecMulVec_apply,
    incR_eq_ev, Matrix.diagonal_apply, Sum.inl.injEq, Finset.mem_singleton]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  simp [ev]

/-- Unit vector at `p` on `V − {x}`, zero if `p = q`. -/
def hat1 (x q p : V) : {z : V // z ≠ x} → ℝ := fun w => if w.1 = q then 0 else if w.1 = p then 1 else 0

theorem ev_W1 (x q s t : V) (w : {z : V // z ≠ x}) : ev q s t w.1 = hat1 x q t w - hat1 x q s w := by
  simp only [ev, hat1]; split_ifs <;> ring

theorem hat1_x (x q : V) (w : {z : V // z ≠ x}) : hat1 x q x w = 0 := by simp [hat1, w.2]
theorem hat1_q (x q : V) (w : {z : V // z ≠ x}) : hat1 x q q w = 0 := by simp [hat1]

/-! ### The three multigraphs -/

section Main2

open Function

/-- `S` on `V ⊕ Unit`: `e₁ : u→w`, `e₂ : w→v`, `f₁ : u→t`, `f₂ : t→v`. -/
def srcS2 (src : E → V) (e1 e2 f1 f2 : E) (u w : V) : E → V ⊕ Unit := fun e =>
  if e = e1 then Sum.inl u else if e = e2 then Sum.inl w else if e = f1 then Sum.inl u
  else if e = f2 then Sum.inr () else Sum.inl (src e)

def tgtS2 (tgt : E → V) (e1 e2 f1 f2 : E) (v w : V) : E → V ⊕ Unit := fun e =>
  if e = e1 then Sum.inl w else if e = e2 then Sum.inl v else if e = f1 then Sum.inr ()
  else if e = f2 then Sum.inl v else Sum.inl (tgt e)

/-- `C` on `V`: contraction `v ↦ u` elsewhere; `g : w→v`, `e₁ : a→w`, `e₂ : a→v`, `f₁ : b→w`,
`f₂ : b→v`. -/
def srcC2 (src : E → V) (e1 e2 f1 f2 g : E) (u v w a b : V) : E → V :=
  update (update (update (update (update (contr src u v) e1 a) e2 a) f1 b) f2 b) g w

def tgtC2 (tgt : E → V) (e1 e2 f1 f2 g : E) (u v w : V) : E → V :=
  update (update (update (update (update (contr tgt u v) e1 w) e2 v) f1 w) f2 v) g v

/-- `(V − {w}) ≃ ((V ⊕ Unit) − {inl w, inr ()})`. -/
def eS (w : V) : {z : V // z ≠ w} ≃ Wx (Sum.inl w : V ⊕ Unit) (Sum.inr ()) where
  toFun a := ⟨Sum.inl a.1, by simp [a.2], by simp⟩
  invFun z := match z with
    | ⟨Sum.inl b, h⟩ => ⟨b, fun hb => h.1 (by rw [hb])⟩
    | ⟨Sum.inr x, h⟩ => absurd (by cases x; rfl) h.2
  left_inv a := rfl
  right_inv := by
    rintro ⟨(b | x), h⟩
    · rfl
    · exact absurd (by cases x; rfl) h.2

/-- `((V − {w}) − {v}) ≃ V − {w, v}`. -/
def eC (w v : V) (hvw : v ≠ w) :
    Wx w v ≃ {i : {z : V // z ≠ w} // i ≠ ⟨v, hvw⟩} where
  toFun z := ⟨⟨z.1, z.2.1⟩, fun h => z.2.2 (congrArg Subtype.val h)⟩
  invFun i := ⟨i.1.1, i.1.2, fun h => i.2 (Subtype.ext h)⟩
  left_inv z := rfl
  right_inv i := rfl

variable {src tgt : E → V} {u v w : V} {e1 e2 f1 f2 g : E}

set_option maxHeartbeats 8000000 in
/-- **Gadget identity** `8 τ(G) = 4 τ(S) + 3 τ(C)`. -/
theorem numTrees_gadget2_identity (hloop : ∀ e, src e ≠ tgt e)
    (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v)
    (h12 : e1 ≠ e2) (h1f1 : e1 ≠ f1) (h1f2 : e1 ≠ f2) (h2f1 : e2 ≠ f1) (h2f2 : e2 ≠ f2)
    (hff : f1 ≠ f2) (hg1 : g ≠ e1) (hg2 : g ≠ e2) (hgf1 : g ≠ f1) (hgf2 : g ≠ f2)
    (he1 : (src e1 = u ∧ tgt e1 = v) ∨ (src e1 = v ∧ tgt e1 = u))
    (he2 : (src e2 = u ∧ tgt e2 = v) ∨ (src e2 = v ∧ tgt e2 = u))
    (hf1 : (src f1 = u ∧ tgt f1 = w) ∨ (src f1 = w ∧ tgt f1 = u))
    (hf2 : (src f2 = w ∧ tgt f2 = v) ∨ (src f2 = v ∧ tgt f2 = w))
    (hrest : ∀ e, e ≠ e1 → e ≠ e2 → e ≠ f1 → e ≠ f2 →
      src e ≠ w ∧ tgt e ≠ w ∧ ¬ ((src e = u ∧ tgt e = v) ∨ (src e = v ∧ tgt e = u))) :
    8 * (numTrees src tgt : ℝ)
      = 4 * numTrees (srcS2 src e1 e2 f1 f2 u w) (tgtS2 tgt e1 e2 f1 f2 v w)
        + 3 * numTrees (srcC2 src e1 e2 f1 f2 g u v w (contr src u v g) (contr tgt u v g))
            (tgtC2 tgt e1 e2 f1 f2 g u v w) := by
  classical
  set a := contr src u v g with ha
  set b := contr tgt u v g with hb
  obtain ⟨hgsw, hgtw, hguv⟩ := hrest g hg1 hg2 hgf1 hgf2
  have hav : a ≠ v := by simp only [ha, contr]; split_ifs with h <;> [exact huv; exact h]
  have hbv : b ≠ v := by simp only [hb, contr]; split_ifs with h <;> [exact huv; exact h]
  have haw : a ≠ w := by simp only [ha, contr]; split_ifs <;> [exact Ne.symm hwu; exact hgsw]
  have hbw : b ≠ w := by simp only [hb, contr]; split_ifs <;> [exact Ne.symm hwu; exact hgtw]
  set Γ : Finset E := {e1, e2, f1, f2} with hΓ
  have hnotΓ : ∀ e, e ∉ Γ → e ≠ e1 ∧ e ≠ e2 ∧ e ≠ f1 ∧ e ≠ f2 := by
    intro e he; simp only [hΓ, Finset.mem_insert, Finset.mem_singleton] at he; tauto
  have hgΓ : g ∉ Γ := by simp only [hΓ, Finset.mem_insert, Finset.mem_singleton]; tauto
  set P := pinLap src tgt (univ \ Γ) u with hP
  have hPw : ∀ c, P c w = 0 ∧ P w c = 0 := fun c =>
    pinLap_zero hwu (fun e he => by
      obtain ⟨n1, n2, n3, n4⟩ := hnotΓ e (Finset.mem_sdiff.1 he).2
      obtain ⟨h1, h2, -⟩ := hrest e n1 n2 n3 n4
      exact ⟨h1, h2⟩) c
  -- facts
  have fwu : w ≠ u := hwu
  have fwv : w ≠ v := hwv
  have fvu : v ≠ u := Ne.symm huv
  have fvw : v ≠ w := Ne.symm hwv
  have fwa : w ≠ a := Ne.symm haw
  have fwb : w ≠ b := Ne.symm hbw
  have fva : v ≠ a := Ne.symm hav
  have fvb : v ≠ b := Ne.symm hbv
  set N1 : Matrix {z : V // z ≠ w} {z : V // z ≠ w} ℝ := of fun a b => P a.1 b.1 with hN1
  set h := hat1 w u v with hh
  set vhat : {z : V // z ≠ w} := ⟨v, fvw⟩ with hvhat
  have hsingle : h = Pi.single vhat 1 := by
    funext z
    simp only [hh, hat1, Pi.single_apply, hvhat]
    by_cases h1 : z.1 = u
    · have : z ≠ ⟨v, fvw⟩ := fun hz => fvu (by rw [← h1, hz])
      simp [h1, this]
    · by_cases h2 : z.1 = v
      · have : z = ⟨v, fvw⟩ := Subtype.ext h2
        simp [h1, h2, this, fvu]
      · have : z ≠ ⟨v, fvw⟩ := fun hz => h2 (by rw [hz])
        simp [h1, h2, this]
  set β := (N1.updateRow vhat (Pi.single vhat 1)).det with hβdef
  have hβ : ∀ c : ℝ, (N1 + c • vecMulVec h h).det = N1.det + c * β := by
    intro c; rw [hsingle, det_add_smul_single]
  ------------------------------------------------------------------ G
  set gG : Fin 4 → V → ℝ := ![ev u u v, ev u u v, ev u u w, ev u w v] with hgG
  have gG0 : gG 0 = ev u u v := rfl
  have gG1 : gG 1 = ev u u v := rfl
  have gG2 : gG 2 = ev u u w := rfl
  have gG3 : gG 3 = ev u w v := rfl
  have hLG : pinLap src tgt univ u = P + ∑ i, vecMulVec (gG i) (gG i) := by
    have hsum : ∑ e ∈ Γ, vecMulVec (incR src tgt {u} e) (incR src tgt {u} e)
        = ∑ i, vecMulVec (gG i) (gG i) := by
      rw [hΓ, Finset.sum_insert (by simp [h12, h1f1, h1f2]),
        Finset.sum_insert (by simp [h2f1, h2f2]), Finset.sum_insert (by simp [hff]),
        Finset.sum_singleton, vm_of_ends u he1, vm_of_ends u he2, vm_of_ends u hf1,
        vm_of_ends u hf2]
      simp [Fin.sum_univ_four, hgG, add_assoc]
    rw [pinLap_decomp src tgt u Γ, hsum]
  have hDG : ∑ i, gG i w * gG i w = 2 := by
    simp only [Fin.sum_univ_four, gG0, gG1, gG2, gG3]
    simp [ev, fwu, fwv]; norm_num
  have hτG : (numTrees src tgt : ℝ) = 2 * (N1 + (5 / 2 : ℝ) • vecMulVec h h).det := by
    rw [← det_pinLap_univ src tgt u, hLG, det_gadget1 w P gG hPw (by rw [hDG]; norm_num), hDG]
    congr 2
    ext z z'
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
      hN1, hh, Fin.sum_univ_four, gG0, gG1, gG2, gG3, ev_W1, hat1_x, hat1_q]
    simp [ev, fwu, fwv]
    ring
  ------------------------------------------------------------------ S
  set sS := srcS2 src e1 e2 f1 f2 u w with hsS
  set tS := tgtS2 tgt e1 e2 f1 f2 v w with htS
  set PS := pinLap sS tS (univ \ Γ) (Sum.inl u) with hPS
  have hPS' : PS = pinLap (fun e => (Sum.inl (src e) : V ⊕ Unit)) (fun e => Sum.inl (tgt e))
      (univ \ Γ) (Sum.inl u) := by
    rw [hPS]; apply redMat_congr
    intro e he
    obtain ⟨n1, n2, n3, n4⟩ := hnotΓ e (Finset.mem_sdiff.1 he).2
    simp [hsS, htS, srcS2, tgtS2, n1, n2, n3, n4]
  have hPSx : ∀ c, PS c (Sum.inl w) = 0 ∧ PS (Sum.inl w) c = 0 := fun c => by
    rw [hPS']
    exact pinLap_zero (by simp [hwu]) (fun e he => by
      obtain ⟨n1, n2, n3, n4⟩ := hnotΓ e (Finset.mem_sdiff.1 he).2
      obtain ⟨h1, h2, -⟩ := hrest e n1 n2 n3 n4
      exact ⟨by simp [h1], by simp [h2]⟩) c
  have hPSy : ∀ c, PS c (Sum.inr ()) = 0 ∧ PS (Sum.inr ()) c = 0 := fun c => by
    rw [hPS']
    exact pinLap_zero (by simp) (fun e _ => ⟨by simp, by simp⟩) c
  set gS : Fin 4 → V ⊕ Unit → ℝ := ![ev (Sum.inl u) (Sum.inl u) (Sum.inl w),
    ev (Sum.inl u) (Sum.inl w) (Sum.inl v), ev (Sum.inl u) (Sum.inl u) (Sum.inr ()),
    ev (Sum.inl u) (Sum.inr ()) (Sum.inl v)] with hgS
  have gS0 : gS 0 = ev (Sum.inl u) (Sum.inl u) (Sum.inl w) := rfl
  have gS1 : gS 1 = ev (Sum.inl u) (Sum.inl w) (Sum.inl v) := rfl
  have gS2 : gS 2 = ev (Sum.inl u) (Sum.inl u) (Sum.inr ()) := rfl
  have gS3 : gS 3 = ev (Sum.inl u) (Sum.inr ()) (Sum.inl v) := rfl
  have hLS : pinLap sS tS univ (Sum.inl u) = PS + ∑ i, vecMulVec (gS i) (gS i) := by
    rw [pinLap_decomp sS tS (Sum.inl u) Γ]
    congr 1
    rw [hΓ, Finset.sum_insert (by simp [h12, h1f1, h1f2]),
      Finset.sum_insert (by simp [h2f1, h2f2]), Finset.sum_insert (by simp [hff]),
      Finset.sum_singleton]
    simp only [incR_eq_ev, hsS, htS, srcS2, tgtS2]
    simp [h12, h1f1, h1f2, h2f1, h2f2, hff, Ne.symm h12, Ne.symm h1f1, Ne.symm h1f2,
      Ne.symm h2f1, Ne.symm h2f2, Ne.symm hff, Fin.sum_univ_four, hgS, add_assoc]
  have hxyS : (Sum.inl w : V ⊕ Unit) ≠ Sum.inr () := by simp
  have hDS : (of fun l l' => ∑ i, gS i (![Sum.inl w, Sum.inr ()] l) * gS i (![Sum.inl w, Sum.inr ()] l'))
      = !![2, 0; 0, 2] := by
    ext l l'; fin_cases l <;> fin_cases l' <;>
      simp [Fin.sum_univ_four, gS0, gS1, gS2, gS3, ev, fwu, fwv] <;> norm_num
  have hτS : (numTrees sS tS : ℝ) = 4 * (N1 + (1 : ℝ) • vecMulVec h h).det := by
    rw [← det_pinLap_univ sS tS (Sum.inl u), hLS,
      det_gadget (Sum.inl w) (Sum.inr ()) hxyS PS gS hPSx hPSy !![1 / 2, 0; 0, 1 / 2]
        (by rw [hDS]; ext l l'; fin_cases l <;> fin_cases l' <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two]),
      hDS, Matrix.det_fin_two_of]
    congr 1
    · norm_num
    · rw [← Matrix.det_submatrix_equiv_self (eS w)]
      congr 1
      ext z z'
      simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply,
        Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four, Matrix.smul_apply, vecMulVec_apply,
        smul_eq_mul, hN1, hh, gS0, gS1, gS2, gS3]
      have hz1 : ((eS w z) : V ⊕ Unit) = Sum.inl z.1 := rfl
      have hz2 : ((eS w z') : V ⊕ Unit) = Sum.inl z'.1 := rfl
      rw [hz1, hz2, hPS', pinLap_inl_entry]
      have hz := z.2; have hz' := z'.2
      simp [ev, hat1, fwu, fwv, hz, hz', Ne.symm hz, Ne.symm hz']
      split_ifs <;> simp_all <;> ring
  ------------------------------------------------------------------ C
  set sC := srcC2 src e1 e2 f1 f2 g u v w a b with hsC
  set tC := tgtC2 tgt e1 e2 f1 f2 g u v w with htC
  set Γ5 : Finset E := insert g Γ with hΓ5
  have hnotΓ5 : ∀ e, e ∉ Γ5 → e ≠ g ∧ e ∉ Γ := by
    intro e he; simp only [hΓ5, Finset.mem_insert] at he
    exact ⟨fun h => he (Or.inl h), fun h => he (Or.inr h)⟩
  set PC := pinLap (contr src u v) (contr tgt u v) (univ \ Γ5) u with hPC
  have hcw : ∀ e, e ∉ Γ → contr src u v e ≠ w ∧ contr tgt u v e ≠ w := by
    intro e he
    obtain ⟨n1, n2, n3, n4⟩ := hnotΓ e he
    obtain ⟨h1, h2, -⟩ := hrest e n1 n2 n3 n4
    simp only [contr]; constructor <;> split_ifs <;> first | exact Ne.symm hwu | assumption
  have hcv : ∀ e, contr src u v e ≠ v ∧ contr tgt u v e ≠ v := by
    intro e; simp only [contr]; constructor <;> split_ifs <;> first | exact huv | assumption
  have hPCw : ∀ c, PC c w = 0 ∧ PC w c = 0 := fun c =>
    pinLap_zero hwu (fun e he => hcw e (hnotΓ5 e (Finset.mem_sdiff.1 he).2).2) c
  have hPCv : ∀ c, PC c v = 0 ∧ PC v c = 0 := fun c =>
    pinLap_zero (Ne.symm huv) (fun e _ => hcv e) c
  set P' := pinLap (contr src u v) (contr tgt u v) (univ \ Γ) u with hP'
  have hP'C : P' = PC + vecMulVec (ev u a b) (ev u a b) := by
    have hgmem : g ∈ univ \ Γ := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hgΓ⟩
    rw [hP', pinLap_erase _ _ hgmem u, incR_eq_ev]
    congr 2
    ext e; simp [hΓ5]
  set gC : Fin 5 → V → ℝ := ![ev u w v, ev u a w, ev u a v, ev u b w, ev u b v] with hgC
  have gC0 : gC 0 = ev u w v := rfl
  have gC1 : gC 1 = ev u a w := rfl
  have gC2 : gC 2 = ev u a v := rfl
  have gC3 : gC 3 = ev u b w := rfl
  have gC4 : gC 4 = ev u b v := rfl
  have hLC : pinLap sC tC univ u = PC + ∑ i, vecMulVec (gC i) (gC i) := by
    rw [pinLap_decomp sC tC u Γ5]
    have hcong : pinLap sC tC (univ \ Γ5) u = PC := by
      rw [hPC]; apply redMat_congr
      intro e he
      obtain ⟨n0, hn⟩ := hnotΓ5 e (Finset.mem_sdiff.1 he).2
      obtain ⟨n1, n2, n3, n4⟩ := hnotΓ e hn
      simp [hsC, htC, srcC2, tgtC2, Function.update_of_ne, n0, n1, n2, n3, n4]
    rw [hcong]
    congr 1
    rw [hΓ5, hΓ, Finset.sum_insert (by simp [hg1, hg2, hgf1, hgf2]),
      Finset.sum_insert (by simp [h12, h1f1, h1f2]), Finset.sum_insert (by simp [h2f1, h2f2]),
      Finset.sum_insert (by simp [hff]), Finset.sum_singleton]
    simp only [incR_eq_ev, hsC, htC, srcC2, tgtC2]
    simp [Function.update_apply, h12, h1f1, h1f2, h2f1, h2f2, hff, hg1, hg2, hgf1, hgf2,
      Ne.symm h12, Ne.symm h1f1, Ne.symm h1f2, Ne.symm h2f1, Ne.symm h2f2, Ne.symm hff,
      Ne.symm hg1, Ne.symm hg2, Ne.symm hgf1, Ne.symm hgf2, Fin.sum_univ_five, hgC, add_assoc]
  have hDC : (of fun l l' => ∑ i, gC i (![w, v] l) * gC i (![w, v] l')) = !![3, -1; -1, 3] := by
    ext l l'; fin_cases l <;> fin_cases l' <;>
      simp [Fin.sum_univ_five, gC0, gC1, gC2, gC3, gC4, ev, fwu, fwv, fvu, fvw, fwa, fwb, fva,
        fvb] <;> norm_num
  have hτC : (numTrees sC tC : ℝ) = 8 * β := by
    rw [← det_pinLap_univ sC tC u, hLC,
      det_gadget w v hwv PC gC hPCw hPCv !![3 / 8, 1 / 8; 1 / 8, 3 / 8]
        (by rw [hDC]; ext l l'; fin_cases l <;> fin_cases l' <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num),
      hDC, Matrix.det_fin_two_of]
    congr 1
    · norm_num
    · rw [hβdef, det_updateRow_single, ← Matrix.det_submatrix_equiv_self (eC w v fvw)]
      congr 1
      ext z z'
      simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply,
        Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_five, gC0, gC1, gC2, gC3, gC4, hN1]
      have hz1 : ((eC w v fvw z) : {z : V // z ≠ w}).1 = z.1 := rfl
      have hz2 : ((eC w v fvw z') : {z : V // z ≠ w}).1 = z'.1 := rfl
      rw [hz1, hz2, hP, ← pinLap_contr_entry src tgt (univ \ Γ) u v z.2.2 z'.2.2, ← hP', hP'C]
      simp only [Matrix.add_apply, vecMulVec_apply, ev_W, hat_x, hat_y, hat_q]
      simp [ev, fwu, fwv, fvu, fvw, fwa, fwb, fva, fvb]
      ring
  rw [hτG, hτS, hτC, hβ, hβ]
  ring

theorem loopless_S2 (hloop : ∀ e, src e ≠ tgt e) (hwu : w ≠ u) (hwv : w ≠ v)
    (h12 : e1 ≠ e2) (h1f1 : e1 ≠ f1) (h1f2 : e1 ≠ f2) (h2f1 : e2 ≠ f1) (h2f2 : e2 ≠ f2)
    (hff : f1 ≠ f2) :
    ∀ e, srcS2 src e1 e2 f1 f2 u w e ≠ tgtS2 tgt e1 e2 f1 f2 v w e := by
  intro e
  by_cases h1 : e = e1
  · subst h1; simp [srcS2, tgtS2, Ne.symm hwu]
  by_cases h2 : e = e2
  · subst h2; simp [srcS2, tgtS2, h1, hwv]
  by_cases h3 : e = f1
  · subst h3; simp [srcS2, tgtS2, h1, h2]
  by_cases h4 : e = f2
  · subst h4; simp [srcS2, tgtS2, h1, h2, h3]
  simp [srcS2, tgtS2, h1, h2, h3, h4, hloop e]

theorem loopless_C2 (hloop : ∀ e, src e ≠ tgt e) (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v)
    (h12 : e1 ≠ e2) (h1f1 : e1 ≠ f1) (h1f2 : e1 ≠ f2) (h2f1 : e2 ≠ f1) (h2f2 : e2 ≠ f2)
    (hff : f1 ≠ f2) (hg1 : g ≠ e1) (hg2 : g ≠ e2) (hgf1 : g ≠ f1) (hgf2 : g ≠ f2)
    (hrest : ∀ e, e ≠ e1 → e ≠ e2 → e ≠ f1 → e ≠ f2 →
      src e ≠ w ∧ tgt e ≠ w ∧ ¬ ((src e = u ∧ tgt e = v) ∨ (src e = v ∧ tgt e = u))) :
    ∀ e, srcC2 src e1 e2 f1 f2 g u v w (contr src u v g) (contr tgt u v g) e
      ≠ tgtC2 tgt e1 e2 f1 f2 g u v w e := by
  obtain ⟨hgsw, hgtw, -⟩ := hrest g hg1 hg2 hgf1 hgf2
  have hav : contr src u v g ≠ v := by simp only [contr]; split_ifs with h <;> [exact huv; exact h]
  have hbv : contr tgt u v g ≠ v := by simp only [contr]; split_ifs with h <;> [exact huv; exact h]
  have haw : contr src u v g ≠ w := by simp only [contr]; split_ifs <;> [exact Ne.symm hwu; exact hgsw]
  have hbw : contr tgt u v g ≠ w := by simp only [contr]; split_ifs <;> [exact Ne.symm hwu; exact hgtw]
  intro e
  by_cases h0 : e = g
  · subst h0; simp [srcC2, tgtC2, hwv]
  by_cases h1 : e = e1
  · rw [h1] at h0 ⊢
    simp [srcC2, tgtC2, Function.update_apply, h0, h12, h1f1, h1f2, haw]
  by_cases h2 : e = e2
  · rw [h2] at h0 h1 ⊢
    simp [srcC2, tgtC2, Function.update_apply, h0, Ne.symm h12, h2f1, h2f2, hav]
  by_cases h3 : e = f1
  · rw [h3] at h0 h1 h2 ⊢
    simp [srcC2, tgtC2, Function.update_apply, h0, Ne.symm h1f1, Ne.symm h2f1, hff, hbw]
  by_cases h4 : e = f2
  · rw [h4] at h0 h1 h2 h3 ⊢
    simp [srcC2, tgtC2, Function.update_apply, h0, Ne.symm h1f2, Ne.symm h2f2, Ne.symm hff, hbv]
  simp only [srcC2, tgtC2, Function.update_of_ne h0, Function.update_of_ne h1,
    Function.update_of_ne h2, Function.update_of_ne h3, Function.update_of_ne h4, contr]
  obtain ⟨-, -, hnot⟩ := hrest e h1 h2 h3 h4
  have := hloop e
  split_ifs with hs ht ht <;> [exact absurd (hs.trans ht.symm) this; skip; skip; exact this]
  · intro hu; exact hnot (Or.inr ⟨hs, hu.symm⟩)
  · intro hu; exact hnot (Or.inl ⟨hu, ht⟩)

end Main2

set_option maxHeartbeats 2000000 in
/-- **(U4) Main theorem.** A loopless multigraph with `m ≥ 5` edges, two vertices `u, v` joined by
exactly two edges and a vertex `w` of degree `2` adjacent to both: `8 τ(G) ≤ 7 T(m)`. -/
theorem eight_tau_le_seven_dw (src tgt : E → V) (hloop : ∀ e, src e ≠ tgt e)
    (h5 : 5 ≤ Fintype.card E) {u v w : V}
    (h2 : (univ.filter fun e => (src e = u ∧ tgt e = v) ∨ (src e = v ∧ tgt e = u)).card = 2)
    (hdw : (incE src tgt w).card = 2)
    (hwu' : ∃ e, (src e = u ∧ tgt e = w) ∨ (src e = w ∧ tgt e = u))
    (hwv' : ∃ e, (src e = w ∧ tgt e = v) ∨ (src e = v ∧ tgt e = w)) :
    8 * numTrees src tgt ≤ 7 * Tmax (Fintype.card E) := by
  classical
  set C := univ.filter fun e => (src e = u ∧ tgt e = v) ∨ (src e = v ∧ tgt e = u) with hCdef
  have hmemC : ∀ e, e ∈ C ↔ (src e = u ∧ tgt e = v) ∨ (src e = v ∧ tgt e = u) := by
    intro e; simp [hCdef]
  obtain ⟨f1, hf1⟩ := hwu'
  obtain ⟨f2, hf2⟩ := hwv'
  have hwu : w ≠ u := by
    intro h; subst h
    rcases hf1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hloop f1 (h1.trans h2.symm)
  have hwv : w ≠ v := by
    intro h; subst h
    rcases hf2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hloop f2 (h1.trans h2.symm)
  have huv : u ≠ v := by
    intro h; subst h
    obtain ⟨e, he⟩ := Finset.card_pos.1 (show 0 < C.card by omega)
    rcases (hmemC e).1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hloop e (h1.trans h2.symm)
  obtain ⟨e1, e2, h12, hC⟩ := Finset.card_eq_two.1 h2
  have he1 := (hmemC e1).1 (by rw [hC]; simp)
  have he2 := (hmemC e2).1 (by rw [hC]; simp)
  have hff : f1 ≠ f2 := by
    rintro rfl
    rcases hf1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hf2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact hwu (b1.symm.trans a1)
    · exact huv (a1.symm.trans b1)
    · exact huv (a2.symm.trans b2)
    · exact hwv (a1.symm.trans b1)
  have hW : incE src tgt w = {f1, f2} := by
    have hsub : ({f1, f2} : Finset E) ⊆ incE src tgt w := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rw [mem_incE]
      rcases he with rfl | rfl
      · rcases hf1 with ⟨-, h⟩ | ⟨h, -⟩
        · exact Or.inr h
        · exact Or.inl h
      · rcases hf2 with ⟨h, -⟩ | ⟨-, h⟩
        · exact Or.inl h
        · exact Or.inr h
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hdw, Finset.card_pair hff])).symm
  -- the gadget edges are distinct
  have hjoin_ne : ∀ e f, ((src e = u ∧ tgt e = v) ∨ (src e = v ∧ tgt e = u)) →
      (src f = w ∨ tgt f = w) → e ≠ f := by
    rintro e f he hf rfl
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hf with h | h
    · exact hwu (h.symm.trans h1)
    · exact hwv (h.symm.trans h2)
    · exact hwv (h.symm.trans h1)
    · exact hwu (h.symm.trans h2)
  have hfw1 : src f1 = w ∨ tgt f1 = w := by
    rcases hf1 with ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inr h
    · exact Or.inl h
  have hfw2 : src f2 = w ∨ tgt f2 = w := by
    rcases hf2 with ⟨h, -⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  have h1f1 := hjoin_ne e1 f1 he1 hfw1
  have h1f2 := hjoin_ne e1 f2 he1 hfw2
  have h2f1 := hjoin_ne e2 f1 he2 hfw1
  have h2f2 := hjoin_ne e2 f2 he2 hfw2
  have hrest : ∀ e, e ≠ e1 → e ≠ e2 → e ≠ f1 → e ≠ f2 →
      src e ≠ w ∧ tgt e ≠ w ∧ ¬ ((src e = u ∧ tgt e = v) ∨ (src e = v ∧ tgt e = u)) := by
    intro e n1 n2 n3 n4
    have hnw : ¬ (src e = w ∨ tgt e = w) := by
      intro h
      have : e ∈ incE src tgt w := mem_incE.2 h
      rw [hW, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h
      · exact n3 h
      · exact n4 h
    refine ⟨fun h => hnw (Or.inl h), fun h => hnw (Or.inr h), fun h => ?_⟩
    have : e ∈ C := (hmemC e).2 h
    rw [hC, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h
    · exact n1 h
    · exact n2 h
  -- a fifth edge
  obtain ⟨g, -, hgΓ⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({e1, e2, f1, f2} : Finset E)) (t := univ) (by
      rw [Finset.card_univ]
      have : ({e1, e2, f1, f2} : Finset E).card ≤ 4 := by
        refine (Finset.card_insert_le _ _).trans ?_
        refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
        refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
        simp
      omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hgΓ
  obtain ⟨hg1, hg2, hgf1, hgf2⟩ := hgΓ
  -- orientations as needed by the identity
  have hf1' : (src f1 = u ∧ tgt f1 = w) ∨ (src f1 = w ∧ tgt f1 = u) := hf1
  have hf2' : (src f2 = w ∧ tgt f2 = v) ∨ (src f2 = v ∧ tgt f2 = w) := hf2
  have hid := numTrees_gadget2_identity (g := g) hloop huv hwu hwv h12 h1f1 h1f2 h2f1 h2f2 hff
    hg1 hg2 hgf1 hgf2 he1 he2 hf1' hf2' hrest
  have hS := le_Tmax _ _ (loopless_S2 (src := src) (tgt := tgt) hloop hwu hwv h12 h1f1 h1f2 h2f1
    h2f2 hff)
  have hCC := le_Tmax _ _ (loopless_C2 hloop huv hwu hwv h12 h1f1 h1f2 h2f1 h2f2 hff hg1 hg2 hgf1
    hgf2 hrest)
  have hid' : 8 * numTrees src tgt
      = 4 * numTrees (srcS2 src e1 e2 f1 f2 u w) (tgtS2 tgt e1 e2 f1 f2 v w)
        + 3 * numTrees (srcC2 src e1 e2 f1 f2 g u v w (contr src u v g) (contr tgt u v g))
            (tgtC2 tgt e1 e2 f1 f2 g u v w) := by
    exact_mod_cast hid
  omega

end KStruct
