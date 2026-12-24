module

public import KStruct.Gadget34Main
public import KStruct.Numbers

/- Module-system port for Palomar. See NOTICE for source and changes. -/
@[expose] public section


/-!
# (U8) Simple maximisers

* `exists_subdiv_max` (key lemma, maximiser form): if `u, v` are joined by exactly two edges
  `e₁, e₂` and `deg u ≥ 4`, then for some other edge `f` at `u`, subdividing `f` in `G − e₂` gives a
  loopless multigraph with `m` edges and `τ = τ(G)`.  Proof (pin at `u`, `K = L⁻¹`, `r = K v v`): for
  `f = u a`, moving `e₁` to `v a` gives `τ(G)(1 + (1 − r)K a a − 2 K v a + K v a²)` and the
  subdivision gives at least `τ(G − e₂) + τ(G − e₂ − f) = τ(G)((1 − r) + (1 − r)(1 − K a a) − K v a²)`;
  the sum is `τ(G)(3 − 2r − 2 K v a)`, and summing over the `d − 2` edges (row sum
  `∑ K v a = 1 − 2r`) gives `2(d − 2) τ(G) + (d − 4) τ(G)(1 − 2r) ≥ 2(d − 2) τ(G)`.  This is the
  coordinator's identity `Σ (τ(P_i) + τ(S_i)) = 2(d−2) τ(G) + (d−4) τ(B)` in determinant form.
* `pexc` : the number of ordered pairs of distinct parallel edges; `IsSimple` : all multiplicities
  `≤ 1`;
* `exists_simple_Tmax` (U8) : for every `m ≥ 5` some simple loopless multigraph attains `T(m)`;
* exceptions: `Tmax 2 = 2` while simple graphs with 2 edges have `τ ≤ 1`; `Tmax 4 = 5` while
  simple graphs with 4 edges have `τ ≤ 4`; `m = 1, 3` are attained by simple graphs.

Credits: statement, key identity and reduction — Filip Majchrzak's work with GPT (OpenAI);
determinant formalisation — Claude sessions.
-/

open Matrix Finset Kenyon Delta5

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace KStruct

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Rank-two downdate. -/
theorem det_sub_two {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) (hM : IsUnit M.det)
    (hsym : M.IsSymm) (i j : n) :
    (M - vecMulVec (Pi.single i 1) (Pi.single i 1) - vecMulVec (Pi.single j 1) (Pi.single j 1)).det
      = M.det * ((1 - M⁻¹ i i) * (1 - M⁻¹ j j) - (M⁻¹ i j) ^ 2) := by
  set ei : n → ℝ := Pi.single i 1 with hei
  set ej : n → ℝ := Pi.single j 1 with hej
  set U : Matrix n (Fin 2) ℝ := Matrix.of fun k c => ![-(ei k), -(ej k)] c with hU
  set W : Matrix (Fin 2) n ℝ := Matrix.of fun c k => ![ei k, ej k] c with hW
  have hUW : M - vecMulVec ei ei - vecMulVec ej ej = M + U * W := by
    ext k l
    simp only [hU, hW, Matrix.add_apply, Matrix.sub_apply, vecMulVec_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp; ring
  rw [hUW, det_add_mul U W hM, det_fin_two]
  have hK : (M⁻¹).IsSymm := hsym.inv
  have hji : M⁻¹ j i = M⁻¹ i j := hK.apply i j
  set K := M⁻¹ with hKdef
  have hent : ∀ c c' : Fin 2, (W * K * U) c c' = ∑ k, ∑ l, W c k * K k l * U l c' := by
    intro c c'
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have e00 : (W * K * U) 0 0 = -K i i := by
    rw [hent]; simp [hU, hW, hei, Pi.single_apply]
  have e01 : (W * K * U) 0 1 = -K i j := by
    rw [hent]; simp [hU, hW, hei, hej, Pi.single_apply]
  have e10 : (W * K * U) 1 0 = -K j i := by
    rw [hent]; simp [hU, hW, hei, hej, Pi.single_apply]
  have e11 : (W * K * U) 1 1 = -K j j := by
    rw [hent]; simp [hU, hW, hej, Pi.single_apply]
  simp only [Matrix.add_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), e00, e01, e10, e11, hji]
  ring

section Pinned

variable {src tgt : E → V} {u : V}

/-- Exact effect of moving the edge `e = u–a` (pin `u`) to `a–b`. -/
theorem numTrees_move_eq (hloop : ∀ e, src e ≠ tgt e) (hmax : IsMaxTrees src tgt) {e : E}
    (he : src e = u ∨ tgt e = u) {b : V} (hb : b ≠ u) :
    (numTrees (Function.update src e (other src tgt u e)) (Function.update tgt e b) : ℝ)
      = (numTrees src tgt : ℝ) * (1 + (1 - Kmat src tgt u (other src tgt u e) (other src tgt u e))
          * Kmat src tgt u b b - 2 * Kmat src tgt u (other src tgt u e) b
          + (Kmat src tgt u (other src tgt u e) b) ^ 2) := by
  rw [← det_pinLap_univ _ _ u, pinLap_move src tgt hloop u he hb,
    det_move _ (isUnit_max hmax) (pinLap_isSymm src tgt univ u), det_pinLap_univ]

/-- Subdividing `f` (at `u`) in `G − e₂`, where `e₂ = u–v`, `f = u–a`, `a ≠ v`. -/
theorem numTrees_subdiv_lower (hloop : ∀ e, src e ≠ tgt e) (hmax : IsMaxTrees src tgt)
    {e2 f : E} (hf2 : f ≠ e2) (he2 : src e2 = u ∨ tgt e2 = u) (hf : src f = u ∨ tgt f = u)
    (hav : other src tgt u f ≠ other src tgt u e2) :
    (numTrees src tgt : ℝ) * ((1 - Kmat src tgt u (other src tgt u e2) (other src tgt u e2))
        + ((1 - Kmat src tgt u (other src tgt u e2) (other src tgt u e2))
            * (1 - Kmat src tgt u (other src tgt u f) (other src tgt u f))
          - (Kmat src tgt u (other src tgt u e2) (other src tgt u f)) ^ 2))
      ≤ numTrees (subSrc (fun e : {e // e ≠ e2} => src e.1))
          (subTgt (fun e : {e // e ≠ e2} => tgt e.1) ⟨f, hf2⟩) := by
  classical
  set v := other src tgt u e2 with hv
  set a := other src tgt u f with ha
  let src1 : {e // e ≠ e2} → V := fun e => src e.1
  let tgt1 : {e // e ≠ e2} → V := fun e => tgt e.1
  set f' : {e // e ≠ e2} := ⟨f, hf2⟩ with hf'
  have hsub := numTrees_subdiv_ge src1 tgt1 f'
  have hsplit := numTrees_split src1 tgt1 f'
  have hnat : numTrees src1 tgt1 + numTreesWithout src1 tgt1 f'
      ≤ numTrees (subSrc src1) (subTgt tgt1 f') := by omega
  have hT1 : (numTrees src1 tgt1 : ℝ) = (numTrees src tgt : ℝ) * (1 - Kmat src tgt u v v) := by
    have h1 : numTrees src1 tgt1 = numTreesWithout src tgt e2 := by
      rw [← numForests_univ_eq src1 tgt1 u, numForests_subtype, ← numForests_erase_eq src tgt u e2]
      congr 1
      ext e; simp
    rw [h1, K_without hloop hmax he2]
  have hT2 : (numTreesWithout src1 tgt1 f' : ℝ) = (numTrees src tgt : ℝ)
      * ((1 - Kmat src tgt u v v) * (1 - Kmat src tgt u a a) - (Kmat src tgt u v a) ^ 2) := by
    have h1 : numTreesWithout src1 tgt1 f' = numForests src tgt ((univ.erase e2).erase f) {u} := by
      rw [← numForests_erase_eq src1 tgt1 u f', numForests_subtype]
      congr 1
      ext e
      simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
        Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨fun h => hx (Subtype.ext h), x.2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨e, h2⟩, fun h => h1 (congrArg Subtype.val h), rfl⟩
    have hmem : f ∈ univ.erase e2 := Finset.mem_erase.2 ⟨hf2, Finset.mem_univ _⟩
    have hL : pinLap src tgt ((univ.erase e2).erase f) u
        = pinLap src tgt univ u - vecMulVec (Pi.single v 1) (Pi.single v 1)
          - vecMulVec (Pi.single a 1) (Pi.single a 1) := by
      have hA := pinLap_erase src tgt (Finset.mem_univ e2) u
      have hB := pinLap_erase src tgt hmem u
      rw [vecMulVec_incR_incident (hloop e2) he2] at hA
      rw [vecMulVec_incR_incident (hloop f) hf] at hB
      rw [hA, hB]
      abel
    rw [h1, ← det_pinLap, hL, det_sub_two _ (isUnit_max hmax) (pinLap_isSymm src tgt univ u),
      det_pinLap_univ]
  have hreal : (numTrees src1 tgt1 : ℝ) + numTreesWithout src1 tgt1 f'
      ≤ numTrees (subSrc src1) (subTgt tgt1 f') := by exact_mod_cast hnat
  rw [hT1, hT2] at hreal
  linarith

set_option maxHeartbeats 4000000 in
/-- **Key lemma (maximiser form).** -/
theorem exists_subdiv_max (hloop : ∀ e, src e ≠ tgt e) (hmax : IsMaxTrees src tgt) {v : V}
    {e1 e2 : E} (h12 : e1 ≠ e2)
    (he1 : (src e1 = u ∧ tgt e1 = v) ∨ (src e1 = v ∧ tgt e1 = u))
    (he2 : (src e2 = u ∧ tgt e2 = v) ∨ (src e2 = v ∧ tgt e2 = u))
    (hexact : ∀ e, ((src e = u ∧ tgt e = v) ∨ (src e = v ∧ tgt e = u)) → e = e1 ∨ e = e2)
    (hd : 4 ≤ deg src tgt u) :
    ∃ f, f ≠ e1 ∧ ∃ hf2 : f ≠ e2, numTrees (subSrc (fun e : {e // e ≠ e2} => src e.1))
        (subTgt (fun e : {e // e ≠ e2} => tgt e.1) ⟨f, hf2⟩) = numTrees src tgt := by
  classical
  have huv : u ≠ v := by
    intro h; subst h
    rcases he1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hloop e1 (h1.trans h2.symm)
  have atu : ∀ e, ((src e = u ∧ tgt e = v) ∨ (src e = v ∧ tgt e = u)) →
      (src e = u ∨ tgt e = u) ∧ other src tgt u e = v := by
    intro e he
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Or.inl h1, by simp [other, h1, h2]⟩
    · refine ⟨Or.inr h2, ?_⟩
      have : ¬ src e = u := fun h => huv (h.symm.trans h1)
      unfold other; rw [if_neg this]; exact h1
  obtain ⟨u1, o1⟩ := atu e1 he1
  obtain ⟨u2, o2⟩ := atu e2 he2
  set K := Kmat src tgt u with hK
  set r := K v v with hr
  set T := (numTrees src tgt : ℝ) with hT
  have hTpos : 0 < T := by rw [hT]; exact_mod_cast numTrees_pos_max src tgt hmax
  set F := (incE src tgt u).filter (fun f => f ≠ e1 ∧ f ≠ e2) with hF
  have hFmem : ∀ f ∈ F, (src f = u ∨ tgt f = u) ∧ f ≠ e1 ∧ f ≠ e2 := by
    intro f hf
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hf
    exact ⟨mem_incE.1 h1, h2⟩
  have hFv : ∀ f ∈ F, other src tgt u f ≠ v := by
    intro f hf hov
    obtain ⟨hu, n1, n2⟩ := hFmem f hf
    have hj : (src f = u ∧ tgt f = v) ∨ (src f = v ∧ tgt f = u) := by
      unfold other at hov
      by_cases hs : src f = u
      · rw [if_pos hs] at hov; exact Or.inl ⟨hs, hov⟩
      · rw [if_neg hs] at hov; exact Or.inr ⟨hov, hu.resolve_left hs⟩
    rcases hexact f hj with h | h
    · exact n1 h
    · exact n2 h
  -- the complementary part of `incE u`
  have hpair : (incE src tgt u).filter (fun f => ¬ (f ≠ e1 ∧ f ≠ e2)) = {e1, e2} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, not_and_or, not_not]
    constructor
    · rintro ⟨-, h | h⟩
      · exact Or.inl h
      · exact Or.inr h
    · rintro (rfl | rfl)
      · exact ⟨⟨Finset.mem_univ _, u1⟩, Or.inl rfl⟩
      · exact ⟨⟨Finset.mem_univ _, u2⟩, Or.inr rfl⟩
  have hcardF : (F.card : ℝ) + 2 = deg src tgt u := by
    have := Finset.card_filter_add_card_filter_not (s := incE src tgt u) (fun f => f ≠ e1 ∧ f ≠ e2)
    rw [hpair, Finset.card_pair h12] at this
    unfold deg
    rw [← hF] at this
    exact_mod_cast this
  have hrowF : ∑ f ∈ F, K v (other src tgt u f) = 1 - 2 * r := by
    have h := K_row (v := u) hloop hmax (Ne.symm huv)
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun f => f ≠ e1 ∧ f ≠ e2), hpair,
      Finset.sum_pair h12, o1, o2] at h
    rw [← hF] at h
    simp only [hK] at h ⊢
    rw [hr]; linarith
  have hr2 : 2 * r ≤ 1 := by
    obtain ⟨hk, -⟩ := K_copies (v := u) hloop hmax u1
    rw [o1] at hk
    have h2le : (2 : ℝ) ≤ ((incE src tgt u).filter fun e => other src tgt u e = v).card := by
      have : ({e1, e2} : Finset E) ⊆ (incE src tgt u).filter fun e => other src tgt u e = v := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact Finset.mem_filter.2 ⟨mem_incE.2 u1, o1⟩
        · exact Finset.mem_filter.2 ⟨mem_incE.2 u2, o2⟩
      have := Finset.card_le_card this
      rw [Finset.card_pair h12] at this
      exact_mod_cast this
    have hr0 := K_diag_pos (v := u) hmax v
    simp only [hK, hr] at hk hr0 ⊢
    nlinarith
  -- the subdivisions
  by_contra hno
  push Not at hno
  have hcard1 : Fintype.card (Option {e // e ≠ e2}) = Fintype.card E := by
    rw [Fintype.card_option, card_subtype_ne]
    have : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e1⟩
    omega
  have hterm : ∀ f ∈ F, T * (3 - 2 * r - 2 * K v (other src tgt u f)) ≤ 2 * T - 1 := by
    intro f hf
    obtain ⟨hu, n1, n2⟩ := hFmem f hf
    have hav := hFv f hf
    set a := other src tgt u f with ha
    have hau : a ≠ u := other_ne (hloop f) hu
    -- the subdivision
    have hlow := numTrees_subdiv_lower hloop hmax n2 u2 hu (by rw [o2]; exact hav)
    rw [o2] at hlow
    have hPle : numTrees (subSrc (fun e : {e // e ≠ e2} => src e.1))
        (subTgt (fun e : {e // e ≠ e2} => tgt e.1) ⟨f, n2⟩) ≤ numTrees src tgt :=
      hmax _ _ _ _ hcard1 (subdiv_loopless (fun e : {e // e ≠ e2} => hloop e.1) _)
    have hPne := hno f n1 n2
    have hPle' : (numTrees (subSrc (fun e : {e // e ≠ e2} => src e.1))
        (subTgt (fun e : {e // e ≠ e2} => tgt e.1) ⟨f, n2⟩) : ℝ) ≤ T - 1 := by
      have : numTrees (subSrc (fun e : {e // e ≠ e2} => src e.1))
          (subTgt (fun e : {e // e ≠ e2} => tgt e.1) ⟨f, n2⟩) + 1 ≤ numTrees src tgt := by
        omega
      rw [hT]; have := (show ((numTrees (subSrc (fun e : {e // e ≠ e2} => src e.1))
          (subTgt (fun e : {e // e ≠ e2} => tgt e.1) ⟨f, n2⟩) + 1 : ℕ) : ℝ) ≤ numTrees src tgt by
            exact_mod_cast this)
      push_cast at this; linarith
    -- the move of `e₁` to `v–a`
    have hmv := numTrees_move_eq hloop hmax u1 hau
    rw [o1] at hmv
    have hloopS : ∀ e, Function.update src e1 v e ≠ Function.update tgt e1 a e := by
      intro e
      by_cases he : e = e1
      · subst he; simp [Ne.symm hav]
      · simp [Function.update_of_ne he, hloop e]
    have hSle : (numTrees (Function.update src e1 v) (Function.update tgt e1 a) : ℝ) ≤ T := by
      rw [hT]; exact_mod_cast hmax V E _ _ rfl hloopS
    rw [hmv] at hSle
    simp only [hK, hr] at hlow hSle ⊢
    nlinarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hlhs : ∑ f ∈ F, T * (3 - 2 * r - 2 * K v (other src tgt u f))
      = T * ((3 - 2 * r) * F.card - 2 * (1 - 2 * r)) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      hrowF]
    ring
  rw [hlhs] at hsum
  have hd' : (4 : ℝ) ≤ deg src tgt u := by exact_mod_cast hd
  have hF2 : (2 : ℝ) ≤ F.card := by linarith
  nlinarith [mul_nonneg hTpos.le (mul_nonneg (show (0 : ℝ) ≤ 1 - 2 * r by linarith)
    (show (0 : ℝ) ≤ (F.card : ℝ) - 2 by linarith))]

end Pinned

/-! ### Degree of an end of a double edge -/

theorem deg_ge_three_of_double {src tgt : E → V} (hloop : ∀ e, src e ≠ tgt e)
    (hmax : IsMaxTrees src tgt) (h3E : 3 ≤ Fintype.card E) {a b : V} (hab : a ≠ b)
    (hmab : mult src tgt a b = 2) :
    3 ≤ deg src tgt a := by
  classical
  obtain ⟨f1, f2, hf12, hF⟩ := Finset.card_eq_two.1 hmab
  have mf1 : f1 ∈ univ.filter fun e => (src e = a ∧ tgt e = b) ∨ (src e = b ∧ tgt e = a) := by
    rw [hF]; simp
  have mf2 : f2 ∈ univ.filter fun e => (src e = a ∧ tgt e = b) ∨ (src e = b ∧ tgt e = a) := by
    rw [hF]; simp
  have hf1 := (Finset.mem_filter.1 mf1).2
  have hf2 := (Finset.mem_filter.1 mf2).2
  have i1 : f1 ∈ incE src tgt a := by
    rw [mem_incE]; rcases hf1 with ⟨h, -⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  have i2 : f2 ∈ incE src tgt a := by
    rw [mem_incE]; rcases hf2 with ⟨h, -⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  have hge2 : 2 ≤ deg src tgt a := by
    unfold deg
    calc 2 = ({f1, f2} : Finset E).card := (Finset.card_pair hf12).symm
      _ ≤ _ := Finset.card_le_card (by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact i1
        · exact i2)
  have hne2 : deg src tgt a ≠ 2 := by
    intro hd2
    have hinc : incE src tgt a = {f1, f2} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact i1
        · exact i2
      · rw [Finset.card_pair hf12]; unfold deg at hd2; omega
    have hall : ∀ e, (src e = a ∨ tgt e = a) → (src e = b ∨ tgt e = b) := by
      intro e he
      have : e ∈ incE src tgt a := mem_incE.2 he
      rw [hinc, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · rcases hf1 with ⟨-, h⟩ | ⟨h, -⟩
        · exact Or.inr h
        · exact Or.inl h
      · rcases hf2 with ⟨-, h⟩ | ⟨h, -⟩
        · exact Or.inr h
        · exact Or.inl h
    have h3 : 3 ≤ Fintype.card V := by
      by_contra hlt
      push Not at hlt
      have hV : ∀ z : V, z = a ∨ z = b := by
        intro z
        by_contra hz
        push Not at hz
        have : ({a, b, z} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, Ne.symm hz.1]),
            Finset.card_pair (Ne.symm hz.2)]
        have := Finset.card_le_univ ({a, b, z} : Finset V)
        omega
      have hallE : univ.filter (fun e => (src e = a ∧ tgt e = b) ∨ (src e = b ∧ tgt e = a))
          = univ := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases hV (src e) with hs | hs <;> rcases hV (tgt e) with ht | ht
        · exact absurd (hs.trans ht.symm) (hloop e)
        · exact Or.inl ⟨hs, ht⟩
        · exact Or.inr ⟨hs, ht⟩
        · exact absurd (hs.trans ht.symm) (hloop e)
      unfold mult at hmab
      rw [hallE, Finset.card_univ] at hmab
      omega
    obtain ⟨w, hwa, hwb⟩ : ∃ w, w ≠ a ∧ w ≠ b := by
      by_contra hno
      push Not at hno
      have : Fintype.card V ≤ 2 := by
        calc Fintype.card V = (univ : Finset V).card := rfl
          _ ≤ ({a, b} : Finset V).card := Finset.card_le_card (by
              intro z _; by_cases hz : z = a
              · simp [hz]
              · simp [hno z hz])
          _ ≤ 2 := Finset.card_le_two
      omega
    exact not_conn_avoid (Ne.symm hwa) hall
      (no_cut_vertex src tgt hloop hmax h3 b a w hab hwb)
  omega

/-! ### Parallel excess -/

/-- Ordered pairs of distinct parallel edges. -/
def parPairs (src tgt : E → V) : Finset (E × E) :=
  univ.filter fun p => p.1 ≠ p.2 ∧
    ((src p.1 = src p.2 ∧ tgt p.1 = tgt p.2) ∨ (src p.1 = tgt p.2 ∧ tgt p.1 = src p.2))

/-- Parallel excess. -/
def pexc (src tgt : E → V) : ℕ := (parPairs src tgt).card

/-- All multiplicities are at most one. -/
def IsSimple (src tgt : E → V) : Prop := ∀ u w, mult src tgt u w ≤ 1

theorem isSimple_of_pexc_zero {src tgt : E → V} (h : pexc src tgt = 0) : IsSimple src tgt := by
  intro u w
  by_contra hlt
  push Not at hlt
  unfold mult at hlt
  obtain ⟨e, he, e', he', hne⟩ := Finset.one_lt_card.1 hlt
  have hmem : (e, e') ∈ parPairs src tgt := by
    simp only [parPairs, Finset.mem_filter, Finset.mem_univ, true_and] at he he' ⊢
    refine ⟨hne, ?_⟩
    rcases he with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases he' with ⟨c, d⟩ | ⟨c, d⟩
    · exact Or.inl ⟨a.trans c.symm, b.trans d.symm⟩
    · exact Or.inr ⟨a.trans d.symm, b.trans c.symm⟩
    · exact Or.inr ⟨a.trans d.symm, b.trans c.symm⟩
    · exact Or.inl ⟨a.trans c.symm, b.trans d.symm⟩
  unfold pexc at h
  rw [Finset.card_eq_zero] at h
  rw [h] at hmem; simp at hmem

/-- In a subdivision, the two new edges are parallel to nothing. -/
theorem subdiv_par_old {src tgt : E → V} (hloop : ∀ e, src e ≠ tgt e) (f : E)
    {p : Option E × Option E} (hp : p ∈ parPairs (subSrc src) (subTgt tgt f)) :
    ∃ a b : E, p = (some a, some b) ∧ a ≠ f ∧ b ≠ f := by
  obtain ⟨o1, o2⟩ := p
  simp only [parPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨hne, hpar⟩ := hp
  cases o1 with
  | none =>
    exfalso
    cases o2 with
    | none => exact hne rfl
    | some b =>
      by_cases hb : b = f
      · subst hb; simp [subSrc, subTgt] at hpar; exact hloop b hpar.symm
      · simp [subSrc, subTgt, hb] at hpar
  | some a =>
    cases o2 with
    | none =>
      exfalso
      by_cases ha : a = f
      · subst ha; simp [subSrc, subTgt] at hpar; exact hloop a hpar
      · simp [subSrc, subTgt, ha] at hpar
    | some b =>
      by_cases ha : a = f
      · by_cases hb : b = f
        · subst ha; subst hb; exact absurd rfl hne
        · exfalso; subst ha; simp [subSrc, subTgt, hb] at hpar
      · by_cases hb : b = f
        · exfalso; subst hb; simp [subSrc, subTgt, ha] at hpar
        · exact ⟨a, b, rfl, ha, hb⟩

/-- Deleting `e₂` (parallel to `e₁`) and subdividing another edge lowers the parallel excess. -/
theorem pexc_subdiv_lt {src tgt : E → V} (hloop : ∀ e, src e ≠ tgt e) {e1 e2 f : E}
    (h12 : e1 ≠ e2) (hf1 : f ≠ e1) (hf2 : f ≠ e2)
    (hpar : (src e1 = src e2 ∧ tgt e1 = tgt e2) ∨ (src e1 = tgt e2 ∧ tgt e1 = src e2)) :
    pexc (subSrc (fun e : {e // e ≠ e2} => src e.1))
        (subTgt (fun e : {e // e ≠ e2} => tgt e.1) ⟨f, hf2⟩) < pexc src tgt := by
  classical
  have hmem : (e1, e2) ∈ parPairs src tgt := by
    simp only [parPairs, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h12, hpar⟩
  refine lt_of_le_of_lt ?_ (Finset.card_erase_lt_of_mem hmem)
  unfold pexc
  refine Finset.card_le_card_of_injOn
    (fun p => (Option.elim p.1 f Subtype.val, Option.elim p.2 f Subtype.val)) ?_ ?_
  · intro p hp
    have hp' : p ∈ parPairs (subSrc (fun e : {e // e ≠ e2} => src e.1))
        (subTgt (fun e : {e // e ≠ e2} => tgt e.1) ⟨f, hf2⟩) := by simpa using hp
    obtain ⟨a, b, rfl, ha, hb⟩ := subdiv_par_old (fun e : {e // e ≠ e2} => hloop e.1) _ hp'
    rw [parPairs, Finset.mem_filter] at hp'
    obtain ⟨-, hne, hpar'⟩ := hp'
    simp only [subSrc, subTgt, Option.elim, if_neg ha, if_neg hb, Option.some.injEq] at hpar'
    show (a.1, b.1) ∈ (parPairs src tgt).erase (e1, e2)
    rw [Finset.mem_erase]
    refine ⟨fun h => b.2 (congrArg Prod.snd h), ?_⟩
    rw [parPairs, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun h => hne (congrArg some (Subtype.ext h)), hpar'⟩
  · intro p hp q hq hpq
    obtain ⟨a, b, rfl, -, -⟩ := subdiv_par_old (fun e : {e // e ≠ e2} => hloop e.1) _
      (Finset.mem_coe.1 hp)
    obtain ⟨c, d, rfl, -, -⟩ := subdiv_par_old (fun e : {e // e ≠ e2} => hloop e.1) _
      (Finset.mem_coe.1 hq)
    simp only [Option.elim, Prod.mk.injEq] at hpq
    rw [Subtype.ext hpq.1, Subtype.ext hpq.2]

/-! ### (U8) Main theorem -/

theorem exists_simple_Tmax (m : ℕ) (hm : 5 ≤ m) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq V) (_ : DecidableEq E)
      (src tgt : E → V), Fintype.card E = m ∧ (∀ e, src e ≠ tgt e) ∧
        numTrees src tgt = Tmax m ∧ IsSimple src tgt := by
  classical
  let P : ℕ → Prop := fun k => ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq V)
    (_ : DecidableEq E) (src tgt : E → V), Fintype.card E = m ∧ (∀ e, src e ≠ tgt e) ∧
      numTrees src tgt = Tmax m ∧ pexc src tgt = k
  have hP : ∃ k, P k := by
    obtain ⟨V, E, _, _, src, tgt, hE, hl, hT⟩ := exists_Tmax m
    exact ⟨_, V, E, inferInstance, inferInstance, Classical.decEq _, Classical.decEq _, src, tgt,
      hE, hl, hT, rfl⟩
  obtain ⟨V, E, iV, iE, dV, dE, src, tgt, hE, hl, hT, hk⟩ := Nat.find_spec hP
  refine ⟨V, E, iV, iE, dV, dE, src, tgt, hE, hl, hT, ?_⟩
  intro u v
  by_contra hlt
  push Not at hlt
  have hT' : numTrees src tgt = Tmax (Fintype.card E) := by rw [hE]; exact hT
  have hmax := isMaxTrees_of_Tmax hT'
  have hτ := numTrees_pos_max src tgt hmax
  have hm2 : mult src tgt u v = 2 :=
    le_antisymm (mult_le_two src tgt hl hmax (by omega) u v) hlt
  have huv : u ≠ v := by intro h; subst h; rw [mult_self hl] at hm2; omega
  have hm2' := hm2
  unfold mult at hm2'
  obtain ⟨e1, e2, h12, hC⟩ := Finset.card_eq_two.1 hm2'
  have mem1 : e1 ∈ univ.filter fun e => (src e = u ∧ tgt e = v) ∨ (src e = v ∧ tgt e = u) := by
    rw [hC]; simp
  have mem2 : e2 ∈ univ.filter fun e => (src e = u ∧ tgt e = v) ∨ (src e = v ∧ tgt e = u) := by
    rw [hC]; simp
  have he1 := (Finset.mem_filter.1 mem1).2
  have he2 := (Finset.mem_filter.1 mem2).2
  have hexact : ∀ e, ((src e = u ∧ tgt e = v) ∨ (src e = v ∧ tgt e = u)) → e = e1 ∨ e = e2 := by
    intro e he
    have : e ∈ univ.filter fun e => (src e = u ∧ tgt e = v) ∨ (src e = v ∧ tgt e = u) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩
    rw [hC] at this; simpa using this
  have hpar : (src e1 = src e2 ∧ tgt e1 = tgt e2) ∨ (src e1 = tgt e2 ∧ tgt e1 = src e2) := by
    rcases he1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases he2 with ⟨c, d⟩ | ⟨c, d⟩
    · exact Or.inl ⟨a.trans c.symm, b.trans d.symm⟩
    · exact Or.inr ⟨a.trans d.symm, b.trans c.symm⟩
    · exact Or.inr ⟨a.trans d.symm, b.trans c.symm⟩
    · exact Or.inl ⟨a.trans c.symm, b.trans d.symm⟩
  have step : ∀ a b : V, ((src e1 = a ∧ tgt e1 = b) ∨ (src e1 = b ∧ tgt e1 = a)) →
      ((src e2 = a ∧ tgt e2 = b) ∨ (src e2 = b ∧ tgt e2 = a)) →
      (∀ e, ((src e = a ∧ tgt e = b) ∨ (src e = b ∧ tgt e = a)) → e = e1 ∨ e = e2) →
      4 ≤ deg src tgt a → False := by
    intro a b ha1 ha2 hax hd
    obtain ⟨f, hf1, hf2, hfT⟩ := exists_subdiv_max (u := a) hl hmax h12 ha1 ha2 hax hd
    have hlt' := pexc_subdiv_lt hl h12 hf1 hf2 hpar
    rw [hk] at hlt'
    apply Nat.find_min hP hlt'
    refine ⟨Option V, Option {e // e ≠ e2}, inferInstance, inferInstance, inferInstance,
      inferInstance, _, _, ?_, subdiv_loopless (fun e : {e // e ≠ e2} => hl e.1) _,
      by rw [hfT, hT], rfl⟩
    rw [Fintype.card_option, card_subtype_ne]
    have : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e1⟩
    omega
  have hdu := deg_ge_three_of_double hl hmax (by omega) huv hm2
  have hdv := deg_ge_three_of_double hl hmax (by omega) (Ne.symm huv)
    (by rw [mult_comm]; exact hm2)
  by_cases hu4 : 4 ≤ deg src tgt u
  · exact step u v he1 he2 hexact hu4
  by_cases hv4 : 4 ≤ deg src tgt v
  · refine step v u (Or.comm.1 he1) (Or.comm.1 he2) (fun e he => hexact e (Or.comm.1 he)) hv4
  have hu3 : (incE src tgt u).card = 3 := by unfold deg at hdu hu4; omega
  have hv3 : (incE src tgt v).card = 3 := by unfold deg at hdv hv4; omega
  have := (eight_tau_le_seven src tgt hl (by omega) hu3 hv3 hm2').2
  rw [← hT'] at this
  omega

/-! ### Small numbers of edges -/

theorem Tmax_le_choose_half (m : ℕ) : Tmax m ≤ m.choose (m / 2) := by
  refine csSup_le (treeCounts_nonempty m) ?_
  rintro n ⟨V', E', _, _, s, t, hE, hl, rfl⟩
  classical
  have := numTrees_le_choose s t
  rw [hE] at this
  exact this.trans (Nat.choose_le_middle _ _)

def ptSrc : Fin 0 → Fin 1 := Fin.elim0
def ptTgt : Fin 0 → Fin 1 := Fin.elim0
def k2Src : Fin 1 → Fin 2 := ![0]
def k2Tgt : Fin 1 → Fin 2 := ![1]
def dblSrc : Fin 2 → Fin 2 := ![0, 0]
def dblTgt : Fin 2 → Fin 2 := ![1, 1]
def triSrc3 : Fin 3 → Fin 3 := ![0, 1, 0]
def triTgt3 : Fin 3 → Fin 3 := ![1, 2, 2]

theorem numTrees_pt : numTrees ptSrc ptTgt = 1 :=
  Numbers.numTrees_eq_of_LU _ _ 0 1 ![![1]] ![![1]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem numTrees_k2 : numTrees k2Src k2Tgt = 1 :=
  Numbers.numTrees_eq_of_LU _ _ 1 1 ![![1, 0], ![0, 1]] ![![1, 0], ![0, 1]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem numTrees_dbl : numTrees dblSrc dblTgt = 2 :=
  Numbers.numTrees_eq_of_LU _ _ 1 2 ![![1, 0], ![0, 1]] ![![2, 0], ![0, 1]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem numTrees_tri3 : numTrees triSrc3 triTgt3 = 3 :=
  Numbers.numTrees_eq_of_LU _ _ 2 3 ![![1, 0, 0], ![1, 2, 0], ![0, 0, 1]]
    ![![2, -1, 0], ![0, 3, 0], ![0, 0, 1]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem Tmax_zero : Tmax 0 = 1 := by
  apply le_antisymm Tmax_zero_le
  have h := le_Tmax ptSrc ptTgt (fun e => Fin.elim0 e)
  rwa [numTrees_pt, Fintype.card_fin] at h

theorem Tmax_one : Tmax 1 = 1 := by
  apply le_antisymm ((Tmax_le_choose_half 1).trans (by decide))
  have h := le_Tmax k2Src k2Tgt (by decide)
  rwa [numTrees_k2, Fintype.card_fin] at h

theorem Tmax_two : Tmax 2 = 2 := by
  apply le_antisymm ((Tmax_le_choose_half 2).trans (by decide))
  have h := le_Tmax dblSrc dblTgt (by decide)
  rwa [numTrees_dbl, Fintype.card_fin] at h

theorem Tmax_three : Tmax 3 = 3 := by
  apply le_antisymm ((Tmax_le_choose_half 3).trans (by decide))
  have h := le_Tmax triSrc3 triTgt3 (by decide)
  rwa [numTrees_tri3, Fintype.card_fin] at h

/-- Two vertices: every edge of a loopless multigraph joins them. -/
theorem all_parallel_of_card_two {src tgt : E → V} (hloop : ∀ e, src e ≠ tgt e)
    (hV : Fintype.card V = 2) (e : E) :
    mult src tgt (src e) (tgt e) = Fintype.card E := by
  classical
  have hV' : ∀ z : V, z = src e ∨ z = tgt e := by
    intro z
    by_contra hz
    push Not at hz
    have : ({src e, tgt e, z} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hloop e, Ne.symm hz.1]),
        Finset.card_pair (Ne.symm hz.2)]
    have := Finset.card_le_univ ({src e, tgt e, z} : Finset V)
    omega
  unfold mult
  have : (univ.filter fun e' => (src e' = src e ∧ tgt e' = tgt e) ∨
      (src e' = tgt e ∧ tgt e' = src e)) = univ := by
    ext e'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases hV' (src e') with hs | hs <;> rcases hV' (tgt e') with ht | ht
    · exact absurd (hs.trans ht.symm) (hloop e')
    · exact Or.inl ⟨hs, ht⟩
    · exact Or.inr ⟨hs, ht⟩
    · exact absurd (hs.trans ht.symm) (hloop e')
  rw [this, Finset.card_univ]

/-- A simple loopless graph with two edges has at most one spanning tree (`< T(2) = 2`). -/
theorem simple_two_le (src tgt : E → V) (hloop : ∀ e, src e ≠ tgt e) (hs : IsSimple src tgt)
    (hE : Fintype.card E = 2) : numTrees src tgt ≤ 1 := by
  classical
  have hc := numTrees_le_choose src tgt
  rw [hE] at hc
  by_cases hV : Fintype.card V = 2
  · exfalso
    obtain ⟨e⟩ : Nonempty E := Fintype.card_pos_iff.1 (by omega)
    have h := all_parallel_of_card_two hloop hV e
    have := hs (src e) (tgt e)
    omega
  · refine hc.trans ?_
    rcases h : Fintype.card V - 1 with _ | _ | _ | k
    · decide
    · omega
    · decide
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; omega

/-- A simple loopless graph with four edges has at most four spanning trees (`< T(4) = 5`). -/
theorem simple_four_le (src tgt : E → V) (hloop : ∀ e, src e ≠ tgt e) (hs : IsSimple src tgt)
    (hE : Fintype.card E = 4) : numTrees src tgt ≤ 4 := by
  classical
  have hc := numTrees_le_choose src tgt
  rw [hE] at hc
  by_cases hV : Fintype.card V = 3
  · exfalso
    have hdeg : ∀ u, deg src tgt u ≤ 2 := by
      intro u
      rw [deg_eq_sum_mult hloop, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
        mult_self hloop, zero_add]
      calc _ ≤ ∑ w ∈ univ.erase u, 1 := Finset.sum_le_sum (fun w _ => hs u w)
        _ = 2 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (mem_univ _),
            card_univ, hV]
    have hsum := sum_deg hloop (src := src) (tgt := tgt)
    have : ∑ v, deg src tgt v ≤ ∑ _v : V, 2 := Finset.sum_le_sum (fun v _ => hdeg v)
    rw [Finset.sum_const, card_univ, hV, hsum, hE, smul_eq_mul] at this
    omega
  · refine hc.trans ?_
    rcases h : Fintype.card V - 1 with _ | _ | _ | _ | _ | k
    · decide
    · decide
    · omega
    · decide
    · decide
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; omega

/-- **U8, complete form.**  `T(m)` is attained by a simple loopless graph iff `m ≠ 2, 4`. -/
theorem simple_Tmax_iff (m : ℕ) :
    (∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq V) (_ : DecidableEq E)
      (src tgt : E → V), Fintype.card E = m ∧ (∀ e, src e ≠ tgt e) ∧
        numTrees src tgt = Tmax m ∧ IsSimple src tgt) ↔ m ≠ 2 ∧ m ≠ 4 := by
  constructor
  · rintro ⟨V, E, _, _, _, _, src, tgt, hE, hl, hT, hs⟩
    constructor
    · rintro rfl
      have := simple_two_le src tgt hl hs hE
      rw [hT, Tmax_two] at this; omega
    · rintro rfl
      have := simple_four_le src tgt hl hs hE
      rw [hT, Tmax_four] at this; omega
  · rintro ⟨h2, h4⟩
    rcases (show m = 0 ∨ m = 1 ∨ m = 3 ∨ 5 ≤ m by omega) with rfl | rfl | rfl | h5
    · exact ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, ptSrc, ptTgt,
        Fintype.card_fin _, fun e => Fin.elim0 e, by rw [numTrees_pt, Tmax_zero],
        by unfold IsSimple; decide⟩
    · exact ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, k2Src, k2Tgt,
        Fintype.card_fin _, by decide, by rw [numTrees_k2, Tmax_one],
        by unfold IsSimple; decide⟩
    · exact ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, triSrc3, triTgt3,
        Fintype.card_fin _, by decide, by rw [numTrees_tri3, Tmax_three],
        by unfold IsSimple; decide⟩
    · exact exists_simple_Tmax m h5

end KStruct
