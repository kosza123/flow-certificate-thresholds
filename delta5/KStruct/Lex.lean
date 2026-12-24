module

public import KStruct.Small4

/- Module-system port for Palomar. See NOTICE for source and changes. -/
@[expose] public section


/-!
# (U6) Lexicographic basics: `Φ = ∑ deg²` among maximisers

* `Phi` : `Φ(G) = ∑_v deg(v)²`;
* `exists_phiMin` : for every `m` there is a loopless multigraph with `m` edges attaining `T(m)`
  which minimises `Φ` among all loopless multigraphs with `m` edges attaining `T(m)` (`IsPhiMin`);
* `phi_reloc_tgt`, `phi_reloc_src` : relocating one endpoint of an edge from `v` to `x` (`x ≠ v`,
  the result loopless) changes `Φ` by exactly `2 (d_x − d_v + 1)`;
* `phi_split` : splitting `v` (degree `d`) by moving the `v`-ends of `k` of its edges to a new vertex
  changes `Φ` by exactly `−2 k (d − k)`;
* `phiMin_no_neutral_reloc_tgt/src` : in a `Φ`-minimal maximiser no relocation from a degree-5
  vertex to a vertex of degree `≤ 3` preserves `τ`;
* `phiMin_no_neutral_split` : in a `Φ`-minimal maximiser no nontrivial split (`0 < k < d`) preserves
  `τ`.

Credits: Filip Majchrzak's work with GPT (OpenAI) (DELTA4_NOTES.md §2–3); formalisation — Claude
sessions.
-/

open Matrix Finset Kenyon Delta5

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace KStruct

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- `Φ(G) = ∑_v deg(v)²`. -/
def Phi (src tgt : E → V) : ℕ := ∑ v, deg src tgt v ^ 2

/-- `G` attains the maximum number of trees and minimises `Φ` among the graphs that do. -/
def IsPhiMin (src tgt : E → V) : Prop :=
  IsMaxTrees src tgt ∧
    ∀ (V' E' : Type) [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E'] (src' tgt' : E' → V'),
      Fintype.card E' = Fintype.card E → (∀ e, src' e ≠ tgt' e) →
        numTrees src' tgt' = numTrees src tgt → Phi src tgt ≤ Phi src' tgt'

theorem isMaxTrees_of_Tmax {src tgt : E → V} (h : numTrees src tgt = Tmax (Fintype.card E)) :
    IsMaxTrees src tgt := by
  intro V' E' _ _ _ src' tgt' hcard hl
  rw [h, ← hcard]; exact le_Tmax src' tgt' hl

/-- **Existence of a `Φ`-minimal maximiser.** -/
theorem exists_phiMin (m : ℕ) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq V) (_ : DecidableEq E)
      (src tgt : E → V), Fintype.card E = m ∧ (∀ e, src e ≠ tgt e) ∧
        numTrees src tgt = Tmax m ∧ IsPhiMin src tgt := by
  classical
  let P : ℕ → Prop := fun k => ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq V)
    (_ : DecidableEq E) (src tgt : E → V), Fintype.card E = m ∧ (∀ e, src e ≠ tgt e) ∧
      numTrees src tgt = Tmax m ∧ Phi src tgt = k
  have hP : ∃ k, P k := by
    obtain ⟨V, E, _, _, src, tgt, hE, hl, hT⟩ := exists_Tmax m
    exact ⟨_, V, E, inferInstance, inferInstance, Classical.decEq _, Classical.decEq _, src, tgt,
      hE, hl, hT, rfl⟩
  obtain ⟨V, E, iV, iE, dV, dE, src, tgt, hE, hl, hT, hk⟩ := Nat.find_spec hP
  refine ⟨V, E, iV, iE, dV, dE, src, tgt, hE, hl, hT, ?_, ?_⟩
  · exact isMaxTrees_of_Tmax (by rw [hE]; exact hT)
  · intro V' E' _ _ _ _ src' tgt' hcard hl' hτ
    rw [hk]
    apply Nat.find_min'
    exact ⟨V', E', inferInstance, inferInstance, inferInstance, inferInstance, src', tgt',
      by rw [hcard, hE], hl', by rw [hτ, hT], rfl⟩

/-! ### Exact potential changes -/

/-- Sum of a function that differs from another only at `v` and `x`. -/
theorem sum_sq_change (f g : V → ℕ) {v x : V} (hvx : v ≠ x) (hrest : ∀ z, z ≠ v → z ≠ x → g z = f z) :
    ((∑ z, g z ^ 2 : ℕ) : ℤ) - ∑ z, f z ^ 2
      = ((g v : ℤ) ^ 2 - (f v) ^ 2) + ((g x : ℤ) ^ 2 - (f x) ^ 2) := by
  push_cast
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_add v x hvx]
  · intro z _ hz; rw [hrest z hz.1 hz.2]; ring
  · intro h; exact absurd (Finset.mem_univ v) h
  · intro h; exact absurd (Finset.mem_univ x) h

/-- **Relocating the `tgt`-end of `e` from `v` to `x`:** `ΔΦ = 2 (d_x − d_v + 1)`. -/
theorem phi_reloc_tgt {src tgt : E → V} (hloop : ∀ e, src e ≠ tgt e) {e : E} {v x : V}
    (hv : tgt e = v) (hxv : x ≠ v) (hsx : src e ≠ x) :
    (Phi src (Function.update tgt e x) : ℤ) - Phi src tgt
      = 2 * ((deg src tgt x : ℤ) - deg src tgt v + 1) := by
  have hsv : src e ≠ v := hv ▸ hloop e
  -- degrees after the move
  have hother : ∀ z, z ≠ v → z ≠ x → deg src (Function.update tgt e x) z = deg src tgt z := by
    intro z hzv hzx
    unfold deg incE
    congr 1; ext e'
    by_cases he : e' = e
    · subst he; simp [Function.update_self, hv, Ne.symm hzv, Ne.symm hzx]
    · simp [Function.update_of_ne he]
  have hdv : deg src (Function.update tgt e x) v + 1 = deg src tgt v := by
    unfold deg incE
    have : (univ.filter fun e' => src e' = v ∨ tgt e' = v)
        = insert e (univ.filter fun e' => src e' = v ∨ Function.update tgt e x e' = v) := by
      ext e'
      by_cases he : e' = e
      · subst he; simp [hv]
      · simp [Function.update_of_ne he, he]
    rw [this, Finset.card_insert_of_notMem]
    simp [hsv, Ne.symm hxv, hxv]
  have hdx : deg src (Function.update tgt e x) x = deg src tgt x + 1 := by
    unfold deg incE
    have : (univ.filter fun e' => src e' = x ∨ Function.update tgt e x e' = x)
        = insert e (univ.filter fun e' => src e' = x ∨ tgt e' = x) := by
      ext e'
      by_cases he : e' = e
      · subst he; simp
      · simp [Function.update_of_ne he, he]
    rw [this, Finset.card_insert_of_notMem]
    simp [hsx, hv, hxv, Ne.symm hxv]
  unfold Phi
  rw [sum_sq_change _ _ (Ne.symm hxv) (fun z h1 h2 => hother z h1 h2)]
  have h1 : (deg src (Function.update tgt e x) v : ℤ) = deg src tgt v - 1 := by omega
  have h2 : (deg src (Function.update tgt e x) x : ℤ) = deg src tgt x + 1 := by omega
  rw [h1, h2]; ring

/-- **Relocating the `src`-end of `e` from `v` to `x`.** -/
theorem phi_reloc_src {src tgt : E → V} (hloop : ∀ e, src e ≠ tgt e) {e : E} {v x : V}
    (hv : src e = v) (hxv : x ≠ v) (htx : tgt e ≠ x) :
    (Phi (Function.update src e x) tgt : ℤ) - Phi src tgt
      = 2 * ((deg src tgt x : ℤ) - deg src tgt v + 1) := by
  have hdeg : ∀ (s t : E → V) z, deg s t z = deg t s z := by
    intro s t z; unfold deg incE; congr 1; ext e'; simp [or_comm]
  have hphi : ∀ (s t : E → V), Phi s t = Phi t s := by
    intro s t; unfold Phi; congr 1; ext z; rw [hdeg]
  rw [hphi (Function.update src e x), hphi src, hdeg src tgt x, hdeg src tgt v]
  exact phi_reloc_tgt (fun e' => Ne.symm (hloop e')) hv hxv htx

/-- **Splitting `v`:** moving the `v`-ends of the `k` edges of `S` to a new vertex gives
`ΔΦ = −2 k (d − k)`. -/
theorem phi_split {src tgt : E → V} (hloop : ∀ e, src e ≠ tgt e) (v : V) (S : Finset E)
    (hS : S ⊆ incE src tgt v) :
    (Phi (splitEnd S src v) (splitEnd S tgt v) : ℤ) - Phi src tgt
      = -2 * S.card * ((deg src tgt v : ℤ) - S.card) := by
  have hSv : ∀ e ∈ S, src e = v ∨ tgt e = v := fun e he => mem_incE.1 (hS he)
  -- degrees of the split graph
  have hz : ∀ z, z ≠ v → deg (splitEnd S src v) (splitEnd S tgt v) (Sum.inl z) = deg src tgt z := by
    intro z hzv
    unfold deg incE
    refine congrArg Finset.card (Finset.ext fun e => ?_)
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, splitEnd]
    by_cases he : e ∈ S <;> by_cases hs : src e = v <;> by_cases ht : tgt e = v
    · exact absurd (hs.trans ht.symm) (hloop e)
    all_goals simp [he, hs, ht, Ne.symm hzv]
  have hvdeg : deg (splitEnd S src v) (splitEnd S tgt v) (Sum.inl v) + S.card = deg src tgt v := by
    unfold deg incE
    have : (univ.filter fun e => splitEnd S src v e = Sum.inl v ∨ splitEnd S tgt v e = Sum.inl v)
        = (univ.filter fun e => src e = v ∨ tgt e = v) \ S := by
      ext e
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, splitEnd]
      by_cases he : e ∈ S
      · have := hloop e
        rcases hSv e he with h | h
        · have h' : ¬ tgt e = v := fun h2 => this (h.trans h2.symm)
          simp [he, h, h']
        · have h' : ¬ src e = v := fun h2 => this (h2.trans h.symm)
          simp [he, h, h']
      · simp [he]
    rw [this]
    exact Finset.card_sdiff_add_card_eq_card hS
  have hnew : deg (splitEnd S src v) (splitEnd S tgt v) (Sum.inr ()) = S.card := by
    unfold deg incE
    have : (univ.filter fun e => splitEnd S src v e = Sum.inr () ∨ splitEnd S tgt v e = Sum.inr ()) = S := by
      ext e
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, splitEnd]
      by_cases he : e ∈ S
      · rcases hSv e he with h | h <;> simp [he, h]
      · simp [he]
    rw [this]
  unfold Phi
  have hnew' : ∑ a : Unit, deg (splitEnd S src v) (splitEnd S tgt v) (Sum.inr a) ^ 2 = S.card ^ 2 := by
    rw [Fintype.sum_unique]; exact congrArg (· ^ 2) hnew
  rw [Fintype.sum_sum_type, hnew']
  have hsplit : ∑ z : V, deg (splitEnd S src v) (splitEnd S tgt v) (Sum.inl z) ^ 2
      = ∑ z : V, (if z = v then (deg src tgt v - S.card) ^ 2 else deg src tgt z ^ 2) := by
    apply Finset.sum_congr rfl; intro z _
    by_cases hzv : z = v
    · subst hzv; rw [if_pos rfl]; congr 1; omega
    · rw [if_neg hzv, hz z hzv]
  rw [hsplit, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ v), if_pos rfl,
    Finset.sum_congr rfl (fun z hz => if_neg (Finset.ne_of_mem_erase hz))]
  have hle : S.card ≤ deg src tgt v := by omega
  push_cast [Nat.cast_sub hle]
  ring

/-! ### Corollaries for `Φ`-minimal maximisers -/

theorem phiMin_no_neutral_reloc_tgt {src tgt : E → V} (hloop : ∀ e, src e ≠ tgt e)
    (hmin : IsPhiMin src tgt) {e : E} {v x : V} (hv : tgt e = v) (hxv : x ≠ v) (hsx : src e ≠ x)
    (h5 : deg src tgt v = 5) (h3 : deg src tgt x ≤ 3) :
    numTrees src (Function.update tgt e x) ≠ numTrees src tgt := by
  intro hτ
  have hl' : ∀ e', src e' ≠ Function.update tgt e x e' := by
    intro e'
    by_cases he : e' = e
    · subst he; simp [hsx]
    · simp [Function.update_of_ne he, hloop e']
  have hle := hmin.2 V E src (Function.update tgt e x) rfl hl' hτ
  have hΔ := phi_reloc_tgt hloop hv hxv hsx
  have : (Phi src tgt : ℤ) ≤ Phi src (Function.update tgt e x) := by exact_mod_cast hle
  rw [h5] at hΔ
  push_cast at hΔ
  have : (deg src tgt x : ℤ) ≤ 3 := by exact_mod_cast h3
  linarith

theorem phiMin_no_neutral_reloc_src {src tgt : E → V} (hloop : ∀ e, src e ≠ tgt e)
    (hmin : IsPhiMin src tgt) {e : E} {v x : V} (hv : src e = v) (hxv : x ≠ v) (htx : tgt e ≠ x)
    (h5 : deg src tgt v = 5) (h3 : deg src tgt x ≤ 3) :
    numTrees (Function.update src e x) tgt ≠ numTrees src tgt := by
  intro hτ
  have hl' : ∀ e', Function.update src e x e' ≠ tgt e' := by
    intro e'
    by_cases he : e' = e
    · subst he; simp [Ne.symm htx]
    · simp [Function.update_of_ne he, hloop e']
  have hle := hmin.2 V E (Function.update src e x) tgt rfl hl' hτ
  have hΔ := phi_reloc_src hloop hv hxv htx
  have : (Phi src tgt : ℤ) ≤ Phi (Function.update src e x) tgt := by exact_mod_cast hle
  rw [h5] at hΔ
  push_cast at hΔ
  have : (deg src tgt x : ℤ) ≤ 3 := by exact_mod_cast h3
  linarith

theorem phiMin_no_neutral_split {src tgt : E → V} (hloop : ∀ e, src e ≠ tgt e)
    (hmin : IsPhiMin src tgt) (v : V) (S : Finset E) (hS : S ⊆ incE src tgt v)
    (hk : 0 < S.card) (hk' : S.card < deg src tgt v) :
    numTrees (splitEnd S src v) (splitEnd S tgt v) ≠ numTrees src tgt := by
  intro hτ
  have hle := hmin.2 (V ⊕ Unit) E (splitEnd S src v) (splitEnd S tgt v) rfl
    (splitEnd_loopless hloop v S) hτ
  have hΔ := phi_split hloop v S hS
  have : (Phi src tgt : ℤ) ≤ Phi (splitEnd S src v) (splitEnd S tgt v) := by exact_mod_cast hle
  have h1 : (0 : ℤ) < S.card := by exact_mod_cast hk
  have h2 : (0 : ℤ) < (deg src tgt v : ℤ) - S.card := by
    have : (S.card : ℤ) < deg src tgt v := by exact_mod_cast hk'
    linarith
  nlinarith [mul_pos h1 h2]

end KStruct
