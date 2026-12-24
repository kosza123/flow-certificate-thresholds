module

public import Delta5.Pinned

/- Module-system port for Palomar. See NOTICE for source and changes. -/
@[expose] public section


/-!
# Edges at a vertex: row sums, deletion, edge moves and vertex splits

`src tgt : E → V` is a loopless multigraph and `v` a vertex; `other e` is the end of an edge `e`
at `v` different from `v`.  With `M = pinLap src tgt univ v`:

* `pinLap_mulVec_one`   : `M 𝟙 = e_v + Σ_{e at v} e_{other e}`;
* `det_delete_incident` : `numTreesWithout e = det M · (1 - M⁻¹ a a)` for an edge `e` at `v`, `a = other e`;
* `pinLap_move`         : moving `e = v–a` to `a–b` gives `M - e_a e_aᵀ + (e_a - e_b)(e_a - e_b)ᵀ`;
* `pinLap_split`        : moving the `v`-ends of the edges in `S` to a new vertex gives the bordered
  matrix `[[M, -β], [-βᵀ, Σ β]]` with `β = Σ_{e ∈ S} e_{other e}`.
-/

open Matrix Finset Kenyon

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Delta5

variable {V E : Type} [Fintype V] [DecidableEq V]

/-- The end of `e` different from `v` (for an edge at `v`). -/
def other (src tgt : E → V) (v : V) (e : E) : V := if src e = v then tgt e else src e

theorem other_ne {src tgt : E → V} {v : V} {e : E} (hl : src e ≠ tgt e)
    (hv : src e = v ∨ tgt e = v) : other src tgt v e ≠ v := by
  unfold other
  rcases hv with hs | ht
  · rw [if_pos hs]; exact fun h => hl (hs.trans h.symm)
  · by_cases hs : src e = v
    · exact absurd (hs.trans ht.symm) hl
    · rw [if_neg hs]; exact hs

theorem incR_of_src {src tgt : E → V} {v : V} {e : E} (hs : src e = v) (hl : src e ≠ tgt e) :
    incR src tgt {v} e = Pi.single (tgt e) 1 := by
  have ht : tgt e ≠ v := fun h => hl (hs.trans h.symm)
  funext y
  by_cases hy : y = v
  · subst hy
    simp [incR, Pi.single_apply, Ne.symm ht]
  · have h1 : ¬ src e = y := fun h => hy (h ▸ hs)
    by_cases h2 : tgt e = y
    · subst h2; simp [incR, inc, hy, h1]
    · simp [incR, inc, hy, h1, h2, Pi.single_apply, Ne.symm h2]

theorem incR_of_tgt {src tgt : E → V} {v : V} {e : E} (ht : tgt e = v) (hl : src e ≠ tgt e) :
    incR src tgt {v} e = -Pi.single (src e) 1 := by
  have hs : src e ≠ v := fun h => hl (h.trans ht.symm)
  funext y
  by_cases hy : y = v
  · subst hy
    simp [incR, Pi.single_apply, Ne.symm hs]
  · have h1 : ¬ tgt e = y := fun h => hy (h ▸ ht)
    by_cases h2 : src e = y
    · subst h2; simp [incR, inc, hy, h1]
    · simp [incR, inc, hy, h1, h2, Pi.single_apply, Ne.symm h2]

theorem incR_of_ne {src tgt : E → V} {v : V} {e : E} (hs : src e ≠ v) (ht : tgt e ≠ v) :
    incR src tgt {v} e = inc src tgt e := by
  funext y
  by_cases hy : y = v
  · subst hy; simp [incR, inc, hs, ht]
  · simp [incR, hy]

theorem sum_inc (src tgt : E → V) (e : E) : ∑ y, inc src tgt e y = 0 := by
  have := inc_dot src tgt e (fun _ => (1 : ℝ))
  simpa using this

theorem vecMulVec_neg_neg (x : V → ℝ) : vecMulVec (-x) (-x) = vecMulVec x x := by
  ext a b; simp [vecMulVec_apply]

theorem vecMulVec_incR_incident {src tgt : E → V} {v : V} {e : E} (hl : src e ≠ tgt e)
    (hv : src e = v ∨ tgt e = v) :
    vecMulVec (incR src tgt {v} e) (incR src tgt {v} e)
      = vecMulVec (Pi.single (other src tgt v e) 1) (Pi.single (other src tgt v e) 1) := by
  rcases hv with hs | ht
  · rw [incR_of_src hs hl]; simp [other, hs]
  · have hs : src e ≠ v := fun h => hl (h.trans ht.symm)
    rw [incR_of_tgt ht hl, vecMulVec_neg_neg]; simp [other, hs]

/-- Row sums of the pinned Laplacian. -/
theorem pinLap_mulVec_one [Fintype E] (src tgt : E → V) (hloop : ∀ e, src e ≠ tgt e) (v : V) :
    pinLap src tgt univ v *ᵥ (fun _ => (1 : ℝ))
      = Pi.single v 1
        + ∑ e ∈ univ.filter (fun e => src e = v ∨ tgt e = v), Pi.single (other src tgt v e) 1 := by
  simp only [pinLap, redMat, add_mulVec, one_smul, sum_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
  congr 1
  · funext x
    rw [mulVec_diagonal]
    by_cases hx : x = v
    · subst hx; simp
    · simp [hx, Pi.single_apply]
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hs : src e = v
    · rw [incR_of_src hs (hloop e), if_pos (Or.inl hs)]
      simp [other, hs, single_one_dotProduct]
    · by_cases ht : tgt e = v
      · rw [incR_of_tgt ht (hloop e), if_pos (Or.inr ht)]
        simp [other, hs, dotProduct, Pi.single_apply]
      · rw [incR_of_ne hs ht, if_neg (by tauto)]
        have h0 : inc src tgt e ⬝ᵥ (fun _ => (1 : ℝ)) = 0 := by
          simpa [dotProduct] using sum_inc src tgt e
        rw [h0, zero_smul]

/-- Rank-one determinant update. -/
theorem det_sub_vecMulVec_single (M : Matrix V V ℝ) (hM : IsUnit M.det) (a : V) :
    (M - vecMulVec (Pi.single a 1) (Pi.single a 1)).det = M.det * (1 - M⁻¹ a a) := by
  set U : Matrix V Unit ℝ := of fun k _ => -((Pi.single a (1 : ℝ) : V → ℝ) k) with hU
  set W : Matrix Unit V ℝ := of fun _ k => (Pi.single a (1 : ℝ) : V → ℝ) k with hW
  have h : M - vecMulVec (Pi.single a 1) (Pi.single a 1) = M + U * W := by
    ext k l
    simp [hU, hW, Matrix.mul_apply, vecMulVec_apply, sub_eq_add_neg]
  rw [h, det_add_mul U W hM]
  congr 1
  rw [det_unique]
  simp [hU, hW, Matrix.mul_apply, Pi.single_apply, sub_eq_add_neg]

/-- Trees avoiding an edge `e = v–a`: `numTreesWithout e = det M · (1 - M⁻¹ a a)`. -/
theorem det_delete_incident [Fintype E] [DecidableEq E] (src tgt : E → V)
    (hloop : ∀ e, src e ≠ tgt e) (v : V) {e : E} (hv : src e = v ∨ tgt e = v)
    (hM : IsUnit (pinLap src tgt univ v).det) :
    (numTreesWithout src tgt e : ℝ)
      = (pinLap src tgt univ v).det
        * (1 - (pinLap src tgt univ v)⁻¹ (other src tgt v e) (other src tgt v e)) := by
  rw [← numForests_erase_eq src tgt v e, ← det_pinLap]
  have h := pinLap_erase src tgt (Finset.mem_univ e) v
  rw [vecMulVec_incR_incident (hloop e) hv] at h
  have h' : pinLap src tgt (univ.erase e) v
      = pinLap src tgt univ v - vecMulVec (Pi.single (other src tgt v e) 1)
          (Pi.single (other src tgt v e) 1) := by
    rw [h]; abel
  rw [h', det_sub_vecMulVec_single _ hM]

theorem redMat_congr {src tgt src' tgt' : E → V} {Es : Finset E} (R : Finset V) (c : V → ℝ)
    (z : ℝ) (h : ∀ e ∈ Es, src' e = src e ∧ tgt' e = tgt e) :
    redMat src' tgt' Es R c z = redMat src tgt Es R c z := by
  unfold redMat
  congr 2
  apply Finset.sum_congr rfl
  intro e he
  obtain ⟨h1, h2⟩ := h e he
  have : incR src' tgt' R e = incR src tgt R e := by
    funext a; simp [incR, inc, h1, h2]
  rw [this]

/-- Moving the edge `e = v–a` to `a–b`. -/
theorem pinLap_move [Fintype E] [DecidableEq E] (src tgt : E → V) (hloop : ∀ e, src e ≠ tgt e)
    (v : V) {e : E} (hv : src e = v ∨ tgt e = v) {b : V} (hb : b ≠ v) :
    pinLap (Function.update src e (other src tgt v e)) (Function.update tgt e b) univ v
      = pinLap src tgt univ v
        - vecMulVec (Pi.single (other src tgt v e) 1) (Pi.single (other src tgt v e) 1)
        + vecMulVec (Pi.single (other src tgt v e) 1 - Pi.single b 1)
            (Pi.single (other src tgt v e) 1 - Pi.single b 1) := by
  set a := other src tgt v e with ha
  have hav : a ≠ v := other_ne (hloop e) hv
  set src' := Function.update src e a
  set tgt' := Function.update tgt e b
  have h1 := pinLap_erase src' tgt' (Finset.mem_univ e) v
  have h2 := pinLap_erase src tgt (Finset.mem_univ e) v
  have hc : pinLap src' tgt' (univ.erase e) v = pinLap src tgt (univ.erase e) v := by
    apply redMat_congr
    intro e' he'
    have hne : e' ≠ e := Finset.ne_of_mem_erase he'
    simp [src', tgt', Function.update_of_ne hne]
  have hw' : incR src' tgt' {v} e = Pi.single b 1 - Pi.single a 1 := by
    rw [incR_of_ne (by simp [src', hav]) (by simp [tgt', hb])]
    funext y
    simp only [inc, src', tgt', Function.update_self, Pi.sub_apply, Pi.single_apply]
    simp only [@eq_comm _ b y, @eq_comm _ a y]
  rw [vecMulVec_incR_incident (hloop e) hv] at h2
  rw [h1, hc, hw']
  have hsq : vecMulVec ((Pi.single b (1 : ℝ) : V → ℝ) - Pi.single a 1)
        ((Pi.single b (1 : ℝ) : V → ℝ) - Pi.single a 1)
      = vecMulVec ((Pi.single a (1 : ℝ) : V → ℝ) - Pi.single b 1)
        ((Pi.single a (1 : ℝ) : V → ℝ) - Pi.single b 1) := by
    rw [← vecMulVec_neg_neg]; congr 1 <;> abel
  rw [hsq, h2]
  abel

section Split

variable [DecidableEq E]

/-- The ends of the split graph: the `v`-ends of the edges in `S` go to the new vertex `inr ()`. -/
def splitEnd (S : Finset E) (s : E → V) (v : V) (e : E) : V ⊕ Unit :=
  if e ∈ S ∧ s e = v then Sum.inr () else Sum.inl (s e)

theorem splitEnd_loopless {src tgt : E → V} (hloop : ∀ e, src e ≠ tgt e) (v : V) (S : Finset E)
    (e : E) : splitEnd S src v e ≠ splitEnd S tgt v e := by
  unfold splitEnd
  by_cases hS : e ∈ S
  · by_cases hs : src e = v
    · have ht : ¬ tgt e = v := fun h => hloop e (hs.trans h.symm)
      simp [hS, hs, ht]
    · by_cases ht : tgt e = v
      · simp [hS, hs, ht]
      · simp [hS, hs, ht, hloop e]
  · simp [hS, hloop e]

/-- The incidence coefficient of `e` at the new vertex. -/
def tsplit (src : E → V) (v : V) (S : Finset E) (e : E) : ℝ :=
  if e ∈ S then (if src e = v then -1 else 1) else 0

theorem incR_split_inl (src tgt : E → V) (v : V) (S : Finset E) (e : E) (x : V) :
    incR (splitEnd S src v) (splitEnd S tgt v) {Sum.inl v} e (Sum.inl x) = incR src tgt {v} e x := by
  by_cases hx : x = v
  · subst hx; simp [incR]
  · have hs : splitEnd S src v e = Sum.inl x ↔ src e = x := by
      unfold splitEnd
      by_cases h : e ∈ S ∧ src e = v
      · rw [if_pos h]; simp only [reduceCtorEq, false_iff]; exact fun h' => hx (h' ▸ h.2)
      · rw [if_neg h]; simp
    have ht : splitEnd S tgt v e = Sum.inl x ↔ tgt e = x := by
      unfold splitEnd
      by_cases h : e ∈ S ∧ tgt e = v
      · rw [if_pos h]; simp only [reduceCtorEq, false_iff]; exact fun h' => hx (h' ▸ h.2)
      · rw [if_neg h]; simp
    simp only [incR, inc, Finset.mem_singleton, Sum.inl.injEq, hx, if_false]
    simp only [hs, ht]

theorem incR_split_inr {src tgt : E → V} (hloop : ∀ e, src e ≠ tgt e) (v : V) {S : Finset E}
    (hS : ∀ e ∈ S, src e = v ∨ tgt e = v) (e : E) :
    incR (splitEnd S src v) (splitEnd S tgt v) {Sum.inl v} e (Sum.inr ()) = tsplit src v S e := by
  have hS' := hS
  unfold incR inc tsplit splitEnd
  by_cases hS : e ∈ S
  · by_cases hs : src e = v
    · have ht : ¬ tgt e = v := fun h => hloop e (hs.trans h.symm)
      simp [hS, hs, ht]
    · by_cases ht : tgt e = v
      · simp [hS, hs, ht]
      · exact absurd (hS' e hS) (by tauto)
  · simp [hS]

theorem incR_mul_tsplit {src tgt : E → V} (hloop : ∀ e, src e ≠ tgt e) (v : V) {S : Finset E}
    (hS : ∀ e ∈ S, src e = v ∨ tgt e = v) (e : E) (x : V) :
    incR src tgt {v} e x * tsplit src v S e
      = if e ∈ S then -((Pi.single (other src tgt v e) (1 : ℝ) : V → ℝ) x) else 0 := by
  unfold tsplit
  by_cases he : e ∈ S
  · rw [if_pos he, if_pos he]
    rcases hS e he with hs | ht
    · rw [incR_of_src hs (hloop e), if_pos hs]; simp [other, hs]
    · have hs : ¬ src e = v := fun h => hloop e (h.trans ht.symm)
      rw [incR_of_tgt ht (hloop e), if_neg hs]; simp [other, hs]
  · rw [if_neg he, if_neg he, mul_zero]

theorem tsplit_sq (src : E → V) (v : V) (S : Finset E) (e : E) :
    tsplit src v S e * tsplit src v S e = if e ∈ S then 1 else 0 := by
  unfold tsplit
  by_cases he : e ∈ S
  · by_cases hs : src e = v <;> simp [he, hs]
  · simp [he]

/-- The pinned Laplacian of the split graph is the bordered matrix. -/
theorem pinLap_split [Fintype E] (src tgt : E → V) (hloop : ∀ e, src e ≠ tgt e) (v : V)
    (S : Finset E) (hS : ∀ e ∈ S, src e = v ∨ tgt e = v) :
    pinLap (splitEnd S src v) (splitEnd S tgt v) univ (Sum.inl v)
      = Matrix.fromBlocks (pinLap src tgt univ v)
          (Matrix.of fun k (_ : Unit) => -(∑ e ∈ S, (Pi.single (other src tgt v e) (1 : ℝ) : V → ℝ)) k)
          (Matrix.of fun (_ : Unit) k => -(∑ e ∈ S, (Pi.single (other src tgt v e) (1 : ℝ) : V → ℝ)) k)
          (Matrix.of fun (_ : Unit) (_ : Unit) =>
            ∑ w, (∑ e ∈ S, (Pi.single (other src tgt v e) (1 : ℝ) : V → ℝ)) w) := by
  ext p q
  rcases p with x | ⟨⟩ <;> rcases q with y | ⟨⟩
  · simp only [pinLap, redMat, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      vecMulVec_apply, smul_eq_mul, one_mul, Matrix.fromBlocks_apply₁₁, incR_split_inl,
      Matrix.diagonal_apply, Sum.inl.injEq, Finset.mem_singleton]
  · simp only [pinLap, redMat, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      vecMulVec_apply, smul_eq_mul, one_mul, Matrix.fromBlocks_apply₁₂, incR_split_inl,
      incR_split_inr hloop v hS, Matrix.diagonal_apply, reduceCtorEq, if_false, zero_add,
      Matrix.of_apply, incR_mul_tsplit hloop v hS, Finset.sum_apply]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_neg_distrib]
  · simp only [pinLap, redMat, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      vecMulVec_apply, smul_eq_mul, one_mul, Matrix.fromBlocks_apply₂₁, incR_split_inl,
      incR_split_inr hloop v hS, Matrix.diagonal_apply, reduceCtorEq, if_false, zero_add,
      Matrix.of_apply, Finset.sum_apply]
    simp_rw [mul_comm (tsplit src v S _), incR_mul_tsplit hloop v hS]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_neg_distrib]
  · simp only [pinLap, redMat, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      vecMulVec_apply, smul_eq_mul, one_mul, Matrix.fromBlocks_apply₂₂, incR_split_inr hloop v hS,
      Matrix.diagonal_apply, Finset.mem_singleton, reduceCtorEq, if_false, if_true,
      Matrix.of_apply, tsplit_sq src v S, zero_add]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    simp

end Split

end Delta5
