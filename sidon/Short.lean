module

public import Energy
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
Short differences and the two ends of a Golomb ruler. The sums of the
outermost r consecutive gaps at both ends have a lower bound coming from
the 2r distinct positive gaps. The short differences and the gaps may
overlap. They are used in separate inequalities, not added as disjoint sets.
-/

open Finset
namespace Sidon.Small

private theorem positive_sum (s : Finset ℕ) (hpos : ∀ a ∈ s, 0 < a) :
    s.card * (s.card+1) ≤ 2 * ∑ a ∈ s, a := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · let u := s.max' h
      have hu : u ∈ s := s.max'_mem h
      have hb : s.card ≤ u := by
        have hsub : s ⊆ Icc 1 u := by
          intro a ha
          exact mem_Icc.mpr ⟨hpos a ha, s.le_max' a ha⟩
        simpa [Nat.card_Icc] using card_le_card hsub
      have ih' := ih (s.erase u) (erase_ssubset hu)
        (fun a ha => hpos a (mem_of_mem_erase ha))
      have hc := card_erase_add_one hu
      have hs := sum_erase_add s (fun a => a) hu
      rw [← hs, ← hc]
      rw [← hc] at hb
      nlinarith
    · simp [not_nonempty_iff_eq_empty.mp h]

private theorem distinct_sum {ι : Type} (s : Finset ι) (f : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < f i) (hinj : Set.InjOn f ↑s) :
    s.card * (s.card+1) ≤ 2 * ∑ i ∈ s, f i := by
  have he := positive_sum (s.image f) (by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact hpos i hi)
  rw [card_image_of_injOn hinj, sum_image hinj] at he
  exact he

private structure Marks (k D : ℕ) where
  a : ℕ → ℕ
  inc : ∀ i j, i < j → j < k → a i < a j
  ub : ∀ i < k, a i ≤ D
  uniq : ∀ i j u v, i < j → j < k → u < v → v < k →
    a j - a i = a v - a u → i = u ∧ j = v

variable {k D : ℕ}

private theorem marks_of_sidon {T : Finset ℕ} (ht : SidonEnergy.Sidon T)
    (hd : ∀ a ∈ T, a ≤ D) : Nonempty (Marks T.card D) := by
  let a (i : ℕ) := if hi : i < T.card then T.orderEmbOfFin rfl ⟨i,hi⟩ else 0
  have mem (i : ℕ) (hi : i < T.card) : a i ∈ T := by
    simp [a,hi]
  have inc (i j : ℕ) (hij : i < j) (hj : j < T.card) : a i < a j := by
    have hi := hij.trans hj
    simpa [a,hi,hj] using (T.orderEmbOfFin rfl).strictMono
      (show (⟨i,hi⟩ : Fin T.card) < ⟨j,hj⟩ from hij)
  have inj (i j : ℕ) (hi : i < T.card) (hj : j < T.card) (he : a i = a j) : i = j := by
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((inc i j h hj).ne he)
    · exact h
    · exact False.elim ((inc j i h hi).ne he.symm)
  refine ⟨⟨a,inc,fun i hi => hd _ (mem i hi),?_⟩⟩
  intro i j u v hij hj huv hv he
  have h1 := inc i j hij hj
  have h2 := inc u v huv hv
  obtain ⟨hvj,hui⟩ := ht _ (mem j hj) _ (mem i (hij.trans hj))
    _ (mem v hv) _ (mem u (huv.trans hv)) h1.ne' (by omega)
  exact ⟨inj _ _ (hij.trans hj) (huv.trans hv) hui, inj _ _ hj hv hvj⟩

private def gap (b : Marks k D) (i : ℕ) := b.a (i+1) - b.a i

private theorem gap_sum (b : Marks k D) (m r : ℕ) (h : m+r < k) :
    (∑ i ∈ range r, gap b (m+i)) + b.a m = b.a (m+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, Nat.add_right_comm, ih (by omega)]
    have hi := b.inc (m+r) (m+r+1) (by omega) (by omega)
    unfold gap
    rw [← Nat.add_assoc]
    omega

private theorem edges (b : Marks k D) (r : ℕ) (hr : 2*r < k) :
    2*r*(2*r+1) ≤ 2 * (b.a r + (D - b.a (k-1-r))) := by
  let m := k-1-r
  let f (i : ℕ) := m+i
  have hf : Set.InjOn f ↑(range r) := by
    intro i _ j _ e
    exact Nat.add_left_cancel e
  have hsep : Disjoint (range r) ((range r).image f) := by
    apply disjoint_left.mpr
    intro i hi he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    have := mem_range.mp hi
    unfold f m at this
    omega
  let s := range r ∪ (range r).image f
  have below (i : ℕ) (hi : i ∈ s) : i+1 < k := by
    rcases mem_union.mp hi with h|h
    · have := mem_range.mp h
      omega
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      have := mem_range.mp hj
      unfold f m
      omega
  have hpos : ∀ i ∈ s, 0 < gap b i := fun i hi =>
    Nat.sub_pos_of_lt (b.inc i (i+1) (by omega) (below i hi))
  have hi : Set.InjOn (gap b) ↑s := by
    intro i hi j hj he
    exact (b.uniq i (i+1) j (j+1) (by omega) (below i hi)
      (by omega) (below j hj) he).1
  have hs := distinct_sum s (gap b) hpos hi
  unfold s at hs
  rw [card_union_of_disjoint hsep, card_image_of_injOn hf, card_range, sum_union hsep,
    sum_image hf, ← two_mul] at hs
  have hl := gap_sum b 0 r (by omega)
  simp only [zero_add] at hl
  have hh := gap_sum b m r (by unfold m;omega)
  have hub := b.ub (m+r) (by unfold m;omega)
  change 2*r*(2*r+1) ≤ 2 * (b.a r + (D - b.a m))
  unfold f at hs
  omega

private def dist (b : Marks k D) (d i : ℕ) := b.a (d+i) - b.a i

private theorem telescoping (b : Marks k D) (d : ℕ) (hp : 0 < d) (hd : d ≤ k) :
    (∑ i ∈ range (k-d), dist b d i) + (∑ r ∈ range d, b.a r) =
      ∑ r ∈ range d, b.a (k-1-r) := by
  have he : (∑ i ∈ range (k-d), dist b d i) + (∑ i ∈ range (k-d), b.a i) =
      ∑ i ∈ range (k-d), b.a (d+i) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    exact Nat.sub_add_cancel (b.inc i (d+i) (by omega) (by omega)).le
  have h1 := sum_range_add b.a d (k-d)
  have h2 := sum_range_add b.a (k-d) d
  rw [Nat.add_sub_of_le hd] at h1
  rw [Nat.sub_add_cancel hd] at h2
  have hr : (∑ r ∈ range d, b.a (k-1-r)) = ∑ r ∈ range d, b.a (k-d+r) := by
    rw [← sum_range_reflect (fun r => b.a (k-d+r)) d]
    refine sum_congr rfl fun r h => ?_
    have := mem_range.mp h
    rw [show k-d+(d-1-r) = k-1-r by omega]
  omega

private theorem one_span (b : Marks k D) (d : ℕ) (hp : 0 < d) (hd : 2*d ≤ k) :
    2 * (∑ i ∈ range (k-d), dist b d i) + (∑ r ∈ range d, 2*r*(2*r+1)) ≤ 2*d*D := by
  have he := telescoping b d hp (by omega)
  have hb : (∑ r ∈ range d, 2*r*(2*r+1)) ≤
      ∑ r ∈ range d, 2*(b.a r + (D - b.a (k-1-r))) := by
    refine sum_le_sum fun r hr => edges b r ?_
    have := mem_range.mp hr
    omega
  have hm : (∑ r ∈ range d, (D - b.a (k-1-r))) + (∑ r ∈ range d, b.a (k-1-r)) =
      d*D := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _r ∈ range d, D := by
        refine sum_congr rfl fun r hr => ?_
        exact Nat.sub_add_cancel (b.ub _ (by omega))
      _ = d*D := by simp
  rw [← mul_sum, sum_add_distrib] at hb
  rw [Nat.mul_assoc 2 d D]
  omega

private theorem short_lower (b : Marks k D) (t : ℕ) :
    (∑ d ∈ range t, (k-(d+1))) * ((∑ d ∈ range t, (k-(d+1)))+1) ≤
      2 * ∑ d ∈ range t, ∑ i ∈ range (k-(d+1)), dist b (d+1) i := by
  let s : Finset ((_ : ℕ) × ℕ) := (range t).sigma (fun d => range (k-(d+1)))
  let f (z : (_ : ℕ) × ℕ) := dist b (z.1+1) z.2
  have below (z : (_ : ℕ) × ℕ) (hz : z ∈ s) : z.1+1+z.2 < k := by
    have := mem_range.mp (mem_sigma.mp hz).2
    omega
  have hp : ∀ z ∈ s, 0 < f z := by
    intro z hz
    exact Nat.sub_pos_of_lt (b.inc _ _ (by omega) (below z hz))
  have hi : Set.InjOn f ↑s := by
    intro x hx y hy he
    obtain ⟨h1,h2⟩ := b.uniq x.2 _ y.2 _ (by omega) (below x hx)
      (by omega) (below y hy) he
    exact Sigma.ext (by omega) (heq_of_eq h1)
  have h := distinct_sum s f hp hi
  simpa only [s, f, card_sigma, sum_sigma, card_range] using h

/-- A bound for the diameter from the first t nontrivial diagonals of differences.
    The second term uses the outermost consecutive gaps on both ends. -/
theorem short_bound {T : Finset ℕ} (ht : SidonEnergy.Sidon T) (hd : ∀ a ∈ T, a ≤ D)
    (t : ℕ) (h : 2*t ≤ T.card) :
    (∑ d ∈ range t, (T.card-(d+1))) * ((∑ d ∈ range t, (T.card-(d+1)))+1) +
      (∑ d ∈ range t, ∑ r ∈ range (d+1), 2*r*(2*r+1)) ≤
      (∑ d ∈ range t, 2*(d+1)) * D := by
  obtain ⟨b⟩ := marks_of_sidon ht hd
  refine le_trans (Nat.add_le_add_right (short_lower b t) _) ?_
  rw [mul_sum, ← sum_add_distrib, sum_mul]
  refine sum_le_sum fun d hd' => one_span b (d+1) (by omega) ?_
  have := mem_range.mp hd'
  omega

end Sidon.Small
