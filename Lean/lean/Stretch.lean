module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Exact discrete refinement of a WT witness

Each window cell is divided into L equal parts. An extra block of S − 2NL ones
is inserted at the beginning of the table's middle plateau. For a fixed offset q,
each of the L residue classes of refined indices uses exactly one coarse knot.
-/

@[expose] public section
open Finset
namespace Sidon.Stretch
noncomputable section

variable {N K L S : ℕ}

/-- Repeat the masses at scale L, dividing each by L. -/
def W (L : ℕ) (X : ℕ → ℝ) (r : ℕ) : ℝ := X (r/L) / L

/-- Insert D ones starting at index M. -/
def pad (M D : ℕ) (A : ℕ → ℝ) (s : ℕ) : ℝ :=
  if s < M then A s else if s < M+D then 1 else A (s-D)

/-- Repeat table entries at scale L, and extend the middle plateau. -/
def Z (N L S : ℕ) (Y : ℕ → ℝ) (s : ℕ) : ℝ :=
  pad (N*L) (S-2*(N*L)) (fun u => Y (u/L)) s

theorem blocks (f : ℕ → ℝ) (n b : ℕ) :
    ∑ r ∈ range (n*b), f r =
      ∑ i ∈ range n, ∑ s ∈ range b, f (i*b+s) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

theorem split_index {s : ℕ} (hL : 0 < L) (hs : s < L) (i : ℕ) :
    (i*L+s)/L = i := by
  rw [Nat.mul_comm i L, Nat.mul_add_div hL, Nat.div_eq_of_lt hs, Nat.add_zero]

theorem repeated (A : ℕ → ℝ) (N : ℕ) (hL : 0 < L) :
    ∑ r ∈ range (N*L), A (r/L) = L * ∑ i ∈ range N, A i := by
  rw [blocks, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ _s ∈ range L, A i := by
      refine sum_congr rfl fun s hs => ?_
      rw [split_index hL (mem_range.mp hs)]
    _ = _ := by simp

theorem W_mass (X : ℕ → ℝ) (hL : 0 < L) (hx : ∑ l ∈ range N, X l = 1) :
    ∑ r ∈ range (N*L), W L X r = 1 := by
  have hp : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  unfold W
  rw [← sum_div, repeated X N hL, hx, mul_one, div_self hp.ne']

theorem W_sq (N : ℕ) (X : ℕ → ℝ) (hL : 0 < L) :
    ∑ r ∈ range (N*L), (W L X r)^2 = (∑ l ∈ range N, (X l)^2) / L := by
  have hp : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  simp only [W, div_pow]
  rw [← sum_div, repeated (fun j => (X j)^2) N hL]
  field_simp

theorem pad_sq (A : ℕ → ℝ) (M D : ℕ) :
    ∑ s ∈ range ((M+D)+2*M), (pad M D A s)^2 =
      (∑ s ∈ range (3*M), (A s)^2) + D := by
  have left : ∑ s ∈ range M, (pad M D A s)^2 = ∑ s ∈ range M, (A s)^2 := by
    refine sum_congr rfl fun s hs => ?_
    rw [pad, ite_eq_left (mem_range.mp hs)]
  have mid : ∑ s ∈ range D, (pad M D A (M+s))^2 = (D : ℝ) := by
    calc
      _ = ∑ _s ∈ range D, (1 : ℝ) := by
        refine sum_congr rfl fun s hs => ?_
        have h := mem_range.mp hs
        rw [pad, ite_eq_right (by omega), ite_eq_left (by omega), one_pow]
      _ = _ := by simp
  have right : ∑ s ∈ range (2*M), (pad M D A (M+D+s))^2 =
      ∑ s ∈ range (2*M), (A (M+s))^2 := by
    refine sum_congr rfl fun s hs => ?_
    rw [pad, ite_eq_right (by omega), ite_eq_right (by omega), show M+D+s-D = M+s by omega]
  rw [sum_range_add, sum_range_add, left, mid, right, show 3*M=M+2*M by omega, sum_range_add]
  ring

theorem Z_sq (Y : ℕ → ℝ) (hL : 0 < L) (hS : 2*N*L ≤ S) :
    ∑ s ∈ range (S+N*L), (Z N L S Y s)^2 =
      (S : ℝ) + L * ((∑ l ∈ range (3*N), (Y l)^2) - 2*N) := by
  rw [Nat.mul_assoc] at hS
  have heq : S+N*L = (N*L+(S-2*(N*L)))+2*(N*L) := by omega
  unfold Z
  rw [heq, pad_sq, ← Nat.mul_assoc 3 N L, repeated (fun i => (Y i)^2) (3*N) hL,
    Nat.cast_sub hS]
  push_cast
  ring

theorem W_nonneg (X : ℕ → ℝ) (hL : 0 < L) (hx : ∀ l < N, 0 ≤ X l)
    (r : ℕ) (hr : r < N*L) : 0 ≤ W L X r :=
  div_nonneg (hx _ ((Nat.div_lt_iff_lt_mul hL).mpr hr)) (Nat.cast_nonneg L)

theorem Z_nonneg (Y : ℕ → ℝ) (hL : 0 < L) (hS : 2*N*L ≤ S)
    (hy : ∀ l < 3*N, 0 ≤ Y l) (s : ℕ) (hs : s < S+N*L) :
    0 ≤ Z N L S Y s := by
  rw [Nat.mul_assoc] at hS
  have hr : ∀ t < 3*(N*L), 0 ≤ Y (t/L) := by
    intro t ht
    apply hy
    rw [Nat.div_lt_iff_lt_mul hL, Nat.mul_assoc]
    exact ht
  unfold Z pad
  split
  · exact hr _ (by omega)
  split
  · exact zero_le_one
  · exact hr _ (by omega)

theorem rep_middle (Y : ℕ → ℝ) (hL : 0 < L) (hm : ∀ l < N, Y (N+l) = 1)
    (r : ℕ) (h1 : N*L ≤ r) (h2 : r < 2*(N*L)) : Y (r/L) = 1 := by
  have ha := (Nat.le_div_iff_mul_le hL).mpr h1
  have hb : r/L < 2*N := (Nat.div_lt_iff_lt_mul hL).mpr (by rwa [Nat.mul_assoc])
  exact (congrArg Y (show r/L = N+(r/L-N) by omega)).trans (hm _ (by omega))

theorem Z_middle (Y : ℕ → ℝ) (hL : 0 < L) (hS : 2*N*L ≤ S)
    (hm : ∀ l < N, Y (N+l) = 1)
    (s : ℕ) (h1 : N*L ≤ s) (h2 : s < S) : Z N L S Y s = 1 := by
  rw [Nat.mul_assoc] at hS
  unfold Z pad
  rw [ite_eq_right (by omega)]
  split
  · rfl
  · exact rep_middle Y hL hm _ (by omega) (by omega)

/-- Erase the inserted plateau at the level of offsets, uniformly in the chosen row. -/
def shrink (M D q : ℕ) : ℕ :=
  if q < M then q else if q < M+D then M else q-D

theorem shrink_le {M D q : ℕ} (hq : q ≤ 2*M+D) : shrink M D q ≤ 2*M := by
  unfold shrink
  split_ifs <;> omega

theorem pad_shift (A : ℕ → ℝ) (M D q r : ℕ) (hr : r < M)
    (hm : ∀ t, M ≤ t → t < 2*M → A t = 1) :
    pad M D A (r+q) = A (r+shrink M D q) := by
  unfold pad shrink
  by_cases hq : q < M
  · rw [ite_eq_left hq]
    by_cases h : r+q < M
    · rw [ite_eq_left h]
    rw [ite_eq_right h, hm (r+q) (by omega) (by omega)]
    split
    · rfl
    · exact hm _ (by omega) (by omega)
  rw [ite_eq_right hq, ite_eq_right (show ¬r+q < M by omega)]
  by_cases h : q < M+D
  · rw [ite_eq_left h, hm (r+M) (by omega) (by omega)]
    split
    · rfl
    · exact hm _ (by omega) (by omega)
  rw [ite_eq_right h, ite_eq_right (show ¬r+q < M+D by omega),
    show r+q-D = r+(q-D) by omega]

/-- Every residue class gives one original convolution knot. -/
theorem row_conv (X Y : ℕ → ℝ) (hL : 0 < L)
    (hm : ∀ l < N, Y (N+l) = 1) (S q : ℕ) :
    ∑ r ∈ range (N*L), W L X r * Z N L S Y (r+q) =
      (∑ s ∈ range L, ∑ l ∈ range N,
        X l * Y ((s+shrink (N*L) (S-2*(N*L)) q)/L+l)) / L := by
  rw [blocks, sum_comm, sum_div]
  refine sum_congr rfl fun s hs => ?_
  rw [sum_div]
  refine sum_congr rfl fun l hl => ?_
  have hlt : l*L+s < N*L := by
    have hu := Nat.mul_le_mul_right L (Nat.succ_le_of_lt (mem_range.mp hl))
    rw [Nat.succ_mul] at hu
    have hv := mem_range.mp hs
    omega
  unfold W Z
  rw [split_index hL (mem_range.mp hs), pad_shift _ _ _ _ _ hlt (rep_middle Y hL hm)]
  let c := shrink (N*L) (S-2*(N*L)) q
  change X l / L * Y ((l*L+s+c)/L) = X l * Y ((s+c)/L+l) / L
  rw [show l*L+s+c = (s+c)+l*L by omega, Nat.add_mul_div_right _ _ hL]
  ring

theorem knots (p : ℕ → ℝ) (X Y : ℕ → ℕ → ℝ) (hL : 0 < L) (hS : 2*N*L ≤ S)
    (hm : ∀ i < K, ∀ l < N, Y i (N+l) = 1)
    (hk : ∀ j ≤ 2*N, 1 ≤ ∑ i ∈ range K, p i * ∑ l ∈ range N, X i l * Y i (j+l))
    (q : ℕ) (hq : q < S) :
    1 ≤ ∑ i ∈ range K, p i * ∑ r ∈ range (N*L), W L (X i) r * Z N L S (Y i) (r+q) := by
  let c := shrink (N*L) (S-2*(N*L)) q
  have hc : c ≤ 2*(N*L) := by
    rw [Nat.mul_assoc] at hS
    exact shrink_le (by omega)
  let A (i s : ℕ) := ∑ l ∈ range N, X i l * Y i ((s+c)/L+l)
  have heq : ∀ i < K, ∑ r ∈ range (N*L), W L (X i) r * Z N L S (Y i) (r+q)
      = (∑ s ∈ range L, A i s) / L := fun i hi => row_conv _ _ hL (hm i hi) S q
  have hp : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  calc
    1 = (∑ _s ∈ range L, (1 : ℝ)) / L := by simp [hp.ne']
    _ ≤ (∑ s ∈ range L, ∑ i ∈ range K, p i * A i s) / L := by
      apply div_le_div_of_nonneg_right _ hp.le
      refine sum_le_sum fun s hs => hk _ ?_
      apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul hL, Nat.succ_mul, Nat.mul_assoc]
      have h := mem_range.mp hs
      omega
    _ = _ := by
      rw [sum_comm, sum_div]
      refine sum_congr rfl fun i hi => ?_
      rw [heq i (mem_range.mp hi), ← mul_sum, mul_div_assoc]

end
end Sidon.Stretch
