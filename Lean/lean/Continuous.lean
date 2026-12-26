module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Exact interpolation for unit-cell windows and reversed tables

We use half-open cells. The table is reflected, so its natural cells are closed
on the right. All identities below use Lebesgue integrals on the full real line.
-/

@[expose] public section

open MeasureTheory Finset

namespace WT
noncomputable section

/-- A constant height on one half-open interval, zero elsewhere. -/
def piece (a b c : ℝ) : ℝ → ℝ := (Set.Ico a b).indicator fun _ => c

/-- Unit width cells in their natural order, zero off the window. -/
def w (N : ℕ) (x : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑ l ∈ range N, piece l (l + 1) (x l) z

/-- The order of the stored cells is reversed on the physical table. -/
def t (N : ℕ) (y : ℕ → ℝ) (z : ℝ) : ℝ :=
  w (3 * N) y (2 * N - z)

variable {N K : ℕ}

theorem integrable_piece (a b c : ℝ) : Integrable (piece a b c) := by
  exact (integrable_indicator_iff measurableSet_Ico).2
    (integrableOn_const measure_Ico_lt_top.ne)

theorem integral_piece (a b c : ℝ) (hab : a ≤ b) :
    (∫ z, piece a b c z) = (b-a)*c := by
  rw [piece, integral_indicator measurableSet_Ico, setIntegral_const,
    Real.volume_real_Ico_of_le hab, smul_eq_mul]

theorem integrable_w (N : ℕ) (x : ℕ → ℝ) : Integrable (w N x) := by
  exact integrable_finsetSum (range N) (fun _ _ => integrable_piece _ _ _)

theorem integrable_t (N : ℕ) (y : ℕ → ℝ) : Integrable (t N y) :=
  (integrable_w (3 * N) y).comp_sub_left (2 * N)

theorem integral_w (N : ℕ) (x : ℕ → ℝ) :
    (∫ z, w N x z) = ∑ l ∈ range N, x l := by
  unfold w
  rw [integral_finsetSum _ (fun _ _ => integrable_piece _ _ _)]
  refine sum_congr rfl fun l _ => ?_
  rw [integral_piece _ _ _ (by linarith)]
  ring

theorem w_cell (x : ℕ → ℝ) {l : ℕ} (hl : l < N) {z : ℝ}
    (hz : (l : ℝ) ≤ z) (hz' : z < l + 1) : w N x z = x l := by
  unfold w
  rw [sum_eq_single_of_mem l (mem_range.mpr hl)]
  · exact Set.indicator_of_mem (Set.mem_Ico.mpr ⟨hz, hz'⟩) (fun _ => x l)
  · intro j _ hj
    apply Set.indicator_of_notMem
    intro hm
    obtain ⟨h₁,h₂⟩ := Set.mem_Ico.mp hm
    rcases lt_or_gt_of_ne hj with h|h
    · have h' : (j : ℝ) + 1 ≤ l := by exact_mod_cast h
      linarith
    · have h' : (l : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith

theorem w_zero (N : ℕ) (x : ℕ → ℝ) {z : ℝ} (hz : z < 0 ∨ N ≤ z) :
    w N x z = 0 := by
  apply sum_eq_zero
  intro l hl
  have hl' : (l : ℝ) + 1 ≤ N := by exact_mod_cast mem_range.mp hl
  apply Set.indicator_of_notMem
  intro hm
  obtain ⟨h₁,h₂⟩ := Set.mem_Ico.mp hm
  have h₃ : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  rcases hz with h|h <;> linarith

theorem w_nonneg (x : ℕ → ℝ) (hx : ∀ l < N, 0 ≤ x l) (z : ℝ) : 0 ≤ w N x z := by
  apply sum_nonneg
  intro l hl
  exact Set.indicator_nonneg (fun _ _ => hx l (mem_range.mp hl)) z

theorem t_nonneg (y : ℕ → ℝ) (hy : ∀ l < 3*N, 0 ≤ y l) (z : ℝ) :
    0 ≤ t N y z := w_nonneg y hy _

theorem t_zero (N : ℕ) (y : ℕ → ℝ) {z : ℝ} (hz : z ≤ -(N : ℝ) ∨ 2 * (N : ℝ) < z) :
    t N y z = 0 := by
  apply w_zero
  push_cast
  rcases hz with h|h
  · right
    linarith
  · left
    linarith

theorem t_one (y : ℕ → ℝ) (hy : ∀ l, N ≤ l → l < 2 * N → y l = 1)
    {z : ℝ} (hz : 0 < z) (hz' : z ≤ N) : t N y z = 1 := by
  let u := 2 * (N : ℝ) - z
  have hu : 0 ≤ u := by unfold u; linarith
  have hl : N ≤ ⌊u⌋₊ := (Nat.le_floor (by unfold u; linarith))
  have hr : ⌊u⌋₊ < 2 * N := by
    apply (Nat.floor_lt hu).mpr
    push_cast
    unfold u
    linarith
  exact (w_cell y (show ⌊u⌋₊ < 3*N by omega) (Nat.floor_le hu)
    (Nat.lt_floor_add_one u)).trans (hy _ hl hr)

theorem w_sq (N : ℕ) (x : ℕ → ℝ) :
    (fun z => w N x z ^ 2) = w N (fun l => x l ^ 2) := by
  funext z
  by_cases hz : z < 0 ∨ N ≤ z
  · simp [w_zero N _ hz]
  push Not at hz
  have hl := (Nat.floor_lt hz.1).mpr hz.2
  rw [w_cell x hl (Nat.floor_le hz.1) (Nat.lt_floor_add_one _),
      w_cell _ hl (Nat.floor_le hz.1) (Nat.lt_floor_add_one _)]

theorem integrable_w_sq (N : ℕ) (x : ℕ → ℝ) : Integrable (fun z => w N x z ^ 2) := by
  rw [w_sq]
  exact integrable_w _ _

theorem integrable_t_sq (N : ℕ) (y : ℕ → ℝ) : Integrable (fun z => t N y z ^ 2) :=
  (integrable_w_sq (3 * N) y).comp_sub_left (2 * N)

theorem integral_w_sq (N : ℕ) (x : ℕ → ℝ) :
    (∫ z, w N x z ^ 2) = ∑ l ∈ range N, x l ^ 2 := by
  rw [w_sq, integral_w]

theorem integral_t_sq (N : ℕ) (y : ℕ → ℝ) :
    (∫ z, t N y z ^ 2) = ∑ l ∈ range (3 * N), y l ^ 2 := by
  exact (integral_sub_left_eq_self (fun z => w (3 * N) y z ^ 2) volume
    (2 * (N : ℝ))).trans (integral_w_sq _ _)


/-- The factor on a single cell splits into two rectangular pieces. -/
theorem split_cell (x y : ℕ → ℝ) {j l : ℕ} (hj : j < 2 * N) (hl : l < N)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (z : ℝ) :
    piece l (l+1) (x l) z * t N y (2 * N - j - r - z) =
    piece l (l+1-r) (x l * y (j+l)) z +
      piece (l+1-r) (l+1) (x l * y (j+1+l)) z := by
  let u := 2 * (N : ℝ) - (2 * N - j - r - z)
  by_cases hz : (l : ℝ) ≤ z
  · by_cases hz' : z < l+1
    · have hmem := Set.mem_Ico.mpr ⟨hz, hz'⟩
      rcases lt_or_ge z (l+1-r) with hs|hs
      · have ht : t N y (2 * N - j - r - z) = y (j+l) := by
          exact w_cell y (show j+l < 3*N by omega)
            (show (↑(j+l) : ℝ) ≤ u by push_cast; unfold u; linarith)
            (show u < ↑(j+l) + 1 by push_cast; unfold u; linarith)
        rw [ht]
        unfold piece
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (Set.mem_Ico.mpr ⟨hz,hs⟩),
          Set.indicator_of_notMem (show z ∉ Set.Ico (l+1-r) (l+1) from
            fun h => (not_le_of_gt hs) h.1), add_zero]
      · have ht : t N y (2 * N - j - r - z) = y (j+1+l) := by
          exact w_cell y (show j+1+l < 3*N by omega)
            (show (↑(j+1+l) : ℝ) ≤ u by push_cast; unfold u; linarith)
            (show u < ↑(j+1+l) + 1 by push_cast; unfold u; linarith)
        rw [ht]
        unfold piece
        rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem
          (show z ∉ Set.Ico (l : ℝ) (l+1-r) from fun h => (not_lt_of_ge hs) h.2),
          Set.indicator_of_mem (Set.mem_Ico.mpr ⟨hs,hz'⟩), zero_add]
    · have h : ¬ z < l+1-r := by linarith
      simp [piece, Set.indicator, hz', h]
  · have h : ¬ l+1-r ≤ z := by linarith
    simp [piece, Set.indicator, hz, h]

/-- At every fractional shift, the convolution is the affine combination of
the two adjacent discrete correlations. The limiting weights 0 and 1 are allowed. -/
theorem conv_affine (x y : ℕ → ℝ) {j : ℕ} (hj : j < 2*N)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (∫ z, w N x z * t N y (2 * N - j - r - z)) =
    (1-r) * (∑ l ∈ range N, x l * y (j+l)) +
    r * (∑ l ∈ range N, x l * y (j+1+l)) := by
  let f := fun l : ℕ => piece l (l+1-r) (x l * y (j+l))
  let g := fun l : ℕ => piece (l+1-r) (l+1) (x l * y (j+1+l))
  have hfg : (fun z => w N x z * t N y (2 * N - j - r - z)) =
      (fun z => ∑ l ∈ range N, f l z + ∑ l ∈ range N, g l z) := by
    funext z
    unfold w
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun l hl => ?_
    exact split_cell x y hj (mem_range.mp hl) hr hr' z
  have hf : ∀ l ∈ range N, Integrable (f l) := fun _ _ => integrable_piece _ _ _
  have hg : ∀ l ∈ range N, Integrable (g l) := fun _ _ => integrable_piece _ _ _
  rw [hfg, integral_add (integrable_finsetSum _ hf) (integrable_finsetSum _ hg),
    integral_finsetSum _ hf, integral_finsetSum _ hg, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun l _ => ?_
    dsimp [f]
    rw [integral_piece _ _ _ (by linarith)]
    ring
  · refine sum_congr rfl fun l _ => ?_
    dsimp [g]
    rw [integral_piece _ _ _ (by linarith)]
    ring

/-- A closed interval of real translations is covered by the adjacent knot pairs.
Use the final pair also at its right endpoint. -/
theorem bracketing (hN : 0 < N) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 2 * (N : ℝ)) :
    ∃ (j : ℕ) (r : ℝ), j < 2*N ∧ 0 ≤ r ∧ r ≤ 1 ∧ s = 2 * N - j - r := by
  rcases hs.eq_or_lt with he|hp
  · refine ⟨2*N-1, 1, by omega, zero_le_one, le_rfl, ?_⟩
    rw [Nat.cast_sub (show 1 ≤ 2*N by omega)]
    push_cast
    linarith
  · let u := 2 * (N : ℝ) - s
    have hu : 0 ≤ u := sub_nonneg.mpr hs'
    refine ⟨⌊u⌋₊, u - ⌊u⌋₊, (Nat.floor_lt hu).mpr ?_, sub_nonneg.mpr (Nat.floor_le hu),
      ?_, ?_⟩
    · push_cast
      unfold u
      linarith
    · linarith [Nat.lt_floor_add_one u]
    · unfold u
      ring

/-- All the real translation inequalities follow solely from the finite checks. -/
theorem conv_ge_one (hN : 0 < N) (p : ℕ → ℝ) (x y : ℕ → ℕ → ℝ)
    (hk : ∀ j ≤ 2*N, 1 ≤ ∑ i ∈ range K, p i * ∑ l ∈ range N, x i l * y i (j+l))
    (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 2 * (N : ℝ)) :
    1 ≤ ∑ i ∈ range K, p i * ∫ z : ℝ, w N (x i) z * t N (y i) (s-z) := by
  obtain ⟨j,r,hj,hr,hr',he⟩ := bracketing hN s hs hs'
  rw [he]
  let a := fun j i : ℕ => p i * ∑ l ∈ range N, x i l * y i (j+l)
  calc
    1 = (1-r)*1 + r*1 := by ring
    _ ≤ (1-r) * (∑ i ∈ range K, a j i) + r * (∑ i ∈ range K, a (j+1) i) :=
      add_le_add (mul_le_mul_of_nonneg_left (hk _ hj.le) (sub_nonneg.mpr hr'))
        (mul_le_mul_of_nonneg_left (hk (j+1) hj) hr)
    _ = _ := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      dsimp [a]
      rw [conv_affine (x i) (y i) hj hr hr']
      ring

end
end WT
