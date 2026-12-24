module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Set
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Abs

/-!
# Wheatstone-balanced pieces: basic notions

Paper: *Harmonic circle colourings ...* (v1.8, `phc_v18.tex`), Section 9.9.

We work over an arbitrary linearly ordered field `K` (the paper uses `ℝ`; every chain resistance
there is rational, but nothing below needs that).

* `IsInt x`      : `x ∈ ℤ`, i.e. `∃ n : ℤ, x = n`.
* `ChainRes r`   : `r = 1` (light chain, a single wire) or `r ≥ 3` (heavy chain).  In the paper this
                   is derived ("all resistances of chains lie in `{1} ∪ [3,∞)`"); here it is a hypothesis.
* `Adm r J`      : `J` is an admissible current of a chain of resistance `r`:
                   `J ∉ ℤ` if the chain is light, `0 < |J| < 1/2` if it is heavy.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Wheatstone

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `x ∈ ℤ`. -/
def IsInt (x : K) : Prop := ∃ n : ℤ, x = n

/-- The resistance of a chain: `1` (light) or at least `3` (heavy). -/
def ChainRes (r : K) : Prop := r = 1 ∨ 3 ≤ r

/-- Admissible currents of a chain of resistance `r` (paper, §9.9):
`Adm(N) = ℝ \ ℤ` if `N` is light (`r = 1`) and `Adm(N) = (-1/2, 1/2) \ {0}` if `N` is heavy (`r ≥ 3`). -/
def Adm (r J : K) : Prop := (r = 1 ∧ ¬ IsInt J) ∨ (3 ≤ r ∧ 0 < |J| ∧ |J| < 1 / 2)

/-! ### Integers -/

theorem isInt_intCast (n : ℤ) : IsInt (n : K) := ⟨n, rfl⟩

theorem isInt_zero : IsInt (0 : K) := ⟨0, by simp⟩

theorem isInt_one : IsInt (1 : K) := ⟨1, by simp⟩

theorem IsInt.add {x y : K} (hx : IsInt x) (hy : IsInt y) : IsInt (x + y) := by
  obtain ⟨m, rfl⟩ := hx; obtain ⟨n, rfl⟩ := hy; exact ⟨m + n, by push_cast; ring⟩

theorem IsInt.neg {x : K} (hx : IsInt x) : IsInt (-x) := by
  obtain ⟨m, rfl⟩ := hx; exact ⟨-m, by push_cast; ring⟩

theorem IsInt.sub {x y : K} (hx : IsInt x) (hy : IsInt y) : IsInt (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem isInt_neg_iff {x : K} : IsInt (-x) ↔ IsInt x :=
  ⟨fun h => by simpa using h.neg, fun h => h.neg⟩

theorem IsInt.of_eq {x y : K} (hx : IsInt x) (h : x = y) : IsInt y := h ▸ hx

/-- No integer lies strictly between `n` and `n + 1`. -/
theorem not_isInt_of_lt_of_lt (n : ℤ) {J : K} (h1 : (n : K) < J) (h2 : J < n + 1) : ¬ IsInt J := by
  rintro ⟨m, rfl⟩
  have a : n < m := by exact_mod_cast h1
  have b : m < n + 1 := by exact_mod_cast h2
  omega

theorem not_isInt_of_pos_lt_one {J : K} (h1 : 0 < J) (h2 : J < 1) : ¬ IsInt J :=
  not_isInt_of_lt_of_lt 0 (by simpa using h1) (by simpa using h2)

theorem not_isInt_of_neg_gt_neg_one {J : K} (h1 : -1 < J) (h2 : J < 0) : ¬ IsInt J :=
  not_isInt_of_lt_of_lt (-1) (by simpa using h1) (by simpa using h2)

theorem not_isInt_of_ne_zero_abs_lt_one {J : K} (h0 : J ≠ 0) (h : |J| < 1) : ¬ IsInt J := by
  rcases lt_or_gt_of_ne h0 with hn | hp
  · exact not_isInt_of_neg_gt_neg_one (by linarith [neg_abs_le J]) hn
  · exact not_isInt_of_pos_lt_one hp (by linarith [le_abs_self J])

theorem not_isInt_of_pos_lt_two_ne_one {J : K} (h1 : 0 < J) (h2 : J < 2) (h3 : J ≠ 1) :
    ¬ IsInt J := by
  rcases lt_or_gt_of_ne h3 with h | h
  · exact not_isInt_of_pos_lt_one h1 h
  · exact not_isInt_of_lt_of_lt 1 (by simpa using h) (by norm_num; linarith)

/-! ### Admissible currents -/

theorem adm_neg_iff {r J : K} : Adm r (-J) ↔ Adm r J := by
  simp only [Adm, abs_neg, isInt_neg_iff]

theorem Adm.neg {r J : K} (h : Adm r J) : Adm r (-J) := adm_neg_iff.mpr h

theorem adm_light {r J : K} (hr : r = 1) (hJ : ¬ IsInt J) : Adm r J := Or.inl ⟨hr, hJ⟩

theorem adm_heavy {r J : K} (hr : 3 ≤ r) (h0 : J ≠ 0) (h : |J| < 1 / 2) : Adm r J :=
  Or.inr ⟨hr, abs_pos.mpr h0, h⟩

/-- A non-zero current with `|J| < 1/2` is admissible for every chain. -/
theorem adm_of_abs_lt_half {r J : K} (hr : ChainRes r) (h0 : J ≠ 0) (h : |J| < 1 / 2) : Adm r J := by
  rcases hr with hr | hr
  · exact adm_light hr (not_isInt_of_ne_zero_abs_lt_one h0 (by linarith))
  · exact adm_heavy hr h0 h

theorem adm_of_bounds {r J : K} (hr : ChainRes r) (h0 : J ≠ 0) (hl : -(1 / 2) < J) (hu : J < 1 / 2) :
    Adm r J :=
  adm_of_abs_lt_half hr h0 (abs_lt.mpr ⟨hl, hu⟩)

theorem adm_of_pos_lt_half {r J : K} (hr : ChainRes r) (h0 : 0 < J) (h : J < 1 / 2) : Adm r J :=
  adm_of_bounds hr h0.ne' (by linarith) h

theorem adm_of_neg_gt_neg_half {r J : K} (hr : ChainRes r) (h0 : J < 0) (h : -(1 / 2) < J) :
    Adm r J :=
  adm_of_bounds hr h0.ne h (by linarith)

theorem ChainRes.one_le {r : K} (hr : ChainRes r) : 1 ≤ r := by
  rcases hr with hr | hr <;> linarith

theorem ChainRes.pos {r : K} (hr : ChainRes r) : 0 < r := by
  linarith [hr.one_le]

theorem ChainRes.ne_two {r : K} (hr : ChainRes r) : r ≠ 2 := by
  rcases hr with hr | hr <;> intro h <;> rw [h] at hr <;> norm_num at hr

end Wheatstone
