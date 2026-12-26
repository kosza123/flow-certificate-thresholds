/-
Copyright (c) 2026 Aleksei Voskresenskii. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
Adapted for Lean 4.34.1. The final interpolation and iteration steps
are in the companion module Renewal. The integral bounds use
measure_Ioc_lt_top and the exponential identity uses Real.exp_nat_mul.
Additional Lean 4.35.0 port for Palomar. See NOTICE.
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases

/-!
# Scalar Renewal Function, Contraction Certificate, and Finite Variance Identity

Constructs the uniform renewal function `U(x)` via its exact finite piecewise-exponential
sum, proves continuity on `[0, ∞)` and right-differentiability `HasDerivWithinAt U (r x) (Ioi x) x`
for all `x > 0` (`r x = U x - U (x - 1)`), derives the exact finite variance identity
`∫ x in (0 : ℝ)..(D + 1), (tableT D x)^2 ≤ D + 2/3 + 2 * max (E (D + 1)) 0` without any 2D Fubini
swap, and provides the lemmas used by the companion module for the bound
`|E (D + 1)| ≤ (27 / 5000) * (1 / 2) ^ (⌊D⌋₊ - 1)` for all `D ≥ 1`.
-/

@[expose] public section

namespace SidonAllN5a

open Set Filter MeasureTheory intervalIntegral

/-- `k`-th smooth renewal term `((-1)^k / k!) * (x - k)^k * exp (x - k)`. -/
noncomputable def renewalTerm (k : ℕ) (x : ℝ) : ℝ :=
  ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) * (x - (k : ℝ)) ^ k * Real.exp (x - (k : ℝ))

/-- `k`-th causal renewal piece, supported on `[k, ∞)`. Continuous on `[0, ∞)` for `k = 0`
and continuous on all of `ℝ` for every `k ≥ 1`. -/
noncomputable def renewalPiece (k : ℕ) (x : ℝ) : ℝ :=
  if x < (k : ℝ) then 0 else renewalTerm k x

/-- Exact uniform renewal function `U(x)`: zero for `x < 0`, `U(0) = 1`, solving
`U'_+(x) = U(x) - U(x - 1)` for all `x > 0`. -/
noncomputable def U (x : ℝ) : ℝ :=
  if x < 0 then 0 else ∑ k ∈ Finset.range (⌊x⌋₊ + 1), renewalPiece k x

/-- Step difference `r(x) = U(x) - U(x - 1)` (the right derivative of `U` on `(0, ∞)`). -/
noncomputable def renewalR (x : ℝ) : ℝ := U x - U (x - 1)

/-- Linear-asymptotic remainder `E(x) = U(x) - 2x - 2/3`. -/
noncomputable def renewalE (x : ℝ) : ℝ := U x - 2 * x - 2 / 3

/-- Scalar asymmetric triangular ramp `p(u) = 2(1 - u)` on `[0, 1]`. -/
noncomputable def rampP (u : ℝ) : ℝ :=
  if u < 0 then 0 else if 1 < u then 0 else 2 * (1 - u)

/-- Finite one-sided renewal table `T_D(x) = r(D + 1 - x) - 1` on `[0, D + 1]`. -/
noncomputable def tableT (D x : ℝ) : ℝ :=
  renewalR (D + 1 - x) - 1

lemma renewalTerm_at_nat (k : ℕ) (hk : 1 ≤ k) : renewalTerm k (k : ℝ) = 0 := by
  unfold renewalTerm
  have hk0 : k ≠ 0 := by omega
  simp [sub_self, zero_pow hk0]

lemma continuous_renewalTerm (k : ℕ) : Continuous (renewalTerm k) := by
  unfold renewalTerm
  fun_prop

lemma continuous_renewalPiece_succ (k : ℕ) : Continuous (renewalPiece (k + 1)) := by
  have hrew : renewalPiece (k + 1) =
      fun x : ℝ ↦ if x ≤ ((k + 1 : ℕ) : ℝ) then 0 else renewalTerm (k + 1) x := by
    ext x
    unfold renewalPiece
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; exact h2 h1.le
    · have h_eq : x = ((k + 1 : ℕ) : ℝ) := le_antisymm h2 (not_lt.mp h1)
      rw [h_eq, renewalTerm_at_nat (k + 1) (by omega)]
    · rfl
  rw [hrew]
  refine Continuous.if_le continuous_const (continuous_renewalTerm (k + 1))
    continuous_id continuous_const ?_
  intro x hx
  rw [hx, renewalTerm_at_nat (k + 1) (by omega)]

lemma continuousOn_renewalPiece_zero : ContinuousOn (renewalPiece 0) (Ici (0 : ℝ)) := by
  refine (continuous_renewalTerm 0).continuousOn.congr ?_
  intro x hx
  unfold renewalPiece
  split_ifs with hlt
  · exfalso
    rw [Nat.cast_zero] at hlt
    linarith [mem_Ici.mp hx]
  · rfl

/-- Fixed-horizon representation of `U`: for any `M : ℕ` and `0 ≤ x ≤ M`,
`U x = ∑ k ∈ Finset.range (M + 1), renewalPiece k x`. -/
lemma U_eq_sum_range_of_le {M : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hxM : x < (M : ℝ) + 1) :
    U x = ∑ k ∈ Finset.range (M + 1), renewalPiece k x := by
  unfold U
  have hnotneg : ¬ x < 0 := not_lt.mpr hx0
  simp only [hnotneg, ↓reduceIte]
  have hfl : ⌊x⌋₊ ≤ M := by
    have : ⌊x⌋₊ < M + 1 := (Nat.floor_lt hx0).mpr (by exact_mod_cast hxM)
    omega
  refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
  intro k hk hnot
  rw [Finset.mem_range] at hk hnot
  have hgt : ⌊x⌋₊ + 1 ≤ k := by omega
  have hlt : x < (k : ℝ) := by
    calc
      x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      _ ≤ (k : ℝ) := by exact_mod_cast hgt
  unfold renewalPiece
  simp [hlt]

/-- `U` is continuous on `[0, ∞)`. -/
theorem continuousOn_U_Ici : ContinuousOn U (Ici (0 : ℝ)) := by
  have hcont_n : ∀ n : ℕ, ContinuousOn (fun y ↦ ∑ k ∈ Finset.range n, renewalPiece k y) (Ici 0) := by
    intro n
    induction n with
    | zero =>
      have : (fun y : ℝ ↦ ∑ k ∈ Finset.range 0, renewalPiece k y) = fun _ ↦ 0 := by
        ext y; simp
      rw [this]
      exact continuousOn_const
    | succ j ih =>
      have hstep : (fun y ↦ ∑ k ∈ Finset.range (j + 1), renewalPiece k y) =
          (fun y ↦ (∑ k ∈ Finset.range j, renewalPiece k y) + renewalPiece j y) := by
        ext y; exact Finset.sum_range_succ _ j
      rw [hstep]
      refine ih.add ?_
      cases j with
      | zero => exact continuousOn_renewalPiece_zero
      | succ m => exact (continuous_renewalPiece_succ m).continuousOn
  intro x hx
  let M : ℕ := ⌊x⌋₊ + 1
  have hxM : x < (M : ℝ) + 1 := by
    dsimp [M]
    push_cast
    linarith [Nat.lt_floor_add_one x]
  refine (hcont_n (M + 1) x hx).congr_of_eventuallyEq ?_ (U_eq_sum_range_of_le (mem_Ici.mp hx) hxM)
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hxM), self_mem_nhdsWithin] with y hy1 hy0
  exact U_eq_sum_range_of_le (mem_Ici.mp hy0) (mem_Iio.mp hy1)

lemma U_zero : U 0 = 1 := by
  unfold U renewalPiece renewalTerm
  norm_num

lemma U_of_lt_zero {x : ℝ} (hx : x < 0) : U x = 0 := by
  unfold U
  simp [hx]

lemma U_eq_on_zero_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : U x = Real.exp x := by
  rw [U_eq_sum_range_of_le (M := 1) hx0 (by norm_num; linarith)]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  unfold renewalPiece renewalTerm
  push_cast
  split_ifs with h0 h1 h1
  · linarith
  · linarith
  · norm_num [Nat.factorial]
  · have hx_eq : x = 1 := le_antisymm hx1 (not_lt.mp h1)
    rw [hx_eq]
    norm_num [Nat.factorial]

lemma U_eq_on_one_two {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    U x = Real.exp x - (x - 1) * Real.exp (x - 1) := by
  rw [U_eq_sum_range_of_le (M := 2) (by linarith) (by norm_num; linarith)]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  unfold renewalPiece renewalTerm
  push_cast
  have hn0 : ¬ x < 0 := by linarith
  have hn1 : ¬ x < 1 := by linarith
  simp only [hn0, hn1, ↓reduceIte]
  split_ifs with h2
  · norm_num [Nat.factorial]; ring
  · have hx_eq : x = 2 := le_antisymm hx2 (not_lt.mp h2)
    rw [hx_eq]
    norm_num [Nat.factorial]
    ring

lemma U_eq_on_two_three {x : ℝ} (hx2 : 2 ≤ x) (hx3 : x ≤ 3) :
    U x = Real.exp x - (x - 1) * Real.exp (x - 1) + ((x - 2) ^ 2 / 2) * Real.exp (x - 2) := by
  rw [U_eq_sum_range_of_le (M := 3) (by linarith) (by norm_num; linarith)]
  iterate 3 rw [Finset.sum_range_succ]
  rw [Finset.sum_range_one]
  unfold renewalPiece renewalTerm
  push_cast
  have hn0 : ¬ x < 0 := by linarith
  have hn1 : ¬ x < 1 := by linarith
  have hn2 : ¬ x < 2 := by linarith
  simp only [hn0, hn1, hn2, ↓reduceIte]
  split_ifs with h3
  · norm_num [Nat.factorial]; ring
  · have hx_eq : x = 3 := le_antisymm hx3 (not_lt.mp h3)
    rw [hx_eq]
    norm_num [Nat.factorial]
    ring

/-- Derivative of `renewalTerm`: `renewalTerm' 0 x = renewalTerm 0 x` and
`renewalTerm' (k + 1) x = renewalTerm (k + 1) x - renewalTerm k (x - 1)`. -/
lemma hasDerivAt_renewalTerm_zero (x : ℝ) :
    HasDerivAt (renewalTerm 0) (renewalTerm 0 x) x := by
  have heq : renewalTerm 0 = Real.exp := by
    ext y
    unfold renewalTerm
    norm_num
  rw [heq]
  exact Real.hasDerivAt_exp x

lemma hasDerivAt_renewalTerm_succ (k : ℕ) (x : ℝ) :
    HasDerivAt (renewalTerm (k + 1)) (renewalTerm (k + 1) x - renewalTerm k (x - 1)) x := by
  unfold renewalTerm
  set c : ℝ := (-1 : ℝ) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)
  have h1 := ((hasDerivAt_id' x).sub_const (((k + 1 : ℕ) : ℝ))).fun_pow (k + 1)
  have h2 := ((hasDerivAt_id' x).sub_const (((k + 1 : ℕ) : ℝ))).exp
  have hprod := (hasDerivAt_const x c).fun_mul (h1.fun_mul h2)
  have hfun : (fun y : ℝ ↦ c * ((y - ((k + 1 : ℕ) : ℝ)) ^ (k + 1) *
      Real.exp (y - ((k + 1 : ℕ) : ℝ)))) =
      (fun y : ℝ ↦ ((-1 : ℝ) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) *
        (y - ((k + 1 : ℕ) : ℝ)) ^ (k + 1) * Real.exp (y - ((k + 1 : ℕ) : ℝ))) := by
    ext y; unfold c; ring
  rw [← hfun]
  refine hprod.congr_deriv ?_
  have hfac : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hfk_ne : (Nat.factorial k : ℝ) ≠ 0 := by positivity
  have hshift : x - 1 - (k : ℝ) = x - ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  have hsub : k + 1 - 1 = k := by omega
  rw [hshift, hsub]
  unfold c
  rw [pow_succ (-1 : ℝ), hfac]
  field_simp
  ring

/-- Right derivative of `U`: for every `x ≥ 0`, `HasDerivWithinAt U (renewalR x) (Ioi x) x`. -/
theorem hasDerivWithinAt_U_Ioi {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt U (renewalR x) (Ioi x) x := by
  let m : ℕ := ⌊x⌋₊
  have hm_le : (m : ℝ) ≤ x := Nat.floor_le hx
  have hx_lt : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  let g : ℝ → ℝ := fun y ↦ ∑ k ∈ Finset.range (m + 1), renewalTerm k y
  have hg_deriv : HasDerivAt g (renewalR x) x := by
    have hsum : HasDerivAt g
        ((∑ k ∈ Finset.range m, (renewalTerm (k + 1) x - renewalTerm k (x - 1))) + renewalTerm 0 x) x := by
      have hg_eq : g = fun y ↦ (∑ k ∈ Finset.range m, renewalTerm (k + 1) y) + renewalTerm 0 y := by
        ext y; dsimp [g]; exact Finset.sum_range_succ' _ m
      rw [hg_eq]
      exact (HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_renewalTerm_succ k x).fun_add
        (hasDerivAt_renewalTerm_zero x)
    refine hsum.congr_deriv ?_
    unfold renewalR
    have hUx : U x = (∑ k ∈ Finset.range m, renewalTerm (k + 1) x) + renewalTerm 0 x := by
      unfold U
      have hnotneg : ¬ x < 0 := not_lt.mpr hx
      simp only [hnotneg, ↓reduceIte]
      change (∑ k ∈ Finset.range (m + 1), renewalPiece k x) = _
      have hpiece : ∀ k ∈ Finset.range (m + 1), renewalPiece k x = renewalTerm k x := by
        intro k hk
        rw [Finset.mem_range] at hk
        unfold renewalPiece
        have : ¬ x < (k : ℝ) := by
          have : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : k ≤ m)
          linarith
        simp [this]
      rw [Finset.sum_congr rfl hpiece, Finset.sum_range_succ']
    have hUxm1 : U (x - 1) = ∑ k ∈ Finset.range m, renewalTerm k (x - 1) := by
      rcases hm_eq : m with _ | j
      · have hlt0 : x - 1 < 0 := by
          rw [hm_eq] at hx_lt
          push_cast at hx_lt
          linarith
        rw [U_of_lt_zero hlt0, Finset.sum_range_zero]
      · rw [hm_eq] at hm_le hx_lt
        push_cast at hm_le hx_lt
        have hx1_nonneg : 0 ≤ x - 1 := by
          have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          linarith
        have hfl1 : ⌊x - 1⌋₊ = j := by
          apply (Nat.floor_eq_iff hx1_nonneg).mpr
          exact ⟨by linarith, by linarith⟩
        unfold U
        have hnotneg : ¬ x - 1 < 0 := not_lt.mpr hx1_nonneg
        simp only [hnotneg, ↓reduceIte, hfl1]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        unfold renewalPiece
        have : ¬ x - 1 < (k : ℝ) := by
          have : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : k ≤ j)
          linarith
        simp [this]
    rw [hUx, hUxm1, Finset.sum_sub_distrib]
    ring
  refine hg_deriv.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hx_lt), self_mem_nhdsWithin] with y hy_lt hy_gt
    rw [mem_Ioi] at hy_gt
    rw [mem_Iio] at hy_lt
    have hy0 : 0 ≤ y := le_trans hx hy_gt.le
    have hfl_y : ⌊y⌋₊ = m := by
      apply (Nat.floor_eq_iff hy0).mpr
      exact ⟨le_trans hm_le hy_gt.le, hy_lt⟩
    unfold U
    have hnotneg : ¬ y < 0 := not_lt.mpr hy0
    simp only [hnotneg, ↓reduceIte, hfl_y]
    dsimp [g]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    unfold renewalPiece
    have : ¬ y < (k : ℝ) := by
      have : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : k ≤ m)
      have : (m : ℝ) < y := lt_of_le_of_lt hm_le hy_gt
      linarith
    simp [this]
  · unfold U
    have hnotneg : ¬ x < 0 := not_lt.mpr hx
    simp only [hnotneg, ↓reduceIte]
    change (∑ k ∈ Finset.range (m + 1), renewalPiece k x) = g x
    dsimp [g]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    unfold renewalPiece
    have : ¬ x < (k : ℝ) := by
      have : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : k ≤ m)
      linarith
    simp [this]

/-- Measurability and local integrability of `U` and `renewalR`. -/
lemma measurable_U : Measurable U := by
  have hrew : U = fun x : ℝ ↦ if x < 0 then 0 else U (max x 0) := by
    ext x
    split_ifs with hx
    · exact U_of_lt_zero hx
    · rw [max_eq_left (not_lt.mp hx)]
  rw [hrew]
  have hcont_max : Continuous fun x : ℝ ↦ U (max x 0) :=
    continuousOn_U_Ici.comp_continuous (continuous_id.max continuous_const) (fun x ↦ le_max_right x 0)
  exact Measurable.ite measurableSet_Iio measurable_const hcont_max.measurable

lemma bounded_U_on_Icc (a b : ℝ) : ∃ C : ℝ, ∀ x ∈ Icc a b, |U x| ≤ C := by
  let bpos := max b 0
  have hcomp : IsCompact (Icc (0 : ℝ) bpos) := isCompact_Icc
  rcases hcomp.exists_bound_of_continuousOn (continuousOn_U_Ici.mono Icc_subset_Ici_self) with ⟨C, hC⟩
  refine ⟨max C 0, fun x hx ↦ ?_⟩
  rcases lt_or_ge x 0 with hneg | hnonneg
  · rw [U_of_lt_zero hneg, abs_zero]
    exact le_max_right C 0
  · exact le_trans (hC x ⟨hnonneg, le_trans hx.2 (le_max_left b 0)⟩) (le_max_left C 0)

lemma intervalIntegrable_U (a b : ℝ) : IntervalIntegrable U volume a b := by
  rcases bounded_U_on_Icc (min a b) (max a b) with ⟨C, hC⟩
  rw [intervalIntegrable_iff]
  refine MeasureTheory.IntegrableOn.of_bound (show volume (uIoc a b) < ⊤ from measure_Ioc_lt_top) measurable_U.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  exact hC x (uIoc_subset_uIcc hx)

lemma intervalIntegrable_U_sub_one (a b : ℝ) :
    IntervalIntegrable (fun x ↦ U (x - 1)) volume a b := by
  have h := (intervalIntegrable_U (a - 1) (b - 1)).comp_sub_right 1
  simpa only [sub_add_cancel] using h

lemma intervalIntegrable_renewalR (a b : ℝ) : IntervalIntegrable renewalR volume a b :=
  (intervalIntegrable_U a b).sub (intervalIntegrable_U_sub_one a b)

/-- Fundamental integral equation `U(B) - 1 = ∫ x in (B - 1)..B, U x` for every `B ≥ 0`. -/
theorem renewal_integral_eq (B : ℝ) (hB : 0 ≤ B) :
    U B - 1 = ∫ x in (B - 1)..B, U x := by
  have hftc : ∫ x in (0 : ℝ)..B, renewalR x = U B - U 0 :=
    integral_eq_sub_of_hasDeriv_right_of_le hB
      (continuousOn_U_Ici.mono Icc_subset_Ici_self)
      (fun x hx ↦ hasDerivWithinAt_U_Ioi hx.1.le)
      (intervalIntegrable_renewalR 0 B)
  rw [U_zero] at hftc
  rw [← hftc]
  unfold renewalR
  rw [integral_sub (intervalIntegrable_U 0 B) (intervalIntegrable_U_sub_one 0 B)]
  rw [integral_comp_sub_right U 1]
  have hsplit1 : (∫ x in (-1 : ℝ)..0, U x) + (∫ x in (0 : ℝ)..(B - 1), U x) =
      ∫ x in (-1 : ℝ)..(B - 1), U x :=
    integral_add_adjacent_intervals (intervalIntegrable_U (-1) 0) (intervalIntegrable_U 0 (B - 1))
  have hneg_zero : ∫ x in (-1 : ℝ)..0, U x = 0 := by
    rw [integral_of_le (by norm_num)]
    refine MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hne hx
    exact U_of_lt_zero (lt_of_le_of_ne hx.2 hne)
  have hsplit2 : (∫ x in (0 : ℝ)..(B - 1), U x) + (∫ x in (B - 1)..B, U x) =
      ∫ x in (0 : ℝ)..B, U x :=
    integral_add_adjacent_intervals (intervalIntegrable_U 0 (B - 1)) (intervalIntegrable_U (B - 1) B)
  have h0sub : (0 : ℝ) - 1 = -1 := by norm_num
  rw [h0sub]
  linarith

/-- Exact ramp reproduction: for every `y ≥ 1`, `∫ s in (y - 1)..y, 2 * (1 - y + s) * renewalR s = 2`. -/
theorem ramp_reproduction_on_unit (y : ℝ) (hy : 1 ≤ y) :
    (∫ s in (y - 1)..y, 2 * (1 - y + s) * renewalR s) = 2 := by
  let G : ℝ → ℝ := fun s ↦ 2 * (1 - y + s) * U s
  let G' : ℝ → ℝ := fun s ↦ 2 * U s + 2 * (1 - y + s) * renewalR s
  have hy0 : 0 ≤ y - 1 := by linarith
  have hcont : ContinuousOn G (Icc (y - 1) y) :=
    ((continuous_const.add continuous_id).const_mul 2).continuousOn.mul
      (continuousOn_U_Ici.mono fun s hs ↦ le_trans hy0 hs.1)
  have hderiv : ∀ s ∈ Ioo (y - 1) y, HasDerivWithinAt G (G' s) (Ioi s) s := by
    intro s hs
    have hd1 : HasDerivWithinAt (fun z : ℝ ↦ 2 * (1 - y + z)) 2 (Ioi s) s :=
      (((hasDerivAt_const s (2 : ℝ)).fun_mul
        ((hasDerivAt_const s (1 - y)).fun_add (hasDerivAt_id' s))).congr_deriv
        (by ring)).hasDerivWithinAt
    have hd2 := hasDerivWithinAt_U_Ioi (le_trans hy0 hs.1.le)
    exact (hd1.fun_mul hd2).congr_deriv (by dsimp [G'])
  have hint1 : IntervalIntegrable (fun s ↦ 2 * U s) volume (y - 1) y :=
    (intervalIntegrable_U (y - 1) y).const_mul 2
  have hint2 : IntervalIntegrable (fun s ↦ 2 * (1 - y + s) * renewalR s) volume (y - 1) y := by
    have hcont_lin : Continuous fun s : ℝ ↦ 2 * (1 - y + s) := by fun_prop
    exact (intervalIntegrable_renewalR (y - 1) y).continuousOn_mul hcont_lin.continuousOn
  have hftc := integral_eq_sub_of_hasDeriv_right_of_le (by linarith) hcont hderiv (hint1.add hint2)
  dsimp [G, G'] at hftc
  rw [integral_add hint1 hint2, intervalIntegral.integral_const_mul] at hftc
  have hUy := renewal_integral_eq y (by linarith)
  have hGy1 : 2 * (1 - y + (y - 1)) * U (y - 1) = 0 := by ring
  have hGy : 2 * (1 - y + y) * U y = 2 * U y := by ring
  rw [hGy1, hGy] at hftc
  linarith

/-- Table inner-product reproduction: for every `D ≥ 0` and every `a ∈ [0, D]`,
`∫ x in (0 : ℝ)..(D + 1), rampP (x - a) * tableT D x = 1`. -/
theorem tableT_reproduces_ramp (D a : ℝ) (ha0 : 0 ≤ a) (haD : a ≤ D) :
    (∫ x in (0 : ℝ)..(D + 1), rampP (x - a) * tableT D x) = 1 := by
  have hsplit1 :
      (∫ x in (0 : ℝ)..(D + 1), rampP (x - a) * tableT D x)
        = (∫ x in (0 : ℝ)..a, rampP (x - a) * tableT D x)
          + (∫ x in a..(a + 1), rampP (x - a) * tableT D x)
          + (∫ x in (a + 1)..(D + 1), rampP (x - a) * tableT D x) := by
    have hint_all : ∀ u v : ℝ, IntervalIntegrable (fun x ↦ rampP (x - a) * tableT D x) volume u v := by
      intro u v
      have hmeas_p : Measurable fun x : ℝ ↦ rampP (x - a) := by
        unfold rampP
        refine Measurable.ite (measurableSet_lt (measurable_id.sub measurable_const) measurable_const)
          measurable_const ?_
        exact Measurable.ite (measurableSet_lt measurable_const (measurable_id.sub measurable_const))
          measurable_const (by fun_prop)
      have hbnd_p : ∀ x, |rampP (x - a)| ≤ 2 := by
        intro x; unfold rampP
        split_ifs with h1 h2
        · norm_num
        · norm_num
        · rw [abs_of_nonneg (by linarith)]; linarith
      have hint_t : IntervalIntegrable (tableT D) volume u v := by
        unfold tableT
        have hcomp : IntervalIntegrable (fun x ↦ renewalR (D + 1 - x)) volume u v := by
          have h := (intervalIntegrable_renewalR (D + 1 - u) (D + 1 - v)).comp_sub_left (D + 1)
          simpa only [sub_sub_cancel] using h
        exact hcomp.sub intervalIntegrable_const
      rw [intervalIntegrable_iff] at hint_t ⊢
      exact hint_t.bdd_mul (hmeas_p.aestronglyMeasurable) (Filter.Eventually.of_forall hbnd_p)
    rw [← integral_add_adjacent_intervals ((hint_all 0 a).trans (hint_all a (a + 1)))
        (hint_all (a + 1) (D + 1)),
      ← integral_add_adjacent_intervals (hint_all 0 a) (hint_all a (a + 1))]
  have hleft : (∫ x in (0 : ℝ)..a, rampP (x - a) * tableT D x) = 0 := by
    rw [integral_of_le ha0]
    refine MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton a)] with x hne hx
    have hlt : x - a < 0 := sub_lt_zero.mpr (lt_of_le_of_ne hx.2 hne)
    unfold rampP
    simp [hlt]
  have hright : (∫ x in (a + 1)..(D + 1), rampP (x - a) * tableT D x) = 0 := by
    rw [integral_of_le (by linarith)]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hgt : 1 < x - a := by linarith [hx.1]
    have hnlt : ¬ x - a < 0 := by linarith
    unfold rampP
    simp [hnlt, hgt]
  rw [hsplit1, hleft, hright, zero_add, add_zero]
  have hmid_congr :
      (∫ x in a..(a + 1), rampP (x - a) * tableT D x) =
        ∫ x in a..(a + 1), 2 * (1 - (x - a)) * (renewalR (D + 1 - x) - 1) := by
    refine integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by linarith)] at hx
    unfold rampP tableT
    have h1 : ¬ x - a < 0 := by linarith [hx.1]
    have h2 : ¬ 1 < x - a := by linarith [hx.2]
    simp [h1, h2]
  rw [hmid_congr]
  -- Change variable `s = D + 1 - x` (`y = D + 1 - a ≥ 1`)
  set y : ℝ := D + 1 - a
  have hy1 : 1 ≤ y := by unfold y; linarith
  have hsub_var := integral_comp_sub_left (fun s ↦ 2 * (1 - y + s) * (renewalR s - 1)) (D + 1)
    (a := a) (b := a + 1)
  have h_end1 : D + 1 - (a + 1) = y - 1 := by unfold y; ring
  have h_end2 : D + 1 - a = y := rfl
  have h_integrand :
      (fun x ↦ 2 * (1 - (x - a)) * (renewalR (D + 1 - x) - 1)) =
        (fun x ↦ 2 * (1 - y + (D + 1 - x)) * (renewalR (D + 1 - x) - 1)) := by
    ext x; unfold y; ring
  rw [h_integrand, hsub_var, h_end1, h_end2]
  have hint_r : IntervalIntegrable (fun s ↦ 2 * (1 - y + s) * renewalR s) volume (y - 1) y := by
    have hc : Continuous fun s : ℝ ↦ 2 * (1 - y + s) := by fun_prop
    exact (intervalIntegrable_renewalR (y - 1) y).continuousOn_mul hc.continuousOn
  have hint_c : IntervalIntegrable (fun s ↦ 2 * (1 - y + s)) volume (y - 1) y :=
    (by fun_prop : Continuous fun s : ℝ ↦ 2 * (1 - y + s)).intervalIntegrable _ _
  have hrew_diff :
      (∫ s in (y - 1)..y, 2 * (1 - y + s) * (renewalR s - 1))
        = (∫ s in (y - 1)..y, 2 * (1 - y + s) * renewalR s)
          - (∫ s in (y - 1)..y, 2 * (1 - y + s)) := by
    rw [← integral_sub hint_r hint_c]
    refine integral_congr fun s _ ↦ by ring
  have hlin_int : (∫ s in (y - 1)..y, 2 * (1 - y + s)) = 1 := by
    have hd : ∀ s ∈ uIcc (y - 1) y, HasDerivAt (fun z : ℝ ↦ (1 - y + z) ^ 2) (2 * (1 - y + s)) s := by
      intro s _
      exact (((hasDerivAt_const s (1 - y)).fun_add (hasDerivAt_id' s)).fun_pow 2).congr_deriv (by ring)
    rw [integral_eq_sub_of_hasDerivAt hd hint_c]
    ring
  rw [hrew_diff, ramp_reproduction_on_unit y hy1, hlin_int]
  norm_num

/-- Exact ramp-`U` convolution `(p * U)(x) = 2 * x` on `[x - 1, x]` for all `x ≥ 1`. -/
theorem ramp_U_conv_eq (x : ℝ) (hx : 1 ≤ x) :
    (∫ s in (x - 1)..x, 2 * (1 - x + s) * U s) = 2 * x := by
  let A : ℝ → ℝ := fun t ↦ 2 * (x - t) * U t
  let A' : ℝ → ℝ := fun t ↦ -2 * U t + 2 * (x - t) * renewalR t
  have hcont : ContinuousOn A (Icc 0 x) :=
    ((continuous_const.sub continuous_id).const_mul 2).continuousOn.mul
      (continuousOn_U_Ici.mono Icc_subset_Ici_self)
  have hderiv : ∀ t ∈ Ioo 0 x, HasDerivWithinAt A (A' t) (Ioi t) t := by
    intro t ht
    have hd1 : HasDerivWithinAt (fun z : ℝ ↦ 2 * (x - z)) (-2) (Ioi t) t :=
      (((hasDerivAt_const t (2 : ℝ)).fun_mul
        ((hasDerivAt_const t x).fun_sub (hasDerivAt_id' t))).congr_deriv
        (by ring)).hasDerivWithinAt
    have hd2 := hasDerivWithinAt_U_Ioi ht.1.le
    exact (hd1.fun_mul hd2).congr_deriv (by dsimp [A'])
  have hint1 : IntervalIntegrable (fun t ↦ -2 * U t) volume 0 x :=
    (intervalIntegrable_U 0 x).const_mul (-2)
  have hint2 : IntervalIntegrable (fun t ↦ 2 * (x - t) * renewalR t) volume 0 x :=
    (intervalIntegrable_renewalR 0 x).continuousOn_mul
      (by fun_prop : Continuous fun t : ℝ ↦ 2 * (x - t)).continuousOn
  have hftc := integral_eq_sub_of_hasDeriv_right_of_le (by linarith) hcont hderiv (hint1.add hint2)
  dsimp [A, A'] at hftc
  simp only [U_zero, sub_self, mul_zero, zero_mul, sub_zero, mul_one] at hftc
  rw [integral_add hint1 hint2, intervalIntegral.integral_const_mul] at hftc
  -- Expand `renewalR t = U t - U (t - 1)` in `∫_0^x 2 * (x - t) * renewalR t`
  have hint_u1 : IntervalIntegrable (fun t ↦ 2 * (x - t) * U t) volume 0 x :=
    (intervalIntegrable_U 0 x).continuousOn_mul
      (by fun_prop : Continuous fun t : ℝ ↦ 2 * (x - t)).continuousOn
  have hint_u2 : IntervalIntegrable (fun t ↦ 2 * (x - t) * U (t - 1)) volume 0 x :=
    (intervalIntegrable_U_sub_one 0 x).continuousOn_mul
      (by fun_prop : Continuous fun t : ℝ ↦ 2 * (x - t)).continuousOn
  have hexp :
      (∫ t in (0 : ℝ)..x, 2 * (x - t) * renewalR t)
        = (∫ t in (0 : ℝ)..x, 2 * (x - t) * U t)
          - (∫ t in (0 : ℝ)..x, 2 * (x - t) * U (t - 1)) := by
    rw [← integral_sub hint_u1 hint_u2]
    refine integral_congr fun t _ ↦ by unfold renewalR; ring
  have hshift :
      (∫ t in (0 : ℝ)..x, 2 * (x - t) * U (t - 1))
        = ∫ s in (0 : ℝ)..(x - 1), 2 * (x - 1 - s) * U s := by
    have hcomp := integral_comp_sub_right (fun s ↦ 2 * (x - 1 - s) * U s) 1 (a := 0) (b := x)
    have hrew : (fun t ↦ 2 * (x - t) * U (t - 1)) = (fun t ↦ 2 * (x - 1 - (t - 1)) * U (t - 1)) := by
      ext t; ring
    have h0sub : (0 : ℝ) - 1 = -1 := by norm_num
    rw [hrew, hcomp, h0sub]
    have hint_neg : IntervalIntegrable (fun s ↦ 2 * (x - 1 - s) * U s) volume (-1) 0 :=
      (intervalIntegrable_U (-1) 0).continuousOn_mul
        (by fun_prop : Continuous fun s : ℝ ↦ 2 * (x - 1 - s)).continuousOn
    have hint_pos : IntervalIntegrable (fun s ↦ 2 * (x - 1 - s) * U s) volume 0 (x - 1) :=
      (intervalIntegrable_U 0 (x - 1)).continuousOn_mul
        (by fun_prop : Continuous fun s : ℝ ↦ 2 * (x - 1 - s)).continuousOn
    rw [← integral_add_adjacent_intervals hint_neg hint_pos]
    have hzero : (∫ s in (-1 : ℝ)..0, 2 * (x - 1 - s) * U s) = 0 := by
      rw [integral_of_le (by norm_num)]
      refine MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with s hne hs
      rw [U_of_lt_zero (lt_of_le_of_ne hs.2 hne), mul_zero]
    rw [hzero, zero_add]
  have hint_a : ∀ a b, IntervalIntegrable (fun s ↦ 2 * (x - s) * U s) volume a b := fun a b ↦
    (intervalIntegrable_U a b).continuousOn_mul
      (by fun_prop : Continuous fun s : ℝ ↦ 2 * (x - s)).continuousOn
  have hint_b : IntervalIntegrable (fun s ↦ 2 * (x - 1 - s) * U s) volume 0 (x - 1) :=
    (intervalIntegrable_U 0 (x - 1)).continuousOn_mul
      (by fun_prop : Continuous fun s : ℝ ↦ 2 * (x - 1 - s)).continuousOn
  have hsplit_u1 :
      (∫ s in (0 : ℝ)..x, 2 * (x - s) * U s)
        = (∫ s in (0 : ℝ)..(x - 1), 2 * (x - s) * U s)
          + (∫ s in (x - 1)..x, 2 * (x - s) * U s) := by
    rw [integral_add_adjacent_intervals (hint_a 0 (x - 1)) (hint_a (x - 1) x)]
  have hdiff_0 :
      (∫ s in (0 : ℝ)..(x - 1), 2 * (x - s) * U s)
        - (∫ s in (0 : ℝ)..(x - 1), 2 * (x - 1 - s) * U s)
        = 2 * (∫ s in (0 : ℝ)..(x - 1), U s) := by
    rw [← integral_sub (hint_a 0 (x - 1)) hint_b, ← intervalIntegral.integral_const_mul]
    refine integral_congr fun s _ ↦ by ring
  have hsplit_U :
      (∫ s in (0 : ℝ)..x, U s) = (∫ s in (0 : ℝ)..(x - 1), U s) + (∫ s in (x - 1)..x, U s) := by
    rw [integral_add_adjacent_intervals (intervalIntegrable_U 0 (x - 1))
      (intervalIntegrable_U (x - 1) x)]
  have hcomb :
      (∫ s in (x - 1)..x, 2 * (1 - x + s) * U s)
        = 2 * (∫ s in (x - 1)..x, U s) - (∫ s in (x - 1)..x, 2 * (x - s) * U s) := by
    rw [← intervalIntegral.integral_const_mul, ← integral_sub ((intervalIntegrable_U (x - 1) x).const_mul 2)
      (hint_a (x - 1) x)]
    refine integral_congr fun s _ ↦ by ring
  linarith

lemma intervalIntegrable_renewalE (a b : ℝ) : IntervalIntegrable renewalE volume a b := by
  unfold renewalE
  exact ((intervalIntegrable_U a b).sub
    ((by fun_prop : Continuous fun x : ℝ ↦ 2 * x).intervalIntegrable a b)).sub
    intervalIntegrable_const

/-- Unit-window mean identity `renewalE x = ∫ s in (x - 1)..x, renewalE s` for all `x ≥ 0`. -/
theorem renewalE_unit_mean (x : ℝ) (hx : 0 ≤ x) :
    renewalE x = ∫ s in (x - 1)..x, renewalE s := by
  have hU := renewal_integral_eq x hx
  have hlin : (∫ s in (x - 1)..x, (2 * s + 2 / 3)) = 2 * x - 1 / 3 := by
    have hd : ∀ s ∈ uIcc (x - 1) x, HasDerivAt (fun z : ℝ ↦ z ^ 2 + (2 / 3) * z) (2 * s + 2 / 3) s := by
      intro s _
      have h1 := (hasDerivAt_id' s).fun_pow 2
      have h2 := (hasDerivAt_const s (2 / 3 : ℝ)).fun_mul (hasDerivAt_id' s)
      exact (h1.fun_add h2).congr_deriv (by ring)
    rw [integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun s : ℝ ↦ 2 * s + 2 / 3).intervalIntegrable _ _)]
    ring
  have hrew :
      (∫ s in (x - 1)..x, renewalE s)
        = (∫ s in (x - 1)..x, U s) - (∫ s in (x - 1)..x, (2 * s + 2 / 3)) := by
    rw [← integral_sub (intervalIntegrable_U (x - 1) x)
      ((by fun_prop : Continuous fun s : ℝ ↦ 2 * s + 2 / 3).intervalIntegrable _ _)]
    refine integral_congr fun s _ ↦ by unfold renewalE; ring
  have hEx : renewalE x = U x - 2 * x - 2 / 3 := rfl
  linarith

/-- Contraction integral equation `renewalE x = ∫ u in (0 : ℝ)..1, (2 * u - 1) * renewalE (x - u)`
for all `x ≥ 1`. -/
theorem renewalE_contraction_eq (x : ℝ) (hx : 1 ≤ x) :
    renewalE x = ∫ u in (0 : ℝ)..1, (2 * u - 1) * renewalE (x - u) := by
  have hvar := integral_comp_sub_left (fun s ↦ (2 * (x - s) - 1) * renewalE s) x (a := 0) (b := 1)
  simp only [sub_zero] at hvar
  have hvar' : (∫ u in (0 : ℝ)..1, (2 * u - 1) * renewalE (x - u)) =
      ∫ u in (0 : ℝ)..1, (2 * (x - (x - u)) - 1) * renewalE (x - u) :=
    integral_congr fun u _ ↦ by ring
  rw [hvar', hvar]
  have hmean := renewalE_unit_mean x (by linarith)
  have hpU := ramp_U_conv_eq x hx
  have hplin : (∫ s in (x - 1)..x, 2 * (1 - x + s) * (2 * s + 2 / 3)) = 2 * x := by
    let P : ℝ → ℝ := fun z ↦ (4 / 3) * z ^ 3 + (8 / 3 - 2 * x) * z ^ 2 + (4 / 3) * (1 - x) * z
    have hd : ∀ s ∈ uIcc (x - 1) x, HasDerivAt P (2 * (1 - x + s) * (2 * s + 2 / 3)) s := by
      intro s _
      have h1 := (hasDerivAt_const s (4 / 3 : ℝ)).fun_mul ((hasDerivAt_id' s).fun_pow 3)
      have h2 := (hasDerivAt_const s (8 / 3 - 2 * x)).fun_mul ((hasDerivAt_id' s).fun_pow 2)
      have h3 := (hasDerivAt_const s ((4 / 3) * (1 - x))).fun_mul (hasDerivAt_id' s)
      exact ((h1.fun_add h2).fun_add h3).congr_deriv (by ring)
    rw [integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s : ℝ ↦ 2 * (1 - x + s) * (2 * s + 2 / 3)).intervalIntegrable _ _)]
    dsimp [P]
    ring
  have hpE : (∫ s in (x - 1)..x, 2 * (1 - x + s) * renewalE s) = 0 := by
    have hint1 : IntervalIntegrable (fun s ↦ 2 * (1 - x + s) * U s) volume (x - 1) x :=
      (intervalIntegrable_U (x - 1) x).continuousOn_mul
        (by fun_prop : Continuous fun s : ℝ ↦ 2 * (1 - x + s)).continuousOn
    have hint2 : IntervalIntegrable (fun s ↦ 2 * (1 - x + s) * (2 * s + 2 / 3)) volume (x - 1) x :=
      (by fun_prop : Continuous fun s : ℝ ↦ 2 * (1 - x + s) * (2 * s + 2 / 3)).intervalIntegrable _ _
    have hsub :
        (∫ s in (x - 1)..x, 2 * (1 - x + s) * renewalE s)
          = (∫ s in (x - 1)..x, 2 * (1 - x + s) * U s)
            - (∫ s in (x - 1)..x, 2 * (1 - x + s) * (2 * s + 2 / 3)) := by
      rw [← integral_sub hint1 hint2]
      refine integral_congr fun s _ ↦ by unfold renewalE; ring
    linarith
  have hint_e1 : IntervalIntegrable renewalE volume (x - 1) x := intervalIntegrable_renewalE (x - 1) x
  have hint_e2 : IntervalIntegrable (fun s ↦ 2 * (1 - x + s) * renewalE s) volume (x - 1) x :=
    hint_e1.continuousOn_mul (by fun_prop : Continuous fun s : ℝ ↦ 2 * (1 - x + s)).continuousOn
  have hcomb :
      (∫ s in (x - 1)..x, (2 * (x - s) - 1) * renewalE s)
        = (∫ s in (x - 1)..x, renewalE s) - (∫ s in (x - 1)..x, 2 * (1 - x + s) * renewalE s) := by
    rw [← integral_sub hint_e1 hint_e2]
    refine integral_congr fun s _ ↦ by ring
  linarith

lemma intervalIntegrable_of_bdd {f : ℝ → ℝ} (a b : ℝ) (hm : Measurable f)
    (hb : ∃ C : ℝ, ∀ x ∈ Icc (min a b) (max a b), |f x| ≤ C) :
    IntervalIntegrable f volume a b := by
  rcases hb with ⟨C, hC⟩
  rw [intervalIntegrable_iff]
  refine MeasureTheory.IntegrableOn.of_bound (show volume (uIoc a b) < ⊤ from measure_Ioc_lt_top) hm.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  exact hC x (uIoc_subset_uIcc hx)

lemma measurable_renewalR : Measurable renewalR :=
  measurable_U.sub (measurable_U.comp (measurable_id.sub measurable_const))

lemma measurable_renewalE : Measurable renewalE :=
  (measurable_U.sub (measurable_const.mul measurable_id)).sub measurable_const

lemma bounded_renewalR_on_Icc (a b : ℝ) : ∃ C : ℝ, ∀ x ∈ Icc a b, |renewalR x| ≤ C := by
  rcases bounded_U_on_Icc a b with ⟨C1, h1⟩
  rcases bounded_U_on_Icc (a - 1) (b - 1) with ⟨C2, h2⟩
  refine ⟨C1 + C2, fun x hx ↦ ?_⟩
  unfold renewalR
  calc
    |U x - U (x - 1)| ≤ |U x| + |U (x - 1)| := abs_sub _ _
    _ ≤ C1 + C2 := add_le_add (h1 x hx) (h2 (x - 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩)

lemma bounded_renewalE_on_Icc (a b : ℝ) : ∃ C : ℝ, ∀ x ∈ Icc a b, |renewalE x| ≤ C := by
  rcases bounded_U_on_Icc a b with ⟨C1, h1⟩
  refine ⟨C1 + 2 * max |a| |b| + 1, fun x hx ↦ ?_⟩
  unfold renewalE
  have hx_abs : |x| ≤ max |a| |b| := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have : -|a| ≤ a := neg_abs_le a
      linarith [hx.1, le_max_left |a| |b|]
    · have : b ≤ |b| := le_abs_self b
      linarith [hx.2, le_max_right |a| |b|]
  have h1x := h1 x hx
  calc
    |U x - 2 * x - 2 / 3| = |(U x) + (-2 * x - 2 / 3)| := by ring_nf
    _ ≤ |U x| + |-2 * x - 2 / 3| := abs_add_le _ _
    _ ≤ |U x| + (|2 * x| + |2 / 3|) := by
      gcongr
      calc
        |-2 * x - 2 / 3| = |-(2 * x) + -(2 / 3)| := by ring_nf
        _ ≤ |-(2 * x)| + |-(2 / 3)| := abs_add_le _ _
        _ = |2 * x| + |2 / 3| := by rw [abs_neg, abs_neg]
    _ ≤ C1 + 2 * max |a| |b| + 1 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
      linarith

/-- Exact finite variance bound on `‖tableT D‖₂²` (`Astra eq. (3)-(4)`): for every `D ≥ 0`,
`∫ x in (0 : ℝ)..(D + 1), (tableT D x)^2 ≤ D + 2/3 + 2 * max (renewalE (D + 1)) 0`. -/
theorem tableT_norm_sq_le (D : ℝ) (hD : 0 ≤ D) :
    (∫ x in (0 : ℝ)..(D + 1), (tableT D x) ^ 2) ≤ D + 2 / 3 + 2 * max (renewalE (D + 1)) 0 := by
  set B : ℝ := D + 1
  have hB1 : 1 ≤ B := by unfold B; linarith
  have hB0 : 0 ≤ B := by linarith
  have hflip : (∫ x in (0 : ℝ)..B, (tableT D x) ^ 2) = ∫ y in (0 : ℝ)..B, (renewalR y - 1) ^ 2 := by
    have hv := integral_comp_sub_left (fun y ↦ (renewalR y - 1) ^ 2) B (a := 0) (b := B)
    simp only [sub_zero, sub_self] at hv
    unfold tableT
    change (∫ x in (0 : ℝ)..B, (renewalR (B - x) - 1) ^ 2) = _
    rw [hv]
  rw [hflip]
  have hcont_U2 : ContinuousOn (fun y ↦ (U y) ^ 2) (Icc 0 B) :=
    (continuousOn_U_Ici.mono Icc_subset_Ici_self).pow 2
  have hderiv_U2 : ∀ y ∈ Ioo 0 B, HasDerivWithinAt (fun z ↦ (U z) ^ 2) (2 * U y * renewalR y) (Ioi y) y := by
    intro y hy
    exact ((hasDerivWithinAt_U_Ioi hy.1.le).fun_pow 2).congr_deriv (by ring)
  have hint_U2 : ∀ a b, IntervalIntegrable (fun y ↦ (U y) ^ 2) volume a b := by
    intro a b
    rcases bounded_U_on_Icc (min a b) (max a b) with ⟨C, hC⟩
    refine intervalIntegrable_of_bdd a b (measurable_U.pow_const 2) ⟨C ^ 2, fun y hy ↦ ?_⟩
    simpa [abs_sq] using pow_le_pow_left₀ (abs_nonneg _) (hC y hy) 2
  have hint_UR : IntervalIntegrable (fun y ↦ 2 * U y * renewalR y) volume 0 B := by
    rcases bounded_U_on_Icc (min 0 B) (max 0 B) with ⟨C1, h1⟩
    rcases bounded_renewalR_on_Icc (min 0 B) (max 0 B) with ⟨C2, h2⟩
    refine intervalIntegrable_of_bdd 0 B ((measurable_const.mul measurable_U).mul measurable_renewalR)
      ⟨2 * max C1 0 * max C2 0, fun y hy ↦ ?_⟩
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hc1 : |U y| ≤ max C1 0 := le_trans (h1 y hy) (le_max_left C1 0)
    have hc2 : |renewalR y| ≤ max C2 0 := le_trans (h2 y hy) (le_max_left C2 0)
    gcongr
  have hftc_U2 := integral_eq_sub_of_hasDeriv_right_of_le hB0 hcont_U2 hderiv_U2 hint_UR
  rw [U_zero, one_pow] at hftc_U2
  have hint_R2m1 : IntervalIntegrable (fun y ↦ (renewalR y - 1) ^ 2) volume 0 B := by
    rcases bounded_renewalR_on_Icc (min 0 B) (max 0 B) with ⟨C, hC⟩
    refine intervalIntegrable_of_bdd 0 B ((measurable_renewalR.sub measurable_const).pow_const 2)
      ⟨(max C 0 + 1) ^ 2, fun y hy ↦ ?_⟩
    rw [abs_pow]
    have : |renewalR y - 1| ≤ max C 0 + 1 := by
      calc
        |renewalR y - 1| ≤ |renewalR y| + |1| := abs_sub _ _
        _ ≤ max C 0 + 1 := by
          rw [abs_one]
          linarith [hC y hy, le_max_left C 0]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hint_U2_shift : IntervalIntegrable (fun y ↦ (U (y - 1)) ^ 2) volume 0 B := by
    have h := (hint_U2 (-1) (B - 1)).comp_sub_right 1
    have h0 : (-1 : ℝ) + 1 = 0 := by norm_num
    rw [h0, sub_add_cancel] at h
    exact h
  have hint_2R : IntervalIntegrable (fun y ↦ 2 * renewalR y) volume 0 B :=
    (intervalIntegrable_renewalR 0 B).const_mul 2
  have hpoint : ∀ y : ℝ,
      (renewalR y - 1) ^ 2 = 2 * U y * renewalR y - (U y) ^ 2 + (U (y - 1)) ^ 2 - 2 * renewalR y + 1 := by
    intro y; unfold renewalR; ring
  have hint_step1 :
      (∫ y in (0 : ℝ)..B, (renewalR y - 1) ^ 2)
        = (∫ y in (0 : ℝ)..B, 2 * U y * renewalR y)
          - (∫ y in (0 : ℝ)..B, (U y) ^ 2)
          + (∫ y in (0 : ℝ)..B, (U (y - 1)) ^ 2)
          - (∫ y in (0 : ℝ)..B, 2 * renewalR y)
          + (∫ y in (0 : ℝ)..B, (1 : ℝ)) := by
    have hcongr : (∫ y in (0 : ℝ)..B, (renewalR y - 1) ^ 2) =
        ∫ y in (0 : ℝ)..B, ((((2 * U y * renewalR y - (U y) ^ 2) + (U (y - 1)) ^ 2) - 2 * renewalR y) + 1) :=
      integral_congr fun y _ ↦ hpoint y
    rw [hcongr,
      integral_add (((hint_UR.sub (hint_U2 0 B)).add hint_U2_shift).sub hint_2R) intervalIntegrable_const,
      integral_sub ((hint_UR.sub (hint_U2 0 B)).add hint_U2_shift) hint_2R,
      integral_add (hint_UR.sub (hint_U2 0 B)) hint_U2_shift,
      integral_sub hint_UR (hint_U2 0 B)]
  have hU2_shift_eval :
      (∫ y in (0 : ℝ)..B, (U (y - 1)) ^ 2) = ∫ s in (0 : ℝ)..(B - 1), (U s) ^ 2 := by
    have h0sub : (0 : ℝ) - 1 = -1 := by norm_num
    rw [integral_comp_sub_right (fun s ↦ (U s) ^ 2) 1, h0sub]
    rw [← integral_add_adjacent_intervals (hint_U2 (-1) 0) (hint_U2 0 (B - 1))]
    have hz : (∫ s in (-1 : ℝ)..0, (U s) ^ 2) = 0 := by
      rw [integral_of_le (by norm_num)]
      refine MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with s hne hs
      rw [U_of_lt_zero (lt_of_le_of_ne hs.2 hne), zero_pow (by norm_num)]
    rw [hz, zero_add]
  have hU2_split :
      (∫ s in (0 : ℝ)..B, (U s) ^ 2) =
        (∫ s in (0 : ℝ)..(B - 1), (U s) ^ 2) + (∫ s in (B - 1)..B, (U s) ^ 2) := by
    rw [integral_add_adjacent_intervals (hint_U2 0 (B - 1)) (hint_U2 (B - 1) B)]
  have h2R_eval : (∫ y in (0 : ℝ)..B, 2 * renewalR y) = 2 * (U B - 1) := by
    rw [intervalIntegral.integral_const_mul]
    have hftc_U := integral_eq_sub_of_hasDeriv_right_of_le hB0
      (continuousOn_U_Ici.mono Icc_subset_Ici_self)
      (fun x hx ↦ hasDerivWithinAt_U_Ioi hx.1.le)
      (intervalIntegrable_renewalR 0 B)
    rw [U_zero] at hftc_U
    rw [hftc_U]
  have h1_eval : (∫ _y in (0 : ℝ)..B, (1 : ℝ)) = B := by simp
  have hvar_id :
      (∫ y in (0 : ℝ)..B, (renewalR y - 1) ^ 2) =
        B + (U B - 1) ^ 2 - (∫ y in (B - 1)..B, (U y) ^ 2) := by
    linarith
  rw [hvar_id]
  -- Decompose `U y = (2 * y + 2 / 3) + renewalE y` on `[B - 1, B]`
  have hquad_lin : (∫ y in (B - 1)..B, (2 * y + 2 / 3) ^ 2) = (2 * B - 1 / 3) ^ 2 + 1 / 3 := by
    let Q : ℝ → ℝ := fun z ↦ (4 / 3) * z ^ 3 + (4 / 3) * z ^ 2 + (4 / 9) * z
    have hd : ∀ y ∈ uIcc (B - 1) B, HasDerivAt Q ((2 * y + 2 / 3) ^ 2) y := by
      intro y _
      have h1 := (hasDerivAt_const y (4 / 3 : ℝ)).fun_mul ((hasDerivAt_id' y).fun_pow 3)
      have h2 := (hasDerivAt_const y (4 / 3 : ℝ)).fun_mul ((hasDerivAt_id' y).fun_pow 2)
      have h3 := (hasDerivAt_const y (4 / 9 : ℝ)).fun_mul (hasDerivAt_id' y)
      exact ((h1.fun_add h2).fun_add h3).congr_deriv (by ring)
    rw [integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun y : ℝ ↦ (2 * y + 2 / 3) ^ 2).intervalIntegrable _ _)]
    dsimp [Q]
    ring
  have hmeanE := renewalE_unit_mean B hB0
  have hcontrE : renewalE B = ∫ y in (B - 1)..B, (2 * (B - y) - 1) * renewalE y := by
    have hc := renewalE_contraction_eq B hB1
    have hv := integral_comp_sub_left (fun y ↦ (2 * (B - y) - 1) * renewalE y) B (a := 0) (b := 1)
    simp only [sub_zero] at hv
    have hv' : (∫ u in (0 : ℝ)..1, (2 * u - 1) * renewalE (B - u)) =
        ∫ u in (0 : ℝ)..1, (2 * (B - (B - u)) - 1) * renewalE (B - u) :=
      integral_congr fun u _ ↦ by ring
    rw [hc, hv', hv]
  have hint_lin2 : IntervalIntegrable (fun y ↦ (2 * y + 2 / 3) ^ 2) volume (B - 1) B :=
    (by fun_prop : Continuous fun y : ℝ ↦ (2 * y + 2 / 3) ^ 2).intervalIntegrable _ _
  have hint_cross : IntervalIntegrable (fun y ↦ 2 * (2 * y + 2 / 3) * renewalE y) volume (B - 1) B :=
    (intervalIntegrable_renewalE (B - 1) B).continuousOn_mul
      (by fun_prop : Continuous fun y : ℝ ↦ 2 * (2 * y + 2 / 3)).continuousOn
  have hint_E2 : IntervalIntegrable (fun y ↦ (renewalE y) ^ 2) volume (B - 1) B := by
    rcases bounded_renewalE_on_Icc (min (B - 1) B) (max (B - 1) B) with ⟨C, hC⟩
    refine intervalIntegrable_of_bdd (B - 1) B (measurable_renewalE.pow_const 2) ⟨C ^ 2, fun y hy ↦ ?_⟩
    simpa [abs_sq] using pow_le_pow_left₀ (abs_nonneg _) (hC y hy) 2
  have hU2_decomp :
      (∫ y in (B - 1)..B, (U y) ^ 2)
        = (∫ y in (B - 1)..B, (2 * y + 2 / 3) ^ 2)
          + (∫ y in (B - 1)..B, 2 * (2 * y + 2 / 3) * renewalE y)
          + (∫ y in (B - 1)..B, (renewalE y) ^ 2) := by
    have hcongr : (∫ y in (B - 1)..B, (U y) ^ 2) =
        ∫ y in (B - 1)..B, (((2 * y + 2 / 3) ^ 2 + 2 * (2 * y + 2 / 3) * renewalE y) + (renewalE y) ^ 2) := by
      refine integral_congr fun y _ ↦ ?_
      unfold renewalE
      ring
    rw [hcongr, integral_add (hint_lin2.add hint_cross) hint_E2, integral_add hint_lin2 hint_cross]
  have hcross_eval :
      (∫ y in (B - 1)..B, 2 * (2 * y + 2 / 3) * renewalE y)
        = 2 * (2 * B - 1 / 3) * renewalE B - 2 * renewalE B := by
    have hint_c1 : IntervalIntegrable (fun y ↦ 2 * (2 * B - 1 / 3) * renewalE y) volume (B - 1) B :=
      (intervalIntegrable_renewalE (B - 1) B).const_mul (2 * (2 * B - 1 / 3))
    have hint_c2 : IntervalIntegrable (fun y ↦ 2 * ((2 * (B - y) - 1) * renewalE y)) volume (B - 1) B :=
      ((intervalIntegrable_renewalE (B - 1) B).continuousOn_mul
        (by fun_prop : Continuous fun y : ℝ ↦ 2 * (B - y) - 1).continuousOn).const_mul 2
    have hrew :
        (∫ y in (B - 1)..B, 2 * (2 * y + 2 / 3) * renewalE y)
          = (∫ y in (B - 1)..B, 2 * (2 * B - 1 / 3) * renewalE y)
            - (∫ y in (B - 1)..B, 2 * ((2 * (B - y) - 1) * renewalE y)) := by
      rw [← integral_sub hint_c1 hint_c2]
      refine integral_congr fun y _ ↦ by ring
    rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← hmeanE, ← hcontrE]
  have hE2_ge : (renewalE B) ^ 2 ≤ ∫ y in (B - 1)..B, (renewalE y) ^ 2 := by
    have hnonneg : 0 ≤ ∫ y in (B - 1)..B, (renewalE y - renewalE B) ^ 2 :=
      integral_nonneg (by linarith) (fun y _ ↦ sq_nonneg _)
    have hint_sub :
        (∫ y in (B - 1)..B, (renewalE y - renewalE B) ^ 2)
          = (∫ y in (B - 1)..B, (renewalE y) ^ 2)
            - (∫ y in (B - 1)..B, 2 * renewalE B * renewalE y)
            + (∫ _y in (B - 1)..B, (renewalE B) ^ 2) := by
      have hc : (∫ y in (B - 1)..B, (renewalE y - renewalE B) ^ 2) =
          ∫ y in (B - 1)..B, (((renewalE y) ^ 2 - 2 * renewalE B * renewalE y) + (renewalE B) ^ 2) :=
        integral_congr fun y _ ↦ by ring
      have hmid : IntervalIntegrable (fun y ↦ 2 * renewalE B * renewalE y) volume (B - 1) B :=
        (intervalIntegrable_renewalE (B - 1) B).const_mul (2 * renewalE B)
      rw [hc, integral_add (hint_E2.sub hmid) intervalIntegrable_const,
        integral_sub hint_E2 hmid]
    have hm1 : (∫ y in (B - 1)..B, 2 * renewalE B * renewalE y) = 2 * (renewalE B) ^ 2 := by
      rw [intervalIntegral.integral_const_mul, ← hmeanE]; ring
    have hm2 : (∫ _y in (B - 1)..B, (renewalE B) ^ 2) = (renewalE B) ^ 2 := by simp
    linarith
  have hUB_eq : U B - 1 = (2 * B - 1 / 3) + renewalE B := by unfold renewalE; ring
  have hle_max : renewalE B ≤ max (renewalE B) 0 := le_max_left _ _
  have hB_def : B = D + 1 := rfl
  nlinarith [hU2_decomp, hquad_lin, hcross_eval, hE2_ge, hUB_eq, hle_max]

/-- Contraction weight integral `∫ u in (0 : ℝ)..1, |2 * u - 1| = 1 / 2`. -/
lemma integral_abs_two_mul_sub_one :
    (∫ u in (0 : ℝ)..1, |2 * u - 1|) = 1 / 2 := by
  have hcont : Continuous fun u : ℝ ↦ |2 * u - 1| := by fun_prop
  rw [← integral_add_adjacent_intervals (hcont.intervalIntegrable 0 (1 / 2))
    (hcont.intervalIntegrable (1 / 2) 1)]
  have h1 : (∫ u in (0 : ℝ)..(1 / 2), |2 * u - 1|) = ∫ u in (0 : ℝ)..(1 / 2), (1 - 2 * u) := by
    refine integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hu
    rw [abs_of_nonpos (by linarith [hu.2])]
    ring
  have h2 : (∫ u in (1 / 2 : ℝ)..1, |2 * u - 1|) = ∫ u in (1 / 2 : ℝ)..1, (2 * u - 1) := by
    refine integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hu
    exact abs_of_nonneg (by linarith [hu.1])
  have hev1 : (∫ u in (0 : ℝ)..(1 / 2), (1 - 2 * u)) = 1 / 4 := by
    have hd : ∀ u ∈ uIcc (0 : ℝ) (1 / 2), HasDerivAt (fun z : ℝ ↦ z - z ^ 2) (1 - 2 * u) u := by
      intro u _
      exact ((hasDerivAt_id' u).fun_sub ((hasDerivAt_id' u).fun_pow 2)).congr_deriv (by ring)
    rw [integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun u : ℝ ↦ 1 - 2 * u).intervalIntegrable _ _)]
    norm_num
  have hev2 : (∫ u in (1 / 2 : ℝ)..1, (2 * u - 1)) = 1 / 4 := by
    have hd : ∀ u ∈ uIcc (1 / 2 : ℝ) 1, HasDerivAt (fun z : ℝ ↦ z ^ 2 - z) (2 * u - 1) u := by
      intro u _
      exact (((hasDerivAt_id' u).fun_pow 2).fun_sub (hasDerivAt_id' u)).congr_deriv (by ring)
    rw [integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun u : ℝ ↦ 2 * u - 1).intervalIntegrable _ _)]
    norm_num
  linarith

/-- One-step supremum contraction: if `|renewalE s| ≤ M` on `[a - 1, a]` (`a ≥ 1`),
then `|renewalE x| ≤ M / 2` on `[a, a + 1]`. -/
theorem renewalE_sup_contraction {a M : ℝ} (ha : 1 ≤ a) (hM0 : 0 ≤ M)
    (hprev : ∀ s ∈ Icc (a - 1) a, |renewalE s| ≤ M) :
    ∀ x ∈ Icc a (a + 1), |renewalE x| ≤ M / 2 := by
  have hcont_abs : ContinuousOn (fun x ↦ |renewalE x|) (Icc a (a + 1)) := by
    unfold renewalE
    refine ((continuousOn_U_Ici.mono fun x hx ↦ ?_).sub
      (by fun_prop : ContinuousOn (fun x : ℝ ↦ 2 * x) _)).sub continuousOn_const |>.abs
    rcases hx with ⟨hx1, _⟩
    change 0 ≤ x
    linarith
  rcases isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith : a ≤ a + 1)) hcont_abs
    with ⟨x_star, hx_star_mem, hx_max⟩
  set M_next : ℝ := |renewalE x_star|
  have hM_next_nonneg : 0 ≤ M_next := abs_nonneg _
  have hstar_bound : M_next ≤ (1 / 2) * max M M_next := by
    have hM_eq : M_next = |∫ u in (0 : ℝ)..1, (2 * u - 1) * renewalE (x_star - u)| := by
      unfold M_next
      rw [renewalE_contraction_eq x_star (le_trans ha hx_star_mem.1)]
    have hint_f : IntervalIntegrable (fun u ↦ (2 * u - 1) * renewalE (x_star - u)) volume 0 1 := by
      have hcomp := (intervalIntegrable_renewalE x_star (x_star - 1)).comp_sub_left x_star
      rw [sub_self, sub_sub_cancel] at hcomp
      exact hcomp.continuousOn_mul (by fun_prop : Continuous fun u : ℝ ↦ 2 * u - 1).continuousOn
    have hint_abs : IntervalIntegrable (fun u ↦ |(2 * u - 1) * renewalE (x_star - u)|) volume 0 1 :=
      hint_f.abs
    have hle1 :
        |∫ u in (0 : ℝ)..1, (2 * u - 1) * renewalE (x_star - u)|
          ≤ ∫ u in (0 : ℝ)..1, |(2 * u - 1) * renewalE (x_star - u)| :=
      abs_integral_le_integral_abs (by norm_num)
    have hle2 :
        (∫ u in (0 : ℝ)..1, |(2 * u - 1) * renewalE (x_star - u)|)
          ≤ ∫ u in (0 : ℝ)..1, |2 * u - 1| * max M M_next := by
      refine integral_mono_on (by norm_num) hint_abs
        (((by fun_prop : Continuous fun u : ℝ ↦ |2 * u - 1|).mul continuous_const).intervalIntegrable 0 1)
        fun u hu ↦ ?_
      rcases hu with ⟨hu1, hu2⟩
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rcases lt_or_ge (x_star - u) a with hlt | hge
      · exact le_trans (hprev (x_star - u) ⟨by linarith [hx_star_mem.1, hu2], hlt.le⟩) (le_max_left _ _)
      · exact le_trans (hx_max ⟨hge, by linarith [hx_star_mem.2, hu1]⟩) (le_max_right _ _)
    have hev : (∫ u in (0 : ℝ)..1, |2 * u - 1| * max M M_next) = (1 / 2) * max M M_next := by
      have : (fun u ↦ |2 * u - 1| * max M M_next) = (fun u ↦ max M M_next * |2 * u - 1|) := by
        ext u; ring
      rw [this, intervalIntegral.integral_const_mul, integral_abs_two_mul_sub_one]
      ring
    linarith
  have hM_next_le_M : M_next ≤ M := by
    by_contra hgt
    rw [not_le] at hgt
    rw [max_eq_right hgt.le] at hstar_bound
    linarith
  rw [max_eq_left hM_next_le_M] at hstar_bound
  intro x hx
  exact le_trans (hx_max hx) (by linarith)

/-- Base bound `|renewalE x| ≤ 1 / 3` on `[0, 1]`. -/
theorem abs_renewalE_le_one_third_on_zero_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |renewalE x| ≤ 1 / 3 := by
  unfold renewalE
  rw [U_eq_on_zero_one hx0 hx1, abs_le]
  constructor
  · -- Lower bound via tangent `1 + (x - log 2) ≤ exp (x - log 2) = exp x / 2`
    have htan := Real.add_one_le_exp (x - Real.log 2)
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at htan
    have hlog := Real.log_two_lt_d9
    linarith
  · -- Upper bound `exp x ≤ 2 * x + 1` on `[0, 1]` via `Real.add_one_le_exp` on `[0, 1/2]` and `[1/2, 1]`
    have hexp_pos : 0 < Real.exp x := Real.exp_pos x
    rcases le_or_gt x (1 / 2) with hhalf | hhalf
    · have h1 := Real.add_one_le_exp (-x)
      have hmul := mul_le_mul_of_nonneg_right h1 hexp_pos.le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      have hquad : (1 : ℝ) ≤ (2 * x + 1) * (1 - x) := by nlinarith
      nlinarith
    · have h1 := Real.add_one_le_exp (1 - x)
      have hmul := mul_le_mul_of_nonneg_right h1 hexp_pos.le
      have hsum : (1 - x) + x = 1 := by ring
      rw [← Real.exp_add, hsum] at hmul
      have he3 := Real.exp_one_lt_three
      have hquad : (3 : ℝ) ≤ (2 * x + 1) * (1 - x + 1) := by nlinarith
      nlinarith

/-- Global coarse bound `|renewalE x| ≤ 1 / 3` for all `x ≥ 0`. -/
theorem abs_renewalE_le_one_third {x : ℝ} (hx : 0 ≤ x) : |renewalE x| ≤ 1 / 3 := by
  suffices h_ind : ∀ m : ℕ, ∀ y ∈ Icc (m : ℝ) ((m : ℝ) + 1), |renewalE y| ≤ 1 / 3 by
    exact h_ind ⌊x⌋₊ x ⟨Nat.floor_le hx, (Nat.lt_floor_add_one x).le⟩
  intro m
  induction m with
  | zero =>
    intro y hy
    simp only [Nat.cast_zero, zero_add] at hy
    exact abs_renewalE_le_one_third_on_zero_one hy.1 hy.2
  | succ k ih =>
    intro y hy
    push_cast at hy
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hstep := renewalE_sup_contraction (a := (k : ℝ) + 1) (M := 1 / 3)
      hk1 (by norm_num) (fun s hs ↦ ih s ⟨by linarith [hs.1], hs.2⟩) y
      ⟨hy.1, by linarith [hy.2]⟩
    linarith

/-- Rational bracket `11813604 / 10000000 < exp (1 / 6) < 11813605 / 10000000` derived directly
from `Real.exp_one_gt_d9` and `Real.exp_one_lt_d9`. -/
theorem exp_one_sixth_bounds :
    (11813604 / 10000000 : ℝ) < Real.exp (1 / 6) ∧
      Real.exp (1 / 6) < (11813605 / 10000000 : ℝ) := by
  set z : ℝ := Real.exp (1 / 6)
  have hz_pos : 0 < z := Real.exp_pos _
  have hz6 : z ^ 6 = Real.exp 1 := by
    unfold z
    rw [← Real.exp_nat_mul]
    norm_num
  constructor
  · by_contra hle
    rw [not_lt] at hle
    have hp : z ^ 6 ≤ (11813604 / 10000000 : ℝ) ^ 6 := pow_le_pow_left₀ hz_pos.le hle 6
    rw [hz6] at hp
    have he := Real.exp_one_gt_d9
    norm_num at hp he
    linarith
  · by_contra hge
    rw [not_lt] at hge
    have hp : (11813605 / 10000000 : ℝ) ^ 6 ≤ z ^ 6 := pow_le_pow_left₀ (by norm_num) hge 6
    rw [hz6] at hp
    have he := Real.exp_one_lt_d9
    norm_num at hp he
    linarith

/-- Elementary FTC linear-interpolation bound on `[a, b]`: if `f` has continuous derivatives
`f'` and `f''` with `|f'' t| ≤ M` on `[a, b]`, then for all `x ∈ [a, b]`,
`|f x| ≤ max |f a| |f b| + M * (b - a)^2 / 8`. -/
lemma linear_interp_bound_of_second_deriv {f f' f'' : ℝ → ℝ} {a b M : ℝ}
    (hab : a < b) (hM : 0 ≤ M)
    (hf' : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hf'' : ∀ t ∈ Icc a b, HasDerivAt f' (f'' t) t)
    (hcont'' : ContinuousOn f'' (Icc a b))
    (hbnd'' : ∀ t ∈ Icc a b, |f'' t| ≤ M)
    {x : ℝ} (hx : x ∈ Icc a b) :
    |f x| ≤ max |f a| |f b| + M * (b - a) ^ 2 / 8 := by
  have hcont' : ContinuousOn f' (Icc a b) := fun t ht ↦ (hf'' t ht).continuousAt.continuousWithinAt
  -- IBP on `[a, x]`: `∫_a^x (t - a) * f'' t = (x - a) * f' x - (f x - f a)`
  have hibp_left :
      (∫ t in a..x, (t - a) * f'' t) = (x - a) * f' x - (f x - f a) := by
    let G1 : ℝ → ℝ := fun t ↦ (t - a) * f' t - f t
    have hd1 : ∀ t ∈ uIcc a x, HasDerivAt G1 ((t - a) * f'' t) t := by
      intro t ht
      rw [uIcc_of_le hx.1] at ht
      rcases ht with ⟨ht1, ht2⟩
      have ht_ab : t ∈ Icc a b := ⟨ht1, le_trans ht2 hx.2⟩
      have hp1 : HasDerivAt (fun z ↦ z - a) 1 t := (hasDerivAt_id' t).sub_const a
      exact ((hp1.fun_mul (hf'' t ht_ab)).fun_sub (hf' t ht_ab)).congr_deriv (by ring)
    have hint1 : IntervalIntegrable (fun t ↦ (t - a) * f'' t) volume a x := by
      rw [intervalIntegrable_iff, uIoc_of_le hx.1]
      exact (((continuous_id.sub continuous_const).continuousOn.mul
        (hcont''.mono (Icc_subset_Icc_right hx.2))).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    rw [integral_eq_sub_of_hasDerivAt hd1 hint1]
    dsimp [G1]; ring
  -- IBP on `[x, b]`: `∫_x^b (b - t) * f'' t = -(b - x) * f' x + (f b - f x)`
  have hibp_right :
      (∫ t in x..b, (b - t) * f'' t) = -(b - x) * f' x + (f b - f x) := by
    let G2 : ℝ → ℝ := fun t ↦ (b - t) * f' t + f t
    have hd2 : ∀ t ∈ uIcc x b, HasDerivAt G2 ((b - t) * f'' t) t := by
      intro t ht
      rw [uIcc_of_le hx.2] at ht
      rcases ht with ⟨ht1, ht2⟩
      have ht_ab : t ∈ Icc a b := ⟨le_trans hx.1 ht1, ht2⟩
      have hp2 : HasDerivAt (fun z ↦ b - z) (-1) t :=
        ((hasDerivAt_const t b).fun_sub (hasDerivAt_id' t)).congr_deriv (by ring)
      exact ((hp2.fun_mul (hf'' t ht_ab)).fun_add (hf' t ht_ab)).congr_deriv (by ring)
    have hint2 : IntervalIntegrable (fun t ↦ (b - t) * f'' t) volume x b := by
      rw [intervalIntegrable_iff, uIoc_of_le hx.2]
      exact (((continuous_const.sub continuous_id).continuousOn.mul
        (hcont''.mono (Icc_subset_Icc_left hx.1))).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    rw [integral_eq_sub_of_hasDerivAt hd2 hint2]
    dsimp [G2]; ring
  set θ : ℝ := (x - a) / (b - a)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hx.1) hba.le
  have hθ1 : 0 ≤ 1 - θ := by
    have : 1 - θ = (b - x) / (b - a) := by unfold θ; field_simp; ring
    rw [this]; exact div_nonneg (sub_nonneg.mpr hx.2) hba.le
  have hlin_id :
      (1 - θ) * f a + θ * f b - f x
        = (1 - θ) * (∫ t in a..x, (t - a) * f'' t) + θ * (∫ t in x..b, (b - t) * f'' t) := by
    rw [hibp_left, hibp_right]
    unfold θ
    field_simp [hba.ne']
    ring
  have hbnd_left :
      |∫ t in a..x, (t - a) * f'' t| ≤ M * (x - a) ^ 2 / 2 := by
    have hint_abs : IntervalIntegrable (fun t ↦ |(t - a) * f'' t|) volume a x := by
      rw [intervalIntegrable_iff, uIoc_of_le hx.1]
      exact ((((continuous_id.sub continuous_const).continuousOn.mul
        (hcont''.mono (Icc_subset_Icc_right hx.2))).abs).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    have h1 : |∫ t in a..x, (t - a) * f'' t| ≤ ∫ t in a..x, |(t - a) * f'' t| :=
      abs_integral_le_integral_abs hx.1
    have h2 : (∫ t in a..x, |(t - a) * f'' t|) ≤ ∫ t in a..x, (t - a) * M := by
      refine integral_mono_on hx.1 hint_abs
        (((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable a x)
        fun t ht ↦ ?_
      rcases ht with ⟨ht1, ht2⟩
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1)]
      exact mul_le_mul_of_nonneg_left (hbnd'' t ⟨ht1, le_trans ht2 hx.2⟩) (sub_nonneg.mpr ht1)
    have h3 : (∫ t in a..x, (t - a) * M) = M * (x - a) ^ 2 / 2 := by
      have hd : ∀ t ∈ uIcc a x, HasDerivAt (fun z ↦ (M / 2) * (z - a) ^ 2) ((t - a) * M) t := by
        intro t _
        have hp := (hasDerivAt_const t (M / 2)).fun_mul (((hasDerivAt_id' t).sub_const a).fun_pow 2)
        exact hp.congr_deriv (by ring)
      rw [integral_eq_sub_of_hasDerivAt hd
        (((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable a x)]
      ring
    linarith
  have hbnd_right :
      |∫ t in x..b, (b - t) * f'' t| ≤ M * (b - x) ^ 2 / 2 := by
    have hint_abs : IntervalIntegrable (fun t ↦ |(b - t) * f'' t|) volume x b := by
      rw [intervalIntegrable_iff, uIoc_of_le hx.2]
      exact ((((continuous_const.sub continuous_id).continuousOn.mul
        (hcont''.mono (Icc_subset_Icc_left hx.1))).abs).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    have h1 : |∫ t in x..b, (b - t) * f'' t| ≤ ∫ t in x..b, |(b - t) * f'' t| :=
      abs_integral_le_integral_abs hx.2
    have h2 : (∫ t in x..b, |(b - t) * f'' t|) ≤ ∫ t in x..b, (b - t) * M := by
      refine integral_mono_on hx.2 hint_abs
        (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable x b)
        fun t ht ↦ ?_
      rcases ht with ⟨ht1, ht2⟩
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht2)]
      exact mul_le_mul_of_nonneg_left (hbnd'' t ⟨le_trans hx.1 ht1, ht2⟩) (sub_nonneg.mpr ht2)
    have h3 : (∫ t in x..b, (b - t) * M) = M * (b - x) ^ 2 / 2 := by
      have hd : ∀ t ∈ uIcc x b, HasDerivAt (fun z ↦ (-M / 2) * (b - z) ^ 2) ((b - t) * M) t := by
        intro t _
        have hp := (hasDerivAt_const t (-M / 2)).fun_mul
          ((((hasDerivAt_const t b).fun_sub (hasDerivAt_id' t)).fun_pow 2))
        exact hp.congr_deriv (by ring)
      rw [integral_eq_sub_of_hasDerivAt hd
        (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable x b)]
      ring
    linarith
  have herr :
      |(1 - θ) * f a + θ * f b - f x| ≤ M * (b - a) ^ 2 / 8 := by
    rw [hlin_id]
    have hq : θ * (1 - θ) ≤ 1 / 4 := by nlinarith [sq_nonneg (θ - 1 / 2)]
    calc
      |(1 - θ) * (∫ t in a..x, (t - a) * f'' t) + θ * (∫ t in x..b, (b - t) * f'' t)|
          ≤ |(1 - θ) * (∫ t in a..x, (t - a) * f'' t)| + |θ * (∫ t in x..b, (b - t) * f'' t)| :=
            abs_add_le _ _
      _ = (1 - θ) * |∫ t in a..x, (t - a) * f'' t| + θ * |∫ t in x..b, (b - t) * f'' t| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hθ1, abs_of_nonneg hθ0]
      _ ≤ (1 - θ) * (M * (x - a) ^ 2 / 2) + θ * (M * (b - x) ^ 2 / 2) := by
            gcongr
      _ = (M * (b - a) ^ 2 / 2) * (θ * (1 - θ)) := by
            unfold θ
            field_simp [hba.ne']
            ring
      _ ≤ (M * (b - a) ^ 2 / 2) * (1 / 4) :=
            mul_le_mul_of_nonneg_left hq (by positivity)
      _ = M * (b - a) ^ 2 / 8 := by ring
  have hconv_max : |(1 - θ) * f a + θ * f b| ≤ max |f a| |f b| := by
    calc
      |(1 - θ) * f a + θ * f b| ≤ |(1 - θ) * f a| + |θ * f b| := abs_add_le _ _
      _ = (1 - θ) * |f a| + θ * |f b| := by rw [abs_mul, abs_mul, abs_of_nonneg hθ1, abs_of_nonneg hθ0]
      _ ≤ (1 - θ) * max |f a| |f b| + θ * max |f a| |f b| := by
            gcongr
            · exact le_max_left _ _
            · exact le_max_right _ _
      _ = max |f a| |f b| := by ring
  have htri : |f x| ≤ |(1 - θ) * f a + θ * f b| + |(1 - θ) * f a + θ * f b - f x| := by
    calc
      |f x| = |((1 - θ) * f a + θ * f b) - ((1 - θ) * f a + θ * f b - f x)| := by ring_nf
      _ ≤ |(1 - θ) * f a + θ * f b| + |(1 - θ) * f a + θ * f b - f x| := abs_sub _ _
  linarith

end SidonAllN5a
