/-
Copyright (c) 2026 Aleksei Voskresenskii. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii

Adapted for Lean 4.34.1. This excerpt retains only the scalar argument.
The first all-N proof is specialized to cardinality at least five and
its intermediate estimate is exposed as AV26_raw via an explicit record of analytic lemmas and the sharpened
dyadic bound, before the final algebraic relaxation.
Additional Lean 4.35.0 port for Palomar. See NOTICE.
-/
module

public import SidonAllN5a.ElementarySidon
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace SidonAllN5a.ScalarCore

open Set Filter MeasureTheory intervalIntegral

noncomputable def kernelK (u : ℝ) : ℝ :=
  if u < 0 then 0 else if 1 ≤ u then 0 else 4 / 3 - 2 * u + (2 / 3) * u ^ 3

noncomputable def rampP (u : ℝ) : ℝ :=
  if u < 0 then 0 else if 1 < u then 0 else 2 * (1 - u)

noncomputable def tableT (R : ℝ → ℝ) (D x : ℝ) : ℝ := R (D + 1 - x) - 1

/-- All input lemmas are supplied by their verified implementations in SidonMain. -/
structure RenewalFacts where
  R : ℝ → ℝ
  E : ℝ → ℝ
  measurableR : Measurable R
  boundedR : ∀ a b : ℝ, ∃ C : ℝ, ∀ x ∈ Icc a b, |R x| ≤ C
  reproduces : ∀ D a : ℝ, 0 ≤ a → a ≤ D →
    (∫ x in (0 : ℝ)..(D + 1), rampP (x - a) * tableT R D x) = 1
  norm_bound : ∀ D : ℝ, 0 ≤ D →
    (∫ x in (0 : ℝ)..(D + 1), (tableT R D x) ^ 2) ≤ D + 2 / 3 + 2 * max (E (D + 1)) 0
  dyadic : ∀ D : ℝ, 1 ≤ D →
    |E (D + 1)| ≤ (27 / 5000) * (1 / 2 : ℝ) ^ (⌊D⌋₊ - 1)
  kernel_nonneg : ∀ u : ℝ, 0 ≤ kernelK u
  discrete : ∀ H : ℝ, 0 < H → ∀ M : ℕ,
    2 * (∑ j ∈ Finset.Icc 1 M, kernelK ((j : ℝ) / H)) ≤ H - 4 / 3 + 1 / (2 * H)

variable (data : RenewalFacts)

lemma intervalIntegrable_of_bdd {f : ℝ → ℝ} (a b : ℝ) (hm : Measurable f)
    (hb : ∃ C : ℝ, ∀ x ∈ Icc (min a b) (max a b), |f x| ≤ C) :
    IntervalIntegrable f volume a b := by
  rcases hb with ⟨C, hC⟩
  rw [intervalIntegrable_iff]
  refine MeasureTheory.IntegrableOn.of_bound (show volume (uIoc a b) < ⊤ from measure_Ioc_lt_top) hm.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  exact hC x (uIoc_subset_uIcc hx)

/-- Elementary 1D Cauchy–Schwarz inequality on `[0, B]` (`0 ≤ B`) via quadratic discriminant. -/
theorem interval_cauchy_schwarz {B : ℝ} (hB : 0 ≤ B) {T F : ℝ → ℝ}
    (hT2 : IntervalIntegrable (fun x ↦ (T x) ^ 2) volume 0 B)
    (hF2 : IntervalIntegrable (fun x ↦ (F x) ^ 2) volume 0 B)
    (hTF : IntervalIntegrable (fun x ↦ T x * F x) volume 0 B) :
    (∫ x in (0 : ℝ)..B, T x * F x) ^ 2 ≤
      (∫ x in (0 : ℝ)..B, (T x) ^ 2) * (∫ x in (0 : ℝ)..B, (F x) ^ 2) := by
  set a : ℝ := ∫ x in (0 : ℝ)..B, (T x) ^ 2
  set b : ℝ := ∫ x in (0 : ℝ)..B, T x * F x
  set c : ℝ := ∫ x in (0 : ℝ)..B, (F x) ^ 2
  have ha0 : 0 ≤ a := integral_nonneg hB (fun x _ ↦ sq_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ c - 2 * t * b + t ^ 2 * a := by
    intro t
    have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..B, (F x - t * T x) ^ 2 :=
      integral_nonneg hB (fun x _ ↦ sq_nonneg _)
    have hexp :
        (∫ x in (0 : ℝ)..B, (F x - t * T x) ^ 2) = c - 2 * t * b + t ^ 2 * a := by
      have hc1 : (∫ x in (0 : ℝ)..B, (F x - t * T x) ^ 2) =
          ∫ x in (0 : ℝ)..B, (((F x) ^ 2 - (2 * t) * (T x * F x)) + (t ^ 2) * (T x) ^ 2) :=
        integral_congr fun x _ ↦ by ring
      have hm1 : IntervalIntegrable (fun x ↦ (2 * t) * (T x * F x)) volume 0 B := hTF.const_mul (2 * t)
      have hm2 : IntervalIntegrable (fun x ↦ (t ^ 2) * (T x) ^ 2) volume 0 B := hT2.const_mul (t ^ 2)
      rw [hc1, integral_add (hF2.sub hm1) hm2, integral_sub hF2 hm1,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  rcases eq_or_lt_of_le ha0 with ha_eq | ha_pos
  · have hb0 : b = 0 := by
      by_contra hne
      have hq := hquad ((c + 1) / (2 * b))
      rw [← ha_eq, mul_zero, add_zero] at hq
      have hcancel : 2 * ((c + 1) / (2 * b)) * b = c + 1 := by field_simp [hne]
      linarith
    rw [hb0, ← ha_eq]
    norm_num
  · have hq := hquad (b / a)
    have hmul := mul_le_mul_of_nonneg_left hq ha_pos.le
    have hrew : a * (c - 2 * (b / a) * b + (b / a) ^ 2 * a) = a * c - b ^ 2 := by
      field_simp [ha_pos.ne']
      ring
    linarith

lemma measurable_rampP_shift (u : ℝ) : Measurable fun x : ℝ ↦ rampP (x - u) := by
  unfold rampP
  refine Measurable.ite (measurableSet_lt (measurable_id.sub measurable_const) measurable_const)
    measurable_const ?_
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_id.sub measurable_const))
    measurable_const (by fun_prop)

lemma abs_rampP_le_two (z : ℝ) : |rampP z| ≤ 2 := by
  unfold rampP
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · rw [abs_of_nonneg (by linarith)]; linarith

/-- Exact cross-correlation integral of two shifted triangular ramps on `[0, D + 1]`
when `0 ≤ u ≤ v ≤ D`: `∫ x in 0..(D + 1), rampP (x - u) * rampP (x - v) = kernelK (v - u)`. -/
theorem ramp_overlap_integral {D u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hvD : v ≤ D) :
    (∫ x in (0 : ℝ)..(D + 1), rampP (x - u) * rampP (x - v)) = kernelK (v - u) := by
  have hB : 0 ≤ D + 1 := by linarith
  have hint_prod : ∀ p q : ℝ, IntervalIntegrable (fun x ↦ rampP (x - u) * rampP (x - v)) volume p q := by
    intro p q
    refine intervalIntegrable_of_bdd p q ((measurable_rampP_shift u).mul (measurable_rampP_shift v))
      ⟨4, fun x _ ↦ ?_⟩
    rw [abs_mul]
    have h1 := abs_rampP_le_two (x - u)
    have h2 := abs_rampP_le_two (x - v)
    nlinarith [abs_nonneg (rampP (x - u)), abs_nonneg (rampP (x - v))]
  rcases le_or_gt 1 (v - u) with hfar | hnear
  · -- Disjoint open supports (`v ≥ u + 1`)
    have hk0 : kernelK (v - u) = 0 := by
      unfold kernelK
      have : ¬ (v - u < 0) := by linarith
      simp [this, hfar]
    rw [hk0, integral_of_le hB]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
    rcases lt_or_ge x v with hlt | hge
    · have : x - v < 0 := by linarith
      unfold rampP; simp [this]
    · rcases eq_or_lt_of_le (show u + 1 ≤ x by linarith) with rfl | hgt
      · have hr1 : rampP (u + 1 - u) = 0 := by
          unfold rampP; split_ifs <;> linarith
        rw [hr1, zero_mul]
      · have hr1 : rampP (x - u) = 0 := by
          unfold rampP; split_ifs <;> linarith
        rw [hr1, zero_mul]
  · -- Overlapping supports `[v, u + 1] ⊆ [0, D + 1]` (`0 ≤ v - u < 1`)
    have hv_le_up1 : v ≤ u + 1 := by linarith
    have hup1_le_B : u + 1 ≤ D + 1 := by linarith
    rw [← integral_add_adjacent_intervals (hint_prod 0 v) (hint_prod v (D + 1)),
      ← integral_add_adjacent_intervals (hint_prod v (u + 1)) (hint_prod (u + 1) (D + 1))]
    have hz1 : (∫ x in (0 : ℝ)..v, rampP (x - u) * rampP (x - v)) = 0 := by
      rw [integral_of_le (by linarith)]
      refine MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton v)] with x hne hx
      have : x - v < 0 := sub_lt_zero.mpr (lt_of_le_of_ne hx.2 hne)
      have hr : rampP (x - v) = 0 := by unfold rampP; simp [this]
      rw [hr, mul_zero]
    have hz2 : (∫ x in (u + 1)..(D + 1), rampP (x - u) * rampP (x - v)) = 0 := by
      rw [integral_of_le hup1_le_B]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hgt : 1 < x - u := by linarith [hx.1]
      have hnneg : ¬ (x - u < 0) := by linarith
      have hr : rampP (x - u) = 0 := by unfold rampP; simp [hnneg, hgt]
      rw [hr, zero_mul]
    rw [hz1, hz2, zero_add, add_zero]
    have hmid :
        (∫ x in v..(u + 1), rampP (x - u) * rampP (x - v)) =
          ∫ x in v..(u + 1), 4 * (1 - (x - u)) * (1 - (x - v)) := by
      refine integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hv_le_up1] at hx
      have h1a : ¬ (x - u < 0) := by linarith [hx.1]
      have h1b : ¬ (1 < x - u) := by linarith [hx.2]
      have h2a : ¬ (x - v < 0) := by linarith [hx.1]
      have h2b : ¬ (1 < x - v) := by linarith [hx.2]
      have hr1 : rampP (x - u) = 2 * (1 - (x - u)) := by unfold rampP; simp [h1a, h1b]
      have hr2 : rampP (x - v) = 2 * (1 - (x - v)) := by unfold rampP; simp [h2a, h2b]
      rw [hr1, hr2]; ring
    rw [hmid]
    set d : ℝ := v - u
    let P : ℝ → ℝ := fun z ↦
      (4 / 3) * (z - v) ^ 3 - 2 * (2 - d) * (z - v) ^ 2 + 4 * (1 - d) * (z - v)
    have hd : ∀ x ∈ uIcc v (u + 1), HasDerivAt P (4 * (1 - (x - u)) * (1 - (x - v))) x := by
      intro x _
      have hp3 := (hasDerivAt_const x (4 / 3 : ℝ)).fun_mul (((hasDerivAt_id' x).sub_const v).fun_pow 3)
      have hp2 := (hasDerivAt_const x (2 * (2 - d))).fun_mul (((hasDerivAt_id' x).sub_const v).fun_pow 2)
      have hp1 := (hasDerivAt_const x (4 * (1 - d))).fun_mul ((hasDerivAt_id' x).sub_const v)
      exact ((hp3.fun_sub hp2).fun_add hp1).congr_deriv (by unfold d; ring)
    rw [integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun x : ℝ ↦ 4 * (1 - (x - u)) * (1 - (x - v))).intervalIntegrable _ _)]
    unfold kernelK
    split_ifs with h1 h2
    · linarith
    · linarith
    · dsimp [P, d]; ring

lemma intervalIntegrable_finset_sum_real {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hnot ih =>
    have hrew : (fun x ↦ ∑ i ∈ insert j t, f i x) =
        fun x ↦ f j x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hnot
    rw [hrew]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma intervalIntegral_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hnot ih =>
    have h1 : IntervalIntegrable (f j) volume a b := hf j (Finset.mem_insert_self j t)
    have h2 : IntervalIntegrable (fun x ↦ ∑ i ∈ t, f i x) volume a b :=
      intervalIntegrable_finset_sum_real t f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hcongr : (∫ x in a..b, ∑ i ∈ insert j t, f i x) =
        ∫ x in a..b, (f j x + ∑ i ∈ t, f i x) :=
      integral_congr fun x _ ↦ Finset.sum_insert hnot
    rw [hcongr, integral_add h1 h2, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert hnot]

lemma measurable_finset_sum_real {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x ↦ ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hnot ih =>
    have hrew : (fun x ↦ ∑ i ∈ insert j t, f i x) =
        fun x ↦ f j x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hnot
    rw [hrew]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Smoothed Sidon field `F_S(x) = ∑_{a ∈ S} rampP(x - (a - 1) / H)` and its exact `L^2` expansion
on `[0, D + 1]` (`D = (N - 1) / H`, `N ≥ 1`, `S ⊆ Finset.Icc 1 N`). -/
noncomputable def sidonField (S : Finset ℕ) (H x : ℝ) : ℝ :=
  ∑ a ∈ S, rampP (x - ((a : ℝ) - 1) / H)

lemma intervalIntegrable_sidonField_mul_table (S : Finset ℕ) (N : ℕ) (H : ℝ) :
    let D : ℝ := ((N : ℝ) - 1) / H
    IntervalIntegrable (fun x ↦ tableT data.R D x * sidonField S H x) volume 0 (D + 1) := by
  intro D
  unfold sidonField
  have hrew : (fun x ↦ tableT data.R D x * ∑ a ∈ S, rampP (x - ((a : ℝ) - 1) / H)) =
      fun x ↦ ∑ a ∈ S, tableT data.R D x * rampP (x - ((a : ℝ) - 1) / H) := by
    ext x; rw [Finset.mul_sum]
  rw [hrew]
  refine intervalIntegrable_finset_sum_real S _ fun a _ ↦ ?_
  -- Bound `tableT data.R D x = data.R (D + 1 - x) - 1` on `[min 0 (D+1), max 0 (D+1)]`
  rcases data.boundedR (min 0 (D + 1)) (max 0 (D + 1)) with ⟨C2, hC2⟩
  refine intervalIntegrable_of_bdd 0 (D + 1)
    (((data.measurableR.comp (measurable_const.sub measurable_id)).sub measurable_const).mul
      (measurable_rampP_shift _))
    ⟨(max C2 0 + 1) * 2, fun x hx ↦ ?_⟩
  rw [abs_mul]
  have hsub_mem : D + 1 - x ∈ Icc (min 0 (D + 1)) (max 0 (D + 1)) := by
    rcases le_total 0 (D + 1) with hle | hge
    · rw [min_eq_left hle, max_eq_right hle] at hx ⊢
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · rw [min_eq_right hge, max_eq_left hge] at hx ⊢
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have ht : |tableT data.R D x| ≤ max C2 0 + 1 := by
    unfold tableT
    calc
      |data.R (D + 1 - x) - 1| ≤ |data.R (D + 1 - x)| + |1| := abs_sub _ _
      _ ≤ max C2 0 + 1 := by rw [abs_one]; linarith [hC2 _ hsub_mem, le_max_left C2 0]
  exact mul_le_mul ht (abs_rampP_le_two _) (abs_nonneg _) (by positivity)

lemma intervalIntegrable_sidonField_sq (S : Finset ℕ) (H B : ℝ) :
    IntervalIntegrable (fun x ↦ (sidonField S H x) ^ 2) volume 0 B := by
  refine intervalIntegrable_of_bdd 0 B
    ((measurable_finset_sum_real S _ fun a _ ↦ measurable_rampP_shift _).pow_const 2)
    ⟨(2 * (S.card : ℝ)) ^ 2, fun x _ ↦ ?_⟩
  rw [abs_pow]
  have hb : |sidonField S H x| ≤ 2 * (S.card : ℝ) := by
    unfold sidonField
    calc
      |∑ a ∈ S, rampP (x - ((a : ℝ) - 1) / H)|
          ≤ ∑ a ∈ S, |rampP (x - ((a : ℝ) - 1) / H)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ S, (2 : ℝ) := Finset.sum_le_sum fun a _ ↦ abs_rampP_le_two _
      _ = 2 * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  exact pow_le_pow_left₀ (abs_nonneg _) hb 2

/-- Exact linear reproduction `∫ x in 0..(D + 1), tableT data.R D x * sidonField S H x = S.card`. -/
theorem sidonField_reproduction {S : Finset ℕ} {N : ℕ} {H : ℝ}
    (hN : 1 ≤ N) (hH : 0 < H) (hS : S ⊆ Finset.Icc 1 N) :
    let D : ℝ := ((N : ℝ) - 1) / H
    (∫ x in (0 : ℝ)..(D + 1), tableT data.R D x * sidonField S H x) = (S.card : ℝ) := by
  intro D
  have hrew : (fun x ↦ tableT data.R D x * sidonField S H x) =
      fun x ↦ ∑ a ∈ S, rampP (x - ((a : ℝ) - 1) / H) * tableT data.R D x := by
    ext x; unfold sidonField; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  rw [hrew, intervalIntegral_finset_sum]
  · have heach : ∀ a ∈ S,
        (∫ x in (0 : ℝ)..(D + 1), rampP (x - ((a : ℝ) - 1) / H) * tableT data.R D x) = 1 := by
      intro a ha
      have ha_mem := Finset.mem_Icc.mp (hS ha)
      have ha0 : 0 ≤ ((a : ℝ) - 1) / H := by
        have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_mem.1
        exact div_nonneg (by linarith) hH.le
      have haD : ((a : ℝ) - 1) / H ≤ D := by
        dsimp [D]
        have : (a : ℝ) ≤ (N : ℝ) := by exact_mod_cast ha_mem.2
        exact div_le_div_of_nonneg_right (by linarith) hH.le
      exact data.reproduces D (((a : ℝ) - 1) / H) ha0 haD
    rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, mul_one]
  · intro a _
    rcases data.boundedR (min 0 (D + 1)) (max 0 (D + 1)) with ⟨C2, hC2⟩
    refine intervalIntegrable_of_bdd 0 (D + 1)
      ((measurable_rampP_shift _).mul
        ((data.measurableR.comp (measurable_const.sub measurable_id)).sub measurable_const))
      ⟨2 * (max C2 0 + 1), fun x hx ↦ ?_⟩
    rw [abs_mul]
    have hD0 : 0 ≤ D + 1 := by
      dsimp [D]
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have : 0 ≤ ((N : ℝ) - 1) / H := div_nonneg (by linarith) hH.le
      linarith
    rw [min_eq_left hD0, max_eq_right hD0] at hx hC2
    have ht : |tableT data.R D x| ≤ max C2 0 + 1 := by
      unfold tableT
      calc
        |data.R (D + 1 - x) - 1| ≤ |data.R (D + 1 - x)| + |1| := abs_sub _ _
        _ ≤ max C2 0 + 1 := by
          rw [abs_one]
          linarith [hC2 (D + 1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩, le_max_left C2 0]
    exact mul_le_mul (abs_rampP_le_two _) ht (abs_nonneg _) (by positivity)

/-- Exact `L^2` expansion of `sidonField S H` on `[0, D + 1]`. -/
theorem sidonField_norm_sq_eq {S : Finset ℕ} {N : ℕ} {H : ℝ}
    (_hN : 1 ≤ N) (hH : 0 < H) (hS : S ⊆ Finset.Icc 1 N) :
    let D : ℝ := ((N : ℝ) - 1) / H
    (∫ x in (0 : ℝ)..(D + 1), (sidonField S H x) ^ 2) =
      (4 / 3) * (S.card : ℝ) +
        2 * ∑ p ∈ ({p ∈ S ×ˢ S | p.2 < p.1} : Finset (ℕ × ℕ)),
          kernelK (((p.1 - p.2 : ℕ) : ℝ) / H) := by
  intro D
  have hrew : (fun x ↦ (sidonField S H x) ^ 2) =
      fun x ↦ ∑ p ∈ S ×ˢ S,
        rampP (x - ((p.1 : ℝ) - 1) / H) * rampP (x - ((p.2 : ℝ) - 1) / H) := by
    ext x; unfold sidonField; rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  rw [hrew, intervalIntegral_finset_sum]
  · let P_lt := ({p ∈ S ×ˢ S | p.2 < p.1} : Finset (ℕ × ℕ))
    let P_gt := ({p ∈ S ×ˢ S | p.1 < p.2} : Finset (ℕ × ℕ))
    let P_eq := ({p ∈ S ×ˢ S | p.1 = p.2} : Finset (ℕ × ℕ))
    have hunion : S ×ˢ S = (P_lt ∪ P_gt) ∪ P_eq := by
      ext ⟨a, b⟩
      simp only [P_lt, P_gt, P_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · intro h
        rcases lt_trichotomy b a with hlt | heq | hgt
        · exact Or.inl (Or.inl ⟨h, hlt⟩)
        · exact Or.inr ⟨h, heq.symm⟩
        · exact Or.inl (Or.inr ⟨h, hgt⟩)
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint P_lt P_gt := by
      rw [Finset.disjoint_filter]; intro ⟨a, b⟩ _ h1 h2; omega
    have hd2 : Disjoint (P_lt ∪ P_gt) P_eq := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [P_lt, P_gt, P_eq, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> omega
    have hsplit_sum :
        (∑ p ∈ S ×ˢ S, ∫ x in (0 : ℝ)..(D + 1),
          rampP (x - ((p.1 : ℝ) - 1) / H) * rampP (x - ((p.2 : ℝ) - 1) / H))
          = ((∑ p ∈ P_lt, ∫ x in (0 : ℝ)..(D + 1),
              rampP (x - ((p.1 : ℝ) - 1) / H) * rampP (x - ((p.2 : ℝ) - 1) / H))
            + (∑ p ∈ P_gt, ∫ x in (0 : ℝ)..(D + 1),
              rampP (x - ((p.1 : ℝ) - 1) / H) * rampP (x - ((p.2 : ℝ) - 1) / H)))
            + (∑ p ∈ P_eq, ∫ x in (0 : ℝ)..(D + 1),
              rampP (x - ((p.1 : ℝ) - 1) / H) * rampP (x - ((p.2 : ℝ) - 1) / H)) := by
      rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1]
    have heq_eval :
        (∑ p ∈ P_eq, ∫ x in (0 : ℝ)..(D + 1),
          rampP (x - ((p.1 : ℝ) - 1) / H) * rampP (x - ((p.2 : ℝ) - 1) / H))
          = (4 / 3) * (S.card : ℝ) := by
      have hcongr : ∀ p ∈ P_eq,
          (∫ x in (0 : ℝ)..(D + 1),
            rampP (x - ((p.1 : ℝ) - 1) / H) * rampP (x - ((p.2 : ℝ) - 1) / H)) = 4 / 3 := by
        intro ⟨a, b⟩ hp
        simp only [P_eq, Finset.mem_filter, Finset.mem_product] at hp
        rcases hp with ⟨⟨ha, _⟩, rfl⟩
        have hm := Finset.mem_Icc.mp (hS ha)
        have ha1_r : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hm.1
        have haN_r : (a : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm.2
        have hu0 : 0 ≤ ((a : ℝ) - 1) / H := div_nonneg (by linarith) hH.le
        have huD : ((a : ℝ) - 1) / H ≤ D := div_le_div_of_nonneg_right (by linarith) hH.le
        rw [ramp_overlap_integral hu0 le_rfl huD, sub_self]
        unfold kernelK; norm_num
      have hcard : P_eq.card = S.card := by
        refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun a ha ↦ ?_)
        · simp only [P_eq, Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.1
        · simp only [P_eq, Finset.mem_filter] at hp₁ hp₂; ext <;> omega
        · refine ⟨(a, a), ?_, rfl⟩
          simp [P_eq, ha]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard, nsmul_eq_mul]; ring
    have hlt_eval :
        (∑ p ∈ P_lt, ∫ x in (0 : ℝ)..(D + 1),
          rampP (x - ((p.1 : ℝ) - 1) / H) * rampP (x - ((p.2 : ℝ) - 1) / H))
          = ∑ p ∈ P_lt, kernelK (((p.1 - p.2 : ℕ) : ℝ) / H) := by
      refine Finset.sum_congr rfl fun ⟨a, b⟩ hp ↦ ?_
      simp only [P_lt, Finset.mem_filter, Finset.mem_product] at hp
      have ha_m := Finset.mem_Icc.mp (hS hp.1.1)
      have hb_m := Finset.mem_Icc.mp (hS hp.1.2)
      have hb1_r : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_m.1
      have hba_r : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hp.2.le
      have haN_r : (a : ℝ) ≤ (N : ℝ) := by exact_mod_cast ha_m.2
      have hb0 : 0 ≤ ((b : ℝ) - 1) / H := div_nonneg (by linarith) hH.le
      have hba : ((b : ℝ) - 1) / H ≤ ((a : ℝ) - 1) / H :=
        div_le_div_of_nonneg_right (by linarith) hH.le
      have haD : ((a : ℝ) - 1) / H ≤ D :=
        div_le_div_of_nonneg_right (by linarith) hH.le
      have hcomm : (∫ x in (0 : ℝ)..(D + 1),
          rampP (x - ((a : ℝ) - 1) / H) * rampP (x - ((b : ℝ) - 1) / H))
          = ∫ x in (0 : ℝ)..(D + 1),
            rampP (x - ((b : ℝ) - 1) / H) * rampP (x - ((a : ℝ) - 1) / H) :=
        integral_congr fun x _ ↦ mul_comm _ _
      rw [hcomm, ramp_overlap_integral hb0 hba haD]
      congr 1
      rw [Nat.cast_sub hp.2.le]
      ring
    have hgt_eq_lt :
        (∑ p ∈ P_gt, ∫ x in (0 : ℝ)..(D + 1),
          rampP (x - ((p.1 : ℝ) - 1) / H) * rampP (x - ((p.2 : ℝ) - 1) / H))
          = ∑ p ∈ P_lt, ∫ x in (0 : ℝ)..(D + 1),
            rampP (x - ((p.1 : ℝ) - 1) / H) * rampP (x - ((p.2 : ℝ) - 1) / H) := by
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) (fun ⟨a, b⟩ hp ↦ ?_)
        (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h ↦ by cases h; rfl) (fun ⟨a, b⟩ hp ↦ ?_)
        (fun ⟨a, b⟩ _ ↦ integral_congr fun x _ ↦ mul_comm _ _)
      · simp only [P_gt, P_lt, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · simp only [P_gt, P_lt, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨(b, a), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
    rw [hsplit_sum, hgt_eq_lt, hlt_eval, heq_eval]
    change ((∑ p ∈ P_lt, kernelK (((p.1 - p.2 : ℕ) : ℝ) / H)) +
        (∑ p ∈ P_lt, kernelK (((p.1 - p.2 : ℕ) : ℝ) / H))) + 4 / 3 * (S.card : ℝ)
      = 4 / 3 * (S.card : ℝ) + 2 * (∑ p ∈ P_lt, kernelK (((p.1 - p.2 : ℕ) : ℝ) / H))
    ring
  · intro ⟨a, b⟩ _
    refine intervalIntegrable_of_bdd 0 (D + 1)
      ((measurable_rampP_shift _).mul (measurable_rampP_shift _)) ⟨4, fun x _ ↦ ?_⟩
    rw [abs_mul]
    have h1 := abs_rampP_le_two (x - ((a : ℝ) - 1) / H)
    have h2 := abs_rampP_le_two (x - ((b : ℝ) - 1) / H)
    nlinarith [abs_nonneg (rampP (x - ((a : ℝ) - 1) / H)),
      abs_nonneg (rampP (x - ((b : ℝ) - 1) / H))]

/-- Cauchy–Schwarz bound with its dyadic remainder before algebraic closure. -/
theorem AV26_core (data : RenewalFacts) (N : ℕ) (A : Finset ℕ)
    (hS : IsSidon (A : Set ℕ)) (hA : A ⊆ Finset.Icc 1 N) (hk_ge5 : 5 ≤ A.card) :
    let k : ℕ := A.card
    let n : ℝ := (k : ℝ) - 1
    let H : ℝ := Real.sqrt (2 * n * (N : ℝ))
    let D : ℝ := ((N : ℝ) - 1) / H
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ (27 / 5000) * (1 / 2 : ℝ) ^ (⌊D⌋₊ - 1) ∧
      (k : ℝ) ^ 2 ≤ (D + 2 / 3 + 2 * e) * (H + (4 / 3) * n + 1 / (2 * H)) := by
    dsimp only
    have hdiff := erdos_turan_icc_diff_bound A N hS hA
    have hN11_nat : 11 ≤ N := by
      have : 5 * 4 ≤ A.card * (A.card - 1) := Nat.mul_le_mul hk_ge5 (by omega)
      omega
    have hN1 : 1 ≤ N := by omega
    set k : ℕ := A.card
    set n : ℝ := (k : ℝ) - 1
    have hn4 : (4 : ℝ) ≤ n := by
      change (4 : ℝ) ≤ (k : ℝ) - 1
      have : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge5
      linarith
    have hN11 : (11 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN11_nat
    set H : ℝ := Real.sqrt (2 * n * (N : ℝ))
    have hH_pos : 0 < H := Real.sqrt_pos.mpr (by positivity)
    have hH_sq : H ^ 2 = 2 * n * (N : ℝ) := Real.sq_sqrt (by positivity)
    set D : ℝ := ((N : ℝ) - 1) / H
    have hD0 : 0 ≤ D := div_nonneg (by linarith) hH_pos.le
    -- Prove `D^2 ≥ n / 4 ≥ 1`, hence `1 ≤ D`
    have h2Nm1 : n * (n + 1) ≤ 2 * ((N : ℝ) - 1) := by
      have hcast : ((k : ℝ) * ((k : ℝ) - 1)) ≤ 2 * ((N : ℝ) - 1) := by
        have h1 : (k * (k - 1) : ℕ) ≤ 2 * (N - 1) := hdiff
        have h1r : ((k * (k - 1) : ℕ) : ℝ) ≤ ((2 * (N - 1) : ℕ) : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_mul,
          Nat.cast_sub hN1] at h1r
        simpa using h1r
      unfold n
      linarith
    have hD2_ge : n / 4 ≤ D ^ 2 := by
      unfold D
      rw [div_pow, hH_sq, div_le_div_iff₀ (by norm_num) (by positivity)]
      have hN_ge_np1 : n + 1 ≤ (N : ℝ) := by nlinarith
      nlinarith
    have hD1 : 1 ≤ D := by
      have hD2_1 : (1 : ℝ) ^ 2 ≤ D ^ 2 := by linarith
      nlinarith
    -- Apply 1D Cauchy–Schwarz on `[0, D + 1]`
    have hint_T2 : IntervalIntegrable (fun x ↦ (tableT data.R D x) ^ 2) volume 0 (D + 1) := by
      rcases data.boundedR (min 0 (D + 1)) (max 0 (D + 1)) with ⟨C2, hC2⟩
      refine intervalIntegrable_of_bdd 0 (D + 1)
        (((data.measurableR.comp (measurable_const.sub measurable_id)).sub measurable_const).pow_const 2)
        ⟨(max C2 0 + 1) ^ 2, fun x hx ↦ ?_⟩
      rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hx hC2
      rw [abs_pow]
      have ht : |tableT data.R D x| ≤ max C2 0 + 1 := by
        unfold tableT
        calc
          |data.R (D + 1 - x) - 1| ≤ |data.R (D + 1 - x)| + |1| := abs_sub _ _
          _ ≤ max C2 0 + 1 := by
            rw [abs_one]
            linarith [hC2 (D + 1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩, le_max_left C2 0]
      exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    have hcs_raw := interval_cauchy_schwarz (by linarith : 0 ≤ D + 1) hint_T2
      (intervalIntegrable_sidonField_sq A H (D + 1))
      (intervalIntegrable_sidonField_mul_table data A N H)
    have hrep := sidonField_reproduction data hN1 hH_pos hA
    change (∫ x in (0 : ℝ)..(D + 1), tableT data.R D x * sidonField A H x) = (k : ℝ) at hrep
    rw [hrep] at hcs_raw
    -- Bound `‖sidonField A H‖₂² ≤ H + (4 / 3) * n + 1 / (2 * H)` via injective differences
    have hF_norm :
        (∫ x in (0 : ℝ)..(D + 1), (sidonField A H x) ^ 2)
          ≤ H + (4 / 3) * n + 1 / (2 * H) := by
      have heq := sidonField_norm_sq_eq hN1 hH_pos hA
      change (∫ x in (0 : ℝ)..(D + 1), (sidonField A H x) ^ 2) = _ at heq
      rw [heq]
      let P_lt := ({p ∈ A ×ˢ A | p.2 < p.1} : Finset (ℕ × ℕ))
      have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ p.1 - p.2) (P_lt : Set (ℕ × ℕ)) := by
        intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq_d
        simp only [P_lt, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h₁ h₂
        have ⟨rfl, rfl⟩ := isSidon_eq_of_tsub hS h₁.1.1 h₁.1.2 h₂.1.1 h₂.1.2 h₁.2 h₂.2 heq_d
        rfl
      have hsub_img : P_lt.image (fun p : ℕ × ℕ ↦ p.1 - p.2) ⊆ Finset.Icc 1 (N - 1) := by
        intro d hd
        simp only [P_lt, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists] at hd
        rcases hd with ⟨a, b, ⟨⟨ha, hb⟩, hlt⟩, rfl⟩
        have ha' := Finset.mem_Icc.mp (hA ha)
        have hb' := Finset.mem_Icc.mp (hA hb)
        rw [Finset.mem_Icc]; omega
      have hsum_img :
          (∑ p ∈ P_lt, kernelK (((p.1 - p.2 : ℕ) : ℝ) / H))
            ≤ ∑ j ∈ Finset.Icc 1 (N - 1), kernelK ((j : ℝ) / H) := by
        rw [← Finset.sum_image (f := fun j : ℕ ↦ kernelK ((j : ℝ) / H))
          (fun p₁ hp₁ p₂ hp₂ h ↦ hinj hp₁ hp₂ h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun j _ _ ↦ data.kernel_nonneg _)
      have hdisc := data.discrete H hH_pos (N - 1)
      change (4 / 3) * (k : ℝ) + 2 * (∑ p ∈ P_lt, kernelK (((p.1 - p.2 : ℕ) : ℝ) / H)) ≤ _
      unfold n
      linarith
    have hT_norm := data.norm_bound D hD0
    set e : ℝ := max (data.E (D + 1)) 0
    have he0 : 0 ≤ e := le_max_right _ _
    have he_abs : e ≤ (27 / 5000) * (1 / 2 : ℝ) ^ (⌊D⌋₊ - 1) := by
      exact max_le ((le_abs_self _).trans (data.dyadic D hD1)) (by positivity)
    have hF_nonneg : 0 ≤ ∫ x in (0 : ℝ)..(D + 1), (sidonField A H x) ^ 2 :=
      integral_nonneg (by linarith) (fun x _ ↦ sq_nonneg _)
    have hT_nonneg : 0 ≤ D + 2 / 3 + 2 * e := by positivity
    have hcs_bound :
        (k : ℝ) ^ 2 ≤ (D + 2 / 3 + 2 * e) * (H + (4 / 3) * n + 1 / (2 * H)) :=
      le_trans hcs_raw (mul_le_mul hT_norm hF_norm hF_nonneg hT_nonneg)
    exact ⟨e, he0, he_abs, hcs_bound⟩

end SidonAllN5a.ScalarCore
