/-
Copyright (c) 2026 Aleksei Voskresenskii. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
Adapted for Lean 4.34.1. Only the autocorrelation bounds are retained.
Imports are restricted to the lemmas needed for this part.
Additional Lean 4.35.0 port for Palomar. See NOTICE.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace SidonAllN5a

/-- Autocorrelation kernel `K(u) = 4/3 - 2u + (2/3)u^3` on `[0, 1]` (zero for `u ≥ 1`). -/
noncomputable def kernelK (u : ℝ) : ℝ :=
  if u < 0 then 0 else if 1 ≤ u then 0 else 4 / 3 - 2 * u + (2 / 3) * u ^ 3

lemma kernelK_nonneg (u : ℝ) : 0 ≤ kernelK u := by
  unfold kernelK
  split_ifs with h1 h2
  · exact le_rfl
  · exact le_rfl
  · have h1' : 0 ≤ u := not_lt.mp h1
    have h2' : u < 1 := not_le.mp h2
    have hfac : 4 / 3 - 2 * u + (2 / 3) * u ^ 3 = (2 / 3) * (1 - u) ^ 2 * (u + 2) := by ring
    rw [hfac]
    have : 0 ≤ 1 - u := by linarith
    have : 0 ≤ u + 2 := by linarith
    positivity

/-- Exact Sum-of-Squares certificate for the discrete autocorrelation sum (`Theorem 15.1` / `15.2`):
for all `m ≥ 0` and `t = H - m ≥ 0`, `P(m, t) ≥ 0` without Euler–Maclaurin calculus. -/
theorem discrete_autocorr_sos_nonneg (m t : ℝ) (hm : 0 ≤ m) (ht : 0 ≤ t) :
    0 ≤ 6 * (m + t) ^ 4 - 8 * (m + t) ^ 3 + 3 * (m + t) ^ 2
        - 16 * m * (m + t) ^ 3 + 12 * m * (m + 1) * (m + t) ^ 2
        - 2 * m ^ 2 * (m + 1) ^ 2 := by
  have hid :
      6 * (m + t) ^ 4 - 8 * (m + t) ^ 3 + 3 * (m + t) ^ 2
        - 16 * m * (m + t) ^ 3 + 12 * m * (m + 1) * (m + t) ^ 2
        - 2 * m ^ 2 * (m + 1) ^ 2
      = m ^ 2 + 2 * m * t * ((2 * t - 3 / 2) ^ 2 + 3 / 4)
        + t ^ 2 * (6 * (t - 2 / 3) ^ 2 + 1 / 3) := by
    ring
  rw [hid]
  positivity

/-- Closed-form sum `∑_{j=1}^m j = m(m+1)/2` over `ℝ`. -/
lemma sum_Icc_id_real (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 m, (j : ℝ)) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

/-- Closed-form sum `∑_{j=1}^m j^3 = m^2(m+1)^2 / 4` over `ℝ`. -/
lemma sum_Icc_cube_real (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ 3) = (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 / 4 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

/-- Universal discrete autocorrelation inequality: for every real `H > 0` and every `M : ℕ`,
`2 * ∑_{j=1}^M kernelK (j / H) ≤ H - 4/3 + 1 / (2 * H)`. -/
theorem discrete_autocorr_sum_le (H : ℝ) (hH : 0 < H) (M : ℕ) :
    2 * (∑ j ∈ Finset.Icc 1 M, kernelK ((j : ℝ) / H)) ≤ H - 4 / 3 + 1 / (2 * H) := by
  let m : ℕ := ⌊H⌋₊
  have hm_le : (m : ℝ) ≤ H := Nat.floor_le hH.le
  have hlt_succ : H < (m : ℝ) + 1 := Nat.lt_floor_add_one H
  have hle_m :
      (∑ j ∈ Finset.Icc 1 M, kernelK ((j : ℝ) / H)) ≤
        ∑ j ∈ Finset.Icc 1 m, (4 / 3 - 2 * ((j : ℝ) / H) + (2 / 3) * ((j : ℝ) / H) ^ 3) := by
    calc
      (∑ j ∈ Finset.Icc 1 M, kernelK ((j : ℝ) / H))
          ≤ ∑ j ∈ Finset.Icc 1 (max M m), kernelK ((j : ℝ) / H) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ ↦ kernelK_nonneg _)
            intro j hj
            rw [Finset.mem_Icc] at hj ⊢
            exact ⟨hj.1, le_trans hj.2 (le_max_left M m)⟩
      _ = ∑ j ∈ Finset.Icc 1 m, kernelK ((j : ℝ) / H) := by
            symm
            refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
            · rw [Finset.mem_Icc] at hj ⊢
              exact ⟨hj.1, le_trans hj.2 (le_max_right M m)⟩
            · rw [Finset.mem_Icc] at hj hnot
              have hgt : m < j := by omega
              have h1le : (1 : ℝ) ≤ (j : ℝ) / H := by
                rw [one_le_div hH]
                have : (m : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
                linarith
              unfold kernelK
              have hnotneg : ¬ ((j : ℝ) / H < 0) := by linarith
              simp [hnotneg, h1le]
      _ ≤ ∑ j ∈ Finset.Icc 1 m, (4 / 3 - 2 * ((j : ℝ) / H) + (2 / 3) * ((j : ℝ) / H) ^ 3) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [Finset.mem_Icc] at hj
            have hjpos : (0 : ℝ) ≤ (j : ℝ) / H := by positivity
            unfold kernelK
            split_ifs with hneg hge1
            · linarith
            · have hjle : (j : ℝ) ≤ H := by
                have : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj.2
                linarith
              have hdivle : (j : ℝ) / H ≤ 1 := (div_le_one hH).mpr hjle
              have heq1 : (j : ℝ) / H = 1 := le_antisymm hdivle hge1
              rw [heq1]
              norm_num
            · exact le_rfl
  have hsum_eval :
      2 * (∑ j ∈ Finset.Icc 1 m, (4 / 3 - 2 * ((j : ℝ) / H) + (2 / 3) * ((j : ℝ) / H) ^ 3))
        = (8 / 3 : ℝ) * m - 2 * (m : ℝ) * ((m : ℝ) + 1) / H
          + (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 / (3 * H ^ 3) := by
    have hcard : (Finset.Icc 1 m).card = m := Nat.card_Icc 1 m
    have h1 : (∑ j ∈ Finset.Icc 1 m, (4 / 3 : ℝ)) = (4 / 3 : ℝ) * m := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      ring
    have h2 : (∑ j ∈ Finset.Icc 1 m, 2 * ((j : ℝ) / H)) =
        (2 / H) * (∑ j ∈ Finset.Icc 1 m, (j : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have h3 : (∑ j ∈ Finset.Icc 1 m, (2 / 3) * ((j : ℝ) / H) ^ 3) =
        (2 / (3 * H ^ 3)) * (∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ 3) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3,
      sum_Icc_id_real, sum_Icc_cube_real]
    field_simp
    ring
  have hsos := discrete_autocorr_sos_nonneg (m : ℝ) (H - m) (Nat.cast_nonneg m) (by linarith)
  have hH_eq : (m : ℝ) + (H - m) = H := by ring
  rw [hH_eq] at hsos
  have hdiv :
      (8 / 3 : ℝ) * m - 2 * (m : ℝ) * ((m : ℝ) + 1) / H
        + (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 / (3 * H ^ 3)
        ≤ H - 4 / 3 + 1 / (2 * H) := by
    rw [← sub_nonneg]
    have hrew :
        (H - 4 / 3 + 1 / (2 * H)) -
          ((8 / 3 : ℝ) * m - 2 * (m : ℝ) * ((m : ℝ) + 1) / H
            + (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 / (3 * H ^ 3))
          = (6 * H ^ 4 - 8 * H ^ 3 + 3 * H ^ 2 - 16 * (m : ℝ) * H ^ 3
              + 12 * (m : ℝ) * ((m : ℝ) + 1) * H ^ 2
              - 2 * (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2) / (6 * H ^ 3) := by
      field_simp
      ring
    rw [hrew]
    exact div_nonneg hsos (by positivity)
  linarith

end SidonAllN5a
