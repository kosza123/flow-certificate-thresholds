/-
Copyright (c) 2026 Aleksei Voskresenskii. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii

Adapted for Lean 4.34.1. This excerpt retains only the scalar argument.
The first all-N proof is specialized to cardinality at least five and
its intermediate estimate is exposed as AV26_raw with the sharpened
dyadic bound, before the final algebraic relaxation.
Additional Lean 4.35.0 port for Palomar. See NOTICE.
-/
module

public import SidonAllN5a.ScalarCore
public import SidonAllN5a.Renewal
public import SidonAllN5a.PolynomialCertificates

/-!
# Scalar renewal inequality for Sidon subsets

The final statement retains the dyadic remainder in the proof of Theorem 15.1.
-/

@[expose] public section

namespace SidonAllN5a

open Set Filter MeasureTheory intervalIntegral

/-- Cauchy–Schwarz bound with its dyadic remainder before algebraic closure. -/
theorem AV26_raw (N : ℕ) (A : Finset ℕ)
    (hS : IsSidon (A : Set ℕ)) (hA : A ⊆ Finset.Icc 1 N) (hk_ge5 : 5 ≤ A.card) :
    let k : ℕ := A.card
    let n : ℝ := (k : ℝ) - 1
    let H : ℝ := Real.sqrt (2 * n * (N : ℝ))
    let D : ℝ := ((N : ℝ) - 1) / H
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ (27 / 5000) * (1 / 2 : ℝ) ^ (⌊D⌋₊ - 1) ∧
      (k : ℝ) ^ 2 ≤ (D + 2 / 3 + 2 * e) * (H + (4 / 3) * n + 1 / (2 * H)) := by
  exact ScalarCore.AV26_core
    ⟨renewalR, renewalE, measurable_renewalR, bounded_renewalR_on_Icc, tableT_reproduces_ramp,
      tableT_norm_sq_le, abs_renewalE_le_dyadic, kernelK_nonneg, discrete_autocorr_sum_le⟩
    N A hS hA hk_ge5

end SidonAllN5a
