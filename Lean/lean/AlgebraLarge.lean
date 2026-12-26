module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Comparison of the finite product estimate with the desired square.
The perturbation 2eH is absorbed by replacing n with n + 1/5 under
the square root. No upper or lower comparability of √N and n is needed.
-/
public section

namespace Sidon

private theorem perturbation {n N e H : ℝ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (he : 0 ≤ e) (hse : n*e ≤ 1/16) (hH : H^2 = 2*n*N) :
    (4/3 + 2*e)*H ≤ 2*Real.sqrt N * (2*Real.sqrt 2/3)*Real.sqrt (n+1/5) := by
  have he' : e ≤ 1/16 := by
    linarith only [hse, mul_le_mul_of_nonneg_right hn he]
  have hquad : (4/3 + 2*e)^2 * n ≤ (16/9)*(n+1/5) := by
    have hu := mul_le_mul_of_nonneg_right hse he
    linarith only [hu, he', hse]
  have hp : 0 < N := by linarith only [hN]
  have hp' : 0 < n := by linarith only [hn]
  apply le_of_sq_le_sq _ (by positivity)
  have hv := mul_le_mul_of_nonneg_right hquad hp.le
  rw [mul_pow, hH, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hp.le, div_pow, mul_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sq_sqrt (by positivity)]
  linarith only [hv]

/-- The product estimate suffices on the full range n ≥ 1 and N ≥ 1. -/
theorem wide_general {n N e : ℝ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (he : 0 ≤ e) (hse : n*e ≤ 1/16)
    (h : let H := Real.sqrt (2*n*N)
         let D := (N-1)/H
         (n+1)^2 ≤ (D + 2/3 + 2*e) * (H + (4/3)*n + 1/(2*H))) :
    n+1 ≤ Real.sqrt N + (2*Real.sqrt 2/3)*Real.sqrt (n+1/5) := by
  let H := Real.sqrt (2*n*N)
  let D := (N-1)/H
  change (n+1)^2 ≤ (D+2/3+2*e)*(H+(4/3)*n+1/(2*H)) at h
  have hn' : 0 < n := by linarith only [hn]
  have hN' : 0 < N := by linarith only [hN]
  have hsq : H^2 = 2*n*N := Real.sq_sqrt (by positivity)
  have hH : 1 ≤ H := Real.one_le_sqrt.mpr (by
    linarith only [one_le_mul_of_one_le_of_one_le hn hN])
  have hpos : 0 < H := by linarith only [hH]
  have hD : D*H = N-1 := div_mul_cancel₀ _ hpos.ne'
  have hD0 : 0 ≤ D := div_nonneg (sub_nonneg.mpr hN) hpos.le
  have hDH : 2*n*D ≤ H := by
    apply le_of_mul_le_mul_right _ hpos
    rw [mul_assoc, hD]
    linarith only [hsq, hn]
  have he' : e ≤ 1/16 := by
    linarith only [hse, mul_le_mul_of_nonneg_right hn he]
  have htail : (D+2/3+2*e)*(1/(2*H)) ≤ 3/4 := by
    rw [← mul_div_assoc, mul_one]
    apply (div_le_iff₀ (by positivity : 0 < 2*H)).mpr
    linarith only [hDH, mul_le_mul_of_nonneg_right hn hD0, he', hH]
  have hprod : (n+1)^2 ≤ N + (4/3 + 2*e)*H + (8/9)*n := by
    linarith only [h, hD, hDH, hse, htail]
  have hcross := perturbation hn hN he hse hsq
  apply le_of_sq_le_sq _ (by positivity)
  rw [add_sq (Real.sqrt N), Real.sq_sqrt hN'.le, mul_pow, div_pow, mul_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sq_sqrt (by positivity)]
  linarith only [hprod, hcross]

theorem wide_core {n N e : ℝ} (hn : 2 ≤ n) (hN : 1 ≤ N)
    (he : 0 ≤ e) (hse : n*e ≤ 1/16)
    (h : let H := Real.sqrt (2*n*N)
         let D := (N-1)/H
         (n+1)^2 ≤ (D + 2/3 + 2*e) * (H + (4/3)*n + 1/(2*H))) :
    n+1 ≤ Real.sqrt N + (2*Real.sqrt 2/3)*Real.sqrt (n+1/5) :=
  wide_general (by linarith only [hn]) hN he hse h

theorem wide {n N e : ℝ} (hn : 100 ≤ n) (hN : 1 ≤ N)
    (he : 0 ≤ e) (hse : n*e ≤ 1/16)
    (_hlo : (4/5)*n ≤ Real.sqrt N) (_hhi : Real.sqrt N ≤ n+1)
    (h : let H := Real.sqrt (2*n*N)
         let D := (N-1)/H
         (n+1)^2 ≤ (D + 2/3 + 2*e) * (H + (4/3)*n + 1/(2*H))) :
    n+1 ≤ Real.sqrt N + (2*Real.sqrt 2/3)*Real.sqrt (n+1/5) :=
  wide_general (by linarith only [hn]) hN he hse h

/-- If the additive perturbation is bounded on the H scale, there is no
loss under the final square root. -/
theorem wide_sharp {n N e : ℝ} (hn : 29 ≤ n) (hN : 600 ≤ N)
    (_he : 0 ≤ e) (hse : 2*e*Real.sqrt (2*n*N) ≤ 97/100)
    (h : let H := Real.sqrt (2*n*N)
         let D := (N-1)/H
         (n+1)^2 ≤ (D + 2/3 + 2*e) * (H + (4/3)*n + 1/(2*H))) :
    n+1 ≤ Real.sqrt N + (2*Real.sqrt 2/3)*Real.sqrt n := by
  let H := Real.sqrt (2*n*N)
  let D := (N-1)/H
  change (n+1)^2 ≤ (D+2/3+2*e)*(H+(4/3)*n+1/(2*H)) at h
  change 2*e*H ≤ 97/100 at hse
  have hn' : 0 < n := by linarith only [hn]
  have hN' : 0 < N := by linarith only [hN]
  have hsq : H^2 = 2*n*N := Real.sq_sqrt (by positivity)
  have hN2 : 58*N ≤ H^2 := by
    linarith only [hsq, mul_le_mul_of_nonneg_right hn hN'.le]
  have hH : 100 ≤ H := Real.le_sqrt_of_sq_le (by
    linarith only [hN2, hN, hsq])
  have hpos : 0 < H := by linarith only [hH]
  have hD : D*H = N-1 := div_mul_cancel₀ _ hpos.ne'
  have hL : (D+2*e)*H ≤ N-3/100 := by linarith only [hD, hse]
  have hDH : 2*n*(D+2*e) ≤ H := by
    apply le_of_mul_le_mul_right _ hpos
    rw [mul_assoc]
    linarith only [hsq, hn, mul_le_mul_of_nonneg_left hL hn'.le]
  have htail : (D+2/3+2*e)*(1/(2*H)) ≤ 3/100 := by
    rw [← mul_div_assoc, mul_one]
    apply (div_le_iff₀ (by positivity : 0 < 2*H)).mpr
    apply le_of_mul_le_mul_right _ hpos
    linarith only [hL, hN2, hN, mul_le_mul_of_nonneg_right hH hpos.le]
  have hprod : (n+1)^2 ≤ N + (4/3)*H + (8/9)*n := by
    linarith only [h, hL, hDH, htail]
  apply le_of_sq_le_sq _ (by positivity)
  have hx : H = Real.sqrt 2 * Real.sqrt n * Real.sqrt N := by
    unfold H
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
  rw [hx] at hprod
  rw [add_sq (Real.sqrt N), Real.sq_sqrt hN'.le, mul_pow, div_pow, mul_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sq_sqrt hn'.le]
  linarith only [hprod]

end Sidon
