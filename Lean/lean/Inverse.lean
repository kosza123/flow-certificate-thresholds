module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Inverse cardinality estimates by completing the square in √(k−1).
All numerical comparisons here are rational inequalities.
-/
public section

namespace Sidon

private theorem inverse_aux {k c N : ℝ} (hk : 1 ≤ k) (hc : 0 < c)
    (hs : k - c * Real.sqrt (k - 1) ≤ Real.sqrt N) :
    k ≤ Real.sqrt N + c * Real.sqrt (Real.sqrt N - 1 + c^2/4) + c^2/2 := by
  have he : (Real.sqrt (k-1) - c/2)^2 ≤ Real.sqrt N - 1 + c^2/4 := by
    linarith only [hs, Real.sq_sqrt (sub_nonneg.mpr hk)]
  have hp := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le he) hc.le
  linarith only [hs, hp]

theorem inverse_bound {k c N : ℝ} (hk : 1 ≤ k) (hc : 0 < c)
    (hs : (k - c * Real.sqrt (k - 1))^2 ≤ N) :
    k ≤ Real.sqrt N + c * Real.sqrt (Real.sqrt N - 1 + c^2/4) + c^2/2 :=
  inverse_aux hk hc (Real.le_sqrt_of_sq_le hs)

/-- Comparison on the interval 1 ≤ t² ≤ 350. The tangent line for the square
root at t² gives 2t√(t²−d) ≤ 2t²−d, where d = 1−c²/4. -/
private theorem correction {t : ℝ} (ht : 0 < t) (ht1 : 1 ≤ t^2) (htU : t^2 ≤ 350) :
    t^2 + (94367/100000) * Real.sqrt (t^2 - 1 + (94367/100000)^2/4)
      + (94367/100000)^2/2 ≤
    t^2 + (2*Real.sqrt 2/3)*t + 4/9 - (1/20)/t := by
  let y := Real.sqrt (t^2 - 1 + (94367/100000)^2/4)
  have hy : y^2 = t^2 - 1 + (94367/100000)^2/4 :=
    Real.sq_sqrt (by linarith only [ht1])
  have hty : t*y ≤ t^2 - (1 - (94367/100000)^2/4)/2 := by
    linarith only [sq_nonneg (t-y), hy]
  have h19 : t ≤ 19 := by nlinarith only [htU]
  have hroot : 2828427 / 2000000 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hfactor := mul_le_mul_of_nonneg_right hroot (sq_nonneg t)
  apply le_sub_comm.mpr
  apply (div_le_iff₀ ht).mpr
  change 1/20 ≤ (t^2 + (2*Real.sqrt 2/3)*t + 4/9 -
    (t^2 + (94367/100000)*y + (94367/100000)^2/2))*t
  linarith only [hty, hfactor, htU, h19]

theorem inverse_improved {k c N : ℝ} (hk : 1 ≤ k) (hc : c ≤ 94367/100000)
    (hN : 1 ≤ N) (hU : N ≤ 122500) (hs : (k - c * Real.sqrt (k - 1))^2 ≤ N) :
    k ≤ Real.sqrt N + (2*Real.sqrt 2/3)*Real.sqrt (Real.sqrt N) + 4/9 -
      (1/20)/Real.sqrt (Real.sqrt N) := by
  have hk' : k - (94367/100000)*Real.sqrt (k-1) ≤ Real.sqrt N :=
    le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)) _)
      (Real.le_sqrt_of_sq_le hs)
  apply le_trans (inverse_aux hk (by norm_num) hk')
  have hlow : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr hN
  have hupp : Real.sqrt N ≤ 350 := (Real.sqrt_le_left (by norm_num)).mpr (by
    linarith only [hU])
  have hsq := Real.sq_sqrt (Real.sqrt_nonneg N)
  have hp : 0 < Real.sqrt (Real.sqrt N) := Real.sqrt_pos.mpr (by linarith only [hlow])
  have hc' := correction hp (by rw [hsq]; exact hlow) (by rw [hsq]; exact hupp)
  rw [hsq] at hc'
  exact hc'

end Sidon
