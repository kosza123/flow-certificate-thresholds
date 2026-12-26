import Diameter

namespace Sidon
open Finset

/-- The earlier displayed all-N bound allows cardinality 1000 already at 941267. -/
theorem numerical_old :
    (1000:ℝ) ≤ Real.sqrt 941267 + (2*Real.sqrt 2/3)*Real.sqrt (Real.sqrt 941267) + 4/9 := by
  have hx : (970189156:ℝ)/1000000 ≤ Real.sqrt 941267 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hy : (31147859:ℝ)/1000000 ≤ Real.sqrt (Real.sqrt 941267) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hz : (14142135:ℝ)/10000000 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith only [hx, mul_le_mul hz hy (by norm_num) (Real.sqrt_nonneg 2)]

/-- The improved diameter bound requires at least 941291 positions. -/
theorem numerical_new (A : Finset ℕ) (hS : IsSidon (A : Set ℕ)) (N : ℕ)
    (hA : A ⊆ Icc 1 N) (hk : A.card = 1000) : 941291 ≤ N := by
  have hc := shorter hS hA (by omega)
  rw [hk] at hc
  norm_num only [Nat.cast_ofNat, show (1000:ℝ)-1 = 999 by norm_num] at hc
  have hroot : aStar * Real.sqrt 999 ≤ (29799329 : ℝ)/1000000 := by
    have hs : (aStar * Real.sqrt 999)^2 = 888 := by
      rw [mul_pow, a_bounds.2.2, Real.sq_sqrt (by norm_num)]
      norm_num
    by_contra! h
    nlinarith
  by_contra! h
  have ht : (N:ℝ) ≤ 941290 := by exact_mod_cast (show N ≤ 941290 by omega)
  have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000 - 29799329 / 1000000)
    (sub_le_sub_left hroot 1000) 2
  linarith only [hb,ht,hc]

end Sidon
#print axioms Sidon.numerical_old
#print axioms Sidon.numerical_new
