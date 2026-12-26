import Parameters
import M256
import Continuous
open Sidon Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace ClassicalWT
open M256

theorem finite_coeff :
    2 * Real.sqrt (d.A*d.B) < (1889479980 : ℝ)/1000000000 :=
  valid.coeff_lt (cn:=1889479980) (cd:=1000000000) (by decide) (by decide) coeff_bound

theorem finite_cutoff :
    4 * (1 + Real.sqrt (d.B/d.A))^2 < (30 : ℝ) :=
  valid.cutoff_lt (rn:=1738612) (rd:=1000000) (m := 30) (by decide) (by decide) ratio_bound cutoff_bound

theorem continuous (s : ℝ) (hs : 0 ≤ s) (hu : s ≤ 2*(d.n:ℝ)) :
    1 ≤ ∑ i ∈ range d.k, d.P i * ∫ z : ℝ,
      WT.w d.n (d.X i) z * WT.t d.n (d.Y i) (s-z) :=
  WT.conv_ge_one valid.npos _ _ _ valid.crossReal s hs hu

#print axioms finite_coeff
#print axioms finite_cutoff
#print axioms continuous
end ClassicalWT
