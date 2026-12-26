import Endgame
import SidonAllN5a.SidonMain

/-!
A finite all-length refinement of the displayed upper bound for Sidon sets.
The proof of the renewal estimate builds on A. Voskresenskii, see NOTICE.
-/

open Finset
noncomputable section
namespace Sidon

theorem sharp_sqrt (N : ℕ) (A : Finset ℕ)
    (hS : IsSidon (A : Set ℕ)) (hA : A ⊆ Icc 1 N) :
    (A.card:ℝ) ≤ Real.sqrt N + (2*Real.sqrt 2/3)*Real.sqrt ((A.card:ℝ)-1) := by
  by_cases hk : A.card ≤ 29
  · exact small_closed N A hS hA hk
  have hk30 : 30 ≤ A.card := by omega
  exact finish (by exact_mod_cast hk30) (short_density N A hS hA hk30)
    (SidonAllN5a.AV26_raw N A hS hA (by omega))

theorem all_lengths (N : ℕ) :
    (Erdos30.h N:ℝ) ≤ Real.sqrt N + 4/9 +
      (2*Real.sqrt 2/3)*Real.sqrt (Real.sqrt N - 7/9) := by
  exact close_sup N (fun A hs ha => close_card (sharp_sqrt N A hs ha))

/-- The gap in the right hand sides, without rounding to integers. -/
theorem gain (N : ℕ) (hN : 1 ≤ N) :
    U N + (7*Real.sqrt 2/27)/Real.sqrt (Real.sqrt N) ≤
      Real.sqrt N + (2*Real.sqrt 2/3)*Real.sqrt (Real.sqrt N) + 4/9 := by
  let t := Real.sqrt (Real.sqrt N)
  let s := Real.sqrt (Real.sqrt N-7/9)
  have hn : (1:ℝ) ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by rw [one_pow]; exact_mod_cast hN)
  have ht : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have ht2 : t^2 = Real.sqrt N := Real.sq_sqrt (by linarith)
  have hs2 : s^2 = Real.sqrt N-7/9 := Real.sq_sqrt (by linarith)
  have hh : 7/9 ≤ 2*(t-s)*t := by linarith [sq_nonneg (t-s)]
  have he : (7*Real.sqrt 2/27)/t ≤ aStar*(t-s) := by
    apply (div_le_iff₀ ht).mpr
    unfold aStar
    linarith only [mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg 2)]
  change Real.sqrt N + 4/9 + aStar*s + _ ≤ Real.sqrt N + aStar*t + 4/9
  change Real.sqrt N + 4/9 + aStar*s + (7*Real.sqrt 2/27)/t ≤ _
  linarith only [he]

theorem corrected (N : ℕ) (hN : 1 ≤ N) :
    (Erdos30.h N:ℝ) ≤ Real.sqrt N + (2*Real.sqrt 2/3)*Real.sqrt (Real.sqrt N) + 4/9 -
      (7*Real.sqrt 2/27)/Real.sqrt (Real.sqrt N) :=
  (show (Erdos30.h N:ℝ) ≤ U N from all_lengths N).trans (le_sub_iff_add_le.mpr (gain N hN))

end Sidon

#print axioms Sidon.sharp_sqrt
#print axioms Sidon.all_lengths
#print axioms Sidon.strict_gain
#print axioms Sidon.corrected
