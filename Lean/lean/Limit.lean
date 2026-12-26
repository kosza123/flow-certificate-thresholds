module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# From integer mesh bounds to the optimized real scale

First obtain the estimate at ratios NL/M. These are dense in the positive
reals for each fixed positive N. Optimization subsequently uses a test scale
with strict slack at every cardinality k ≥ 30.
-/

public section

namespace Sidon

/-- Approximate a positive scale from above, by a ratio with the required numerator. -/
theorem scale_approx {N : ℕ} (hN : 0 < N) (R δ : ℝ) (hR : 0 < R) (hδ : 0 < δ) :
    ∃ (L M : ℕ), 0 < L ∧ 0 < M ∧ dist ((N : ℝ)*L/M) R < δ := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨M, hM⟩ := exists_nat_gt ((N : ℝ) / δ)
  have hm : (0 : ℝ) < M := lt_trans (div_pos hn hδ) hM
  let z := R * M / N
  let L := ⌊z⌋₊ + 1
  have hz : 0 ≤ z := (div_pos (mul_pos hR hm) hn).le
  have hL : (L : ℝ) = (⌊z⌋₊ : ℝ) + 1 := by simp [L]
  have low : R < N * (L : ℝ) / M := by
    apply (lt_div_iff₀ hm).mpr
    rw [mul_comm (N : ℝ), ← div_lt_iff₀ hn, hL]
    exact Nat.lt_floor_add_one z
  have high : N * (L : ℝ) / M < R + δ := by
    apply (div_lt_iff₀ hm).mpr
    have hu := (le_div_iff₀ hn).mp (show (⌊z⌋₊ : ℝ) ≤ R * M / N from Nat.floor_le hz)
    have hv := (div_lt_iff₀ hδ).mp hM
    rw [hL]
    linarith
  refine ⟨L, M, Nat.succ_pos _, by exact_mod_cast hm, ?_⟩
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr low)]
  linarith

/-- Real-scale diameter inequality, with the longer of the required table widths. -/
theorem passage {N D : ℕ} (hN : 0 < N) (k A B : ℝ)
    (hd : ∀ L M S : ℕ, 0 < L → 0 < M → 2*N*L ≤ S → (D+1)*M ≤ S →
      (k*(M:ℝ))^2 ≤ ((M:ℝ)+(k-1)*(M:ℝ)^2*B/((N:ℝ)*L))*((S:ℝ)+A*((N:ℝ)*L)))
    (R : ℝ) (hR : 0 < R) :
    k^2 ≤ (1+(k-1)*B/R)*(max ((D:ℝ)+1) (2*R)+A*R) := by
  let F := fun r : ℝ => (1+(k-1)*B/r)*(max ((D:ℝ)+1) (2*r)+A*r)
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have dense : ∀ L M : ℕ, 0 < L → 0 < M → k^2 ≤ F ((N:ℝ)*L/M) := by
    intro L M hL hM
    have hm : (0 : ℝ) < M := by exact_mod_cast hM
    have hl : (0 : ℝ) < L := by exact_mod_cast hL
    let S := max ((D+1)*M) (2*N*L)
    have hs : (S : ℝ) = max ((D:ℝ)+1) (2*((N:ℝ)*L/M)) * M := by
      unfold S
      rw [Nat.cast_max, max_mul_of_nonneg _ _ hm.le]
      push_cast
      congr 1
      field_simp
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hm)).mp
    calc
      k^2 * (M:ℝ)^2 = (k*(M:ℝ))^2 := (mul_pow _ _ _).symm
      _ ≤ ((M:ℝ)+(k-1)*(M:ℝ)^2*B/((N:ℝ)*L))*((S:ℝ)+A*((N:ℝ)*L)) :=
        hd L M S hL hM (le_max_right _ _) (le_max_left _ _)
      _ = F ((N:ℝ)*L/M) * (M:ℝ)^2 := by
        rw [hs]
        unfold F
        field_simp
  have hmax : Continuous (fun r : ℝ => max ((D:ℝ)+1) (2*r)) :=
    continuous_const.max (continuous_const.mul continuous_id)
  have hF : ContinuousAt F R :=
    (continuousAt_const.add (continuousAt_const.div continuousAt_id hR.ne')).mul
      (hmax.continuousAt.add (continuousAt_const.mul continuousAt_id))
  apply le_of_not_gt
  intro h
  obtain ⟨δ, hδ, he⟩ := Metric.eventually_nhds_iff.mp
    (hF.tendsto.eventually_lt_const (show F R < k^2 from h))
  obtain ⟨L,M,hL,hM,he'⟩ := scale_approx hN R δ hR hδ
  exact (not_lt_of_ge (dense L M hL hM)) (he he')

/-- Optimize using a certified simultaneous upper bound for two scaled energies. -/
theorem optimize {D : ℕ} (k A B c r : ℝ) (hk : 30 ≤ k) (hc : 0 < c)
    (hr : 0 < r) (hcr : c+2*r ≤ 557/100) (hA : A*r ≤ c)
    (hB : B ≤ c*r) (hB0 : 0 ≤ B)
    (hd : ∀ R : ℝ, 0 < R →
      k^2 ≤ (1+(k-1)*B/R)*(max ((D:ℝ)+1) (2*R)+A*R)) :
    (k-c*Real.sqrt (k-1))^2 ≤ (D:ℝ)+1 := by
  let h := Real.sqrt (k-1)
  have hk' : 0 < k-1 := by linarith
  have hh : 0 < h := Real.sqrt_pos.mpr hk'
  have he : h^2 = k-1 := Real.sq_sqrt hk'.le
  have hgap : 557/100*h < k := by
    have hprod := mul_nonneg (sub_nonneg.mpr hk)
      (show 0 ≤ k - 10249/10000 by linarith)
    have hsq : (557/100*h)^2 < k^2 := by linarith
    by_contra! hbad
    have := mul_self_le_mul_self (show 0 ≤ k by linarith) hbad
    nlinarith
  let w := k-c*h
  have hw : 2*r*h < w := by
    unfold w
    linarith [mul_le_mul_of_nonneg_right hcr hh.le]
  have hw0 : 0 < w := lt_trans (by positivity) hw
  let R := r*h*w
  have hR : 0 < R := by unfold R; positivity
  have hwidth : 2*R < w^2 := by
    unfold R
    linarith [mul_lt_mul_of_pos_right hw hw0]
  have henergy : A*R ≤ c*h*w := by
    unfold R
    linarith [mul_le_mul_of_nonneg_right hA (mul_pos hh hw0).le]
  have hfrac : (k-1)*B/R ≤ c*h/w := by
    apply (div_le_div_iff₀ hR hw0).mpr
    unfold R
    rw [← he]
    linarith [mul_le_mul_of_nonneg_left hB (mul_pos (sq_pos_of_pos hh) hw0).le]
  have hleft : 0 < 1+(k-1)*B/R := by positivity
  have hsum : 0 ≤ w^2+c*h*w := by positivity
  apply le_of_not_gt
  intro hbad
  have hsmall : max ((D:ℝ)+1) (2*R) < w^2 := max_lt hbad hwidth
  apply (not_lt_of_ge (hd R hR))
  calc
    _ < (1+(k-1)*B/R) * (w^2+c*h*w) :=
      mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le hsmall henergy) hleft
    _ ≤ (1+c*h/w) * (w^2+c*h*w) :=
      mul_le_mul_of_nonneg_right (by linarith) hsum
    _ = k^2 := by
      have hh' : k = w+c*h := by unfold w; ring
      rw [hh']
      field_simp

end Sidon
