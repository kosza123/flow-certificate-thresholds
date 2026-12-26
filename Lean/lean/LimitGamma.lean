module

public import Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Multiplicity-parameter version of the optimized real scale

The hypotheses allow any real multiplicity g in [1, k). Here the
chosen scale is r sqrt(k-g) (k-c sqrt(k-g)) / g.
-/

public section
namespace Sidon

/-- Real-scale diameter inequality, with the longer of the required table widths. -/
theorem passageGamma {N D : ℕ} (hN : 0 < N) (k g A B : ℝ)
    (hd : ∀ L M S : ℕ, 0 < L → 0 < M → 2*N*L ≤ S → (D+1)*M ≤ S →
      (k*(M:ℝ))^2 ≤ (g*(M:ℝ)+(k-g)*(M:ℝ)^2*B/((N:ℝ)*L))*((S:ℝ)+A*((N:ℝ)*L)))
    (R : ℝ) (hR : 0 < R) :
    k^2 ≤ (g+(k-g)*B/R)*(max ((D:ℝ)+1) (2*R)+A*R) := by
  let F := fun r : ℝ => (g+(k-g)*B/r)*(max ((D:ℝ)+1) (2*r)+A*r)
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
      _ ≤ (g*(M:ℝ)+(k-g)*(M:ℝ)^2*B/((N:ℝ)*L))*((S:ℝ)+A*((N:ℝ)*L)) :=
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
theorem optimizeGamma {D : ℕ} (k g A B c r : ℝ) (hk : 30 ≤ k) (hg : 1 ≤ g) (hgk : g < k)
    (hc : 0 < c)
    (hr : 0 < r) (hcr : c+2*r ≤ 557/100) (hA : A*r ≤ c)
    (hB : B ≤ c*r) (hB0 : 0 ≤ B)
    (hd : ∀ R : ℝ, 0 < R →
      k^2 ≤ (g+(k-g)*B/R)*(max ((D:ℝ)+1) (2*R)+A*R)) :
    (k-c*Real.sqrt (k-g))^2 ≤ g*((D:ℝ)+1) := by
  have hg0 : 0 < g := by linarith
  let h := Real.sqrt (k-g)
  have hk' : 0 < k-g := sub_pos.mpr hgk
  have hh : 0 < h := Real.sqrt_pos.mpr hk'
  have he : h^2 = k-g := Real.sq_sqrt hk'.le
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
  let R := r*h*w/g
  have hR : 0 < R := by unfold R; positivity
  have hwidth : 2*R < w^2/g := by
    unfold R
    rw [← mul_div_assoc]
    apply (div_lt_div_iff_of_pos_right hg0).mpr
    linarith [mul_lt_mul_of_pos_right hw hw0]
  have henergy : A*R ≤ c*h*w/g := by
    unfold R
    rw [← mul_div_assoc]
    apply (div_le_div_iff_of_pos_right hg0).mpr
    linarith [mul_le_mul_of_nonneg_right hA (mul_pos hh hw0).le]
  have hfrac : (k-g)*B/R ≤ c*h*g/w := by
    apply (div_le_div_iff₀ hR hw0).mpr
    unfold R
    rw [← he]
    have heq : c*h*g*(r*h*w/g) = c*h*(r*h*w) := by field_simp
    rw [heq]
    linarith [mul_le_mul_of_nonneg_left hB (mul_pos (sq_pos_of_pos hh) hw0).le]
  have hleft : 0 < g+(k-g)*B/R := by positivity
  have hsum : 0 ≤ w^2/g+c*h*w/g := by positivity
  apply le_of_not_gt
  intro hbad
  have hsmall : max ((D:ℝ)+1) (2*R) < w^2/g :=
    max_lt ((lt_div_iff₀ hg0).mpr (by rw [mul_comm]; exact hbad)) hwidth
  apply (not_lt_of_ge (hd R hR))
  calc
    _ < (g+(k-g)*B/R) * (w^2/g+c*h*w/g) :=
      mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le hsmall henergy) hleft
    _ ≤ (g+c*h*g/w) * (w^2/g+c*h*w/g) :=
      mul_le_mul_of_nonneg_right (by linarith) hsum
    _ = k^2 := by
      have hh' : k = w+c*h := by unfold w; ring
      rw [hh']
      field_simp

end Sidon
