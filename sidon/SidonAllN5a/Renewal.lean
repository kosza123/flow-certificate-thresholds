/-
Copyright (c) 2026 Aleksei Voskresenskii. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
Adapted for Lean 4.34.1. The interpolation grid now has 13 nodes.
The refined dyadic bound has coefficient 27/5000.
Additional Lean 4.35.0 port for Palomar. See NOTICE.
-/
module

public import SidonAllN5a.RenewalCore
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace SidonAllN5a

open Set Filter MeasureTheory intervalIntegral

/-- For the twelfth-step grid it suffices to square two rational endpoints. -/
theorem exp_one_twelfth_bounds :
    (10869040 / 10000000 : ℝ) ≤ Real.exp (1 / 12) ∧
      Real.exp (1 / 12) ≤ (10869041 / 10000000 : ℝ) := by
  have he : Real.exp (1 / 12) ^ 2 = Real.exp (1 / 6) := by
    rw [sq, ← Real.exp_add]
    congr 1
    norm_num
  have hx := exp_one_sixth_bounds
  constructor
  · apply le_of_sq_le_sq _ (Real.exp_pos _).le
    rw [he]
    exact le_trans (by norm_num) hx.1.le
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [he]
    exact le_trans hx.2.le (by norm_num)

set_option maxHeartbeats 4000000 in
/-- Outward bounds for the three exponential terms, evaluated by rational arithmetic. -/
private theorem bracket13 (j : ℕ) (hj : j ≤ 12) :
    -(21/5000 : ℝ) ≤ (10869040/10000000 : ℝ)^(24+j) -
      (2 + (j:ℝ)/12 - 1) * (10869041/10000000 : ℝ)^(12+j) +
      ((2 + (j:ℝ)/12 - 2)^2 / 2) * (10869040/10000000 : ℝ)^j -
      2*(2 + (j:ℝ)/12) - 2/3 ∧
    (10869041/10000000 : ℝ)^(24+j) -
      (2 + (j:ℝ)/12 - 1) * (10869040/10000000 : ℝ)^(12+j) +
      ((2 + (j:ℝ)/12 - 2)^2 / 2) * (10869041/10000000 : ℝ)^j -
      2*(2 + (j:ℝ)/12) - 2/3 ≤ 21/5000 := by
  interval_cases j <;> norm_num

/-- Thirteen-node certificate on [2,3]. -/
lemma renewalE_thirteen_nodes_le (j : ℕ) (hj : j ≤ 12) :
    |renewalE (2 + (j : ℝ) / 12)| ≤ 21 / 5000 := by
  have hx2 : 2 ≤ 2 + (j : ℝ) / 12 := le_add_of_nonneg_right (by positivity)
  have hx3 : 2 + (j : ℝ) / 12 ≤ 3 := by
    have : (j : ℝ) ≤ 12 := by exact_mod_cast hj
    linarith
  unfold renewalE
  rw [U_eq_on_two_three hx2 hx3]
  set z : ℝ := Real.exp (1 / 12)
  have hz0 : 0 ≤ z := (Real.exp_pos _).le
  have hlo : (10869040/10000000 : ℝ) ≤ z := exp_one_twelfth_bounds.1
  have hhi : z ≤ (10869041/10000000 : ℝ) := exp_one_twelfth_bounds.2
  have h_e1 : Real.exp (2 + (j : ℝ) / 12) = z ^ (24 + j) := by
    unfold z; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h_e2 : Real.exp (2 + (j : ℝ) / 12 - 1) = z ^ (12 + j) := by
    unfold z; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h_e3 : Real.exp (2 + (j : ℝ) / 12 - 2) = z ^ j := by
    unfold z; rw [← Real.exp_nat_mul]; congr 1; ring
  rw [h_e1, h_e2, h_e3, abs_le]
  have h1 : 0 ≤ 2 + (j:ℝ) / 12 - 1 := by linarith
  obtain ⟨hl,hu⟩ := bracket13 j hj
  constructor
  · apply hl.trans
    gcongr
  · apply le_trans _ hu
    gcongr

/-- The interpolation error is at most 1/864. Added to 21/5000 this is below 27/5000. -/
theorem abs_renewalE_le_refined_on_two_three {x : ℝ} (hx2 : 2 ≤ x) (hx3 : x ≤ 3) :
    |renewalE x| ≤ 27 / 5000 := by
  let f : ℝ → ℝ := fun t ↦
    Real.exp t - (t - 1) * Real.exp (t - 1) + ((t - 2) ^ 2 / 2) * Real.exp (t - 2) - 2 * t - 2 / 3
  let f' : ℝ → ℝ := fun t ↦
    Real.exp t - t * Real.exp (t - 1) + ((t - 2) + (t - 2) ^ 2 / 2) * Real.exp (t - 2) - 2
  let f'' : ℝ → ℝ := fun t ↦
    Real.exp t - (t + 1) * Real.exp (t - 1) + (1 + 2 * (t - 2) + (t - 2) ^ 2 / 2) * Real.exp (t - 2)
  have hf_eq : ∀ t ∈ Icc (2 : ℝ) 3, renewalE t = f t := by
    intro t ht
    unfold renewalE f
    rw [U_eq_on_two_three ht.1 ht.2]
  have hf' : ∀ t : ℝ, HasDerivAt f (f' t) t := by
    intro t
    have h1 := Real.hasDerivAt_exp t
    have h2 := ((hasDerivAt_id' t).sub_const 1).fun_mul (((hasDerivAt_id' t).sub_const 1).exp)
    have h3a := (hasDerivAt_const t (1 / 2 : ℝ)).fun_mul (((hasDerivAt_id' t).sub_const 2).fun_pow 2)
    have h3 := h3a.fun_mul (((hasDerivAt_id' t).sub_const 2).exp)
    have h4 := (hasDerivAt_const t (2 : ℝ)).fun_mul (hasDerivAt_id' t)
    have hfun : f = fun z ↦
        Real.exp z - (z - 1) * Real.exp (z - 1) + ((1 / 2 : ℝ) * (z - 2) ^ 2) * Real.exp (z - 2) -
          2 * z - 2 / 3 := by
      ext z; dsimp [f]; ring
    rw [hfun]
    exact ((((h1.fun_sub h2).fun_add h3).fun_sub h4).sub_const (2 / 3 : ℝ)).congr_deriv
      (by dsimp [f']; ring)
  have hf'' : ∀ t : ℝ, HasDerivAt f' (f'' t) t := by
    intro t
    have h1 := Real.hasDerivAt_exp t
    have h2 := (hasDerivAt_id' t).fun_mul (((hasDerivAt_id' t).sub_const 1).exp)
    have h3a := ((hasDerivAt_id' t).sub_const 2).fun_add
      ((hasDerivAt_const t (1 / 2 : ℝ)).fun_mul (((hasDerivAt_id' t).sub_const 2).fun_pow 2))
    have h3 := h3a.fun_mul (((hasDerivAt_id' t).sub_const 2).exp)
    have hfun : f' = fun z ↦
        Real.exp z - z * Real.exp (z - 1) + ((z - 2) + (1 / 2 : ℝ) * (z - 2) ^ 2) * Real.exp (z - 2) - 2 := by
      ext z; dsimp [f']; ring
    rw [hfun]
    exact (((h1.fun_sub h2).fun_add h3).sub_const 2).congr_deriv (by dsimp [f'']; ring)
  have hbnd'' : ∀ t ∈ Icc (2 : ℝ) 3, |f'' t| ≤ 4 / 3 := by
    intro t ht
    have hrel : f'' t = renewalE t - 2 * renewalE (t - 1) + renewalE (t - 2) := by
      unfold renewalE f''
      rw [U_eq_on_two_three ht.1 ht.2,
        U_eq_on_one_two (by linarith [ht.1]) (by linarith [ht.2]),
        U_eq_on_zero_one (by linarith [ht.1]) (by linarith [ht.2])]
      have hexp_sub : Real.exp (t - 1 - 1) = Real.exp (t - 2) := by congr 1; ring
      rw [hexp_sub]
      ring
    rw [hrel]
    have hb0 := abs_renewalE_le_one_third (x := t) (by linarith [ht.1])
    have hb1 := abs_renewalE_le_one_third (x := t - 1) (by linarith [ht.1])
    have hb2 := abs_renewalE_le_one_third (x := t - 2) (by linarith [ht.1])
    calc
      |renewalE t - 2 * renewalE (t - 1) + renewalE (t - 2)|
          ≤ |renewalE t - 2 * renewalE (t - 1)| + |renewalE (t - 2)| := abs_add_le _ _
      _ ≤ |renewalE t| + |2 * renewalE (t - 1)| + |renewalE (t - 2)| := by
            gcongr; exact abs_sub _ _
      _ = |renewalE t| + 2 * |renewalE (t - 1)| + |renewalE (t - 2)| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 4 / 3 := by linarith
  -- Pick grid index `j = min ⌊12 * (x - 2)⌋₊ 11 ∈ {0, …, 11}` so `x ∈ [2 + j/12, 2 + (j+1)/12]`
  let j : ℕ := min ⌊12 * (x - 2)⌋₊ 11
  have hj11 : j ≤ 11 := Nat.min_le_right _ 11
  set a : ℝ := 2 + (j : ℝ) / 12
  set b : ℝ := 2 + ((j + 1 : ℕ) : ℝ) / 12
  have hx_ab : x ∈ Icc a b := by
    dsimp [a, b, j]
    rcases le_or_gt ⌊12 * (x - 2)⌋₊ 11 with hfl | hfl
    · rw [Nat.min_eq_left hfl]
      have h1 : (⌊12 * (x - 2)⌋₊ : ℝ) ≤ 12 * (x - 2) := Nat.floor_le (by linarith)
      have h2 : 12 * (x - 2) < (⌊12 * (x - 2)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      push_cast
      constructor <;> linarith
    · rw [Nat.min_eq_right hfl.le]
      have hge12 : (12 : ℝ) ≤ 12 * (x - 2) := by
        have h12le : 12 ≤ ⌊12 * (x - 2)⌋₊ := by omega
        exact le_trans (by exact_mod_cast h12le) (Nat.floor_le (by linarith))
      push_cast
      constructor <;> linarith
  have ha2 : 2 ≤ a := by
    dsimp [a]
    have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hb3 : b ≤ 3 := by
    dsimp [b]
    have : ((j + 1 : ℕ) : ℝ) ≤ 12 := by exact_mod_cast (by omega : j + 1 ≤ 12)
    linarith
  have hab : a < b := by dsimp [a, b]; push_cast; linarith
  rw [hf_eq x ⟨hx2, hx3⟩]
  have hinterp := linear_interp_bound_of_second_deriv hab (by norm_num : (0 : ℝ) ≤ 4 / 3)
    (fun t _ ↦ hf' t) (fun t _ ↦ hf'' t)
    ((by fun_prop : Continuous f'').continuousOn)
    (fun t ht ↦ hbnd'' t ⟨le_trans ha2 ht.1, le_trans ht.2 hb3⟩) hx_ab
  have hfa : |f a| ≤ 21 / 5000 := by
    rw [← hf_eq a ⟨ha2, le_trans hab.le hb3⟩]
    exact renewalE_thirteen_nodes_le j (by omega)
  have hfb : |f b| ≤ 21 / 5000 := by
    rw [← hf_eq b ⟨le_trans ha2 hab.le, hb3⟩]
    exact renewalE_thirteen_nodes_le (j + 1) (by omega)
  have hmax : max |f a| |f b| ≤ 21 / 5000 := max_le hfa hfb
  have hlen : b - a = 1 / 12 := by dsimp [a, b]; push_cast; ring
  rw [hlen] at hinterp
  linarith

/-- Refined dyadic remainder decay (`Astra eq. (6)`): for every `D ≥ 1`,
`|renewalE (D + 1)| ≤ (27 / 5000) * (1 / 2) ^ (⌊D⌋₊ - 1)`. -/
theorem abs_renewalE_le_dyadic (D : ℝ) (hD : 1 ≤ D) :
    |renewalE (D + 1)| ≤ (27 / 5000) * (1 / 2 : ℝ) ^ (⌊D⌋₊ - 1) := by
  suffices h_ind : ∀ k : ℕ, ∀ y ∈ Icc (2 + (k : ℝ)) (3 + (k : ℝ)),
      |renewalE y| ≤ (27 / 5000) * (1 / 2 : ℝ) ^ k by
    have hm1 : 1 ≤ ⌊D⌋₊ := (Nat.one_le_floor_iff D).mpr hD
    let k : ℕ := ⌊D⌋₊ - 1
    have hk_eq : ⌊D⌋₊ = k + 1 := by omega
    have hy_lo : 2 + (k : ℝ) ≤ D + 1 := by
      have : (⌊D⌋₊ : ℝ) ≤ D := Nat.floor_le (by linarith)
      rw [hk_eq] at this; push_cast at this; linarith
    have hy_hi : D + 1 ≤ 3 + (k : ℝ) := by
      have : D < (⌊D⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one D
      rw [hk_eq] at this; push_cast at this; linarith
    exact h_ind k (D + 1) ⟨hy_lo, hy_hi⟩
  intro k
  induction k with
  | zero =>
    intro y hy
    simp only [Nat.cast_zero, add_zero, pow_zero, mul_one] at hy ⊢
    exact abs_renewalE_le_refined_on_two_three hy.1 hy.2
  | succ j ih =>
    intro y hy
    push_cast at hy
    have ha_3j : (1 : ℝ) ≤ 3 + (j : ℝ) := by
      have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    have hstep := renewalE_sup_contraction (a := 3 + (j : ℝ))
      (M := (27 / 5000) * (1 / 2 : ℝ) ^ j)
      ha_3j (by positivity)
      (fun s hs ↦ ih s ⟨by linarith [hs.1], hs.2⟩) y
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [pow_succ]
    linarith

end SidonAllN5a
