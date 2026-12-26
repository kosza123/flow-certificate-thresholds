import Limit
import Mathlib.Algebra.Order.Floor.Ring

namespace Sidon
noncomputable section

/-- A cubic envelope deduced from a dyadic envelope. -/
theorem dyadic_cubic (m : ℕ) (hm : 3 ≤ m) :
    (↑m + 1 : ℝ)^3 * (1/2:ℝ)^(m-1) ≤ 16 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [Nat.succ_sub_one, show (1/2:ℝ)^m = (1/2:ℝ)^(m-1)*(1/2) by
           rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    push_cast
    have h : (4:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast (show 4 ≤ m+1 by omega)
    have hpow := pow_le_pow_left₀ (by positivity) (show (m:ℝ)+1+1 ≤ 5/4*((m:ℝ)+1) by linarith) 3
    have hstep : ((m:ℝ)+1+1)^3 / 2 ≤ ((m:ℝ)+1)^3 := by
      linarith [show 0 ≤ ((m:ℝ)+1)^3 by positivity]
    linarith [mul_le_mul_of_nonneg_right hstep (show 0 ≤ (1/2:ℝ)^(m-1) by positivity)]

theorem density_floor {n N : ℝ} (hn : 29 ≤ n)
    (hx : n+1 - (94367/100000)*Real.sqrt n ≤ Real.sqrt N) :
    600 ≤ N ∧ 289*n^2 ≤ 400*N := by
  have hn0 : 0 ≤ n := by linarith
  have hs := Real.sq_sqrt hn0
  have h5 : 5 ≤ Real.sqrt n := by
    exact Real.le_sqrt_of_sq_le (by linarith)
  have ha : 17/20*n ≤ Real.sqrt N := by
    linarith [sq_nonneg (Real.sqrt n - 5)]
  have hp : (17/20*n)^2 ≤ N := (Real.le_sqrt (by linarith)
    (by by_contra! h; rw [Real.sqrt_eq_zero_of_nonpos h.le] at ha; linarith)).mp ha
  constructor <;> nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 29) hn]

theorem dyadic_absorb {n N e : ℝ} (hn : 29 ≤ n)
    (hN : 600 ≤ N) (hs : 289*n^2 ≤ 400*N)
    (he : e ≤ (27/5000)*(1/2:ℝ)^(⌊(N-1) / Real.sqrt (2*n*N)⌋₊ - 1)) :
    2*e*Real.sqrt (2*n*N) ≤ 97/100 := by
  let H := Real.sqrt (2*n*N)
  let D := (N-1)/H
  have hn0 : 0 < n := by linarith
  have hp : 0 < N := by linarith
  have hH : 0 < H := by unfold H; positivity
  have hH2 : H^2 = 2*n*N := Real.sq_sqrt (by positivity)
  have hN1 : 0 < N-1 := by linarith
  have hD : 0 < D := div_pos hN1 hH
  have hL : 599/600*N ≤ N-1 := by linarith
  have hH3 : 3 ≤ D := by
    apply (le_div_iff₀ hH).mpr
    have hsq := pow_le_pow_left₀ (by positivity) hL 2
    have hn' : 20*n ≤ N := by nlinarith [mul_le_mul_of_nonneg_right hn hn0.le]
    have hm := mul_le_mul_of_nonneg_right hn' hp.le
    have hx : (3*H)^2 ≤ (N-1)^2 := by linarith [show 0 ≤ N^2 by positivity]
    by_contra! h
    nlinarith
  have hwide : H ≤ (28/5) * D^3 := by
    unfold D
    rw [div_pow, ← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    have h4 : H*H^3 = 4*n^2*N^2 := by calc
      _ = (H^2)^2 := by ring
      _ = _ := by rw [hH2]; ring
    rw [h4]
    linarith [mul_le_mul_of_nonneg_right hs (sq_nonneg N),
      pow_le_pow_left₀ (by positivity) hL 3, show 0 ≤ N^3 by positivity]
  let m := ⌊D⌋₊
  have hm : 3 ≤ m := (Nat.le_floor hH3)
  have hDm : D ≤ (m:ℝ)+1 := (Nat.lt_floor_add_one D).le
  have hdecay : H * (1/2:ℝ)^(m-1) ≤ 28/5 * 16 := by
    have hh := hwide.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD.le hDm 3)
      (by norm_num))
    linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ (1/2:ℝ)^(m-1) by positivity),
      dyadic_cubic m hm]
  change e ≤ 27/5000 * (1/2:ℝ)^(m-1) at he
  change 2*e*H ≤ _
  linarith [mul_le_mul_of_nonneg_left he hH.le]
end
end Sidon
