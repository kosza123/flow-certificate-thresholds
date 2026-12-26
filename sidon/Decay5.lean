module

public import Decay

@[expose] public section

namespace Sidon
noncomputable section

/-- The fifth-power weight is largest at m = 6. -/
theorem dyadic_quintic (m : ℕ) (hm : 3 ≤ m) :
    (↑m + 1 : ℝ)^5 * (1/2:ℝ)^(m-1) ≤ 526 := by
  by_cases hm6 : 6 ≤ m
  · induction m, hm6 using Nat.le_induction with
    | base => norm_num
    | succ m hm6 ih =>
      rw [Nat.succ_sub_one, show (1/2:ℝ)^m = (1/2:ℝ)^(m-1)*(1/2) by
           rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
      push_cast
      have h : (7:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast (show 7 ≤ m+1 by omega)
      have hpow := pow_le_pow_left₀ (by positivity) (show (m:ℝ)+1+1 ≤ 8/7*((m:ℝ)+1) by linarith) 5
      have hstep : ((m:ℝ)+1+1)^5 / 2 ≤ ((m:ℝ)+1)^5 := by
        linarith [show 0 ≤ ((m:ℝ)+1)^5 by positivity]
      have hprev := ih (by omega)
      linarith [mul_le_mul_of_nonneg_right hstep (show 0 ≤ (1/2:ℝ)^(m-1) by positivity)]
  · rcases (show m = 3 ∨ m = 4 ∨ m = 5 by omega) with rfl | rfl | rfl <;> norm_num

theorem dyadic_vanish {n N e : ℝ} (hn : 29 ≤ n)
    (hN : 600 ≤ N) (hs : 289*n^2 ≤ 400*N)
    (he : e ≤ (27/5000)*(1/2:ℝ)^(⌊(N-1) / Real.sqrt (2*n*N)⌋₊ - 1)) :
    2*e*Real.sqrt (2*n*N)+1/(4*n)+1/(3*Real.sqrt (2*n*N)) ≤ 96/n := by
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
  have hnwide : n ≤ 3 * D^2 := by
    unfold D
    rw [div_pow, ← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [hH2]
    linarith [mul_le_mul_of_nonneg_right hs hp.le,
      pow_le_pow_left₀ (by positivity) hL 2, sq_nonneg N]
  have hprod : H * n ≤ (28/5 * 3) * ((m:ℝ)+1)^5 := by
    calc
      _ ≤ (28/5 * D^3) * (3 * D^2) := mul_le_mul hwide hnwide hn0.le (by positivity)
      _ = (28/5 * 3) * D^5 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD.le hDm 5) (by norm_num)
  change e ≤ 27/5000 * (1/2:ℝ)^(m-1) at he
  have heH : 2*e*H*n ≤ 2*(27/5000)*(28/5 * 3)*526 := by
    linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ H*n by positivity),
      mul_le_mul_of_nonneg_right hprod (show 0 ≤ (1/2:ℝ)^(m-1) by positivity),
      dyadic_quintic m hm]
  have h2n : 2*n ≤ H := by
    have hn' : 20*n ≤ N := by nlinarith [mul_le_mul_of_nonneg_right hn hn0.le]
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left hn' hn0.le]
  have ha : 1/(4*n)*n = 1/4 := by field_simp
  have hb : 1/(3*H)*n ≤ 1/6 := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  change 2*e*H+1/(4*n)+1/(3*H) ≤ 96/n
  apply (le_div_iff₀ hn0).mpr
  linarith only [ha,hb,heH]

end
end Sidon
