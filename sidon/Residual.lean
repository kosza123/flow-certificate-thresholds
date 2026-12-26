module

public import AlgebraLarge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Preserve the deficit in the product inequality, including after moving
the main correction term to the left of the inequality.
-/
public section

namespace Sidon

private theorem expand_product {n N e H D : ℝ} (hn : 0 < n) (hH : 0 < H)
    (hs : H^2 = 2*n*N) (hd : D*H = N-1) (he : 2*e*H ≤ 1) :
    (D+2/3+2*e)*(H+(4/3)*n+1/(2*H)) ≤
      N + (4/3)*H + (8/9)*n - (1-2*e*H)*(1+(4/3)*n/H) + 1/(4*n)+1/(3*H) := by
  have hD : (D+2*e)*H = N-(1-2*e*H) := by linarith only [hd]
  have hDH : 2*n*(D+2*e) ≤ H := by
    apply le_of_mul_le_mul_right _ hH
    rw [mul_assoc, hD]
    linarith only [hs, mul_le_mul_of_nonneg_left he hn.le]
  have mid : (D+2*e)*((4/3)*n) = (2/3)*H-(1-2*e*H)*((4/3)*n/H) := by
    apply mul_right_cancel₀ hH.ne'
    rw [sub_mul, mul_assoc (1-2*e*H), div_mul_cancel₀ _ hH.ne']
    linarith only [hs, congrArg (fun z => z*n) hD]
  have tail : (D+2/3+2*e)*(1/(2*H)) ≤ 1/(4*n)+1/(3*H) := by
    field_simp
    linarith only [hDH]
  linarith only [tail, mid, hD]

/-- Product expansion before the correction moves to the left. -/
theorem residual_product {n N e : ℝ} (hn : 29 ≤ n) (hN : 600 ≤ N)
    (hse : 2*e*Real.sqrt (2*n*N) ≤ 97/100)
    (h : let H := Real.sqrt (2*n*N)
         let D := (N-1)/H
         (n+1)^2 ≤ (D + 2/3 + 2*e) * (H + (4/3)*n + 1/(2*H))) :
    let H := Real.sqrt (2*n*N)
    (n+1)^2 ≤ (Real.sqrt N + (2*Real.sqrt 2/3)*Real.sqrt n)^2 -
      (1-2*e*H)*(1+(4/3)*n/H) + 1/(4*n)+1/(3*H) := by
  let H := Real.sqrt (2*n*N)
  have hn' : 0 < n := by linarith only [hn]
  have hN' : 0 < N := by linarith only [hN]
  have hp : 0 < H := by unfold H; positivity
  have hsq : H^2 = 2*n*N := Real.sq_sqrt (by positivity)
  have hex : N+(4/3)*H+(8/9)*n = (Real.sqrt N + (2*Real.sqrt 2/3)*Real.sqrt n)^2 := by
    unfold H
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      add_sq (Real.sqrt N), Real.sq_sqrt hN'.le, mul_pow, div_pow, mul_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sq_sqrt hn'.le]
    ring
  have he : 2*e*H ≤ 1 := hse.trans (by norm_num)
  have hbound := expand_product hn' hp hsq (div_mul_cancel₀ (N-1) hp.ne') he
  rw [hex] at hbound
  exact le_trans h hbound

/-- Under failure of the desired inequality the gap y = x−(k−z)
is at most 1/x. Its square is covered by the tail t. -/
private theorem move_deficit {x z k r t b : ℝ} (hx : 0 < x)
    (hb : 0 ≤ b) (hbx : b*x = z) (hlo : 0 ≤ k-z) (hhi : k-z ≤ x)
    (hr : r ≤ 1) (ht : 1 ≤ t*x^2)
    (h : k^2 ≤ (x+z)^2 - r*(1+b) + t) : (k-z)^2 ≤ x^2-r+t := by
  let y := x-(k-z)
  have hy : 0 ≤ y := sub_nonneg.mpr hhi
  have htx : 0 ≤ t := by
    by_contra ht'
    have hneg := mul_neg_of_neg_of_pos (lt_of_not_ge ht') (sq_pos_of_pos hx)
    linarith only [ht, hneg]
  by_contra! hfail
  have hgap : y*(2*x-y) < r-t := by
    unfold y
    linarith only [hfail]
  have hyx : y*x ≤ 1 := by
    have hu : x ≤ 2*x-y := by unfold y; linarith only [hlo]
    linarith only [hgap, hr, htx, mul_le_mul_of_nonneg_left hu hy]
  have hy2 : y^2 ≤ t := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hx)
    rw [← mul_pow]
    exact le_trans (by simpa using pow_le_pow_left₀ (mul_nonneg hy hx.le) hyx 2) ht
  have hxy : 2*y*x ≤ r := by linarith only [hy2, hgap]
  have hcross : 2*y*z ≤ r*b := by
    rw [← hbx]
    linarith only [mul_le_mul_of_nonneg_right hxy hb]
  unfold y at hcross
  linarith only [hcross, h, hfail]

theorem residual {n N e : ℝ} (hn : 29 ≤ n) (hN : 600 ≤ N)
    (he : 0 ≤ e) (hse : 2*e*Real.sqrt (2*n*N) ≤ 97/100)
    (h : let H := Real.sqrt (2*n*N)
         let D := (N-1)/H
         (n+1)^2 ≤ (D + 2/3 + 2*e) * (H + (4/3)*n + 1/(2*H))) :
    let H := Real.sqrt (2*n*N)
    (n+1-(2*Real.sqrt 2/3)*Real.sqrt n)^2 ≤ N-1+2*e*H+1/(4*n)+1/(3*H) := by
  let H := Real.sqrt (2*n*N)
  let x := Real.sqrt N
  let z := (2*Real.sqrt 2/3)*Real.sqrt n
  let b := (4/3)*n/H
  let t := 1/(4*n)+1/(3*H)
  have hn' : 0 < n := by linarith only [hn]
  have hN' : 0 < N := by linarith only [hN]
  have hp : 0 < H := by unfold H; positivity
  have hx : 0 < x := Real.sqrt_pos.mpr hN'
  have hx2 : x^2 = N := Real.sq_sqrt hN'.le
  have hb : 0 ≤ b := by unfold b; positivity
  have hbx : b*x = z := by
    unfold b
    rw [div_mul_eq_mul_div, div_eq_iff hp.ne']
    unfold x z H
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
    calc
      _ = (2/3)*((Real.sqrt 2)^2)*(Real.sqrt n)^2 * Real.sqrt N := by
        rw [Real.sq_sqrt hn'.le, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
        ring
      _ = _ := by ring
  have hz : z ≤ n/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    unfold z
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      Real.sq_sqrt hn'.le]
    linarith only [hn, mul_le_mul_of_nonneg_right hn hn'.le]
  have hhi : n+1-z ≤ x := sub_le_iff_le_add.mpr (wide_sharp hn hN he hse h)
  have hlo : 0 ≤ n+1-z := by linarith only [hz, hn]
  have hx4 : 4*n ≤ x^2 := by
    have hxhalf : n/2 ≤ x := by linarith only [hz, hhi]
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ n/2) hxhalf 2
    linarith only [hs, hn, mul_le_mul_of_nonneg_right hn hn'.le]
  have ht : 1 ≤ t*x^2 := by
    have hm : 1 ≤ (1/(4*n))*x^2 := by
      rw [div_mul_eq_mul_div, one_mul]
      exact (le_div_iff₀ (by positivity : 0 < 4*n)).mpr (by simpa using hx4)
    unfold t
    rw [add_mul]
    exact le_add_of_le_of_nonneg hm (by positivity)
  have hr : 1-2*e*H ≤ 1 := sub_le_self _ (by positivity)
  have hprod := residual_product hn hN hse h
  dsimp only at hprod
  rw [add_assoc] at hprod
  have hm := move_deficit hx hb hbx hlo hhi hr ht hprod
  change (n+1-z)^2 ≤ N-1+2*e*H+1/(4*n)+1/(3*H)
  rw [hx2] at hm
  unfold t at hm
  linarith only [hm]

end Sidon
