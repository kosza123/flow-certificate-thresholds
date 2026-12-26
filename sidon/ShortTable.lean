module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Exact table of short-gap bounds for 2 ≤ k ≤ 29. -/

namespace Sidon.Small

def m (k t : ℕ) := ∑ d ∈ Finset.range t, (k-(d+1))
def pen (t : ℕ) := ∑ d ∈ Finset.range t, ∑ r ∈ Finset.range (d+1), 2*r*(2*r+1)
def weight (t : ℕ) := ∑ d ∈ Finset.range t, 2*(d+1)

private def width (k : ℕ) :=
  if k < 4 then 1 else if k < 6 then 2 else if k < 14 then 3 else if k < 25 then 4 else 5

/-- The ceiling matters at k = 29. -/
private def dmin (k : ℕ) :=
  let t := width k
  (m k t * (m k t + 1) + pen t + weight t - 1) / weight t

/-- Lower approximations to 1000 sqrt(k-1). The certificate checks their squares. -/
private def u : ℕ → ℕ
  | 2 => 1000
  | 3 => 1414
  | 4 => 1732
  | 5 => 2000
  | 6 => 2236
  | 7 => 2449
  | 8 => 2645
  | 9 => 2828
  | 10 => 3000
  | 11 => 3162
  | 12 => 3316
  | 13 => 3464
  | 14 => 3605
  | 15 => 3741
  | 16 => 3872
  | 17 => 4000
  | 18 => 4123
  | 19 => 4242
  | 20 => 4358
  | 21 => 4472
  | 22 => 4582
  | 23 => 4690
  | 24 => 4795
  | 25 => 4898
  | 26 => 5000
  | 27 => 5099
  | 28 => 5196
  | 29 => 5291
  | _ => 0

private theorem cert : ∀ k ≤ 29, 2 ≤ k →
    2 * width k ≤ k ∧ 0 < weight (width k) ∧
    (u k)^2 ≤ (k-1) * 1000^2 ∧
    942 * u k ≤ k * 1000000 ∧
    (k * 1000000 - 942 * u k)^2 ≤ (dmin k + 1)*1000000^2 := by
  decide +kernel

theorem numeric {k D : ℕ} (hlo : 2 ≤ k) (hhi : k ≤ 29)
    (h : ∀ t : ℕ, 2*t ≤ k → m k t * (m k t + 1) + pen t ≤ weight t * D)
    (c : ℝ) (hc : 942/1000 ≤ c) (hc1 : c ≤ 1) :
    ((k:ℝ) - c*Real.sqrt ((k:ℝ)-1))^2 ≤ (D:ℝ)+1 := by
  obtain ⟨hw, hwpos, hu, huv, hcert⟩ := cert k hhi hlo
  have hd : dmin k ≤ D := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hwpos).mpr
    rw [Nat.succ_mul, Nat.mul_comm D]
    have := h _ hw
    omega
  have hu' : (u k : ℝ)^2 ≤ ((k:ℝ)-1) * 1000^2 := by
    have hu'' : (u k : ℝ)^2 ≤ ((k-1 : ℕ):ℝ) * 1000^2 := by exact_mod_cast hu
    simpa only [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one] using hu''
  have he : ((k:ℝ)*1000000 - 942*(u k : ℝ))^2 ≤ ((dmin k:ℝ) + 1) * 1000000^2 := by
    have he' : ((k * 1000000 - 942 * u k : ℕ):ℝ)^2 ≤ ((dmin k:ℝ) + 1) * 1000000^2 :=
      by exact_mod_cast hcert
    rw [Nat.cast_sub huv] at he'
    push_cast at he'
    exact he'
  have hk : (2:ℝ) ≤ k := by exact_mod_cast hlo
  have hroot := Real.sqrt_nonneg ((k:ℝ)-1)
  have heq := Real.sq_sqrt (show 0 ≤ (k:ℝ)-1 by linarith)
  have hlow : (u k : ℝ) ≤ 1000 * Real.sqrt ((k:ℝ)-1) := by
    by_contra! hbad
    have hs := mul_self_lt_mul_self (show 0 ≤ 1000 * Real.sqrt ((k:ℝ)-1) by positivity) hbad
    nlinarith
  have htop : Real.sqrt ((k:ℝ)-1) ≤ k := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith
  have hnon : 0 ≤ (k:ℝ)-c*Real.sqrt ((k:ℝ)-1) := by
    linarith [mul_le_mul_of_nonneg_right hc1 hroot]
  have hlt : ((k:ℝ)-c*Real.sqrt ((k:ℝ)-1))*1000000 ≤
      (k:ℝ)*1000000 - 942*(u k:ℝ) := by
    linarith [mul_le_mul_of_nonneg_right hc hroot]
  have hs := (pow_le_pow_left₀ (by positivity) hlt 2).trans he
  rw [mul_pow] at hs
  have hd' : (dmin k:ℝ) ≤ D := by exact_mod_cast hd
  exact ((mul_le_mul_iff_left₀ (by norm_num : (0:ℝ) < 1000000^2)).mp hs).trans
    (add_le_add_left hd' _)

end Sidon.Small
