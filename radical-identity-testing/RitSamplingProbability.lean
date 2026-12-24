module

public import RitSamplingScale

@[expose] public section

namespace RitPrimeDensity

private theorem succ_le_pow_two (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    have hn : 1 ≤ (2 : ℕ) ^ n := Nat.succ_le_of_lt (pow_pos (by decide) _)
    omega

/-- Enough candidates to absorb all bad divisors of the norm, even with
log x replaced by the larger integer J. -/
theorem sampling_budget {s J : ℕ} (hJ : 12 * (s + 2) ≤ J) :
    12 * (s + 1)^2 * 2^(2*s) * J ≤ 2^J := by
  set J₀ := 12 * (s + 2) with hJ₀
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show J₀ ≤ J from hJ)
  have hs₁ := succ_le_pow_two s
  have hs₂ := succ_le_pow_two (s + 1)
  have hd₁ := succ_le_pow_two d
  have hJpos : 1 ≤ J₀ := by omega
  have hbound₀ : 12 * (s + 1)^2 * 2^(2*s) * J₀ ≤ 2^J₀ := by
    calc
      _ ≤ 12 * (2^s)^2 * 2^(2*s) * (12 * 2^(s+1)) := by
        dsimp [J₀]
        gcongr
      _ = 144 * 2^(5*s+1) := by
        rw [← pow_mul]
        have h : s * 2 = 2 * s := by omega
        rw [h]
        calc
          _ = 144 * (2^(2*s) * 2^(2*s) * 2^(s+1)) := by ring
          _ = _ := by rw [← pow_add, ← pow_add]; congr 2; omega
      _ ≤ (2 : ℕ)^8 * 2^(5*s+1) := Nat.mul_le_mul_right _ (by decide)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (by omega)
  have hgrow : J₀ + d ≤ J₀ * 2^d := by
    calc
      _ = J₀ + 1*d := by simp
      _ ≤ J₀ + J₀*d := Nat.add_le_add_left (Nat.mul_le_mul_right _ hJpos) _
      _ = J₀ * (d+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hd₁
  rw [hd, pow_add]
  calc
    _ ≤ 12 * (s + 1)^2 * 2^(2*s) * (J₀ * 2^d) := Nat.mul_le_mul_left _ hgrow
    _ = _ * 2^d := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hbound₀

noncomputable def samplerDensity (s x : ℕ) : ℝ :=
  1 / (2 * ((s : ℝ) + 1) * Real.log (x : ℝ))

/-- The factor 2/B cancels when drawing the index k in [1,K], x = B*K. -/
theorem sampler_densityHypothesis {B N D K s : ℕ} (hB : 4 ≤ B)
    (hN : N ≠ 0) (hD : D ≠ 0) (hfac : N.primeFactors = D.primeFactors)
    (hx : 1 < B*K)
    (hfrac : (2 : ℝ) / ((B : ℝ) * (s+1)) ≤
      ((admissibleClasses B N).card : ℝ) / (B*N).totient)
    (hcount : ((admissibleClasses B N).card : ℝ) / (B*N).totient * (B*K) /
      (4 * Real.log (B*K)) ≤
        (primesInClasses (B*N) (B*K) (admissibleClasses B N)).card) :
    Rit.DensityHypothesis B D K (samplerDensity s (B*K)) := by
  have hlog : 0 < Real.log ((B : ℝ)*K) := by
    exact Real.log_pos (by exact_mod_cast hx)
  have hBr : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hsr : 0 < (s : ℝ) + 1 := by positivity
  apply publishedDensityHypothesis_of_primeCount hB hN hD hfac _ hcount
  calc
    _ = (2 : ℝ) / (B * (s+1)) * (B*K) / (4 * Real.log (B*K)) := by
      unfold samplerDensity
      push_cast
      field_simp
      ring
    _ ≤ _ := by gcongr

/-- At most half the guaranteed prime count can be lost to bad divisors. -/
theorem sampler_good_count {s J x : ℕ} (hJ : 12*(s+2) ≤ J)
    (hlog : 0 < Real.log (x : ℝ)) (hlogJ : Real.log (x : ℝ) ≤ J)
    {good bad : ℕ} (hgood :
      samplerDensity s x * (2^J : ℕ) - bad ≤ (good : ℝ))
    (hbad : bad ≤ 3*(s+1)*2^(2*s)) :
    (2^J : ℕ) / (4 * ((s : ℝ)+1) * Real.log (x : ℝ)) ≤ good := by
  have hbudget := sampling_budget hJ
  have hbud : (12 : ℝ) * (s+1)^2 * 2^(2*s) * J ≤ (2 : ℝ)^J := by
    exact_mod_cast hbudget
  have hsr : 0 < (s : ℝ) + 1 := by positivity
  have hden : 0 < 4*((s : ℝ)+1)*Real.log (x : ℝ) := by positivity
  have hb : (bad : ℝ) ≤ 3*(s+1)*(2 : ℝ)^(2*s) := by exact_mod_cast hbad
  have hh : (bad : ℝ) ≤ ((2 : ℝ)^J) / (4*((s : ℝ)+1)*Real.log (x : ℝ)) := by
    apply (le_div_iff₀ hden).2
    calc
      _ ≤ (3*((s : ℝ)+1)*(2 : ℝ)^(2*s)) * (4*((s : ℝ)+1)*Real.log (x : ℝ)) :=
        mul_le_mul_of_nonneg_right hb hden.le
      _ ≤ (3*((s : ℝ)+1)*(2 : ℝ)^(2*s)) * (4*((s : ℝ)+1)*J) := by gcongr
      _ = _ := by ring
      _ ≤ _ := hbud
  unfold samplerDensity at hgood
  push_cast at hgood ⊢
  have hEq : 1 / (2 * ((s : ℝ) + 1) * Real.log (x : ℝ)) * (2 : ℝ)^J =
      2 * ((2 : ℝ)^J / (4 * ((s : ℝ)+1) * Real.log (x : ℝ))) := by
    field_simp
    ring
  linarith

/-- The arithmetic probability calculation for one trial and independent
amplification. The comparison to the individual trial is a separate premise. -/
theorem sampler_amplification {s J x : ℕ} (hJ : 0 < J)
    (hx : 0 < Real.log (x : ℝ))
    (hlog : Real.log (x : ℝ) < (751/1000 : ℝ)*J)
    {ρ : ℝ} (hρ₁ : ρ ≤ 1) (hρ : 1/(5*((s : ℝ)+1)*Real.log (x : ℝ)) ≤ ρ) :
    (1-ρ) ^ (5*(s+1)*J) < 1 / 3 := by
  let R : ℕ := 5*(s+1)*J
  have hR : 0 < (R : ℝ) := by
    exact_mod_cast (show 0 < R by dsimp [R]; positivity)
  have hsr : 0 < (s : ℝ)+1 := by positivity
  have hden : 0 < 5*((s : ℝ)+1)*Real.log (x : ℝ) := by positivity
  have hρpos : 0 < ρ := (one_div_pos.mpr hden).trans_le hρ
  have hprod : (1000/751 : ℝ) < ρ*(R : ℝ) := by
    have hh := (div_le_iff₀ hden).mp hρ
    have hpos : 0 < ρ * (5*((s : ℝ)+1)) := by positivity
    have hab := mul_lt_mul_of_pos_left hlog hpos
    have hRdef : (R : ℝ) = 5*((s : ℝ)+1)*J := by dsimp [R]; push_cast; ring
    rw [hRdef]
    nlinarith only [hh, hab]
  have hlog3 : Real.log 3 < (1000/751 : ℝ) :=
    Real.log_three_lt_d9.trans (by norm_num)
  calc
    (1-ρ)^R ≤ (Real.exp (-ρ))^R :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-ρ)]) _
    _ = Real.exp (-(ρ*(R : ℝ))) := by rw [← Real.exp_natCast_mul]; congr 1; ring
    _ < Real.exp (-Real.log 3) := Real.exp_lt_exp.mpr (by linarith)
    _ = 1 / 3 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<3)]; ring

/-- The 16-attempt fallback in §7 exceeds the stipulated 4/5 success rate. -/
theorem fallback_success : (4/5 : ℝ) < 1 - (8/9 : ℝ)^16 := by norm_num

/-- A uniformly sampled good index yields success with probability at least
4/5. This connects the good-index count to the supposition in amplification. -/
theorem sampler_trial_probability {s J x good : ℕ} (hlog : 0 < Real.log (x : ℝ))
    (hgood : (2^J : ℕ) / (4 * ((s : ℝ)+1) * Real.log (x : ℝ)) ≤ good)
    {ρ : ℝ} (htrial : (4/5 : ℝ) * (good / ((2^J : ℕ) : ℝ)) ≤ ρ) :
    1/(5*((s : ℝ)+1)*Real.log (x : ℝ)) ≤ ρ := by
  have hK : 0 < ((2^J : ℕ) : ℝ) := by positivity
  have hs : 0 < (s : ℝ)+1 := by positivity
  calc
    _ = (4/5 : ℝ) * (((2^J : ℕ) : ℝ) /
        (4 * ((s : ℝ)+1) * Real.log (x : ℝ)) / ((2^J : ℕ) : ℝ)) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hgood hK.le) (by norm_num)
    _ ≤ _ := htrial

end RitPrimeDensity
