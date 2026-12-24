module

public import RitResidueClasses
public import RitSamplingProbability
public import RitMain

@[expose] public section

namespace RitPrimeDensity

/-- All size and residue-count assumptions are supplied internally, at the exact
cutoff and dyadic modulus of the basic sampler. Only the two inputs to the
progressions-to-density theorem remain as premises. -/
theorem basicSampler_density (hTZ : ProgressionEstimate)
    (hChar : AdmissibleCharacterDichotomy) :
    ∃ C : ℕ, 12 ≤ C ∧ ∀ s t D₀ : ℕ, Odd D₀ → 2^t*D₀ ≤ 2^s →
      let B := Rit.progModulus t
      let J := C*(s+2)
      let K := 2^J
      let x := B*K
      Rit.DensityHypothesis B D₀ K (samplerDensity s x) ∧
        0 < Real.log (x : ℝ) ∧ Real.log (x : ℝ) < (751/1000 : ℝ)*J := by
  obtain ⟨C,hC,hDensity⟩ := admissiblePrimeDensity_of_progressions hTZ hChar
  refine ⟨C,hC,?_⟩
  intro s t D₀ hOdd hdeg
  let t' := max t 2
  let B := Rit.progModulus t
  let J := C*(s+2)
  let K := (2 : ℕ)^J
  let x := B*K
  let N := oddSquarefreeKernel D₀
  change Rit.DensityHypothesis B D₀ K (samplerDensity s x) ∧
    0 < Real.log (x : ℝ) ∧ Real.log (x : ℝ) < (751/1000 : ℝ)*J
  have hD₀ : 0 < D₀ := by obtain ⟨a,ha⟩ := hOdd; omega
  obtain ⟨hNOdd,hNSq,hNfac,_⟩ := oddSquarefreeKernel_properties hOdd
  have hN : N ≠ 0 := by
    have hh : Odd N := hNOdd
    obtain ⟨a,ha⟩ := hh
    omega
  have ht' : 2 ≤ t' := le_max_right _ _
  have hB : 4 ≤ B := pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) ht'
  have ⟨_,_,hxC,hlog,hlogJ⟩ := sampler_cutoff hC hD₀ hdeg
  change (B*N)^C ≤ x at hxC
  change 0 < Real.log (x : ℝ) at hlog
  change Real.log (x : ℝ) < (751/1000 : ℝ)*J at hlogJ
  have hBpositive : 0 < B := by omega
  have hx : 1 < x := by
    by_contra! h
    exact (not_lt_of_ge (Real.log_nonpos (by positivity) (by exact_mod_cast h))) hlog
  have hNcount := primeFactorCount_le_size hD₀
    (show D₀ ≤ 2^s from (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)).trans hdeg)
  change N.primeFactors.card ≤ s at hNcount
  have hfrac : (2 : ℝ) / ((B : ℝ)*((s : ℝ)+1)) ≤
      ((admissibleClasses B N).card : ℝ) / (B*N).totient := by
    refine le_trans ?_ (admissibleClasses_fraction ht' hNOdd hNSq)
    have hcard : (N.primeFactors.card : ℝ) ≤ s := by exact_mod_cast hNcount
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg B)
  have hcount := (hDensity t' N x ht' hNOdd hNSq hxC).2
  refine ⟨sampler_densityHypothesis hB hN hD₀.ne' hNfac hx hfrac ?_, hlog, hlogJ⟩
  simpa only [B, t', Rit.progModulus, x, Nat.cast_mul] using hcount

/-- From the existing RIT detection bound, the basic sampler's uniform-prime
phase and independent amplification use the same R as the paper. The final
premise says that a uniformly sampled good index yields success with
conditional probability at least 4/5. -/
theorem basicSampler_error_of_detection_count
    {s J x good : ℕ} (hJ : 12*(s+2) ≤ J)
    (hlog : 0 < Real.log (x : ℝ))
    (hlogJ : Real.log (x : ℝ) < (751/1000 : ℝ)*J)
    (hcount : samplerDensity s x * (2^J : ℕ) - ((3*s*4^s : ℕ) : ℝ) ≤ good)
    {ρ : ℝ} (hρ₁ : ρ ≤ 1) (htrial : (4/5 : ℝ) * (good / ((2^J : ℕ) : ℝ)) ≤ ρ) :
    (1-ρ) ^ (5*(s+1)*J) < 1 / 3 := by
  have hJpos : 0 < J := by omega
  have hJreal : (0 : ℝ) < J := by exact_mod_cast hJpos
  have hlogLe : Real.log (x : ℝ) ≤ J := by linarith
  have hbad : 3*s*4^s ≤ 3*(s+1)*2^(2*s) := by
    have hpow : (4 : ℕ)^s = 2^(2*s) := by rw [pow_mul]; rfl
    rw [hpow]
    gcongr
    omega
  have hgood := sampler_good_count hJ hlog hlogLe hcount hbad
  exact sampler_amplification hJpos hlog hlogJ hρ₁
    (sampler_trial_probability hlog hgood htrial)

end RitPrimeDensity
