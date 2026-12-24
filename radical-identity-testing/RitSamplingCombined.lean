module

public import RitSamplerDensity
public import RitDyadicSquares

@[expose] public section

namespace RitPrimeDensity

/-- Only the large-prime branch of the exceptional-character average remains.
The bounded-conductor branch follows from the proven dyadic reduction. -/
def LargeConductorMean : Prop :=
  ∀ (t N : ℕ), 2 ≤ t → Odd N → Squarefree N →
    ∀ [NeZero (2^t*N)] (z : ExceptionalZero (2^t*N)),
      (∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ z.character.conductor) →
      (∑ a ∈ admissibleClasses (2^t) N, (z.character (a : ZMod (2^t*N))).re) ≤
        ((admissibleClasses (2^t) N).card : ℝ) / 3

theorem admissibleCharacterDichotomy_of_largeConductorMean (h : LargeConductorMean) :
    AdmissibleCharacterDichotomy := by
  intro t N ht hN hs _ z
  by_cases hp : ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ z.character.conductor
  · exact Or.inl (h t N ht hN hs z hp)
  · apply Or.inr
    apply conductor_dvd_twentyFour_of_no_large_prime hN hs
      (quadratic_conductor_dvd_eight_mul hN z.character z.quadratic)
    exact fun p hpr h5 hd => hp ⟨p,hpr,h5,hd⟩

/-- Actual sampler parameters with the published Lean density statement and
with the more precise list of the two remaining hypotheses. -/
theorem basicSampler_density_of_largeConductorMean (hTZ : ProgressionEstimate)
    (hChar : LargeConductorMean) :
    ∃ C : ℕ, 12 ≤ C ∧ ∀ s t D₀ : ℕ, Odd D₀ → 2^t*D₀ ≤ 2^s →
      let B := Rit.progModulus t
      let J := C*(s+2)
      let K := 2^J
      let x := B*K
      Rit.DensityHypothesis B D₀ K (samplerDensity s x) ∧
        0 < Real.log (x : ℝ) ∧ Real.log (x : ℝ) < (751/1000 : ℝ)*J :=
  basicSampler_density hTZ (admissibleCharacterDichotomy_of_largeConductorMean hChar)

end RitPrimeDensity
