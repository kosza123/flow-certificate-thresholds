module

public import Short
public import ShortTable

@[expose] public section

namespace Sidon.Small

/-- Finite range using only elementary inequalities, with no external optimum table. -/
theorem diameter {T : Finset ℕ} {D : ℕ} (hT : SidonEnergy.Sidon T)
    (hD : ∀ a ∈ T, a ≤ D) (hlo : 2 ≤ T.card) (hhi : T.card ≤ 29)
    (c : ℝ) (hc : 942/1000 ≤ c) (hc1 : c ≤ 1) :
    ((T.card:ℝ) - c*Real.sqrt ((T.card:ℝ)-1))^2 ≤ (D:ℝ)+1 :=
  numeric hlo hhi (short_bound hT hD) c hc hc1


end Sidon.Small
