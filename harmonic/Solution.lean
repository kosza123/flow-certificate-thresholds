module

public import Wheatstone.Gluing
public import Mathlib.Algebra.Order.Field.Rat

/-!
# Proper harmonic circle colourings of cubic graphs assembled from chains

Theorem 9.37 in the explicit normal form of Remark 9.41 of Filip Majchrzak,
*Harmonic circle colourings of graphs and the even-clique conjecture*
(DOI 10.5281/zenodo.25027772). Use rational representatives modulo one.
The nontrivial chain is fixed on edge 12. The remaining five chains may be wires.
-/

@[expose] public section

namespace PalomarHarmonic

open Wheatstone.Graph

/-- The expanded graph is simple and cubic. It admits rational labels for which the
outflow at every vertex is integral and every edge joins distinct labels modulo one. -/
theorem phc_cubic_rat (G : Wheatstone.Net.RootK4) :
    Simple G.E ∧ (∀ v : G.V, degAt G.E v = 3) ∧
    ∃ c : G.V → ℚ, (∀ v, Wheatstone.IsInt (flowAt c G.E v)) ∧ Proper c G.E :=
  G.phc_cubic (K := ℚ)

end PalomarHarmonic
