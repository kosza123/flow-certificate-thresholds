module

public import PlanarCore.Final

public section

namespace PalomarFlow

open PlanarCore PlanarCore.MGraph Matrix

/-- The current is a rational with positive denominator. The exact least
common tolerance is the absolute numerator divided by the sum of that
denominator and the absolute numerator. -/
theorem threshold_certified {n q f : ℕ} (G : MGraph n q) (hG : G.Connected) (C : RotCert G f)
    (s t : Fin (n+1)) (e : Fin q) (he : current G.redInc (redB s t) e ≠ 0) :
    0 < G.detL ∧
    current G.redInc (redB s t) e = (G.numer s t e : ℝ) / (G.detL : ℝ) ∧
    IsLeast {ε | AdmissibleTransfer
        (netA (G.oriented s t) (C.dual.reorient (fun i => current G.redInc (redB s t) i < 0)) s t)
        (netB (G.oriented s t) (C.dual.reorient (fun i => current G.redInc (redB s t) i < 0)) s t e)
        ε}
      ((|G.numer s t e| : ℝ) / ((G.detL : ℝ) + |G.numer s t e|)) := by
  exact PlanarCore.theorem1_certified G hG C s t e he

end PalomarFlow
