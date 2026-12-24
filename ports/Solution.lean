module

public import TwoPort.H7

public section

set_option linter.unusedSectionVars false

namespace PalomarPorts

open TwoPort Filter Topology

variable {V E W F : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [Fintype W] [Fintype F] [DecidableEq W] [DecidableEq F]

/-- A two-port with open-circuit data `S, P, Q` and positive resistances off the observed
edge has Möbius data `(mobM S P Q, Q)`. -/
theorem mobius {X : Port V E} {S P Q : ℝ} (h : X.Data S P Q)
    (hpos : ∀ i, i ≠ X.e → 0 < X.res i) (hst : X.s ≠ X.t) : X.HasMob (mobM S P Q) Q := by
  exact TwoPort.Port.hasMob_of_data h hpos hst

/-- **Composition is a matrix product.** -/
theorem composition {X : Port V E} {Y : Port W F} {M M' : Matrix (Fin 2) (Fin 2) ℝ}
    {κ κ' : ℝ} (hX : X.HasMob M κ) (hY : Y.HasMob M' κ') (hst : Y.s ≠ Y.t) :
    (X.comp Y).HasMob (M * M') (κ * κ') := by
  exact TwoPort.Port.hasMob_comp hX hY hst

/-- **Iterated self-substitution.**  The `k`-fold nesting of a gadget with `|κ| = 1` is a
unit-resistance network with `(|E| - 1) k + 1` edges; under unit feed at its ports it has a
solution, and in every solution the observed current has absolute value `1 / q_k`. -/
theorem iteration (g : Gadget) (hκ : |g.κ| = 1) (k : ℕ) :
    Fintype.card (chain (List.replicate k g)).E = (Fintype.card g.tp.E - 1) * k + 1 ∧
    (∀ i, ((chain (List.replicate k g)).port.withRes 1).res i = 1) ∧
    0 < qk g.M k ∧
    (∃ φ, ((chain (List.replicate k g)).port.withRes 1).IsSol
      (feed (chain (List.replicate k g)).port.s (chain (List.replicate k g)).port.t) φ) ∧
    ∀ φ, ((chain (List.replicate k g)).port.withRes 1).IsSol
        (feed (chain (List.replicate k g)).port.s (chain (List.replicate k g)).port.t) φ →
      |((chain (List.replicate k g)).port.withRes 1).cur φ (chain (List.replicate k g)).port.e|
        = 1 / qk g.M k := by
  exact TwoPort.iterate_current g hκ k

/-- For a positive unimodular transfer matrix, any supermultiplicative
sequence satisfying the stated bounds and dominating the iterated inverse
currents has a root limit at least the indicated power of the larger eigenvalue. -/
theorem growth (g : Gadget) (hdet : g.M.det = 1) (hpos : ∀ i j, 0 < g.M i j)
    (hκ : |g.κ| = 1) (m : ℕ) (hm : 1 ≤ m) (hcard : Fintype.card g.tp.E = m + 1)
    (Λ : ℕ → ℝ) (δ : ℝ)
    (h1 : ∀ n, 1 ≤ n → 1 ≤ Λ n) (hδ : ∀ n, 1 ≤ n → Λ n ≤ δ ^ n)
    (hmul : ∀ p q, 1 ≤ p → 1 ≤ q → Λ p * Λ q ≤ Λ (p + q))
    (hbridge : ∀ k, ∀ φ,
      ((chain (List.replicate k g)).port.withRes 1).IsSol
        (feed (chain (List.replicate k g)).port.s (chain (List.replicate k g)).port.t) φ →
      |((chain (List.replicate k g)).port.withRes 1).cur φ
          (chain (List.replicate k g)).port.e|⁻¹
        ≤ Λ (Fintype.card (chain (List.replicate k g)).E)) :
    ∃ L, Tendsto (fun n : ℕ => Λ n ^ (1 / (n:ℝ))) atTop (𝓝 L) ∧ lam g.M ^ (1 / (m:ℝ)) ≤ L := by
  exact TwoPort.growth_fekete g hdet hpos hκ m hm hcard Λ δ h1 hδ hmul hbridge

/-- The explicit seven-vertex two-port admits normalized Möbius data.
Its positive transfer matrix has determinant one and larger eigenvalue 97 + 56√3. -/
theorem example_h7 :
    ∃ g : Gadget, g.tp = H7.tp ∧ g.M = !![83, 94; 98, 111] ∧ |g.κ| = 1 ∧
      g.M.det = 1 ∧ (∀ i j, 0 < g.M i j) ∧ lam g.M = 97 + 56 * Real.sqrt 3 := by
  exact ⟨H7.gadget, rfl, H7.gadget_M, H7.gadget_abs_κ, H7.gadget_det,
    H7.gadget_pos, H7.lam_eq⟩

end PalomarPorts
