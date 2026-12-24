module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sets

/-!
# Electrical response of nested two-ports

We represent a finite resistive network by labelled vertices, directed edges
and resistances. The marked edge is replaced by another network. Iterating
this construction yields an exact inverse current and a conditional growth
bound. No planar embedding is assumed or constructed in this statement.
-/

@[expose] public section

open Finset
set_option linter.unusedSectionVars false

namespace TwoPort

/-- A multigraph with vertices `V`, edges `E` and a resistance on every edge. -/
structure Net (V E : Type) where
  src : E → V
  tgt : E → V
  res : E → ℝ

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

/-- Unit current fed in at `s` and drawn at `t`. -/
def feed (s t : V) (v : V) : ℝ := (if v = s then 1 else 0) - (if v = t then 1 else 0)

namespace Net
variable (N : Net V E)

/-- Potential drop along an edge. -/
def drop (φ : V → ℝ) (i : E) : ℝ := φ (N.src i) - φ (N.tgt i)

/-- Ohm's law: the current through an edge, from `src` to `tgt`. -/
noncomputable def cur (φ : V → ℝ) (i : E) : ℝ := N.drop φ i / N.res i

/-- Signed incidence of the vertex `v` with the edge `i`. -/
def inc (v : V) (i : E) : ℝ := (if N.src i = v then 1 else 0) - (if N.tgt i = v then 1 else 0)

/-- Net current leaving `v` through the edges in `T`. -/
noncomputable def divOn (T : Finset E) (φ : V → ℝ) (v : V) : ℝ :=
  ∑ i ∈ T, N.inc v i * N.cur φ i

/-- Kirchhoff's current law on the edge set `T` with feed `b`. -/
def IsSolOn (T : Finset E) (b φ : V → ℝ) : Prop := ∀ v, N.divOn T φ v = b v

/-- Kirchhoff's current law on the whole network. -/
abbrev IsSol (b φ : V → ℝ) : Prop := N.IsSolOn univ b φ

end Net
end TwoPort

namespace TwoPort

variable {V E W F : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [Fintype W] [Fintype F] [DecidableEq W]

namespace Net

/-- Attaching map of the inner network: the ports go to the ends of `e`, every other vertex
stays a new vertex. -/
def att (X : Net V E) (e : E) (s t : W) (w : W) : V ⊕ {w : W // w ≠ s ∧ w ≠ t} :=
  if hs : w = s then Sum.inl (X.src e)
  else if ht : w = t then Sum.inl (X.tgt e) else Sum.inr ⟨w, hs, ht⟩

/-- `X` with the edge `e` replaced by `Y`, the ports `s, t` of `Y` glued to the ends of `e`. -/
def subst (X : Net V E) (e : E) (Y : Net W F) (s t : W) :
    Net (V ⊕ {w : W // w ≠ s ∧ w ≠ t}) ({i : E // i ≠ e} ⊕ F) where
  src := Sum.elim (fun i => Sum.inl (X.src i)) (fun j => att X e s t (Y.src j))
  tgt := Sum.elim (fun i => Sum.inl (X.tgt i)) (fun j => att X e s t (Y.tgt j))
  res := Sum.elim (fun i => X.res i) Y.res

end Net
end TwoPort

namespace TwoPort

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A two-port: a network, two ports and an observed edge. -/
structure Port (V E : Type) extends Net V E where
  s : V
  t : V
  e : E

namespace Port
variable (X : Port V E)

/-- The network with the observed edge given resistance `r`. -/
def withRes (r : ℝ) : Net V E := { X.toNet with res := Function.update X.res X.e r }

/-- Response of the two-port when the observed edge has resistance `r`: port resistance `R`
and current `J` through the observed edge, under unit feed at the ports. -/
def Resp (r R J : ℝ) : Prop :=
  ∃ φ, (X.withRes r).IsSol (feed X.s X.t) φ ∧ φ X.s - φ X.t = R ∧ (X.withRes r).cur φ X.e = J

/-- Open-circuit data of the two-port (observed edge removed). -/
def Data (S P Q : ℝ) : Prop :=
  ∃ φa φb, X.toNet.IsSolOn (univ.erase X.e) (feed (X.src X.e) (X.tgt X.e)) φa ∧
    X.toNet.IsSolOn (univ.erase X.e) (feed X.s X.t) φb ∧
    φa (X.src X.e) - φa (X.tgt X.e) = P ∧ φb X.s - φb X.t = S ∧
    φb (X.src X.e) - φb (X.tgt X.e) = Q

end Port

/-- The Möbius matrix of a two-port with open-circuit data `S, P, Q`. -/
def mobM (S P Q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![S, S * P - Q ^ 2; 1, P]

end TwoPort

namespace TwoPort

variable {V E W F : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [Fintype W] [Fintype F] [DecidableEq W] [DecidableEq F]

/-- Numerator of the Möbius map of `M`. -/
def num (M : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) : ℝ := M 0 0 * r + M 0 1

/-- Denominator of the Möbius map of `M`. -/
def den (M : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) : ℝ := M 1 0 * r + M 1 1

namespace Port

/-- The two-port has Möbius data `(M, κ)`: for every positive resistance `r` of the observed
edge, the port resistance is `num M r / den M r` and the observed current is `κ / den M r`. -/
def HasMob (X : Port V E) (M : Matrix (Fin 2) (Fin 2) ℝ) (κ : ℝ) : Prop :=
  ∀ r, 0 < r → 0 < den M r ∧ 0 < num M r ∧ X.Resp r (num M r / den M r) (κ / den M r)

/-- `X` with its observed edge replaced by the two-port `Y`. -/
def comp (X : Port V E) (Y : Port W F) :
    Port (V ⊕ {w : W // w ≠ Y.s ∧ w ≠ Y.t}) ({i : E // i ≠ X.e} ⊕ F) where
  toNet := X.toNet.subst X.e Y.toNet Y.s Y.t
  s := Sum.inl X.s
  t := Sum.inl X.t
  e := Sum.inr Y.e

end Port

/-- A two-port together with its (finite) vertex and edge types. -/
structure TP where
  V : Type
  E : Type
  [fV : Fintype V]
  [fE : Fintype E]
  [dV : DecidableEq V]
  [dE : DecidableEq E]
  port : Port V E

attribute [instance] TP.fV TP.fE TP.dV TP.dE

/-- Composition of packaged two-ports. -/
def TP.comp (A B : TP) : TP where
  V := A.V ⊕ {w : B.V // w ≠ B.port.s ∧ w ≠ B.port.t}
  E := {i : A.E // i ≠ A.port.e} ⊕ B.E
  port := A.port.comp B.port

/-- A single edge between its two ports, as a two-port observing itself. -/
def edgePort : Port (Fin 2) Unit where
  src := fun _ => 0
  tgt := fun _ => 1
  res := fun _ => 1
  s := 0
  t := 1
  e := ()

/-- A single edge between its two ports. -/
def TP.edge : TP where
  V := Fin 2
  E := Unit
  port := edgePort

/-- A gadget: a two-port with unit resistances off its observed edge, distinct ports, and
Möbius data `(M, κ)`. -/
structure Gadget where
  tp : TP
  M : Matrix (Fin 2) (Fin 2) ℝ
  κ : ℝ
  hst : tp.port.s ≠ tp.port.t
  hunit : ∀ i, i ≠ tp.port.e → tp.port.res i = 1
  hmob : tp.port.HasMob M κ

/-- Nest the gadgets of the list: the first is outermost, a single edge is innermost. -/
def chain : List Gadget → TP
  | [] => TP.edge
  | g :: l => g.tp.comp (chain l)

/-- `q_k`: the second coordinate of `N^k (1, 1)`. -/
def qk (N : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ) : ℝ := den (N ^ k) 1

/-- The larger eigenvalue of a 2×2 matrix of determinant 1 (trace > 2). -/
noncomputable def lam (N : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (N.trace + Real.sqrt (N.trace ^ 2 - 4)) / 2

namespace H7

/-- The gadget H7 as a two-port. -/
def port : Port (Fin 7) (Fin 11) where
  src := ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4]
  tgt := ![4, 5, 6, 3, 5, 6, 3, 4, 6, 6, 5]
  res := fun _ => 1
  s := 3
  t := 4
  e := 1

/-- H7 with its vertex and edge types. -/
def tp : TP where
  V := Fin 7
  E := Fin 11
  port := port

end H7
end TwoPort

namespace PalomarPorts

open TwoPort Filter Topology

variable {V E W F : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [Fintype W] [Fintype F] [DecidableEq W] [DecidableEq F]

/-- A two-port with open-circuit data `S, P, Q` and positive resistances off the observed
edge has Möbius data `(mobM S P Q, Q)`. -/
theorem mobius {X : Port V E} {S P Q : ℝ} (h : X.Data S P Q)
    (hpos : ∀ i, i ≠ X.e → 0 < X.res i) (hst : X.s ≠ X.t) : X.HasMob (mobM S P Q) Q := by
  sorry

/-- **Composition is a matrix product.** -/
theorem composition {X : Port V E} {Y : Port W F} {M M' : Matrix (Fin 2) (Fin 2) ℝ}
    {κ κ' : ℝ} (hX : X.HasMob M κ) (hY : Y.HasMob M' κ') (hst : Y.s ≠ Y.t) :
    (X.comp Y).HasMob (M * M') (κ * κ') := by
  sorry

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
  sorry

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
  sorry

/-- The explicit seven-vertex two-port admits normalized Möbius data.
Its positive transfer matrix has determinant one and larger eigenvalue 97 + 56√3. -/
theorem example_h7 :
    ∃ g : Gadget, g.tp = H7.tp ∧ g.M = !![83, 94; 98, 111] ∧ |g.κ| = 1 ∧
      g.M.det = 1 ∧ (∀ i j, 0 < g.M i j) ∧ lam g.M = 97 + 56 * Real.sqrt 3 := by
  sorry

end PalomarPorts
