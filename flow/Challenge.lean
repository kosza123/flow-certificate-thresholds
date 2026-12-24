module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Real.Archimedean
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Logic.Relation

/-!
# Shared cost tolerance for two circulation networks

Start with a connected, oriented multigraph, unit resistances, terminals s and t,
an edge e with nonzero current under unit feed, and a rotation system of genus zero.
The two networks below share a topology. Both must produce feasible circulations
and agree on every observed arc. We compute the smallest common additive tolerance
relative to their separate optimal costs. This statement includes the exact current
formula without identifying the determinant with a spanning tree count.
-/

@[expose] public section

namespace PlanarCore

open Matrix

/-- The unit-current flow `I = Aᵀ (A Aᵀ)⁻¹ b`. -/
noncomputable def current {m q : ℕ} (A : Matrix (Fin m) (Fin q) ℝ) (b : Fin m → ℝ) :
    Fin q → ℝ :=
  Aᵀ.mulVec ((A * Aᵀ)⁻¹.mulVec b)

/-- A finite multigraph with vertices `Fin (n+1)` and edges `Fin q`. -/
structure MGraph (n q : ℕ) where
  src : Fin q → Fin (n+1)
  tgt : Fin q → Fin (n+1)

namespace MGraph

variable {n q : ℕ} (G : MGraph n q)

/-- Undirected adjacency through some edge. -/
def Adj (u v : Fin (n+1)) : Prop :=
  ∃ i, (G.src i = u ∧ G.tgt i = v) ∨ (G.src i = v ∧ G.tgt i = u)

/-- Connectivity: every two vertices are joined by a walk. -/
def Connected : Prop := ∀ u v, Relation.ReflTransGen G.Adj u v

/-- Full signed incidence: `+1` at the start of the edge, `-1` at its end (`0` for a loop). -/
def inc (v : Fin (n+1)) (i : Fin q) : ℝ :=
  (if G.src i = v then 1 else 0) - (if G.tgt i = v then 1 else 0)

/-- Reduced incidence matrix: the row of the reference vertex `0` is deleted. -/
def redInc : Matrix (Fin n) (Fin q) ℝ := fun j i => G.inc j.succ i

/-- Full source vector `e_s - e_t`. -/
def bvec (s t : Fin (n+1)) (v : Fin (n+1)) : ℝ :=
  (if v = s then 1 else 0) - (if v = t then 1 else 0)

/-- Reduced source vector (reference row deleted). -/
def redB (s t : Fin (n+1)) : Fin n → ℝ := fun j => bvec s t j.succ

/-- Reorientation of the edges selected by `flip`. -/
def reorient (flip : Fin q → Prop) [DecidablePred flip] : MGraph n q where
  src i := if flip i then G.tgt i else G.src i
  tgt i := if flip i then G.src i else G.tgt i

/-- The graph reoriented along the unit current from `s` to `t`. -/
noncomputable def oriented (s t : Fin (n+1)) : MGraph n q :=
  G.reorient (fun i => current G.redInc (redB s t) i < 0)

/-- Integer signed incidence. -/
def incZ (v : Fin (n+1)) (i : Fin q) : ℤ :=
  (if G.src i = v then 1 else 0) - (if G.tgt i = v then 1 else 0)

/-- Integer reduced incidence matrix. -/
def redIncZ : Matrix (Fin n) (Fin q) ℤ := fun j i => G.incZ j.succ i

/-- Integer reduced source vector. -/
def redBZ (s t : Fin (n+1)) : Fin n → ℤ :=
  fun j => (if j.succ = s then 1 else 0) - (if j.succ = t then 1 else 0)

/-- `D = det (A Aᵀ)` over `ℤ`. -/
def detL : ℤ := (G.redIncZ * G.redIncZᵀ).det

/-- Integer Cramer numerator `N = (Aᵀ adj(A Aᵀ) b)_e`. -/
def numer (s t : Fin (n+1)) (e : Fin q) : ℤ :=
  (G.redIncZᵀ *ᵥ ((G.redIncZ * G.redIncZᵀ).adjugate *ᵥ redBZ s t)) e

end MGraph

/-- Darts: `(i, false)` is the end of edge `i` at `src i`, `(i, true)` the end at `tgt i`. -/
abbrev Dart (q : ℕ) := Fin q × Bool

/-- The edge involution α. -/
def Dart.flip {q : ℕ} (d : Dart q) : Dart q := (d.1, !d.2)

namespace MGraph

variable {n q : ℕ} (G : MGraph n q)

/-- The vertex at which a dart sits. -/
def dv (d : Dart q) : Fin (n+1) := if d.2 then G.tgt d.1 else G.src d.1

end MGraph

/-- **Genus-0 rotation-system certificate** for `G`, with `f + 1` faces. -/
structure RotCert {n q : ℕ} (G : MGraph n q) (f : ℕ) where
  /-- rotation of darts around each vertex -/
  rot : Dart q → Dart q
  rotInv : Dart q → Dart q
  left_inv : ∀ d, rotInv (rot d) = d
  right_inv : ∀ d, rot (rotInv d) = d
  /-- face labels -/
  face : Dart q → Fin (f+1)
  /-- `rot` stays at the vertex -/
  rot_vert : ∀ d, G.dv (rot d) = G.dv d
  /-- face labels are invariant under the face permutation φ = rot ∘ α -/
  face_phi : ∀ d, face (rot d.flip) = face d
  /-- vertex exactness: darts at one vertex form one rot-orbit -/
  vert_exact : ∀ d d', G.dv d = G.dv d' → ∃ k : Fin (2*q), rot^[(k:ℕ)] d = d'
  /-- face exactness: equal labels only within one φ-orbit -/
  face_exact : ∀ d d', face d = face d' → ∃ k : Fin (2*q), (fun x => rot x.flip)^[(k:ℕ)] d = d'
  /-- every label is a face -/
  face_surj : ∀ F, ∃ d, face d = F
  /-- genus 0: V − q + F = 2 -/
  euler : ((n:ℤ) + 1) - q + ((f:ℤ) + 1) = 2

namespace RotCert

variable {n q f : ℕ} {G : MGraph n q} (C : RotCert G f)

/-- The dual multigraph computed from the certificate: dual edge `i` goes from the face of
`(i,false)` to the face of `(i,true)`. -/
def dual : MGraph f q := ⟨fun i => C.face (i, false), fun i => C.face (i, true)⟩

end RotCert

/-- A capacitated network with arc costs; all lower bounds are 0. -/
structure Net (N α : Type) [Fintype α] where
  tail : α → N
  head : α → N
  cap : α → ℝ
  cost : α → ℝ

namespace Net

variable {N α : Type} [Fintype α] [DecidableEq N] (K : Net N α)

/-- Net outflow at node `v`. -/
def netOut (x : α → ℝ) (v : N) : ℝ :=
  ∑ a, ((if K.tail a = v then 1 else 0) - (if K.head a = v then 1 else 0)) * x a

/-- Feasible circulation: `0 ≤ x ≤ cap` and zero balance at every node. -/
def Feasible (x : α → ℝ) : Prop := (∀ a, 0 ≤ x a ∧ x a ≤ K.cap a) ∧ ∀ v, K.netOut x v = 0

/-- Sum of arc costs weighted by the flow. -/
def costOf (x : α → ℝ) : ℝ := ∑ a, K.cost a * x a

/-- Optimal (minimal) cost over feasible circulations. -/
noncomputable def opt : ℝ := sInf (K.costOf '' {x | K.Feasible x})

end Net

/-- Nodes: vertices ⊕ faces ⊕ `u_i` ⊕ `v_i`. -/
abbrev TNode (n d q : ℕ) := Fin (n+1) ⊕ (Fin (d+1) ⊕ (Fin q ⊕ Fin q))
/-- Arcs: observed ⊕ primal-in ⊕ primal-out ⊕ dual-in ⊕ dual-out ⊕ return. -/
abbrev TArc (q : ℕ) := Fin q ⊕ (Fin q ⊕ (Fin q ⊕ (Fin q ⊕ (Fin q ⊕ Unit))))

variable {n d q : ℕ}

section Topology

variable (G : MGraph n q) (Gd : MGraph d q) (s t : Fin (n+1))

/-- Tails of the shared topology. -/
def ttail : TArc q → TNode n d q
  | Sum.inl i => Sum.inr (Sum.inr (Sum.inl i))                              -- observed: u_i
  | Sum.inr (Sum.inl i) => Sum.inl (G.src i)                                -- primal in
  | Sum.inr (Sum.inr (Sum.inl i)) => Sum.inr (Sum.inr (Sum.inr i))          -- primal out: v_i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => Sum.inr (Sum.inl (Gd.src i)) -- dual in
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => Sum.inr (Sum.inr (Sum.inr i)) -- dual out
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))) => Sum.inl t          -- return t → s

/-- Heads of the shared topology. -/
def thead : TArc q → TNode n d q
  | Sum.inl i => Sum.inr (Sum.inr (Sum.inr i))                              -- observed: v_i
  | Sum.inr (Sum.inl i) => Sum.inr (Sum.inr (Sum.inl i))                    -- primal in: u_i
  | Sum.inr (Sum.inr (Sum.inl i)) => Sum.inl (G.tgt i)                      -- primal out
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => Sum.inr (Sum.inr (Sum.inl i)) -- dual in: u_i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => Sum.inr (Sum.inl (Gd.tgt i)) -- dual out
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))) => Sum.inl s          -- return t → s

/-- Capacities: observed arcs 1, primal connectors `cP`, dual connectors `cD`, return `cR`. -/
def tcap (cP cD cR : ℝ) : TArc q → ℝ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => cP
  | Sum.inr (Sum.inr (Sum.inl _)) => cP
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => cD
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => cD
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))) => cR

/-- Costs: observed arc `i` costs `cObs i`, the return arc `cR`, all others 0. -/
def tcost (cR : ℝ) (cObs : Fin q → ℝ) : TArc q → ℝ
  | Sum.inl i => cObs i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))) => cR
  | _ => 0

/-- The shared topology with given capacities and costs. -/
def topo (cap cost : TArc q → ℝ) : Net (TNode n d q) (TArc q) :=
  ⟨ttail G Gd t, thead G Gd s, cap, cost⟩

/-- Version A rewards return flow and disables dual connectors. -/
def netA : Net (TNode n d q) (TArc q) := topo G Gd s t (tcap 1 0 1) (tcost (-1) 0)

/-- Version B charges flow on edge `e` and disables primal connectors and return. -/
def netB (e : Fin q) : Net (TNode n d q) (TArc q) :=
  topo G Gd s t (tcap 0 1 0) (tcost 0 (fun i => if i = e then 1 else 0))

/-- The observation: flows on the observed arcs. -/
def obsOf (x : TArc q → ℝ) : Fin q → ℝ := fun i => x (Sum.inl i)

end Topology

/-- Shared additive tolerance on the *networks*: the two versions return circulations with
the same observation, each within `ε` of its own optimum. -/
def AdmissibleTransfer {N : Type} [DecidableEq N] (KA KB : Net N (TArc q)) (ε : ℝ) : Prop :=
  ∃ xA xB, KA.Feasible xA ∧ KB.Feasible xB ∧ obsOf xA = obsOf xB ∧
    KA.costOf xA - KA.opt ≤ ε ∧ KB.costOf xB - KB.opt ≤ ε

end PlanarCore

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
  sorry

end PalomarFlow
