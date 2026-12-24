module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Order.Field.Rat

/-!
# Proper harmonic circle colourings of cubic graphs assembled from chains

Theorem 9.37 in the explicit normal form of Remark 9.41 of Filip Majchrzak,
*Harmonic circle colourings of graphs and the even-clique conjecture*
(DOI 10.5281/zenodo.25027772). Use rational representatives modulo one.
The nontrivial chain is fixed on edge 12. The remaining five chains may be wires.
-/

@[expose] public section

namespace Wheatstone
section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
/-- `x ∈ ℤ`. -/
def IsInt (x : K) : Prop := ∃ n : ℤ, x = n

end

namespace Graph

variable {V W X : Type*}

/-! ### Edge lists and incidence sums -/
/-- The image of the edge list `E` under the vertex map `g`. -/
def emap (g : V → W) (E : List (V × V)) : List (W × W) := E.map fun e => (g e.1, g e.2)

open Classical in
/-- `incSum f E v = Σ_{edges vu} f v u`: every listed pair `(a, b)` contributes `f a b` if `a = v`
and `f b a` if `b = v` (so multi-edges count with multiplicity). -/
noncomputable def incSum {M : Type*} [AddCommMonoid M] (f : V → V → M) (E : List (V × V))
    (v : V) : M :=
  (E.map fun e => (if e.1 = v then f e.1 e.2 else 0) + (if e.2 = v then f e.2 e.1 else 0)).sum

/-! ### Outflow, degree, properness, simplicity -/

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
/-- The outflow `Σ_{edges vu} (c v - c u) = (L c)(v)` of the colouring `c` at `v`.  The colouring
is harmonic (modulo 1) at `v` iff this is an integer; at a port it is the port current. -/
noncomputable def flowAt (c : V → K) (E : List (V × V)) (v : V) : K :=
  incSum (fun a b => c a - c b) E v
/-- The degree of `v`, counting multi-edges with multiplicity (a loop counts twice). -/
noncomputable def degAt (E : List (V × V)) (v : V) : ℕ := incSum (fun _ _ => 1) E v
/-- `c` is proper: `c u - c v ∉ ℤ` for every edge `uv`. -/
def Proper (c : V → K) (E : List (V × V)) : Prop := ∀ e ∈ E, ¬ IsInt (c e.1 - c e.2)
/-- No loops. -/
def Loopless (E : List (V × V)) : Prop := ∀ e ∈ E, e.1 ≠ e.2
/-- Two listed pairs are the same edge (in either orientation). -/
def SameEdge (e f : V × V) : Prop := (e.1 = f.1 ∧ e.2 = f.2) ∨ (e.1 = f.2 ∧ e.2 = f.1)
/-- A simple graph: no loops, and no two listed pairs with the same two ends. -/
def Simple (E : List (V × V)) : Prop := Loopless E ∧ E.Pairwise fun e f => ¬ SameEdge e f

/-! ### Two-terminal networks -/
/-- Vertices of a two-terminal network: the ports `p`, `q` and the inner vertices `inn i`. -/
inductive TV (I : Type) : Type where
  | p : TV I
  | q : TV I
  | inn : I → TV I
/-- A single wire `pq`. -/
def wireE (I : Type) : List (TV I × TV I) := [(.p, .q)]
/-- The colouring of a wire with drop `J`. -/
def wireColour {I : Type} (J : K) : TV I → K
  | .p => J
  | .q => 0
  | .inn _ => 0

/-! ### Series composition `e A N` (Lemma 9.31) -/
/-- Inner vertices of `e A N`: the ports `x`, `y` of `A`, the inner vertices of `A`, and the inner
vertices of `N`. -/
inductive CInner (IA IN : Type) : Type where
  | x : CInner IA IN
  | y : CInner IA IN
  | inA : IA → CInner IA IN
  | inN : IN → CInner IA IN

section cons
variable {IA IN : Type}
/-- `A` sits between `x` and `y`. -/
def embA : TV IA → TV (CInner IA IN)
  | .p => .inn .x
  | .q => .inn .y
  | .inn i => .inn (.inA i)
/-- `N` sits between `y` and the port `q`. -/
def embN : TV IN → TV (CInner IA IN)
  | .p => .inn .y
  | .q => .q
  | .inn i => .inn (.inN i)
/-- The series composition `e A N`: the wire `p x`, then `A` from `x` to `y`, then `N` from `y`
to `q`. -/
def consE (EA : List (TV IA × TV IA)) (EN : List (TV IN × TV IN)) :
    List (TV (CInner IA IN) × TV (CInner IA IN)) :=
  (.p, .inn .x) :: (emap embA EA ++ emap embN EN)

end cons

/-! ### Pieces `K(N_xa, N_xb, N_ab, N_ay, N_by)` (Lemma 9.32) -/
/-- Inner vertices of a piece: the middle vertices `a`, `b` and the inner vertices of the five
chains `N_xa, N_xb, N_ab, N_ay, N_by` (in this order).  The ports are `x = p` and `y = q`. -/
inductive PInner (I1 I2 I3 I4 I5 : Type) : Type where
  | a : PInner I1 I2 I3 I4 I5
  | b : PInner I1 I2 I3 I4 I5
  | i1 : I1 → PInner I1 I2 I3 I4 I5
  | i2 : I2 → PInner I1 I2 I3 I4 I5
  | i3 : I3 → PInner I1 I2 I3 I4 I5
  | i4 : I4 → PInner I1 I2 I3 I4 I5
  | i5 : I5 → PInner I1 I2 I3 I4 I5

section piece
variable {I1 I2 I3 I4 I5 : Type}
/-- `N_xa` sits between `x = p` and `a`. -/
def emb1 : TV I1 → TV (PInner I1 I2 I3 I4 I5)
  | .p => .p
  | .q => .inn .a
  | .inn i => .inn (.i1 i)
/-- `N_xb` sits between `x = p` and `b`. -/
def emb2 : TV I2 → TV (PInner I1 I2 I3 I4 I5)
  | .p => .p
  | .q => .inn .b
  | .inn i => .inn (.i2 i)
/-- `N_ab` sits between `a` and `b`. -/
def emb3 : TV I3 → TV (PInner I1 I2 I3 I4 I5)
  | .p => .inn .a
  | .q => .inn .b
  | .inn i => .inn (.i3 i)
/-- `N_ay` sits between `a` and `y = q`. -/
def emb4 : TV I4 → TV (PInner I1 I2 I3 I4 I5)
  | .p => .inn .a
  | .q => .q
  | .inn i => .inn (.i4 i)
/-- `N_by` sits between `b` and `y = q`. -/
def emb5 : TV I5 → TV (PInner I1 I2 I3 I4 I5)
  | .p => .inn .b
  | .q => .q
  | .inn i => .inn (.i5 i)
/-- The piece `K(N_xa, N_xb, N_ab, N_ay, N_by)`: `K_4 - xy` on `x, a, b, y` with its five edges
replaced by the networks `E₁, …, E₅`, glued at the corresponding terminals. -/
def pieceE (E1 : List (TV I1 × TV I1)) (E2 : List (TV I2 × TV I2)) (E3 : List (TV I3 × TV I3))
    (E4 : List (TV I4 × TV I4)) (E5 : List (TV I5 × TV I5)) :
    List (TV (PInner I1 I2 I3 I4 I5) × TV (PInner I1 I2 I3 I4 I5)) :=
  emap emb1 E1 ++ emap emb2 E2 ++ emap emb3 E3 ++ emap emb4 E4 ++ emap emb5 E5

end piece

/-! ### `K_4` with its six edges replaced by networks (Theorem 9.37) -/
/-- Vertices of `K_4` on `u_1, …, u_4` with each edge `u_i u_j` replaced by a network: the four
branch vertices and the inner vertices of the six networks `N_12, N_13, N_14, N_34, N_32, N_42`
(`N_ij` runs from `u_i` to `u_j`). -/
inductive K4V (I12 I13 I14 I34 I32 I42 : Type) : Type where
  | u1 : K4V I12 I13 I14 I34 I32 I42
  | u2 : K4V I12 I13 I14 I34 I32 I42
  | u3 : K4V I12 I13 I14 I34 I32 I42
  | u4 : K4V I12 I13 I14 I34 I32 I42
  | i12 : I12 → K4V I12 I13 I14 I34 I32 I42
  | i13 : I13 → K4V I12 I13 I14 I34 I32 I42
  | i14 : I14 → K4V I12 I13 I14 I34 I32 I42
  | i34 : I34 → K4V I12 I13 I14 I34 I32 I42
  | i32 : I32 → K4V I12 I13 I14 I34 I32 I42
  | i42 : I42 → K4V I12 I13 I14 I34 I32 I42

section k4
variable {I12 I13 I14 I34 I32 I42 : Type}
/-- `N_12` from `u_1` to `u_2`. -/
def g12 : TV I12 → K4V I12 I13 I14 I34 I32 I42
  | .p => .u1
  | .q => .u2
  | .inn i => .i12 i
/-- `N_13` from `u_1` to `u_3`. -/
def g13 : TV I13 → K4V I12 I13 I14 I34 I32 I42
  | .p => .u1
  | .q => .u3
  | .inn i => .i13 i
/-- `N_14` from `u_1` to `u_4`. -/
def g14 : TV I14 → K4V I12 I13 I14 I34 I32 I42
  | .p => .u1
  | .q => .u4
  | .inn i => .i14 i
/-- `N_34` from `u_3` to `u_4`. -/
def g34 : TV I34 → K4V I12 I13 I14 I34 I32 I42
  | .p => .u3
  | .q => .u4
  | .inn i => .i34 i
/-- `N_32` from `u_3` to `u_2`. -/
def g32 : TV I32 → K4V I12 I13 I14 I34 I32 I42
  | .p => .u3
  | .q => .u2
  | .inn i => .i32 i
/-- `N_42` from `u_4` to `u_2`. -/
def g42 : TV I42 → K4V I12 I13 I14 I34 I32 I42
  | .p => .u4
  | .q => .u2
  | .inn i => .i42 i
/-- `K_4` on `u_1, …, u_4` with the edge `u_i u_j` replaced by the network `E_ij` (from `u_i` to
`u_j`), glued at the branch vertices. -/
def k4E (E12 : List (TV I12 × TV I12)) (E13 : List (TV I13 × TV I13))
    (E14 : List (TV I14 × TV I14)) (E34 : List (TV I34 × TV I34))
    (E32 : List (TV I32 × TV I32)) (E42 : List (TV I42 × TV I42)) :
    List (K4V I12 I13 I14 I34 I32 I42 × K4V I12 I13 I14 I34 I32 I42) :=
  emap g12 E12 ++ emap g13 E13 ++ emap g14 E14 ++ emap g34 E34 ++ emap g32 E32 ++ emap g42 E42

end k4

end Graph

namespace Net

mutual
/-- A chain `e A_1 e A_2 ⋯ A_k e`: `wire` is a single wire `e` (`k = 0`), and `cons A N` is
`e A N`, a wire followed by the piece `A` and then by the chain `N`. -/
inductive Chain : Type where
  | wire : Chain
  | cons : Piece → Chain → Chain
/-- A piece `K(N_xa, N_xb, N_ab, N_ay, N_by)`: `K_4 - xy` on `x, a, b, y` with each of its five
edges replaced by a chain; its ports are `x` and `y`. -/
inductive Piece : Type where
  | mk : Chain → Chain → Chain → Chain → Chain → Piece
end
/-- `K_4` on `u_1, …, u_4` with root chains, numbered so that the root chain of `e_0 = u_1 u_2` is
non-trivial: `N_{e_0} = e A_1 N_rest`.  The other five root chains are named by their ends, in the
direction in which `S_0 = K(N_13, N_14, N_34, N_32, N_42)` traverses them. -/
structure RootK4 : Type where
  A1 : Piece
  Nrest : Chain
  N13 : Chain
  N14 : Chain
  N34 : Chain
  N32 : Chain
  N42 : Chain

namespace RootK4

variable (G : RootK4)
/-- The non-trivial root chain `N_{e_0} = (u_1 x_1) N'`. -/
def Ne0 : Chain := .cons G.A1 G.Nrest

end RootK4

open Graph

/-! ### The explicit graphs -/

mutual
/-- The inner vertices of the graph of a chain: none for a wire; for `e A N` the ports `x`, `y`
of `A`, the inner vertices of `A` and those of `N`. -/
def Chain.Inner : Chain → Type
  | .wire => Empty
  | .cons A N => CInner A.Inner N.Inner
/-- The inner vertices of the graph of a piece `K(N_xa, …, N_by)`: `a`, `b`, and the inner
vertices of the five chains. -/
def Piece.Inner : Piece → Type
  | .mk nxa nxb nab nay nby => PInner nxa.Inner nxb.Inner nab.Inner nay.Inner nby.Inner
end

mutual
/-- The edge list of the graph of a chain, a two-terminal multigraph on `TV N.Inner` with ports
`p`, `q`. -/
def Chain.E : (N : Chain) → List (TV N.Inner × TV N.Inner)
  | .wire => wireE Empty
  | .cons A N => consE A.E N.E
/-- The edge list of the graph of a piece, a two-terminal multigraph on `TV A.Inner` with ports
`x = p`, `y = q`. -/
def Piece.E : (A : Piece) → List (TV A.Inner × TV A.Inner)
  | .mk nxa nxb nab nay nby => pieceE nxa.E nxb.E nab.E nay.E nby.E
end

/-! ### Theorem 9.37 on graphs -/

namespace RootK4

variable (G : RootK4)
/-- The vertices of `G`: `u_1, …, u_4` and the inner vertices of the six root chains. -/
abbrev V : Type :=
  K4V G.Ne0.Inner G.N13.Inner G.N14.Inner G.N34.Inner G.N32.Inner G.N42.Inner
/-- The edges of `G`: `K_4` on `u_1, …, u_4` with `u_1 u_2` replaced by `N_12 = e A_1 N_rest` and
`u_i u_j` replaced by `N_ij` (from `u_i` to `u_j`) for the other five edges. -/
def E : List (G.V × G.V) := k4E G.Ne0.E G.N13.E G.N14.E G.N34.E G.N32.E G.N42.E

end RootK4
end Net
end Wheatstone

namespace PalomarHarmonic

open Wheatstone.Graph
/-- The expanded graph is simple and cubic. It admits rational labels for which the
outflow at every vertex is integral and every edge joins distinct labels modulo one. -/
theorem phc_cubic_rat (G : Wheatstone.Net.RootK4) :
    Simple G.E ∧ (∀ v : G.V, degAt G.E v = 3) ∧
    ∃ c : G.V → ℚ, (∀ v, Wheatstone.IsInt (flowAt c G.E v)) ∧ Proper c G.E :=
  by sorry

end PalomarHarmonic
