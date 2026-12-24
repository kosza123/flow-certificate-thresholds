module

public import Mathlib
public import KStruct.Simple

/-!
# Extremal spanning trees at a fixed edge count

Fix the number of labelled edges, allowing the vertex set to vary. We compare
all finite loopless undirected multigraphs, including those with parallel edges.
Every maximiser has maximum degree at most five. A simple maximiser exists
exactly when the edge count differs from two and four. The second assertion
is existential and allows other maximisers to have parallel edges.

These statements correspond to the theorems labelled `thm:delta5` and
`thm:simple` in Filip Majchrzak's *Graphs with the Most Spanning Trees for a
Given Number of Edges*, DOI 10.5281/zenodo.25027732. The question restricted
to planar competitors is outside this comparison.
-/

@[expose] public section

open Finset

namespace PalomarDelta5

variable {V E : Type}

/-- An undirected edge with a label in F joins x and y. -/
def Adj (src tgt : E → V) (F : Finset E) (x y : V) : Prop :=
  ∃ e ∈ F, (src e = x ∧ tgt e = y) ∨ (src e = y ∧ tgt e = x)

/-- A finite walk from the first vertex to the second using only edges in F. -/
def Conn (src tgt : E → V) (F : Finset E) : V → V → Prop :=
  Relation.ReflTransGen (Adj src tgt F)

/-- A spanning tree joins every two vertices and has one fewer edge than vertices. -/
def IsTree [Fintype V] (src tgt : E → V) (T : Finset E) : Prop :=
  T.card + 1 = Fintype.card V ∧ ∀ x y, Conn src tgt T x y

open scoped Classical in
/-- Count spanning trees as subsets of the labelled edges. -/
noncomputable def numTrees [Fintype V] [Fintype E] (src tgt : E → V) : ℕ :=
  ((univ : Finset (Finset E)).filter fun T => IsTree src tgt T).card

/-- No finite loopless competitor with the same edge count has more spanning trees. -/
def IsMaxTrees [Fintype V] [Fintype E] (src tgt : E → V) : Prop :=
  ∀ (V' E' : Type) [Fintype V'] [Fintype E'] [DecidableEq V'] (src' tgt' : E' → V'),
    Fintype.card E' = Fintype.card E → (∀ e, src' e ≠ tgt' e) →
      numTrees src' tgt' ≤ numTrees src tgt

/-- The set of spanning-tree counts attainable by loopless multigraphs with m edges. -/
def treeCounts (m : ℕ) : Set ℕ :=
  {n | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (src tgt : E → V),
    Fintype.card E = m ∧ (∀ e, src e ≠ tgt e) ∧ numTrees src tgt = n}

/-- The largest attainable count. The set is nonempty and bounded by two to the power m. -/
noncomputable def Tmax (m : ℕ) : ℕ := sSup (treeCounts m)

/-- The number of edge labels with endpoints u and w, in either order. -/
def mult [Fintype E] [DecidableEq V] (src tgt : E → V) (u w : V) : ℕ :=
  (univ.filter fun e => (src e = u ∧ tgt e = w) ∨ (src e = w ∧ tgt e = u)).card

/-- No two edges have the same unordered endpoints. Looplessness is a separate condition. -/
def IsSimple [Fintype E] [DecidableEq V] (src tgt : E → V) : Prop :=
  ∀ u w, mult src tgt u w ≤ 1

/-- Every vertex of every loopless maximiser is incident with at most five edges. -/
theorem degree_le_five_of_maxTrees [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (src tgt : E → V) (hloop : ∀ e, src e ≠ tgt e)
    (hmax : IsMaxTrees src tgt) (v : V) :
    (univ.filter fun e => src e = v ∨ tgt e = v).card ≤ 5 := by
  exact Delta5.degree_le_five_of_maxTrees src tgt hloop hmax v

/-- A simple loopless graph attains the unrestricted maximum exactly for m outside {2,4}. -/
theorem simple_Tmax_iff (m : ℕ) :
    (∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq V) (_ : DecidableEq E)
      (src tgt : E → V), Fintype.card E = m ∧ (∀ e, src e ≠ tgt e) ∧
        numTrees src tgt = Tmax m ∧ IsSimple src tgt) ↔ m ≠ 2 ∧ m ≠ 4 := by
  exact KStruct.simple_Tmax_iff m

end PalomarDelta5
