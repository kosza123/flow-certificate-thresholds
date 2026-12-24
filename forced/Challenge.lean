module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Basic.Real.Basic

/-!
# Forced-entry costs under paired interval uncertainty

The input consists of finite vertex, arc and interaction sets. Arcs are
distinguished by their labels even when endpoints coincide. Each interaction
assigns a nonnegative weight to a pair of arcs. A rank increasing strictly
along arcs ensures that a walk from s to t visits each vertex at most once.
-/

@[expose] public section

namespace DagCycleAssignment.Subdivision

variable {V A : Type*}

/-- The list of arcs leads from u to v along the given orientations. -/
def IsWalk (tail head : A → V) : V → V → List A → Prop
  | u, v, [] => u = v
  | u, v, a :: l => tail a = u ∧ IsWalk tail head (head a) v l

end DagCycleAssignment.Subdivision

namespace DagCycleAssignment.Adapter

variable {V A J : Type*} [DecidableEq A]

/-- Indicator for membership in the path. -/
def ind (l : List A) (a : A) : ℝ := if a ∈ l then 1 else 0

variable [Fintype A] [Fintype J]

/-- The linear arc cost plus the contribution from the scenario θ. -/
def pathCost (arcA arcB : J → A) (α : A → ℝ) (β θ : J → ℝ) (l : List A) : ℝ :=
  ∑ a, α a * ind l a + ∑ j, (θ j * ind l (arcA j) + (β j - θ j) * ind l (arcB j))

/-- The linear arc cost plus a penalty for each pair used jointly. -/
def quadCost (arcA arcB : J → A) (α : A → ℝ) (β : J → ℝ) (l : List A) : ℝ :=
  ∑ a, α a * ind l a + ∑ j, β j * ind l (arcA j) * ind l (arcB j)

/-- Total assignment cost, including fractional assignments. -/
def dot {n : Type*} [Fintype n] (C X : n → n → ℝ) : ℝ := ∑ x, ∑ y, C x y * X x y

end DagCycleAssignment.Adapter

namespace PalomarForced

open DagCycleAssignment.Subdivision DagCycleAssignment.Adapter

/-- A nonnegative quadratic shortest-path instance on a finite ranked DAG
admits a complete assignment instance of size |V| + |A| + 4 |J|. The unknown
lengths specify the extra indices, C the cost matrix, R and S the matching
of uncertain entries, and u the row prices. All column prices are zero.
Forcing the entry (t,s) costs exactly δ plus the linear path minimum in each
scenario. Minimizing also over scenarios gives δ plus the quadratic minimum. -/
theorem exact_reduction {V A J : Type*} [DecidableEq A] [Fintype J] [Fintype A]
    [Fintype V] [DecidableEq V] (tail head : A → V) (arcA arcB : J → A)
    {s t : V} {α : A → ℝ} {β : J → ℝ} {δ : ℝ} (hst : s ≠ t)
    (hα : ∀ a, 0 ≤ α a) (hβ : ∀ j, 0 ≤ β j) (hδ : 0 < δ)
    {N : ℕ} (rank : V → Fin N) (hA : ∀ a, rank (tail a) < rank (head a))
    (hpath : ∃ l, IsWalk tail head s t l) :
    ∃ length : A → ℕ,
    let I := V ⊕ (Σ a : A, Fin (length a + 1))
    ∃ (C : (J → ℝ) → I → I → ℝ) (R S : J × Bool → I) (u : (J → ℝ) → I → ℝ),
      (∀ θ, C θ (Sum.inl t) (Sum.inl s) = δ) ∧
      Fintype.card I = Fintype.card V + Fintype.card A + 4 * Fintype.card J ∧
      -- Every parameter enters precisely two entries with coefficient +1.
      (∀ θ x y, C θ x y = C (fun _ => 0) x y
        + ∑ p : J × Bool, θ p.1 * (if x = R p ∧ y = S p then 1 else 0)) ∧
      (∀ p, R p = S p ↔ p.2 = false) ∧
      Function.Injective R ∧ Function.Injective S ∧
      (∀ θ : J → ℝ, (∀ j, 0 ≤ θ j ∧ θ j ≤ β j) →
        (∀ x y, 0 ≤ C θ x y) ∧
        -- Dual feasibility, equality on the diagonal and equality of costs.
        ((∀ x y, u θ x + 0 ≤ C θ x y) ∧ (∀ x, u θ x + 0 = C θ x x) ∧
          (∑ x, u θ x + ∑ _x : I, (0 : ℝ) = ∑ x, C θ x x)) ∧
        (∀ X : Matrix I I ℝ, X ∈ doublyStochastic ℝ I → X ≠ 1 →
          (∑ x, C θ x x) < dot (C θ) X) ∧
        (∃ m, IsLeast {x : ℝ | ∃ l, IsWalk tail head s t l ∧
              x = δ + pathCost arcA arcB α β θ l} m ∧
          IsLeast {x : ℝ | ∃ X : Matrix I I ℝ, X ∈ doublyStochastic ℝ I ∧
            X (Sum.inl t) (Sum.inl s) = 1 ∧ x = dot (C θ) X - ∑ i, C θ i i} m)) ∧
      (∃ m, IsLeast {x : ℝ | ∃ l, IsWalk tail head s t l ∧
            x = δ + quadCost arcA arcB α β l} m ∧
        IsLeast {x : ℝ | ∃ θ : J → ℝ, (∀ j, 0 ≤ θ j ∧ θ j ≤ β j) ∧
          ∃ X : Matrix I I ℝ, X ∈ doublyStochastic ℝ I ∧
            X (Sum.inl t) (Sum.inl s) = 1 ∧ x = dot (C θ) X - ∑ i, C θ i i} m) := by
  sorry

end PalomarForced
