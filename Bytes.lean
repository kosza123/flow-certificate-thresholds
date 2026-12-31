import Minimum
import Mathlib.Data.Finset.Sort

/-!
A total specification of certificate acceptance, with an explicit recursion
bound. The proof works for arbitrary byte arrays. It uses the mathematical
representative directly and is distinct from the optimized executable.
-/

namespace M8Bytes
open M8Weight M8Link
open M8Fiber (D)
attribute [local irreducible] M8Fiber.D

/-- Fields are little endian. Bounds are checked by the enclosing record. -/
def readLE (b : ByteArray) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (if h : i < b.size then (b.get i h).toNat else 0) +
              256 * readLE b (i+1) n

def positions (S : State) (ρ : Fin 432 → Fin 432) : Finset (Fin 432) :=
  Finset.univ.filter fun x => 0 < (S x).demand ∧ ρ x = x

/-- One weight per live fixed point, in increasing order. -/
def weights (b : ByteArray) (i width : ℕ) (S : State) (ρ : Fin 432 → Fin 432) : Weight :=
  fun x =>
    let R := positions S ρ
    if ρ x ∈ R then
      readLE b (i + width * (R.filter (fun y => y < ρ x)).card) width
    else 0

def children (f : ℕ → ℕ → Option ℕ) : List ℕ → ℕ → Option ℕ
  | [], i => some i
  | x :: xs, i => (f x i).bind (children f xs)

theorem each_child {f : ℕ → ℕ → Option ℕ} {xs : List ℕ} {i j : ℕ}
    (h : children f xs i = some j) :
    ∀ x ∈ xs, ∃ l r, f x l = some r := by
  induction xs generalizing i with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨k, hk, hs⟩ := Option.bind_eq_some_iff.mp h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | ht
    · exact ⟨i,k,hk⟩
    · exact ih hs x ht

def fieldWidth (d : ℕ) := if d = 0 then 4 else d

/-- At every node, return the offset just after the subtree, or reject.
There are 72 moduli left at the root and at most 73 levels including a leaf. -/
noncomputable def parse (b : ByteArray) :
    ℕ → Finset ℕ → (ℕ → ℕ) → ℕ → Option ℕ
  | 0, _, _, _ => none
  | fuel+1, A, a, i =>
    if i+2 ≤ b.size ∧ ∃ x, 0 < (stateOf A a x).demand then
      let d := readLE b i 2
      if d ≤ 2 then
        let width := fieldWidth d
        let endPos := i+2 + width * (positions (stateOf A a) (rep A a)).card
        let w := weights b (i+2) width (stateOf A a) (rep A a)
        if endPos ≤ b.size ∧
            (∑ e ∈ D \ A, cap (stateOf A a) w e) < W (stateOf A a) w
          then some endPos else none
      else if d ∈ D \ A then
        children (fun u => parse b fuel (insert d A) (Function.update a d u))
          (branches (stateOf A a) d (rep A a)).sort (i+2)
      else none
    else none

theorem parse_sound (b : ByteArray) (fuel : ℕ) (A : Finset ℕ) (a : ℕ → ℕ)
    (i j : ℕ) (h : parse b fuel A a i = some j) : Tree A a := by
  induction fuel generalizing A a i j with
  | zero => simp [parse] at h
  | succ fuel ih =>
    rw [parse] at h
    split at h
    · next active =>
      dsimp only at h
      split at h
      · split at h
        · next hgap => exact .leaf _ hgap.2
        · contradiction
      · split at h
        · next hd =>
          refine .split _ hd active.2 ?_
          intro u hu
          obtain ⟨l,r,hr⟩ := each_child h u ((Finset.mem_sort _).mpr hu)
          exact ih _ _ l r hr
        · contradiction
    · contradiction

def Accepted (b : ByteArray) : Prop :=
  parse b 73 {8} (fun _ => 0) 0 = some b.size

theorem tree_of_accepted {b : ByteArray} (h : Accepted b) : M8Minimum.RootTree :=
  parse_sound b 73 {8} (fun _ => 0) 0 b.size h

theorem exclusion_of_accepted {b : ByteArray} (h : Accepted b) :
    ¬ M8Minimum.Realized 15120 :=
  M8Minimum.exclude_15120 (tree_of_accepted h)

end M8Bytes

