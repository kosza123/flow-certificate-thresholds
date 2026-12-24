module

public import RitNormBound

/-!
# Circuits with shared gates

The delivered theorems model circuits as expression trees (`Circuit`).  A circuit in the usual
sense is a straight-line program: a list of gates, each gate a constant, an input, or an operation
on two earlier gates.  This file unfolds a program into expression trees and proves:

* `unfold_eval`: the unfolded trees compute the values of the gates of the program, in every
  commutative ring;
* `unfold_size_lt`: every unfolded tree of a program with `g` gates has fewer than `2 ^ (g + 1)`
  nodes;
* `unfold_maxConst_le`: the constants of the unfolded trees are constants of the program (or `0`).

So the height bounds stated with `Circuit.size` apply to a program with `g` gates with
`size ≤ 2 ^ (g + 1)`.
-/

@[expose] public section

namespace Rit

/-- Gates of a straight-line program; arguments of `add`, `sub`, `mul` are indices of earlier
gates (an index that is out of range is read as the constant `0`). -/
inductive SLPGate (n : ℕ) : Type where
  | const : ℤ → SLPGate n
  | input : Fin n → SLPGate n
  | add : ℕ → ℕ → SLPGate n
  | sub : ℕ → ℕ → SLPGate n
  | mul : ℕ → ℕ → SLPGate n

namespace SLPGate

variable {n : ℕ}

/-- The expression tree of one gate, given the trees of the earlier gates. -/
def tree (acc : List (Circuit n)) : SLPGate n → Circuit n
  | .const c => .const c
  | .input i => .input i
  | .add i j => .add (acc.getD i (.const 0)) (acc.getD j (.const 0))
  | .sub i j => .sub (acc.getD i (.const 0)) (acc.getD j (.const 0))
  | .mul i j => .mul (acc.getD i (.const 0)) (acc.getD j (.const 0))

/-- The value of one gate, given the values of the earlier gates. -/
def value {S : Type*} [CommRing S] (v : Fin n → S) (acc : List S) : SLPGate n → S
  | .const c => (c : S)
  | .input i => v i
  | .add i j => acc.getD i 0 + acc.getD j 0
  | .sub i j => acc.getD i 0 - acc.getD j 0
  | .mul i j => acc.getD i 0 * acc.getD j 0

/-- Absolute value of the constant of a gate (`0` for other gates). -/
def constAbs : SLPGate n → ℕ
  | .const c => c.natAbs
  | _ => 0

end SLPGate

variable {n : ℕ}

/-- Trees of all gates of a program, appended to `acc`. -/
def unfoldAux : List (SLPGate n) → List (Circuit n) → List (Circuit n)
  | [], acc => acc
  | g :: P, acc => unfoldAux P (acc ++ [g.tree acc])

/-- Values of all gates of a program, appended to `acc`. -/
def evalAux {S : Type*} [CommRing S] (v : Fin n → S) : List (SLPGate n) → List S → List S
  | [], acc => acc
  | g :: P, acc => evalAux v P (acc ++ [g.value v acc])

/-- Trees of all gates of a program. -/
def unfold (P : List (SLPGate n)) : List (Circuit n) := unfoldAux P []

/-- Values of all gates of a program. -/
def evalProgram {S : Type*} [CommRing S] (v : Fin n → S) (P : List (SLPGate n)) : List S :=
  evalAux v P []

theorem getD_eval {S : Type*} [CommRing S] (v : Fin n → S) (acc : List (Circuit n)) (i : ℕ) :
    (acc.map (Circuit.eval v)).getD i 0 = (acc.getD i (.const 0)).eval v := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases acc[i]? <;> simp [Circuit.eval]

theorem tree_eval {S : Type*} [CommRing S] (v : Fin n → S) (acc : List (Circuit n))
    (g : SLPGate n) : (g.tree acc).eval v = g.value v (acc.map (Circuit.eval v)) := by
  cases g <;> simp only [SLPGate.tree, SLPGate.value, Circuit.eval, getD_eval]

theorem unfoldAux_eval {S : Type*} [CommRing S] (v : Fin n → S) (P : List (SLPGate n))
    (acc : List (Circuit n)) :
    (unfoldAux P acc).map (Circuit.eval v) = evalAux v P (acc.map (Circuit.eval v)) := by
  induction P generalizing acc with
  | nil => rfl
  | cons g P ih =>
    rw [unfoldAux, evalAux, ih, List.map_append, List.map_singleton, tree_eval]

/-- **The unfolded trees compute the program.** -/
theorem unfold_eval {S : Type*} [CommRing S] (v : Fin n → S) (P : List (SLPGate n)) :
    (unfold P).map (Circuit.eval v) = evalProgram v P := by
  rw [unfold, evalProgram, unfoldAux_eval]
  rfl

theorem getD_size_lt {acc : List (Circuit n)} {L : ℕ} (h : ∀ t ∈ acc, t.size < 2 ^ (L + 1))
    (i : ℕ) : (acc.getD i (.const 0)).size < 2 ^ (L + 1) := by
  rw [List.getD_eq_getElem?_getD]
  cases hget : acc[i]? with
  | none =>
    show 1 < 2 ^ (L + 1)
    exact Nat.one_lt_two_pow (by omega)
  | some t => exact h t (List.mem_of_getElem? hget)

theorem tree_size_lt {acc : List (Circuit n)} {L : ℕ} (h : ∀ t ∈ acc, t.size < 2 ^ (L + 1))
    (g : SLPGate n) : (g.tree acc).size < 2 ^ (L + 2) := by
  have h2 : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by rw [pow_succ]; ring
  have h1 : 1 < 2 ^ (L + 2) := Nat.one_lt_two_pow (by omega)
  cases g with
  | const c => exact h1
  | input i => exact h1
  | add i j =>
    have := getD_size_lt h i; have := getD_size_lt h j
    simp only [SLPGate.tree, Circuit.size]; omega
  | sub i j =>
    have := getD_size_lt h i; have := getD_size_lt h j
    simp only [SLPGate.tree, Circuit.size]; omega
  | mul i j =>
    have := getD_size_lt h i; have := getD_size_lt h j
    simp only [SLPGate.tree, Circuit.size]; omega

theorem unfoldAux_size_lt (P : List (SLPGate n)) (acc : List (Circuit n))
    (h : ∀ t ∈ acc, t.size < 2 ^ (acc.length + 1)) :
    ∀ t ∈ unfoldAux P acc, t.size < 2 ^ (acc.length + P.length + 1) := by
  induction P generalizing acc with
  | nil => simpa [unfoldAux] using h
  | cons g P ih =>
    intro t ht
    have h' : ∀ t ∈ acc ++ [g.tree acc], t.size < 2 ^ ((acc ++ [g.tree acc]).length + 1) := by
      intro u hu
      rw [List.length_append, List.length_singleton]
      rcases List.mem_append.mp hu with hu | hu
      · exact (h u hu).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
      · rw [List.mem_singleton.mp hu]
        exact tree_size_lt h g
    have := ih _ h' t ht
    rw [List.length_append, List.length_singleton] at this
    rw [List.length_cons]
    convert this using 2
    omega

/-- **Size of the unfolding.** Every unfolded tree of a program with `g` gates has fewer than
`2 ^ (g + 1)` nodes. -/
theorem unfold_size_lt (P : List (SLPGate n)) {t : Circuit n} (ht : t ∈ unfold P) :
    t.size < 2 ^ (P.length + 1) := by
  have := unfoldAux_size_lt P [] (by simp) t ht
  simpa using this

theorem getD_maxConst_le {acc : List (Circuit n)} {M : ℕ} (h : ∀ t ∈ acc, t.maxConst ≤ M)
    (i : ℕ) : (acc.getD i (.const 0)).maxConst ≤ M := by
  rw [List.getD_eq_getElem?_getD]
  cases hget : acc[i]? with
  | none => exact Nat.zero_le _
  | some t => exact h t (List.mem_of_getElem? hget)

theorem unfoldAux_maxConst_le (P : List (SLPGate n)) (acc : List (Circuit n)) (M : ℕ)
    (hP : ∀ g ∈ P, g.constAbs ≤ M) (h : ∀ t ∈ acc, t.maxConst ≤ M) :
    ∀ t ∈ unfoldAux P acc, t.maxConst ≤ M := by
  induction P generalizing acc with
  | nil => simpa [unfoldAux] using h
  | cons g P ih =>
    apply ih _ (fun g' hg' => hP g' (List.mem_cons_of_mem _ hg'))
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact h u hu
    · rw [List.mem_singleton.mp hu]
      have hg := hP g List.mem_cons_self
      cases g with
      | const c => simpa [SLPGate.tree, Circuit.maxConst, SLPGate.constAbs] using hg
      | input i => simp [SLPGate.tree, Circuit.maxConst]
      | add i j =>
        simp only [SLPGate.tree, Circuit.maxConst]
        exact max_le (getD_maxConst_le h i) (getD_maxConst_le h j)
      | sub i j =>
        simp only [SLPGate.tree, Circuit.maxConst]
        exact max_le (getD_maxConst_le h i) (getD_maxConst_le h j)
      | mul i j =>
        simp only [SLPGate.tree, Circuit.maxConst]
        exact max_le (getD_maxConst_le h i) (getD_maxConst_le h j)

/-- **Constants of the unfolding.** -/
theorem unfold_maxConst_le (P : List (SLPGate n)) (M : ℕ) (hP : ∀ g ∈ P, g.constAbs ≤ M)
    {t : Circuit n} (ht : t ∈ unfold P) : t.maxConst ≤ M :=
  unfoldAux_maxConst_le P [] M hP (by simp) t ht

/-- For a program with fewer than `σ` gates whose constants are at most `2 ^ σ` in absolute value,
every unfolded tree satisfies the size hypotheses of `rit_main_density_only_size`. -/
theorem unfold_size_hyps (P : List (SLPGate n)) (σ : ℕ) (hlen : P.length < σ)
    (hconst : ∀ g ∈ P, g.constAbs ≤ 2 ^ σ) {t : Circuit n} (ht : t ∈ unfold P) :
    t.size ≤ 2 ^ σ ∧ t.maxConst ≤ 2 ^ σ :=
  ⟨((unfold_size_lt P ht).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))).le,
    unfold_maxConst_le P _ hconst ht⟩

end Rit
