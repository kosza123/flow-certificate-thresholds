import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic

/-!
# Weighted leaf test and certificate soundness for period 15120

Sections 2 to 5 of `M8-15120.tex`.

* `Cell.demand_hit_add_gain` and `Cell.gain_hit_le` prove Lemma 2.
* `leaf_sound` compares natural numbers directly. All maxima use the full
  range of projected residues. Weights can be arbitrary natural numbers.
* `stateOf_insert` connects the formula in terms of hit counts to the
  sequential model of completions. `Completes.choose_first` proves that
  branching can select an arbitrary free modulus.
* `Certificate.root_sound` excludes every normalized zero-demand assignment
  if supplied with a mathematical tree satisfying all local conditions.
  This file does not construct the large certificate or parse its bytes.
-/

namespace M8Weight

/-- State of one fibre.  `a` and `b` count surviving rows and columns in the
lower bound.  `s` counts single-cell hits, including repeated hits.
A whole-fibre hit sets `a` to zero permanently. -/
structure Cell where
  a : ℕ
  b : ℕ
  s : ℕ
  deriving DecidableEq

namespace Cell

/-- Truncation at zero is built into natural subtraction. -/
def demand (c : Cell) : ℕ := c.a * c.b - c.s

/-- A reached fibre receives an assignment of type `g = gcd d 35`.
The last case is `35` for every such gcd other than 1, 5 or 7. -/
def hit (c : Cell) (g : ℕ) : Cell :=
  if g = 1 then { c with a := 0 }
  else if g = 5 then { c with a := c.a - 1 }
  else if g = 7 then { c with b := c.b - 1 }
  else { c with s := c.s + 1 }

/-- The four marginal decreases from Lemma 2. -/
def gain (c : Cell) (g : ℕ) : ℕ :=
  if g = 1 then c.demand
  else if g = 5 then min c.demand c.b
  else if g = 7 then min c.demand c.a
  else min c.demand 1

/-- Lemma 2, additive form.  This also handles a zero demand before the hit. -/
theorem demand_hit_add_gain (c : Cell) (g : ℕ) :
    (c.hit g).demand + c.gain g = c.demand := by
  unfold hit gain
  split_ifs <;>
    simp only [demand, Nat.sub_mul, Nat.mul_sub, Nat.zero_mul, Nat.one_mul, Nat.mul_one] <;>
    omega

/-- Lemma 2, as an exact decrease. -/
theorem demand_sub_demand_hit (c : Cell) (g : ℕ) :
    c.demand - (c.hit g).demand = c.gain g := by
  exact Nat.sub_eq_of_eq_add' (c.demand_hit_add_gain g).symm

theorem demand_hit_le (c : Cell) (g : ℕ) : (c.hit g).demand ≤ c.demand := by
  exact Nat.le.intro (c.demand_hit_add_gain g)

theorem a_hit_le (c : Cell) (g : ℕ) : (c.hit g).a ≤ c.a := by
  unfold hit
  split_ifs <;> simp

theorem b_hit_le (c : Cell) (g : ℕ) : (c.hit g).b ≤ c.b := by
  unfold hit
  split_ifs <;> simp

/-- Lemma 2, monotonicity.  A hit of any type `k` can only decrease the
gain available to any future assignment of type `g`. -/
theorem gain_hit_le (c : Cell) (k g : ℕ) : (c.hit k).gain g ≤ c.gain g := by
  have ht := c.demand_hit_le k
  unfold gain
  split_ifs
  · exact ht
  · exact min_le_min ht (c.b_hit_le k)
  · exact min_le_min ht (c.a_hit_le k)
  · exact min_le_min ht le_rfl

theorem hit_comm (c : Cell) (g k : ℕ) : (c.hit g).hit k = (c.hit k).hit g := by
  unfold hit
  split_ifs <;> rfl

end Cell

abbrev State := Fin 432 → Cell
abbrev Weight := Fin 432 → ℕ

def initial : State := fun _ => ⟨5, 7, 0⟩

/-- Precision of the projected residue for modulus `d`. -/
def period (d : ℕ) : ℕ := d / d.gcd 35

theorem period_pos {d : ℕ} (hd : 0 < d) : 0 < period d :=
  Nat.div_pos (Nat.gcd_le_left 35 hd) (Nat.gcd_pos_of_pos_left 35 hd)

/-- The input `r` is an already projected residue. -/
def step (S : State) (d r : ℕ) : State :=
  fun x => if x.val % period d = r then (S x).hit (d.gcd 35) else S x

def ZeroDemand (S : State) : Prop := ∀ x, (S x).demand = 0

/-- A completion uses every free modulus once in an arbitrary order.
A projected choice is always in the full range `0 ≤ r < period d`.
The conclusion at the end of the sequence concerns only the lower bounds. -/
inductive Completes : State → Finset ℕ → Prop
  | done {S : State} (h : ZeroDemand S) : Completes S ∅
  | choose {S : State} {F : Finset ℕ} {d r : ℕ} (hd : d ∈ F) (hr : r < period d)
      (h : Completes (step S d r) (F.erase d)) : Completes S F

theorem step_comm (S : State) (d r e u : ℕ) :
    step (step S d r) e u = step (step S e u) d r := by
  funext x
  unfold step
  split_ifs <;> first | rfl | apply Cell.hit_comm

theorem demand_step_le (S : State) (d r : ℕ) (x : Fin 432) :
    (step S d r x).demand ≤ (S x).demand := by
  unfold step
  split
  · apply Cell.demand_hit_le
  · exact le_rfl

theorem gain_step_le (S : State) (d r g : ℕ) (x : Fin 432) :
    (step S d r x).gain g ≤ (S x).gain g := by
  unfold step
  split
  · apply Cell.gain_hit_le
  · exact le_rfl

/-- Total weighted demand, the left-hand side of the leaf test. -/
def W (S : State) (w : Weight) : ℕ := ∑ x, w x * (S x).demand

/-- Sum over all fibres in a single projected class. -/
def classGain (S : State) (w : Weight) (d r : ℕ) : ℕ :=
  ∑ x : Fin 432, if x.val % period d = r then w x * (S x).gain (d.gcd 35) else 0

/-- Maximum over every projected residue, including those omitted by a
branching symmetry.  The range is nonempty for positive `d` by `period_pos`. -/
def cap (S : State) (w : Weight) (d : ℕ) : ℕ :=
  (Finset.range (period d)).sup (classGain S w d)

/-- Telescoping identity for one assignment. -/
theorem W_step_add_classGain (S : State) (w : Weight) (d r : ℕ) :
    W (step S d r) w + classGain S w d r = W S w := by
  unfold W classGain
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  unfold step
  split
  · rw [← Nat.mul_add, Cell.demand_hit_add_gain]
  · exact Nat.add_zero _

theorem classGain_le_cap (S : State) (w : Weight) (d r : ℕ) (hr : r < period d) :
    classGain S w d r ≤ cap S w d :=
  Finset.le_sup (f := classGain S w d) (Finset.mem_range.mpr hr)

/-- The same projected modulus can only lose capacity after another step. -/
theorem cap_step_le (S : State) (w : Weight) (d r e : ℕ) :
    cap (step S d r) w e ≤ cap S w e := by
  apply Finset.sup_mono_fun
  intro u _
  apply Finset.sum_le_sum
  intro x _
  split
  · exact Nat.mul_le_mul_left _ (gain_step_le S d r _ x)
  · exact le_rfl

/-- Section 3.  A completion with zero demands implies the weighted
inequality for every possible choice of weights at the current node. -/
theorem Completes.weight_bound {S : State} {F : Finset ℕ} (h : Completes S F)
    (w : Weight) : W S w ≤ ∑ d ∈ F, cap S w d := by
  induction h with
  | @done S hz =>
    unfold ZeroDemand at hz
    simp [W, hz]
  | @choose S F d r hd hr _ ih =>
    calc
      W S w = W (step S d r) w + classGain S w d r := (W_step_add_classGain ..).symm
      _ ≤ (∑ e ∈ F.erase d, cap S w e) + cap S w d :=
        Nat.add_le_add (ih.trans (Finset.sum_le_sum fun e _ => cap_step_le S w d r e))
          (classGain_le_cap S w d r hr)
      _ = ∑ e ∈ F, cap S w e := Finset.sum_erase_add _ _ hd

/-- A strict weighted obstruction certifies a leaf.  This implication is
one-way and uses no assumption about the search or the selected weights. -/
theorem leaf_sound {S : State} {F : Finset ℕ} {w : Weight}
    (hgap : (∑ d ∈ F, cap S w d) < W S w) : ¬ Completes S F :=
  fun h => Nat.not_lt_of_ge (h.weight_bound w) hgap

/-! ## Direct evaluation from a partial assignment -/

open Finset

/-- Distinct moduli of type `g` reaching fibre `x` among those in `A`. -/
def hits (A : Finset ℕ) (r : ℕ → ℕ) (x : Fin 432) (g : ℕ) : Finset ℕ :=
  A.filter fun d => d.gcd 35 = g ∧ x.val % period d = r d % period d

/-- Evaluate a partial assignment directly from the counts of each hit type. -/
def stateOf (A : Finset ℕ) (r : ℕ → ℕ) : State :=
  fun x =>
    ⟨if (hits A r x 1).card = 0 then 5 - (hits A r x 5).card else 0,
     7 - (hits A r x 7).card, (hits A r x 35).card⟩

theorem stateOf_empty (r : ℕ → ℕ) : stateOf ∅ r = initial := by
  funext x
  simp [stateOf, initial, hits]

theorem stateOf_demand (A : Finset ℕ) (r : ℕ → ℕ) (x : Fin 432) :
    (stateOf A r x).demand = if (hits A r x 1).card = 0 then
      (5 - (hits A r x 5).card) * (7 - (hits A r x 7).card) - (hits A r x 35).card
      else 0 := by
  simp only [stateOf, Cell.demand]
  split <;> simp

private theorem hits_insert_card {A : Finset ℕ} {d : ℕ} (hd : d ∉ A) (r : ℕ → ℕ)
    (x : Fin 432) (g : ℕ) :
    (hits (insert d A) r x g).card =
      if d.gcd 35 = g ∧ x.val % period d = r d % period d
      then (hits A r x g).card + 1 else (hits A r x g).card := by
  unfold hits
  rw [filter_insert]
  split
  · exact card_insert_of_notMem (notMem_mono (filter_subset _ _) hd)
  · rfl

private theorem gcd_cases (d : ℕ) :
    d.gcd 35 = 1 ∨ d.gcd 35 = 5 ∨ d.gcd 35 = 7 ∨ d.gcd 35 = 35 := by
  have check : ∀ g : Fin 36, g.val ∣ 35 →
      g.val = 1 ∨ g.val = 5 ∨ g.val = 7 ∨ g.val = 35 := by decide
  have h := Nat.gcd_dvd_right d 35
  exact check ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h)⟩ h

theorem stateOf_insert {A : Finset ℕ} {d : ℕ} (hd : d ∉ A) (r : ℕ → ℕ) :
    stateOf (insert d A) r = step (stateOf A r) d (r d % period d) := by
  funext x
  simp only [stateOf, step, hits_insert_card hd]
  by_cases hx : x.val % period d = r d % period d
  · rcases gcd_cases d with hg | hg | hg | hg <;>
      simp [Cell.hit, hx, hg, Nat.sub_sub]
    split <;> simp [Nat.sub_sub]
  · simp [hx]

/-- Every full assignment extending `A` and attaining zero demands gives
a completion using exactly the remaining moduli in `F`. -/
theorem completes_of_zero {A F : Finset ℕ} {r : ℕ → ℕ}
    (h : ZeroDemand (stateOf (A ∪ F) r)) (hd : Disjoint A F)
    (hp : ∀ d ∈ F, 0 < d) : Completes (stateOf A r) F := by
  induction F using Finset.induction_on generalizing A with
  | empty => exact .done (by simpa using h)
  | @insert d F hdF ih =>
    obtain ⟨hdA, hdis⟩ := disjoint_insert_right.mp hd
    refine .choose (mem_insert_self d F)
      (Nat.mod_lt (r d) (period_pos (hp d (mem_insert_self d F)))) ?_
    rw [erase_insert hdF, ← stateOf_insert hdA]
    exact ih (by rwa [insert_union, ← union_insert]) (disjoint_insert_left.mpr ⟨hdF, hdis⟩)
      fun e he => hp e (mem_insert_of_mem he)

/-! ## Reordering choices and discarding dead classes -/

/-- Any free modulus can be chosen first, even if the given completion
selected it much later. -/
theorem Completes.choose_first {S : State} {F : Finset ℕ} {d : ℕ}
    (h : Completes S F) (hd : d ∈ F) :
    ∃ r, r < period d ∧ Completes (step S d r) (F.erase d) := by
  induction h with
  | done _ => exact False.elim (notMem_empty _ hd)
  | @choose S F e u he hu htail ih =>
    by_cases hde : d = e
    · subst d
      exact ⟨u, hu, htail⟩
    obtain ⟨r, hr, h⟩ := ih (mem_erase.mpr ⟨hde, hd⟩)
    refine ⟨r, hr, .choose (mem_erase.mpr ⟨Ne.symm hde, he⟩) hu ?_⟩
    rwa [step_comm, erase_right_comm]

/-- On fibres already at zero, no future choices can change the outcome.
This allows the states of those fibres to be discarded. -/
theorem Completes.of_eq_on_live {S T : State} {F : Finset ℕ} (h : Completes T F)
    (heq : ∀ x, 0 < (S x).demand → T x = S x) : Completes S F := by
  induction h generalizing S with
  | done hz =>
    refine .done fun x => Nat.eq_zero_of_not_pos fun hx => ?_
    have h := hz x
    rw [heq x hx] at h
    exact (Nat.ne_of_gt hx) h
  | @choose T F d r hd hr _ ih =>
    refine .choose hd hr (ih ?_)
    intro x hx
    have h := heq x (Nat.lt_of_lt_of_le hx (demand_step_le S d r x))
    simp only [step, h]

/-- Assigning an additional projected class before a successful continuation
preserves the zero-demand conclusion. -/
theorem Completes.extra_step {S : State} {F : Finset ℕ} (h : Completes S F)
    (d r : ℕ) : Completes (step S d r) F := by
  induction h with
  | @done S hz =>
    exact .done fun x => Nat.eq_zero_of_le_zero ((demand_step_le S d r x).trans (hz x).le)
  | @choose S F e u he hu _ ih =>
    refine .choose he hu ?_
    rwa [step_comm]

/-- Replacing a dead choice by any projected class preserves completability. -/
theorem Completes.replace_dead {S : State} {F : Finset ℕ} {d r : ℕ}
    (h : Completes (step S d r) F)
    (dead : ∀ x : Fin 432, x.val % period d = r → ¬ 0 < (S x).demand) (u : ℕ) :
    Completes (step S d u) F := by
  have hdrop : Completes S F := h.of_eq_on_live fun x hx => by
    have hh : x.val % period d ≠ r := fun hhit => dead x hhit hx
    simp [step, hh]
  exact hdrop.extra_step d u

/-! ## Permutations respecting the projections of free moduli -/

/-- The permutation need only preserve the equivalence relation of each
remaining projection. It can permute the residue labels. -/
def Respects (F : Finset ℕ) (e : Equiv.Perm (Fin 432)) : Prop :=
  ∀ d ∈ F, ∀ x y : Fin 432,
    (e x).val % period d = (e y).val % period d ↔ x.val % period d = y.val % period d

/-- Transporting a projected class also works if the class has no members. -/
theorem Respects.class_image {F : Finset ℕ} {e : Equiv.Perm (Fin 432)}
    (he : Respects F e) {d r : ℕ} (hd : d ∈ F) (hr : r < period d) :
    ∃ u, u < period d ∧ ∀ x : Fin 432, (e x).val % period d = u ↔ x.val % period d = r := by
  by_cases h : ∃ y : Fin 432, y.val % period d = r
  · obtain ⟨y, rfl⟩ := h
    exact ⟨_, Nat.mod_lt _ (Nat.zero_lt_of_lt hr), fun x => he d hd x y⟩
  · exact ⟨r, hr, fun x => iff_of_false (fun hx => h ⟨e x, hx⟩) (fun hx => h ⟨x, hx⟩)⟩

theorem Completes.transport {S T : State} {F : Finset ℕ} (h : Completes S F)
    {e : Equiv.Perm (Fin 432)} (he : Respects F e) (hstate : ∀ x, T (e x) = S x) :
    Completes T F := by
  induction h generalizing T with
  | done hz =>
    refine .done fun y => ?_
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [hstate]
    exact hz x
  | @choose S F d r hd hr _ ih =>
    obtain ⟨u, hu, hclass⟩ := he.class_image hd hr
    refine .choose hd hu (ih (fun m hm => he m (mem_erase.mp hm).2) ?_)
    intro x
    simp only [step, hclass x, hstate x]

/-- On every live fibre the chosen representative is the image under some
permutation fixing the state and respecting all free projections. Different
fibres may have different witness permutations. -/
def Admissible (S : State) (F : Finset ℕ) (rep : Fin 432 → Fin 432) : Prop :=
  ∀ x, 0 < (S x).demand → ∃ e : Equiv.Perm (Fin 432),
    Respects F e ∧ (∀ y, S (e y) = S y) ∧ e x = rep x

/-- Exactly the distinct projected residues of live representatives. -/
def branches (S : State) (d : ℕ) (rep : Fin 432 → Fin 432) : Finset ℕ :=
  (univ.filter fun x => 0 < (S x).demand).image fun x => (rep x).val % period d

/-- A successful completion survives branching on the selected modulus.
The live-fibre hypothesis is essential to cover the dead-choice case. -/
theorem Completes.branch {S : State} {F : Finset ℕ} {d : ℕ} {rep : Fin 432 → Fin 432}
    (h : Completes S F) (hd : d ∈ F) (active : ∃ x, 0 < (S x).demand)
    (move : Admissible S F rep) :
    ∃ u ∈ branches S d rep, Completes (step S d u) (F.erase d) := by
  obtain ⟨r, _, htail⟩ := h.choose_first hd
  have live : ∃ x : Fin 432, 0 < (S x).demand ∧
      Completes (step S d (x.val % period d)) (F.erase d) := by
    by_cases hx : ∃ x : Fin 432, 0 < (S x).demand ∧ x.val % period d = r
    · obtain ⟨x, hx, rfl⟩ := hx
      exact ⟨x, hx, htail⟩
    · obtain ⟨x, hx'⟩ := active
      exact ⟨x, hx', htail.replace_dead (fun y hy hl => hx ⟨y, hl, hy⟩) _⟩
  obtain ⟨x, hx, hnext⟩ := live
  obtain ⟨e, he, hstate, hrep⟩ := move x hx
  refine ⟨_, mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩,
    hnext.transport (e := e) (fun m hm => he m (mem_erase.mp hm).2) ?_⟩
  intro y
  rw [← hrep]
  simp only [step, he d hd y x, hstate y]

/-! ## Finite certificates -/

/-- An inductive certificate has a checked strict inequality at each leaf.
Internal nodes require a free modulus, a live fibre, admissible representatives
and all of the distinct children. This definition concerns mathematical trees,
independently of their file format. -/
inductive Certificate : State → Finset ℕ → Prop
  | leaf {S : State} {F : Finset ℕ} (w : Weight)
      (gap : (∑ d ∈ F, cap S w d) < W S w) : Certificate S F
  | branch {S : State} {F : Finset ℕ} (d : ℕ) (hd : d ∈ F)
      (active : ∃ x, 0 < (S x).demand) (rep : Fin 432 → Fin 432)
      (move : Admissible S F rep)
      (children : ∀ u ∈ branches S d rep, Certificate (step S d u) (F.erase d)) :
      Certificate S F

/-- Induction on an arbitrary finite certificate, with no search assumptions. -/
theorem Certificate.sound {S : State} {F : Finset ℕ} (cert : Certificate S F) :
    ¬ Completes S F := by
  induction cert with
  | leaf _ gap => exact leaf_sound gap
  | branch d hd active rep move _ ih =>
    intro h
    obtain ⟨u, hu, hc⟩ := h.branch hd active move
    exact ih u hu hc

/-- Once projected classes have been fixed, no choice of their other
coordinates can affect the node state. -/
theorem stateOf_congr {A : Finset ℕ} {a b : ℕ → ℕ}
    (h : ∀ d ∈ A, a d % period d = b d % period d) :
    stateOf A a = stateOf A b := by
  funext x
  have he (g : ℕ) : hits A a x g = hits A b x g := by
    apply filter_congr
    intro d hd
    rw [h d hd]
  simp only [stateOf, he]

/-- A permutation preserving the membership test for every assigned class
fixes the full state, including the counts on zero-demand fibres. -/
theorem stateOf_fixed {A : Finset ℕ} {a : ℕ → ℕ} {e : Equiv.Perm (Fin 432)}
    (h : ∀ d ∈ A, ∀ x : Fin 432, (e x).val % period d = a d % period d ↔
      x.val % period d = a d % period d) :
    ∀ x, stateOf A a (e x) = stateOf A a x := by
  intro x
  have he (g : ℕ) : hits A a (e x) g = hits A a x g := by
    apply filter_congr
    intro d hd
    rw [h d hd x]
  simp only [stateOf, he]

/-- A certificate at a partial assignment excludes every zero-demand
assignment on the full domain that agrees on the fixed projections. -/
theorem Certificate.excludes {A D : Finset ℕ} {a : ℕ → ℕ}
    (cert : Certificate (stateOf A a) (D \ A)) (hA : A ⊆ D) (hp : ∀ d ∈ D, 0 < d)
    {r : ℕ → ℕ} (h : ∀ d ∈ A, r d % period d = a d % period d) :
    ¬ ZeroDemand (stateOf D r) := by
  intro hz
  apply cert.sound
  rw [← stateOf_congr h]
  exact completes_of_zero (by rwa [union_sdiff_of_subset hA]) disjoint_sdiff
    fun d hd => hp d (mem_sdiff.mp hd).1

/-- Root form specialized to the sole fixed congruence `0 mod 8`. -/
theorem Certificate.root_sound {D : Finset ℕ}
    (cert : Certificate (step initial 8 0) (D.erase 8)) (h8 : 8 ∈ D)
    (hp : ∀ d ∈ D, 0 < d) {r : ℕ → ℕ} (hr : r 8 = 0) :
    ¬ ZeroDemand (stateOf D r) := by
  intro hz
  apply cert.sound
  have hroot : stateOf {8} r = step initial 8 0 := by
    simpa [stateOf_empty, hr] using
      stateOf_insert (Finset.notMem_empty 8) r
  rw [← hroot]
  refine completes_of_zero (by rwa [singleton_union, insert_erase h8]) ?_
    (fun d hd => hp d (mem_erase.mp hd).2)
  rw [erase_eq]
  exact disjoint_sdiff

/-! ## Size of the integer expressions at a leaf -/

theorem stateOf_demand_le (A : Finset ℕ) (r : ℕ → ℕ) (x : Fin 432) :
    (stateOf A r x).demand ≤ 35 := by
  rw [stateOf_demand]
  split
  · exact (Nat.sub_le ..).trans (Nat.mul_le_mul (Nat.sub_le 5 _) (Nat.sub_le 7 _))
  · exact Nat.zero_le _

theorem cap_le_W (S : State) (w : Weight) (d : ℕ) : cap S w d ≤ W S w := by
  apply Finset.sup_le
  intro r _
  exact (Nat.le_add_left _ _).trans (W_step_add_classGain S w d r).le

/-- Bounds for the mathematical sums.  The integer bound itself does not
assert correctness of an implementation of floating-point arithmetic. -/
theorem leaf_bounds {S : State} {w : Weight} {F : Finset ℕ}
    (ht : ∀ x, (S x).demand ≤ 35) (hw : ∀ x, w x < 2 ^ 32) (hf : F.card ≤ 73) :
    W S w ≤ 15120 * (2 ^ 32 - 1) ∧
    (∑ d ∈ F, cap S w d) ≤ 73 * 15120 * (2 ^ 32 - 1) ∧
    73 * 15120 * (2 ^ 32 - 1 : ℕ) < 2 ^ 53 := by
  have hW : W S w ≤ 15120 * (2 ^ 32 - 1) := by
    calc
      W S w ≤ #(univ : Finset (Fin 432)) • ((2 ^ 32 - 1) * 35 : ℕ) :=
        sum_le_card_nsmul _ _ _ fun x _ =>
          Nat.mul_le_mul (Nat.le_sub_one_of_lt (hw x)) (ht x)
      _ = 15120 * (2 ^ 32 - 1) := by
        rw [Nat.nsmul_eq_mul, card_univ, Fintype.card_fin]
        decide
  refine ⟨hW, ?_, by decide⟩
  calc
    (∑ d ∈ F, cap S w d) ≤ F.card • (15120 * (2 ^ 32 - 1) : ℕ) :=
      sum_le_card_nsmul _ _ _ fun d _ => (cap_le_W S w d).trans hW
    _ ≤ 73 * 15120 * (2 ^ 32 - 1) := by
      rw [Nat.nsmul_eq_mul, Nat.mul_assoc 73]
      exact Nat.mul_le_mul_right _ hf

end M8Weight
