import Weight
import Fiber
import Orbits

/-!
# Linking the fibre projection, canonical representatives and weighted tree

`M8Link.theorem_one_of_tree` gives exactly Theorem 1 of `M8-15120.tex`
conditional on a mathematical certificate rooted at the one normalized
assignment. The canonical representatives and every required child are fixed
by the definitions. The premise concerns the entire tree.
-/

namespace M8Link

open M8Weight M8Orbits
open M8Fiber (D mem_D)

attribute [local irreducible] M8Fiber.D

abbrev Domain := {d : ℕ // d ∈ D}

def assigned (A : Finset ℕ) : Set Domain := {d | d.val ∈ A}

def assignment (a : ℕ → ℕ) (d : Domain) : Fin 432 :=
  witness (a d.val)

noncomputable def rep (A : Finset ℕ) (a : ℕ → ℕ) : Fin 432 → Fin 432 :=
  representative Subtype.val (assigned A) (assignment a)

/-- The canonical pair of digit paths is admissible for the weighted model. -/
theorem rep_admissible {A : Finset ℕ} (hA : A ⊆ D) (a : ℕ → ℕ) :
    Admissible (stateOf A a) (D \ A) (rep A a) := by
  intro x _
  let e := orbitPerm Subtype.val (assigned A) (assignment a) x
  have he : Stabilizes (project Subtype.val) (assigned A) (assignment a) e :=
    orbitPerm_stabilizes _ _ _ (fun d => (mem_D.mp d.property).2) x
  refine ⟨e, ?_, stateOf_fixed ?_, orbitPerm_apply _ _ _ _⟩
  · intro d hd y z
    exact he.respects ⟨d, (Finset.mem_sdiff.mp hd).1⟩ y z
  · intro d hd y
    let i : Domain := ⟨d, hA hd⟩
    have ha : project Subtype.val i (assignment a i) = a d % period d :=
      Nat.mod_mod_of_dvd _ (M8Fiber.projected_dvd i.property)
    rw [← ha]
    change project Subtype.val i (e y) = _ ↔ project Subtype.val i y = _
    conv_lhs => rw [← he.fixes i hd]
    exact he.respects i y _

/-- Any sound abstract certificate excludes a cover of this period. -/
theorem theorem_one_of_certificate
    (cert : Certificate (step initial 8 0) (D.erase 8)) (r : ℕ → ℕ) :
    ∃ z : Fin 15120, ∀ d ∈ D, z.val % d ≠ r d % d := by
  by_contra! h
  obtain ⟨a, ha, hz⟩ := M8Fiber.project_cover_finite r h
  have h8 : 8 ∈ D := mem_D.mpr (by decide)
  have hp : ∀ d ∈ D, 0 < d := fun d hd =>
    Nat.lt_of_lt_of_le (by decide : 0 < 8) (mem_D.mp hd).1
  apply cert.root_sound h8 hp ha
  intro x
  rw [stateOf_demand]
  exact hz x

/-- A mathematical certificate with exactly the canonical branch sets of
the paper. These rules require no external proof of representative validity. -/
inductive Tree : Finset ℕ → (ℕ → ℕ) → Prop
  | leaf {A : Finset ℕ} {a : ℕ → ℕ} (w : Weight)
      (gap : (∑ d ∈ D \ A, cap (stateOf A a) w d) < W (stateOf A a) w) : Tree A a
  | split {A : Finset ℕ} {a : ℕ → ℕ} (d : ℕ) (hd : d ∈ D \ A)
      (active : ∃ x, 0 < (stateOf A a x).demand)
      (children : ∀ u ∈ branches (stateOf A a) d (rep A a),
        Tree (insert d A) (Function.update a d u)) : Tree A a

theorem Tree.toCertificate {A : Finset ℕ} {a : ℕ → ℕ} (h : Tree A a) (hA : A ⊆ D) :
    Certificate (stateOf A a) (D \ A) := by
  induction h with
  | leaf w gap => exact .leaf w gap
  | @split A a d hd active _ ih =>
    obtain ⟨hdD, hdA⟩ := Finset.mem_sdiff.mp hd
    refine .branch d hd active (rep A a) (rep_admissible hA a) ?_
    intro u hu
    have hu' : u < period d := by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
      exact Nat.mod_lt _ (period_pos (Nat.lt_of_lt_of_le (by decide : 0 < 8) (mem_D.mp hdD).1))
    have same : stateOf A (Function.update a d u) = stateOf A a := by
      apply stateOf_congr
      intro i hi
      have hne : i ≠ d := by
        rintro rfl
        exact hdA hi
      rw [Function.update_of_ne hne]
    have hc := ih u hu (Finset.insert_subset hdD hA)
    rwa [stateOf_insert hdA, Function.update_self, Nat.mod_eq_of_lt hu', same,
      Finset.sdiff_insert] at hc

/-- Only the mathematical tree starting at the normalized root remains as
an assumption. Running a separate executable does not construct this term. -/
theorem theorem_one_of_tree (tree : Tree {8} (fun _ => 0)) (r : ℕ → ℕ) :
    ∃ z : Fin 15120, ∀ d ∈ D, z.val % d ≠ r d % d := by
  apply theorem_one_of_certificate _ r
  have hc := tree.toCertificate (Finset.singleton_subset_iff.mpr (mem_D.mpr (by decide)))
  have hroot : stateOf {8} (fun _ => 0) = step initial 8 0 := by
    simpa [stateOf_empty] using stateOf_insert (Finset.notMem_empty 8) (fun _ => 0)
  rwa [hroot, Finset.sdiff_singleton_eq_erase] at hc

end M8Link
