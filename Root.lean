import Fiber
import Orbits

/-!
# From a refuted normalized root to Theorem 1

The orbit argument uses a finite type of indices and assigns one fibre to
each index. The projection of a covering system in `Fiber.lean` uses natural
moduli and residues. We identify the two hit counts by the bijection sending
each index to its underlying modulus. Reducing the residue modulo 432
preserves the projected class because its period divides 432.

`exclusion` is conditional on `Refuted`, the absence of a zero-demand
completion at the root where only the class 0 modulo 8 is prescribed.
-/

namespace M8Root

open M8Orbits

attribute [local irreducible] M8Fiber.D

abbrev Index := ↥M8Fiber.D

abbrev modulus : Index → ℕ := Subtype.val

theorem modulus_dvd (d : Index) : modulus d ∣ 15120 :=
  (M8Fiber.mem_D.mp d.property).2

theorem modulus_ge (d : Index) : 8 ≤ modulus d :=
  (M8Fiber.mem_D.mp d.property).1

theorem card_index : Fintype.card Index = 73 :=
  (Fintype.card_coe M8Fiber.D).trans M8Fiber.card_D

def eight : Index := ⟨8, M8Fiber.mem_D.mpr ⟨le_rfl, by decide⟩⟩

def fixed : Set Index := {eight}

/-- Only the value at `eight` is read at the root. -/
def initial : Index → Fin 432 := fun _ => 0

def Refuted : Prop :=
  ¬ ∃ b, Completes (project modulus) (demand modulus) fixed initial b

/-- Project any residue family to a family of witness fibres. -/
def assignment (r : ℕ → ℕ) (d : Index) : Fin 432 :=
  witness (r (modulus d))

theorem project_assignment (r : ℕ → ℕ) (d : Index) :
    project modulus d (assignment r d) = r d.val % (d.val / d.val.gcd 35) :=
  project_witness modulus d (modulus_dvd d) _

/-- Count each index once, including indices with repeated projected labels. -/
theorem count_eq (r : ℕ → ℕ) (x : Fin 432) (g : ℕ) :
    count modulus (hits (project modulus) Set.univ (assignment r) x) g =
      (M8Fiber.hits r x g).card := by
  classical
  unfold count
  apply Finset.card_bij (fun d _ => d.val)
  · intro d hd
    obtain ⟨_, ⟨_, he⟩, hg⟩ := Finset.mem_filter.mp hd
    rw [project_assignment] at he
    exact Finset.mem_filter.mpr ⟨d.property, hg, he⟩
  · exact fun _ _ _ _ he => Subtype.ext he
  · intro n hn
    obtain ⟨hd, hg, he⟩ := Finset.mem_filter.mp hn
    let d : Index := ⟨n, hd⟩
    refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Set.mem_univ _, ?_⟩, hg⟩, rfl⟩
    rw [project_assignment]
    exact he

theorem demand_eq (r : ℕ → ℕ) (x : Fin 432) :
    demand modulus (hits (project modulus) Set.univ (assignment r) x) =
      M8Fiber.demand r x := by
  simp only [demand, M8Fiber.demand, count_eq]

/-- Every cover of a single period yields a completion of the normalized root. -/
theorem completion_of_cover (r : ℕ → ℕ)
    (h : ∀ z : Fin 15120, ∃ d ∈ M8Fiber.D, z.val % d = r d % d) :
    ∃ b, Completes (project modulus) (demand modulus) fixed initial b := by
  obtain ⟨a, ha, hz⟩ := M8Fiber.project_cover_finite r h
  refine ⟨assignment a, ?_, ?_⟩
  · intro d hd
    have he : d = eight := Set.mem_singleton_iff.mp hd
    subst d
    rw [project_assignment]
    change a 8 % (8 / Nat.gcd 8 35) = 0 % (8 / Nat.gcd 8 35)
    rw [ha]
  · intro x
    rw [demand_eq, hz]

/-- Theorem 1 of the preprint, given an exclusion of the normalized root. -/
theorem exclusion (h : Refuted) (r : ℕ → ℕ) :
    ∃ z : Fin 15120, ∀ d ∈ M8Fiber.D, z.val % d ≠ r d % d := by
  by_contra hn
  apply h
  apply completion_of_cover r
  intro z
  by_contra hx
  exact hn ⟨z, fun d hd he => hx ⟨d, hd, he⟩⟩

/-- The same witness excludes every subfamily of the eligible moduli. -/
theorem exclusion_subset (h : Refuted) (r : ℕ → ℕ) (S : Finset ℕ)
    (hs : ∀ d ∈ S, 8 ≤ d ∧ d ∣ 15120) :
    ∃ z : Fin 15120, ∀ d ∈ S, z.val % d ≠ r d % d := by
  obtain ⟨z, hz⟩ := exclusion h r
  exact ⟨z, fun d hd => hz d (M8Fiber.mem_D.mpr (hs d hd))⟩

end M8Root
