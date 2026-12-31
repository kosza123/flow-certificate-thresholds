import Link
import Cover20160
import Mathlib.Data.List.Nodup

/-!
A statement about ordinary distinct covering systems, with explicit dependencies.
A pair gives a modulus and a reduced residue, in that order. The LCM is
specified by its universal property. Every integer is required to be covered.
-/

namespace M8Minimum

attribute [local irreducible] M8Fiber.D

def Realized (N : ℕ) : Prop :=
  0 < N ∧ ∃ C : List (ℕ × ℕ),
    (C.map Prod.fst).Nodup ∧
    (∀ m ∈ C, m.2 < m.1 ∧ 8 ≤ m.1) ∧
    (∃ m ∈ C, m.1 = 8) ∧
    (∀ n : ℕ, N ∣ n ↔ ∀ d ∈ C.map Prod.fst, d ∣ n) ∧
    (∀ x : ℤ, ∃ m ∈ C, x % (m.1 : ℤ) = (m.2 : ℤ))

theorem upper : Realized 20160 := by
  exact ⟨by decide, Cover20160.classes, Cover20160.auditedCover.2⟩

theorem eight_dvd {N : ℕ} (h : Realized N) : 8 ∣ N := by
  obtain ⟨_, C, _, _, ⟨m, hm, he⟩, hl, _⟩ := h
  exact (hl N).mp (dvd_refl N) 8 (List.mem_map.mpr ⟨m, hm, he⟩)

/-- Extend the assignment to every eligible divisor of any multiple M of N.
This also covers the case of missing divisors in the original list. -/
theorem extend {N M : ℕ} (h : Realized N) (hm : N ∣ M) :
    ∃ r : ℕ → ℕ, ∀ z : Fin M, ∃ d : ℕ, 8 ≤ d ∧ d ∣ M ∧ z.val % d = r d % d := by
  classical
  obtain ⟨_, C, hd, hc, _, hl, hcover⟩ := h
  let r : ℕ → ℕ := fun d =>
    if h : ∃ t, (d,t) ∈ C then Classical.choose h else 0
  refine ⟨r, fun z => ?_⟩
  obtain ⟨⟨d,t⟩, ht, he⟩ := hcover z.val
  obtain ⟨hlt, h8⟩ := hc (d,t) ht
  have hr : r d = t := by
    have hex : ∃ t, (d,t) ∈ C := ⟨t, ht⟩
    simp only [r, dite_eq_left hex]
    exact congrArg Prod.snd
      (List.inj_on_of_nodup_map hd (Classical.choose_spec hex) ht rfl)
  refine ⟨d, h8, (hl M).mp hm d (List.mem_map.mpr ⟨(d,t), ht, rfl⟩), ?_⟩
  rw [hr, Nat.mod_eq_of_lt hlt]
  exact Int.ofNat_inj.mp ((Int.natCast_emod z.val d).trans he)

def RootTree : Prop := M8Link.Tree {8} (fun _ => 0)

theorem exclude_divisors (tree : RootTree) {N : ℕ} (hd : N ∣ 15120) :
    ¬ Realized N := by
  intro h
  obtain ⟨r,hr⟩ := extend h hd
  obtain ⟨z,hz⟩ := M8Link.theorem_one_of_tree tree r
  obtain ⟨d,h8,hdiv,he⟩ := hr z
  exact hz d (M8Fiber.mem_D.mpr ⟨h8,hdiv⟩) he

theorem exclude_15120 (tree : RootTree) : ¬ Realized 15120 :=
  exclude_divisors tree (dvd_refl _)

/-- The dependency from [2] in the preprint, stated separately. -/
def OtherExclusions : Prop :=
  ∀ N : ℕ, 0 < N → 8 ∣ N → N < 20160 → N ≠ 15120 → ¬ Realized N

def Minimum (B : ℕ) : Prop := Realized B ∧ ∀ N : ℕ, Realized N → B ≤ N

theorem minimum_of_tree (tree : RootTree) (other : OtherExclusions) : Minimum 20160 := by
  refine ⟨upper, fun N h => ?_⟩
  by_contra! hlt
  by_cases hn : N = 15120
  · subst N
    exact exclude_15120 tree h
  exact other N h.1 (eight_dvd h) hlt hn h

end M8Minimum

