module

public import Energy
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
Translate finite Sidon sets to the natural interval from zero to the diameter.
The endpoint forms record that both ends of the interval are attained.
-/

open Finset
namespace SidonEnergy

def SidonInt (A : Finset ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a ≠ b → a + d = b + c → a = c ∧ b = d

theorem normalizeEndpoints (A : Finset ℕ) (hA : Sidon A) (hn : A.Nonempty) :
    ∃ T : Finset ℕ, Sidon T ∧ T.card = A.card ∧ 0 ∈ T ∧
      A.max' hn - A.min' hn ∈ T ∧ ∀ t ∈ T, t ≤ A.max' hn - A.min' hn := by
  let f (a : ℕ) := a - A.min' hn
  have inv (a : ℕ) (ha : a ∈ A) : f a + A.min' hn = a :=
    Nat.sub_add_cancel (A.min'_le a ha)
  refine ⟨A.image f, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy z hz w hw hxy hsum
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hz
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hw
    have hab : a ≠ b := fun he => hxy (congrArg f he)
    have hsum' : a + d = b + c := by
      have := inv a ha
      have := inv b hb
      have := inv c hc
      have := inv d hd
      omega
    obtain ⟨rfl, rfl⟩ := hA _ ha _ hb _ hc _ hd hab hsum'
    exact ⟨rfl, rfl⟩
  · apply card_image_of_injOn
    intro a ha b hb he
    exact (inv a ha).symm.trans ((congrArg (· + A.min' hn) he).trans (inv b hb))
  · exact mem_image.mpr ⟨A.min' hn, A.min'_mem hn, Nat.sub_self _⟩
  · exact mem_image.mpr ⟨A.max' hn, A.max'_mem hn, rfl⟩
  · intro t ht
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
    exact Nat.sub_le_sub_right (A.le_max' a ha) _

theorem normalize (A : Finset ℕ) (hA : Sidon A) (hn : A.Nonempty) :
    ∃ T : Finset ℕ, Sidon T ∧ T.card = A.card ∧ ∀ t ∈ T, t ≤ A.max' hn - A.min' hn := by
  obtain ⟨T, hs, hc, _, _, hb⟩ := normalizeEndpoints A hA hn
  exact ⟨T, hs, hc, hb⟩

theorem normalizeIntEndpoints (A : Finset ℤ) (hA : SidonInt A) (hn : A.Nonempty) :
    ∃ T : Finset ℕ, Sidon T ∧ T.card = A.card ∧ 0 ∈ T ∧
      (A.max' hn - A.min' hn).toNat ∈ T ∧
      ∀ t ∈ T, (t : ℤ) ≤ A.max' hn - A.min' hn := by
  let f (a : ℤ) := (a - A.min' hn).toNat
  have inv (a : ℤ) (ha : a ∈ A) : (f a : ℤ) + A.min' hn = a := by
    have := A.min'_le a ha
    unfold f
    omega
  refine ⟨A.image f, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy z hz w hw hxy hsum
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hz
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hw
    have hab : a ≠ b := fun he => hxy (congrArg f he)
    have hsum' : a + d = b + c := by
      have := inv a ha
      have := inv b hb
      have := inv c hc
      have := inv d hd
      omega
    obtain ⟨rfl, rfl⟩ := hA _ ha _ hb _ hc _ hd hab hsum'
    exact ⟨rfl, rfl⟩
  · apply card_image_of_injOn
    intro a ha b hb he
    have := inv a ha
    have := inv b hb
    omega
  · exact mem_image.mpr ⟨A.min' hn, A.min'_mem hn, by simp [f]⟩
  · exact mem_image.mpr ⟨A.max' hn, A.max'_mem hn, rfl⟩
  · intro t ht
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
    have := A.le_max' a ha
    have := inv a ha
    omega

theorem normalizeInt (A : Finset ℤ) (hA : SidonInt A) (hn : A.Nonempty) :
    ∃ T : Finset ℕ, Sidon T ∧ T.card = A.card ∧
      ∀ t ∈ T, (t : ℤ) ≤ A.max' hn - A.min' hn := by
  obtain ⟨T, hs, hc, _, _, hb⟩ := normalizeIntEndpoints A hA hn
  exact ⟨T, hs, hc, hb⟩

end SidonEnergy
