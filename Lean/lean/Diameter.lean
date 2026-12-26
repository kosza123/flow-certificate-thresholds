import AllN
import Residual
import Decay5

open Finset
namespace Sidon
noncomputable section

/-- Strengthening with a vanishing remainder in the diameter, k >= 30. -/
theorem shorter {N : ℕ} {A : Finset ℕ}
    (hS : IsSidon (A : Set ℕ)) (hA : A ⊆ Icc 1 N) (hk : 30 ≤ A.card) :
    ((A.card:ℝ) - aStar*Real.sqrt ((A.card:ℝ)-1))^2 ≤
      (N:ℝ)-1+96/((A.card:ℝ)-1) := by
  obtain ⟨hN,hfloor⟩ := short_density N A hS hA hk
  let n : ℝ := (A.card:ℝ) - 1
  have hn : 29 ≤ n := by
    have hh : (30:ℝ) ≤ A.card := by exact_mod_cast hk
    unfold n
    linarith
  obtain ⟨e, he, hu, hb⟩ := SidonAllN5a.AV26_raw N A hS hA (by omega)
  have hc := dyadic_absorb hn hN hfloor hu
  have hv := dyadic_vanish hn hN hfloor hu
  have hr := residual hn hN he hc (by simpa only [n, sub_add_cancel] using hb)
  change ((A.card:ℝ) - (2*Real.sqrt 2/3)*Real.sqrt n)^2 ≤ (N:ℝ)-1+96/n
  have heq : n+1 = A.card := sub_add_cancel _ _
  dsimp only at hr
  rw [heq] at hr
  linarith only [hr,hv]

theorem shift {T : Finset ℕ} {D : ℕ} (ht : SidonEnergy.Sidon T)
    (hu : ∀ a ∈ T, a ≤ D) :
    ∃ B : Finset ℕ, IsSidon (B : Set ℕ) ∧ B ⊆ Icc 1 (D+1) ∧ B.card = T.card := by
  refine ⟨T.image Nat.succ, ?_, ?_, card_image_of_injective _ Nat.succ_injective⟩
  · intro a ha b hb c hc d hd he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hc
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hd
    by_cases h : i = j
    · left; omega
    · have h' := ht i hi j hj m hm l hl h (by omega)
      right; omega
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact mem_Icc.mpr ⟨by omega, Nat.succ_le_succ (hu i hi)⟩

/-- D is max A minus min A. The single bound holds for every k >= 2. -/
theorem diameter_int (A : Finset ℤ) (hS : SidonEnergy.SidonInt A) (hn : A.Nonempty)
    (hk : 2 ≤ A.card) :
    ((A.card:ℝ) - (2*Real.sqrt 2/3)*Real.sqrt ((A.card:ℝ)-1))^2 ≤
      ((A.max' hn - A.min' hn : ℤ):ℝ) + min 1 (96/((A.card:ℝ)-1)) := by
  obtain ⟨T,ht,hc,hb⟩ := SidonEnergy.normalizeInt A hS hn
  let D := (A.max' hn - A.min' hn).toNat
  have hd : 0 ≤ A.max' hn - A.min' hn := sub_nonneg.mpr (min'_le_max' _ _)
  have ed : (D:ℝ) = ((A.max' hn - A.min' hn : ℤ):ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hd]
  obtain ⟨B,hB,hI,hC⟩ := shift ht (D := D) (fun a ha => by
    have := hb a ha
    unfold D
    omega)
  have hh := sharp_sqrt (D+1) B hB hI
  rw [hC,hc,Nat.cast_add,Nat.cast_one] at hh
  have h2 : (2:ℝ) ≤ A.card := by exact_mod_cast hk
  have hx : 0 ≤ (A.card:ℝ) - (2*Real.sqrt 2/3)*Real.sqrt ((A.card:ℝ)-1) := by
    have hu := mul_le_mul_of_nonneg_right a_bounds.2.1 (Real.sqrt_nonneg ((A.card:ℝ)-1))
    have hr : Real.sqrt ((A.card:ℝ)-1) ≤ (A.card:ℝ) := by
      apply (Real.sqrt_le_iff).mpr
      constructor <;> nlinarith
    unfold aStar at hu
    linarith
  have hsq := pow_le_pow_left₀ hx (sub_le_iff_le_add.mpr hh) 2
  rw [Real.sq_sqrt (by positivity)] at hsq
  rw [← ed, ← min_add_add_left]
  refine le_min hsq ?_
  by_cases h30 : 30 ≤ A.card
  · have hm := shorter hB hI (by omega)
    rw [hC,hc,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hm
    exact hm
  · refine hsq.trans (add_le_add_right ?_ _)
    have h29 : (A.card:ℝ) ≤ 29 := by exact_mod_cast (show A.card ≤ 29 by omega)
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)

end
end Sidon
#print axioms Sidon.shorter
#print axioms Sidon.diameter_int
