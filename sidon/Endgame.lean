module

public import AllCore
public import SidonAllN5a.ScalarCore

@[expose] public section

open Finset
noncomputable section
namespace Sidon

theorem short_density (N : ℕ) (A : Finset ℕ)
    (hS : IsSidon (A : Set ℕ)) (hA : A ⊆ Icc 1 N) (hk : 30 ≤ A.card) :
    600 ≤ (N:ℝ) ∧ 289*((A.card:ℝ)-1)^2 ≤ 400*N := by
  let m := ∑ d ∈ range 5, (A.card-(d+1))
  have hs := Small.short_bound (asDiff hS)
    (fun a ha => (Finset.mem_Icc.mp (hA ha)).2) 5 (by omega)
  have he : (∑ d ∈ range 5, 2*(d+1)) = 30 := by decide
  rw [he] at hs
  have hh : m*(m+1) ≤ 30*N := (Nat.le_add_right _ _).trans hs
  have hm : m + 15 = 5*A.card := by
    unfold m
    norm_num [Finset.sum_range_succ]
    omega
  have hk' : (30:ℝ) ≤ A.card := by exact_mod_cast hk
  have hmr : (m:ℝ)+15 = 5*A.card := by exact_mod_cast hm
  have hh' : (m:ℝ)*((m:ℝ)+1) ≤ 30*N := by exact_mod_cast hh
  rw [show (m:ℝ) = 5*A.card - 15 by linarith] at hh'
  constructor <;> nlinarith [sq_nonneg ((A.card:ℝ)-30)]

theorem finish {k N : ℝ} (hk : 30 ≤ k)
    (hd : 600 ≤ N ∧ 289*(k-1)^2 ≤ 400*N)
    (hraw : let n := k - 1
            let H := Real.sqrt (2*n*N)
            let D := (N-1)/H
            ∃ e : ℝ, 0 ≤ e ∧ e ≤ (27/5000)*(1/2:ℝ)^(⌊D⌋₊ - 1) ∧
              k^2 ≤ (D + 2/3 + 2*e) * (H + (4/3)*n + 1/(2*H))) :
    k ≤ Real.sqrt N + aStar * Real.sqrt (k-1) := by
  obtain ⟨e, he, hu, hb⟩ := hraw
  have hn : 29 ≤ k-1 := by linarith
  have hs := dyadic_absorb hn hd.1 hd.2 hu
  have hi := wide_sharp hn hd.1 he hs (by simpa only [sub_add_cancel] using hb)
  simpa only [sub_add_cancel, aStar] using hi

theorem close_card {N : ℕ} {k : ℕ}
    (h : (k:ℝ) ≤ Real.sqrt N + aStar * Real.sqrt ((k:ℝ)-1)) :
    (k:ℝ) ≤ U N := by
  by_cases hk : k = 0
  · rw [hk, Nat.cast_zero]
    have ha := a_bounds.1
    have hh : 0 ≤ aStar := by linarith
    unfold U
    positivity
  exact invert (by exact_mod_cast (show 1 ≤ k by omega)) h

theorem close_sup (N : ℕ) (h : ∀ A : Finset ℕ, IsSidon (A : Set ℕ) → A ⊆ Icc 1 N →
    (A.card:ℝ) ≤ U N) :
    (Erdos30.h N:ℝ) ≤ U N := by
  let T := (Icc 1 N).powerset.filter (fun B : Finset ℕ => IsSidon (B : Set ℕ))
  have hne : T.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [T,IsSidon]
  obtain ⟨A,hA,hmax⟩ := exists_max_image T Finset.card hne
  have he : Erdos30.h N ≤ A.card := Finset.sup_le hmax
  obtain ⟨ha,hs⟩ := mem_filter.mp hA
  exact (show (Erdos30.h N:ℝ) ≤ A.card by exact_mod_cast he).trans (h A hs (mem_powerset.mp ha))

end Sidon
