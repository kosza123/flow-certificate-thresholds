import Decay
import AlgebraLarge
import SidonAllN5a.Defs
import Small
import Translate

/-!
Sharp finite correction to the displayed all-N bound. This file isolates
the algebra and the interface of the two independently proved estimates.
-/
open Finset
noncomputable section
namespace Sidon

def aStar : ℝ := 2 * Real.sqrt 2 / 3

theorem a_bounds : 942/1000 ≤ aStar ∧ aStar ≤ 1 ∧ aStar^2 = 8/9 := by
  unfold aStar
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hp := Real.sqrt_nonneg 2
  refine ⟨?_,?_,?_⟩ <;> nlinarith

theorem asDiff {A : Finset ℕ} (h : IsSidon (A : Set ℕ)) : SidonEnergy.Sidon A := by
  intro a ha b hb c hc d hd hne he
  rcases h a ha b hb d hd c hc he with h'|h'
  · exact False.elim (hne h'.1)
  · exact ⟨h'.1, h'.2.symm⟩

theorem small_closed (N : ℕ) (A : Finset ℕ)
    (hS : IsSidon (A : Set ℕ)) (hA : A ⊆ Icc 1 N) (hk : A.card ≤ 29) :
    (A.card:ℝ) ≤ Real.sqrt N + aStar*Real.sqrt ((A.card:ℝ)-1) := by
  have hzero : 0 ≤ aStar := by linarith [a_bounds.1]
  by_cases h : A.card = 0
  · rw [h, Nat.cast_zero]
    positivity
  have hn := card_pos.mp (show 0 < A.card by omega)
  have hl := mem_Icc.mp (hA (A.min'_mem hn))
  have hu := mem_Icc.mp (hA (A.max'_mem hn))
  have hmm := A.min'_le _ (A.max'_mem hn)
  have hN : 1 ≤ N := by omega
  by_cases h1 : A.card = 1
  · rw [h1, Nat.cast_one, sub_self, Real.sqrt_zero, mul_zero, add_zero]
    exact Real.le_sqrt_of_sq_le (by rw [one_pow]; exact_mod_cast hN)
  obtain ⟨T, ht, hc, hb⟩ := SidonEnergy.normalize A (asDiff hS) hn
  have he := Small.diameter ht hb (by omega) (by omega) aStar a_bounds.1 a_bounds.2.1
  rw [hc] at he
  have hd : (↑(A.max' hn - A.min' hn):ℝ)+1 ≤ N := by
    exact_mod_cast (show A.max' hn - A.min' hn + 1 ≤ N by omega)
  linarith only [Real.le_sqrt_of_sq_le (he.trans hd)]

theorem large_closed {n N e : ℝ} (hn : 29 ≤ n)
    (hx : n+1 - (94367/100000)*Real.sqrt n ≤ Real.sqrt N) (he : 0 ≤ e)
    (hdec : e ≤ (27/5000)*(1/2:ℝ)^(⌊(N-1) / Real.sqrt (2*n*N)⌋₊ - 1))
    (hraw : let H := Real.sqrt (2*n*N)
            let D := (N-1)/H
            (n+1)^2 ≤ (D + 2/3 + 2*e) * (H + (4/3)*n + 1/(2*H))) :
    n+1 ≤ Real.sqrt N + aStar * Real.sqrt n := by
  obtain ⟨hN,hfloor⟩ := density_floor hn hx
  exact wide_sharp hn hN he (dyadic_absorb hn hN hfloor hdec) hraw

def U (N : ℕ) : ℝ := Real.sqrt N + 4/9 + aStar*Real.sqrt (Real.sqrt N - 7/9)

theorem invert {N : ℕ} {k : ℝ} (hk : 1 ≤ k)
    (h : k ≤ Real.sqrt N + aStar*Real.sqrt (k-1)) : k ≤ U N := by
  have ha := a_bounds.2.2
  have hp : 0 ≤ aStar := by linarith [a_bounds.1]
  have hq : (Real.sqrt (k-1) - aStar/2)^2 ≤ Real.sqrt N - 7/9 := by
    linarith only [h, ha, Real.sq_sqrt (sub_nonneg.mpr hk)]
  have he := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hq) hp
  unfold U
  linarith only [he, h, ha]

theorem strict_gain {N : ℕ} (hN : 1 ≤ N) :
    U N < Real.sqrt N + aStar * Real.sqrt (Real.sqrt N) + 4/9 := by
  have hpos : 0 < aStar := by linarith [a_bounds.1]
  have hs : (1:ℝ) ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by rw [one_pow]; exact_mod_cast hN)
  have hh : Real.sqrt (Real.sqrt N - 7/9) < Real.sqrt (Real.sqrt N) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  unfold U
  linarith only [mul_lt_mul_of_pos_left hh hpos]
end Sidon
