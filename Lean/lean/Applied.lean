import Gamma
import Small
import Inverse
import Translate
import Parameters
import FinalCert

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Finset
namespace Sidon
noncomputable section

def cWT : ℝ := 943668097704 / 1000000000000
def rWT : ℝ := 23129882189199 / 10000000000000

theorem certified :
    FinalCert.d.A*rWT ≤ cWT ∧ FinalCert.d.B ≤ cWT*rWT := by
  have he := FinalCert.valid.scaled' (cn:=943668097704) (cd:=1000000000000)
    (rn:=23129882189199) (rd:=10000000000000)
    (by decide) (by decide) FinalCert.ar FinalCert.br
  simp only [Nat.cast_ofNat] at he
  exact he

theorem feasible :
    942/1000 ≤ cWT ∧ cWT ≤ 94367/100000 ∧ 0 < rWT ∧ cWT + 2*rWT ≤ 557/100 := by
  norm_num [cWT,rWT]

theorem gamma_diameter {T : Finset ℕ} {D g : ℕ} (hT : GammaEnergy.Golomb T g)
    (hg : 1 ≤ g) (hgk : g < T.card) (hTD : ∀ a ∈ T, a ≤ D) (hk : 30 ≤ T.card) :
    ((T.card:ℝ) - cWT*Real.sqrt ((T.card:ℝ)-g))^2 ≤ g*((D:ℝ)+1) :=
  interval_gamma FinalCert.valid cWT rWT (by linarith [feasible.1]) feasible.2.2.1
    feasible.2.2.2 certified.1 certified.2 hT hg hgk hTD hk

theorem interval_all {T : Finset ℕ} {D : ℕ} (hT : SidonEnergy.Sidon T)
    (hTD : ∀ a ∈ T, a ≤ D) (hk : 1 ≤ T.card) :
    ((T.card:ℝ) - cWT*Real.sqrt ((T.card:ℝ)-1))^2 ≤ (D:ℝ)+1 := by
  by_cases hx : T.card = 1
  · simp [hx]
  by_cases h : 30 ≤ T.card
  · exact interval_bound FinalCert.valid cWT rWT (by linarith [feasible.1]) feasible.2.2.1
      feasible.2.2.2 certified.1 certified.2 hT hTD h
  · exact Small.diameter hT hTD (by omega) (by omega) cWT feasible.1 (by linarith [feasible.2.1])

theorem int_diameter (A : Finset ℤ) (hA : SidonEnergy.SidonInt A) (hn : A.Nonempty) :
    ((A.card:ℝ) - cWT*Real.sqrt ((A.card:ℝ)-1))^2 ≤
      ((A.max' hn - A.min' hn : ℤ):ℝ)+1 := by
  obtain ⟨T, ht, hc, hb⟩ := SidonEnergy.normalizeInt A hA hn
  have hD : 0 ≤ A.max' hn - A.min' hn := sub_nonneg.mpr (min'_le_max' _ _)
  have he := interval_all ht (D := (A.max' hn - A.min' hn).toNat)
    (fun t h => by have := hb t h; omega) (by rw [hc]; exact card_pos.mpr hn)
  rw [hc, ← Int.cast_natCast (R := ℝ) (A.max' hn - A.min' hn).toNat, Int.toNat_of_nonneg hD] at he
  exact he

theorem nat_length {A : Finset ℕ} {N : ℕ} (hA : SidonEnergy.Sidon A)
    (hsub : A ⊆ Icc 1 N) (hn : A.Nonempty) :
    ((A.card:ℝ) - cWT*Real.sqrt ((A.card:ℝ)-1))^2 ≤ (N:ℝ) := by
  obtain ⟨T, ht, hc, hb⟩ := SidonEnergy.normalize A hA hn
  have he := interval_all ht hb (by rw [hc]; exact card_pos.mpr hn)
  rw [hc] at he
  refine he.trans ?_
  have hi := mem_Icc.mp (hsub (A.max'_mem hn))
  have hl := mem_Icc.mp (hsub (A.min'_mem hn))
  have hmm := A.min'_le _ (A.max'_mem hn)
  exact_mod_cast (show A.max' hn - A.min' hn + 1 ≤ N by omega)

theorem medium {A : Finset ℕ} {N : ℕ} (hA : SidonEnergy.Sidon A)
    (hsub : A ⊆ Icc 1 N) (hn : A.Nonempty) (hU : N ≤ 122500) :
    (A.card:ℝ) ≤ Real.sqrt N + (2*Real.sqrt 2/3)*Real.sqrt (Real.sqrt N)+4/9 -
      (1/20)/Real.sqrt (Real.sqrt N) := by
  have hk : 1 ≤ A.card := card_pos.mpr hn
  have hN := mem_Icc.mp (hsub (A.max'_mem hn))
  exact inverse_improved (by exact_mod_cast hk) feasible.2.1
    (by exact_mod_cast hN.1.trans hN.2) (by exact_mod_cast hU) (nat_length hA hsub hn)
end
end Sidon
