module

public import RitNorm
public import Mathlib.Basic.Real.Basic

/-!
# F5. Counting bad candidates, conditional on a density hypothesis

Candidates are `p_k = B' * k - 1` for `k ∈ [1, K]`.  A candidate is *admissible* if it is prime
and `gcd (p_k - 1, D0) = 1`.

* `DensityHypothesis B' D0 K θ`: named hypothesis, at least `θ * K` of the `k ∈ [1, K]` are
  admissible (the counting form of what a Thorner–Zaman / Montgomery–Vaughan type theorem gives).
* `count_wrong_zero_le`: if every admissible `k` at which the trial reports zero has
  `p_k ∣ N` with `N ≠ 0`, then the number of `k ∈ [1, K]` at which the trial reports zero
  (non-admissible candidates included) is at most `(1 - θ) K + ⌊log₂ |N|⌋`.
* `count_detect_ge`: the number of admissible `k` with a nonzero report is at least
  `θ K - ⌊log₂ |N|⌋`.  Fraction versions divide by `K`.
-/

@[expose] public section

namespace Rit

/-- The `k`-th candidate `B' * k - 1`. -/
def candidate (B' k : ℕ) : ℕ := B' * k - 1

/-- Admissible candidates: prime, with `gcd (p - 1, D0) = 1`. -/
def Admissible (B' D0 k : ℕ) : Prop :=
  (candidate B' k).Prime ∧ Nat.Coprime (candidate B' k - 1) D0

instance (B' D0 : ℕ) : DecidablePred (Admissible B' D0) := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _))

/-- Number of admissible `k ∈ [1, K]`. -/
def admissibleCount (B' D0 K : ℕ) : ℕ :=
  ((Finset.Icc 1 K).filter (Admissible B' D0)).card

/-- **Named hypothesis (density, counting form).** At least a fraction `θ` of the candidates
`k ∈ [1, K]` are admissible. -/
def DensityHypothesis (B' D0 K : ℕ) (θ : ℝ) : Prop :=
  θ * K ≤ admissibleCount B' D0 K

theorem candidate_injOn {B' : ℕ} (hB : 0 < B') :
    Set.InjOn (candidate B') {k | 1 ≤ k} := by
  intro k hk l hl h
  simp only [Set.mem_ofPred_eq, candidate] at hk hl h
  have h1 : 1 ≤ B' * k := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hB.ne' (by omega))
  have h2 : 1 ≤ B' * l := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hB.ne' (by omega))
  have : B' * k = B' * l := by omega
  exact Nat.eq_of_mul_eq_mul_left hB this

/-- Number of admissible `k ∈ [1, K]` at which `Z` holds is at most the number of distinct prime
factors of `N`, when `Z` at an admissible `k` forces `p_k ∣ N`. -/
theorem card_admissible_bad_le (B' D0 K : ℕ) (hB : 0 < B') (N : ℤ) (hN : N ≠ 0)
    (Z : ℕ → Prop) [DecidablePred Z]
    (hZ : ∀ k ∈ Finset.Icc 1 K, Admissible B' D0 k → Z k → (candidate B' k : ℤ) ∣ N) :
    ((Finset.Icc 1 K).filter (fun k => Admissible B' D0 k ∧ Z k)).card ≤
      N.natAbs.primeFactors.card := by
  apply Finset.card_le_card_of_injOn (candidate B')
  · intro k hk
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, hkK⟩, hadm, hz⟩ := hk
    have hdvd := hZ k (Finset.mem_Icc.mpr ⟨hk1, hkK⟩) hadm hz
    simp only [Finset.mem_coe, Nat.mem_primeFactors]
    exact ⟨hadm.1, Int.natCast_dvd.mp hdvd, Int.natAbs_ne_zero.mpr hN⟩
  · intro k hk l hl h
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hk hl
    exact candidate_injOn hB (show 1 ≤ k from hk.1.1) (show 1 ≤ l from hl.1.1) h

/-- **F5 (counting form).** Number of `k ∈ [1, K]` at which the trial reports zero
(non-admissible, or admissible with a zero evaluation) is at most `(1 - θ) K + ⌊log₂ |N|⌋`. -/
theorem count_wrong_zero_le (B' D0 K : ℕ) (hB : 0 < B') (θ : ℝ)
    (hdens : DensityHypothesis B' D0 K θ) (N : ℤ) (hN : N ≠ 0) (Z : ℕ → Prop) [DecidablePred Z]
    (hZ : ∀ k ∈ Finset.Icc 1 K, Admissible B' D0 k → Z k → (candidate B' k : ℤ) ∣ N) :
    (((Finset.Icc 1 K).filter (fun k => ¬ Admissible B' D0 k ∨ Z k)).card : ℝ) ≤
      (1 - θ) * K + Nat.log 2 N.natAbs := by
  classical
  set I := Finset.Icc 1 K
  have hsplit : I.filter (fun k => ¬ Admissible B' D0 k ∨ Z k) ⊆
      I.filter (fun k => ¬ Admissible B' D0 k) ∪ I.filter (fun k => Admissible B' D0 k ∧ Z k) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_union] at hk ⊢
    by_cases h : Admissible B' D0 k
    · exact Or.inr ⟨hk.1, h, hk.2.resolve_left (not_not.mpr h)⟩
    · exact Or.inl ⟨hk.1, h⟩
  have hc1 := Finset.card_le_card hsplit
  have hc2 := Finset.card_union_le (I.filter (fun k => ¬ Admissible B' D0 k))
    (I.filter (fun k => Admissible B' D0 k ∧ Z k))
  have hneg : (I.filter (fun k => ¬ Admissible B' D0 k)).card + admissibleCount B' D0 K = K := by
    rw [admissibleCount, add_comm, Finset.card_filter_add_card_filter_not]
    simp
  have hbad := card_admissible_bad_le B' D0 K hB N hN Z hZ
  have hlog := card_primeFactors_natAbs_le_log N
  have hdens' : θ * K ≤ (admissibleCount B' D0 K : ℝ) := hdens
  have hnegR : ((I.filter (fun k => ¬ Admissible B' D0 k)).card : ℝ) =
      K - admissibleCount B' D0 K := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast hneg
  have htot : ((I.filter (fun k => ¬ Admissible B' D0 k ∨ Z k)).card : ℝ) ≤
      (I.filter (fun k => ¬ Admissible B' D0 k)).card +
        (I.filter (fun k => Admissible B' D0 k ∧ Z k)).card := by
    exact_mod_cast hc1.trans hc2
  have hbadR : ((I.filter (fun k => Admissible B' D0 k ∧ Z k)).card : ℝ) ≤ Nat.log 2 N.natAbs := by
    exact_mod_cast hbad.trans hlog
  rw [hnegR] at htot
  linarith

/-- **F5 (success count).** At least `θ K - ⌊log₂ |N|⌋` of the `k ∈ [1, K]` are admissible with a
nonzero report. -/
theorem count_detect_ge (B' D0 K : ℕ) (hB : 0 < B') (θ : ℝ)
    (hdens : DensityHypothesis B' D0 K θ) (N : ℤ) (hN : N ≠ 0) (Z : ℕ → Prop) [DecidablePred Z]
    (hZ : ∀ k ∈ Finset.Icc 1 K, Admissible B' D0 k → Z k → (candidate B' k : ℤ) ∣ N) :
    θ * K - Nat.log 2 N.natAbs ≤
      (((Finset.Icc 1 K).filter (fun k => Admissible B' D0 k ∧ ¬ Z k)).card : ℝ) := by
  classical
  have h := count_wrong_zero_le B' D0 K hB θ hdens N hN Z hZ
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 K)
    (fun k => ¬ Admissible B' D0 k ∨ Z k)
  have hcongr : (Finset.Icc 1 K).filter (fun k => ¬ (¬ Admissible B' D0 k ∨ Z k)) =
      (Finset.Icc 1 K).filter (fun k => Admissible B' D0 k ∧ ¬ Z k) := by
    apply Finset.filter_congr
    intro k _
    tauto
  rw [hcongr] at hpart
  simp only [Nat.card_Icc, add_tsub_cancel_right] at hpart
  have hpartR : (((Finset.Icc 1 K).filter (fun k => ¬ Admissible B' D0 k ∨ Z k)).card : ℝ) +
      (((Finset.Icc 1 K).filter (fun k => Admissible B' D0 k ∧ ¬ Z k)).card : ℝ) = K := by
    exact_mod_cast hpart
  linarith

/-- **F5 (fraction form, bad side).** -/
theorem fraction_wrong_zero_le (B' D0 K : ℕ) (hB : 0 < B') (hK : 0 < K) (θ : ℝ)
    (hdens : DensityHypothesis B' D0 K θ) (N : ℤ) (hN : N ≠ 0) (Z : ℕ → Prop) [DecidablePred Z]
    (hZ : ∀ k ∈ Finset.Icc 1 K, Admissible B' D0 k → Z k → (candidate B' k : ℤ) ∣ N) :
    (((Finset.Icc 1 K).filter (fun k => ¬ Admissible B' D0 k ∨ Z k)).card : ℝ) / K ≤
      (1 - θ) + (Nat.log 2 N.natAbs : ℝ) / K := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  rw [div_le_iff₀ hKR, add_mul, div_mul_cancel₀ _ hKR.ne']
  exact count_wrong_zero_le B' D0 K hB θ hdens N hN Z hZ

/-- **F5 (fraction form, success side).** -/
theorem fraction_detect_ge (B' D0 K : ℕ) (hB : 0 < B') (hK : 0 < K) (θ : ℝ)
    (hdens : DensityHypothesis B' D0 K θ) (N : ℤ) (hN : N ≠ 0) (Z : ℕ → Prop) [DecidablePred Z]
    (hZ : ∀ k ∈ Finset.Icc 1 K, Admissible B' D0 k → Z k → (candidate B' k : ℤ) ∣ N) :
    θ - (Nat.log 2 N.natAbs : ℝ) / K ≤
      (((Finset.Icc 1 K).filter (fun k => Admissible B' D0 k ∧ ¬ Z k)).card : ℝ) / K := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  rw [le_div_iff₀ hKR, sub_mul, div_mul_cancel₀ _ hKR.ne']
  exact count_detect_ge B' D0 K hB θ hdens N hN Z hZ

end Rit
