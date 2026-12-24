module

public import RitDensityFromProgressions
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace RitPrimeDensity

/-- The arithmetic modulus is the odd squarefree kernel times the dyadic
progression modulus used by the sampler. -/
def oddSquarefreeKernel (D : ℕ) : ℕ :=
  ∏ p ∈ D.primeFactors, p

theorem oddSquarefreeKernel_properties {D : ℕ} (hD : Odd D) :
    Odd (oddSquarefreeKernel D) ∧ Squarefree (oddSquarefreeKernel D) ∧
      (oddSquarefreeKernel D).primeFactors = D.primeFactors ∧ oddSquarefreeKernel D ∣ D := by
  have hn : D ≠ 0 := by obtain ⟨k, hk⟩ := hD; omega
  have hdiv := Nat.prod_primeFactors_dvd D
  refine ⟨?_, Nat.squarefree_prod_primeFactors D,
    Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors hp), hdiv⟩
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro h
  exact (Nat.not_even_iff_odd.mpr hD) (even_iff_two_dvd.mpr (h.trans hdiv))

theorem sampler_modulus_le {s t D₀ : ℕ} (hD₀ : 0 < D₀)
    (hdeg : 2 ^ t * D₀ ≤ 2 ^ s) :
    let B := 2 ^ max t 2
    B * oddSquarefreeKernel D₀ ≤ 2 ^ (s + 2) ∧ B ≤ 2 ^ (s + 2) := by
  dsimp only
  have hNpos : 0 < oddSquarefreeKernel D₀ := by
    unfold oddSquarefreeKernel
    apply Finset.prod_pos
    exact fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hNle := Nat.le_of_dvd hD₀ (Nat.prod_primeFactors_dvd D₀)
  have hmax : max t 2 ≤ t + 2 := by omega
  have hB : 2 ^ max t 2 ≤ 4 * (2 ^ t) := by
    simpa [pow_add, mul_comm] using
      (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hmax)
  have hQ : 2 ^ max t 2 * oddSquarefreeKernel D₀ ≤ 2 ^ (s + 2) := by
    calc
      _ ≤ (4 * 2 ^ t) * D₀ := Nat.mul_le_mul hB hNle
      _ = 4 * (2 ^ t * D₀) := by ring
      _ ≤ 4 * 2 ^ s := Nat.mul_le_mul_left _ hdeg
      _ = _ := by ring_nf
  exact ⟨hQ, (Nat.le_mul_of_pos_right _ hNpos).trans hQ⟩

/-- The precise cutoff used in §7 lies in the uniform range of the density
estimate, and its logarithm satisfies the numerical bound used in the paper. -/
theorem sampler_cutoff {C s t D₀ : ℕ} (hC : 12 ≤ C) (hD₀ : 0 < D₀)
    (hdeg : 2 ^ t * D₀ ≤ 2 ^ s) :
    let B := 2 ^ max t 2
    let Q := B * oddSquarefreeKernel D₀
    let J := C * (s + 2)
    let x := B * 2 ^ J
    4 ≤ Q ∧ Q ^ 12 ≤ x ∧ Q ^ C ≤ x ∧
      0 < Real.log (x : ℝ) ∧ Real.log (x : ℝ) < (751 / 1000 : ℝ) * J := by
  dsimp only
  let B : ℕ := 2 ^ max t 2
  let Q : ℕ := B * oddSquarefreeKernel D₀
  let J : ℕ := C * (s + 2)
  let x : ℕ := B * 2 ^ J
  change 4 ≤ Q ∧ Q ^ 12 ≤ x ∧ Q ^ C ≤ x ∧
    0 < Real.log (x : ℝ) ∧ Real.log (x : ℝ) < (751 / 1000 : ℝ) * J
  obtain ⟨hQ, hB⟩ := sampler_modulus_le hD₀ hdeg
  change Q ≤ 2 ^ (s + 2) at hQ
  change B ≤ 2 ^ (s + 2) at hB
  have hB4 : 4 ≤ B := pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (le_max_right t 2)
  have hNpos : 0 < oddSquarefreeKernel D₀ := by
    unfold oddSquarefreeKernel
    apply Finset.prod_pos
    exact fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hQ4 : 4 ≤ Q := hB4.trans (Nat.le_mul_of_pos_right _ hNpos)
  have hxC : Q ^ C ≤ x := by
    calc
      _ ≤ (2 ^ (s + 2)) ^ C := Nat.pow_le_pow_left hQ _
      _ = 2 ^ J := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ x := by dsimp [x]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hx12 : Q ^ 12 ≤ x :=
    (pow_le_pow_right₀ (by omega : 1 ≤ Q) hC).trans hxC
  have hJ : 12 * (s + 2) ≤ J := Nat.mul_le_mul_right _ hC
  have hJpos : 0 < J := by omega
  have hxpos : 1 < x := by
    have := Nat.le_mul_of_pos_right B (pow_pos (by decide : 0 < (2 : ℕ)) J)
    exact (by omega : 1 < B).trans_le this
  refine ⟨hQ4, hx12, hxC, Real.log_pos (by exact_mod_cast hxpos), ?_⟩
  have hxupper : x ≤ 2 ^ (s + 2 + J) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ hB
  have hlog := Real.log_le_log (by exact_mod_cast (show 0 < x by omega))
    (show (x : ℝ) ≤ (2 : ℝ) ^ (s + 2 + J) by exact_mod_cast hxupper)
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have hJR : 12 * ((s : ℝ) + 2) ≤ J := by exact_mod_cast hJ
  have hJRpos : (0 : ℝ) < J := by exact_mod_cast hJpos
  have h1 := mul_le_mul_of_nonneg_right
    (show (s : ℝ) + 2 + J ≤ (13 / 12 : ℝ) * J by linarith) (by linarith [Real.log_two_gt_d9] : 0 ≤ Real.log 2)
  have h2 := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (show (0 : ℝ) ≤ (13 / 12 : ℝ) * J by positivity)
  linarith

end RitPrimeDensity
