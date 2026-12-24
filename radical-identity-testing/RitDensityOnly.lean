module

public import RitBesicovitchProof
public import RitNormBound

/-!
# The assembled theorem with the density hypothesis as the only external hypothesis

`rit_main_density_only` combines
* `besicovitchPrimes` (Besicovitch's theorem for primes, proved),
* the reduction `besicovitchInjective_of_primes` (pairwise coprime bases `> 1`, not perfect
  powers),
* the explicit height bound `normSizeBound_circuitClass` for the norm in the presentation ring,
* the counting argument under `DensityHypothesis`.

The height bound is `Λ = D^m · (m·δ + 2·y·size C)` where `D = 2^s · D0 ≤ 2^δ`, and `2^y` bounds
the product of the bases, every radicand `a_i` and every constant of the circuit (`y ≥ 1`).
-/

@[expose] public section

namespace Rit

open Pres

variable {m D : ℕ} {b : Fin m → ℕ}

theorem baseProd_eq_prod (hb : ∀ j, 1 ≤ b j) : baseProd b = ∏ j, b j :=
  Finset.prod_congr rfl fun j _ => max_eq_left (hb j)

/-- Under a coherent presentation, the coordinate size of the input monomial `c_i ∏_j T_j^{r_ij}`
is at most the radicand `a_i`. -/
theorem input_size_le_radicand (hb : ∀ j, 1 ≤ b j) {n : ℕ} {a d : Fin n → ℕ}
    {c : Fin n → ℤ} {e r : Fin n → Fin m → ℕ}
    (hpres : IsCoherentPresentation (D := D) (b := b) a d c e r) (i : Fin n) :
    (c i).natAbs * ∏ j, b j ^ (r i j / D) ≤ a i := by
  obtain ⟨hd, h | ⟨hc, ha, hr⟩⟩ := hpres i
  · rw [h.2]; simp
  · rw [hc, ha, Int.natAbs_one, one_mul]
    refine Finset.prod_le_prod fun j _ => Nat.pow_le_pow_right (hb j) ?_
    apply Nat.div_le_of_le_mul
    calc r i j ≤ d i * r i j := Nat.le_mul_of_pos_left _ hd
      _ = D * e i j := hr j

/-- **Explicit height bound from the data of a normalization (presentation-ring norm).** -/
theorem normSizeBound_of_presentation (hD : 0 < D) (hb : ∀ j, 1 ≤ b j) {n : ℕ} (C : Circuit n)
    {a d : Fin n → ℕ} {c : Fin n → ℤ} {e r : Fin n → Fin m → ℕ}
    (hpres : IsCoherentPresentation (D := D) (b := b) a d c e r)
    (y δ : ℕ) (hy : 1 ≤ y) (hδ : D ≤ 2 ^ δ) (hbase : ∏ j, b j ≤ 2 ^ y)
    (hrad : ∀ i, a i ≤ 2 ^ y) (hconst : C.maxConst ≤ 2 ^ y) :
    NormSizeBound (circuitClass (D := D) (b := b) C c r) (D ^ m * (m * δ + 2 * y * C.size)) :=
  normSizeBound_circuitClass hD y δ hy hδ C c r (by rw [baseProd_eq_prod hb]; exact hbase) hconst
    (fun i => (input_size_le_radicand hb hpres i).trans (hrad i))

open Classical in
/-- **Assembled theorem with `DensityHypothesis` as the only external hypothesis.**
Data of the normalization: bases `b_j > 1`, pairwise coprime, not perfect powers; a coherent
presentation `a_i = ∏_j b_j^{e_ij}`, `d_i r_ij = D e_ij` (or `a_i = 0 = c_i`) with
`D = 2^s · D0`, `D0` odd; size parameters `y ≥ 1`, `δ` with `D ≤ 2^δ`, `∏_j b_j ≤ 2^y`,
`a_i ≤ 2^y`, `|constants of C| ≤ 2^y`.  With `Λ = D^m · (m·δ + 2·y·size C)`:
1. if `C(a_1^{1/d_1}, …) = 0`, then the trial value is `0` at every prime `p` and every family of
   `D`-th roots of the bases in `GaloisField p 2`;
2. at every admissible candidate `p_k`, root families exist in `GaloisField p_k 2`;
3. if `C(a_1^{1/d_1}, …) ≠ 0`, then for every choice of root families at least `θ K - Λ` of the
   `k ∈ [1, K]` are admissible and give a nonzero value, and at most `(1 - θ) K + Λ` give zero. -/
theorem rit_main_density_only (s : ℕ) {D0 : ℕ} (hD0 : Odd D0) {m n : ℕ} (b : Fin m → ℕ)
    (hcop : Pairwise fun i j => Nat.Coprime (b i) (b j)) (hb : ∀ j, 1 < b j)
    (hnp : ∀ j, ∀ c k : ℕ, c ^ k = b j → k = 1)
    (C : Circuit n) (a d : Fin n → ℕ) (c : Fin n → ℤ) (e r : Fin n → Fin m → ℕ)
    (hpres : IsCoherentPresentation (D := 2 ^ s * D0) (b := b) a d c e r)
    (y δ : ℕ) (hy : 1 ≤ y) (hδ : 2 ^ s * D0 ≤ 2 ^ δ) (hbase : ∏ j, b j ≤ 2 ^ y)
    (hrad : ∀ i, a i ≤ 2 ^ y) (hconst : C.maxConst ≤ 2 ^ y)
    (K : ℕ) (θ : ℝ) (hdens : DensityHypothesis (progModulus s) D0 K θ) :
    (C.eval (fun i => (a i : ℝ) ^ ((d i : ℝ)⁻¹)) = 0 →
      ∀ (p : ℕ) [Fact p.Prime] (w : Fin m → GaloisField p 2),
        (∀ j, w j ^ (2 ^ s * D0) = (b j : GaloisField p 2)) →
        C.eval (coherentInput m c r w) = 0) ∧
    (∀ k (hk : Admissible (progModulus s) D0 k),
      ∃ w : Fin m → Fp2 (candidate (progModulus s) k) hk.1,
        ∀ j, w j ^ (2 ^ s * D0) = (b j : Fp2 (candidate (progModulus s) k) hk.1)) ∧
    (C.eval (fun i => (a i : ℝ) ^ ((d i : ℝ)⁻¹)) ≠ 0 →
      ∀ (z : ∀ k (hk : Admissible (progModulus s) D0 k),
          Fin m → Fp2 (candidate (progModulus s) k) hk.1),
        (∀ k hk j, z k hk j ^ (2 ^ s * D0) =
          (b j : Fp2 (candidate (progModulus s) k) hk.1)) →
        θ * K - (((2 ^ s * D0) ^ m * (m * δ + 2 * y * C.size) : ℕ) : ℝ) ≤
          (((Finset.Icc 1 K).filter (fun k => ∃ hk : Admissible (progModulus s) D0 k,
            C.eval (coherentInput m c r (z k hk)) ≠ 0)).card : ℝ) ∧
        (((Finset.Icc 1 K).filter (fun k => ¬ ∃ hk : Admissible (progModulus s) D0 k,
            C.eval (coherentInput m c r (z k hk)) ≠ 0)).card : ℝ) ≤
          (1 - θ) * K + (((2 ^ s * D0) ^ m * (m * δ + 2 * y * C.size) : ℕ) : ℝ)) := by
  have hD := rootDegree_pos s hD0
  have heq := realValue_eq_original hD C hpres
  have hΛ := normSizeBound_of_presentation hD (fun j => (hb j).le) C hpres y δ hy hδ hbase hrad
    hconst
  have hmain := rit_main_primes s hD0 b besicovitchPrimes hcop hb hnp C c r K θ hdens _ hΛ
  refine ⟨fun h0 => hmain.1 (heq ▸ h0), hmain.2.1, fun hne => hmain.2.2 (heq ▸ hne)⟩

end Rit
