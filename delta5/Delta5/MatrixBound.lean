module

public import Delta5.StageA
public import Delta5.StageB

/- Module-system port for Palomar. See NOTICE for source and changes. -/
@[expose] public section


/-!
# Stages A + B combined: the degree bound at matrix level

`L` plays the role of the reduced Laplacian of `G` at a vertex `v` of degree `d`, and `u i` is the
other end of the `i`-th edge at `v`.  The hypotheses are exactly the graph facts used in the
argument, stated for determinants:

* `hrow`: `L 𝟙 = Σ_i e_{u i}` (row sums of a Laplacian vanish);
* `hdiag`, `hdiag_nonneg`: `0 ≤ K (u i) (u i) < 1` for `K = L⁻¹` (effective resistance of a non-bridge
  edge; `K` is positive definite);
* `hmove`: moving an edge `v–u i` to `u i–u j` (for `u i ≠ u j`) does not increase the determinant;
* `hsplit`: splitting `v` into two vertices does not increase the determinant (bordered matrix).

With the matrix-tree theorem these say that `G` is a bridgeless maximiser of the number of spanning
trees; that translation is **not** formalized here.  Conclusion: `d ≤ 5`.
-/

open Matrix Finset

namespace Delta5

variable {N d : ℕ}

/-- `(K 𝟙_u)` entries: `(K *ᵥ Σ_j e_{u j}) x = Σ_j K x (u j)`. -/
lemma mulVec_sum_single (K : Matrix (Fin N) (Fin N) ℝ) (u : Fin d → Fin N) (s : Finset (Fin d))
    (x : Fin N) : (K *ᵥ ∑ j ∈ s, Pi.single (u j) (1 : ℝ)) x = ∑ j ∈ s, K x (u j) := by
  rw [mulVec_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl; intro j _
  rw [mulVec_single_one]; rfl

/-- **Degree bound at matrix level.** -/
theorem degree_le_five (L : Matrix (Fin N) (Fin N) ℝ) (hdet : 0 < L.det) (hsym : L.IsSymm)
    (u : Fin d → Fin N)
    (hrow : L *ᵥ (fun _ => (1 : ℝ)) = ∑ i, Pi.single (u i) (1 : ℝ))
    (hdiag : ∀ i, L⁻¹ (u i) (u i) < 1)
    (hdiag_nonneg : ∀ i, 0 ≤ L⁻¹ (u i) (u i))
    (hmove : ∀ i j, u i ≠ u j →
      (L - vecMulVec (Pi.single (u i) 1) (Pi.single (u i) 1)
        + vecMulVec (Pi.single (u i) 1 - Pi.single (u j) 1)
            (Pi.single (u i) 1 - Pi.single (u j) 1)).det ≤ L.det)
    (hsplit : ∀ A : Finset (Fin d),
      let β : Fin N → ℝ := ∑ j ∈ Aᶜ, Pi.single (u j) 1
      (Matrix.fromBlocks L (Matrix.of fun k (_ : Unit) => -β k)
        (Matrix.of fun (_ : Unit) k => -β k)
        (Matrix.of fun (_ : Unit) (_ : Unit) => ∑ w, β w)).det ≤ L.det) :
    d ≤ 5 := by
  have hL : IsUnit L.det := isUnit_iff_ne_zero.mpr hdet.ne'
  set K := L⁻¹ with hK
  have hKsym : K.IsSymm := hsym.inv
  set g : Fin d → Fin d → ℝ := fun i j => K (u i) (u j) with hg
  -- (a) unit row sums
  have hrowg : ∀ i, ∑ j, g i j = 1 := by
    intro i
    have h1 : K *ᵥ (L *ᵥ (fun _ => (1 : ℝ))) = fun _ => 1 := by
      rw [mulVec_mulVec, hK, nonsing_inv_mul L hL, one_mulVec]
    rw [hrow] at h1
    have h2 := congrFun h1 (u i)
    rw [mulVec_sum_single] at h2
    simpa [hg] using h2
  -- (c) the move inequality
  have hmoveg : ∀ i j, i ≠ j → (1 - g i i) * g j j ≤ 2 * g i j - (g i j) ^ 2 := by
    intro i j _
    by_cases huij : u i = u j
    · have e1 : g i j = g i i := by simp only [hg, huij]
      have e2 : g j j = g i i := by simp only [hg, huij]
      rw [e1, e2]
      have := hdiag_nonneg i
      nlinarith
    · have h := hmove i j huij
      rw [det_move L hL hsym (u i) (u j)] at h
      have : 1 + (1 - K (u i) (u i)) * K (u j) (u j) - 2 * K (u i) (u j) + (K (u i) (u j)) ^ 2
          ≤ 1 := by
        by_contra hc
        have hc := lt_of_not_ge hc
        have := mul_lt_mul_of_pos_left hc hdet
        linarith
      simp only [hg]
      linarith
  by_contra hd
  have hd6 : 6 ≤ d := by omega
  obtain ⟨A, hA⟩ := exists_cut_gt_one hd6 g hrowg hdiag hmoveg
  -- the split along `A` increases the determinant
  have hs := hsplit A
  simp only at hs
  set β : Fin N → ℝ := ∑ j ∈ Aᶜ, Pi.single (u j) 1 with hβ
  set γ : Fin N → ℝ := ∑ i ∈ A, Pi.single (u i) 1 with hγ
  have hsum : L *ᵥ (fun _ => (1 : ℝ)) = β + γ := by
    rw [hrow, hβ, hγ, add_comm, sum_add_sum_compl]
  rw [split_ratio L hL β γ hsum, hβ, hγ, cross_eq_sum] at hs
  have hcross : ∑ j ∈ Aᶜ, ∑ i ∈ A, K (u j) (u i) = ∑ i ∈ A, ∑ j ∈ Aᶜ, g i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    simp only [hg]
    exact hKsym.apply (u i) (u j)
  rw [hcross] at hs
  have := mul_lt_mul_of_pos_left hA hdet
  linarith

end Delta5
