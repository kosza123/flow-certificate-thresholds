module

public import Delta5.StageA

/- Module-system port for Palomar. See NOTICE for source and changes. -/
@[expose] public section


/-!
# The real inequality behind the stability of `Δ ≤ 5`

`stab_real`: for `d ≥ 6`, a real `d × d` array `g` with unit row sums and a real `ρ ≥ 1` with
`8 ρ² + 18 ρ - 27 < 0` (that is `1 / ρ > (3 + √33) / 9`), the three families of inequalities

* moves:       `1 + (1 - g i i) g j j - 2 g i j + (g i j)² ≤ ρ` for `i ≠ j`,
* contraction: `3 g i i ≤ 2 ρ`,
* splits:      `∑_{i ∈ A} ∑_{j ∉ A} g i j ≤ ρ` for every `A`,

cannot hold together.  (In the graph, `ρ = T(m) / τ(G)`; the stability statement and the lemma
`T(m + 1) ≥ 3/2 T(m)` behind the contraction bound come from Filip's work in a separate chat with GPT
(OpenAI); the route below, summing the move inequalities before dividing, was reconstructed by the
coordinating Claude session and checked here.)

Route, with `S = ∑ g i i`:
1. summing the moves over `j ≠ i`, Cauchy–Schwarz on each row, summing over `i`, and
   `d ∑ (g i i)² ≥ S²` give `d (d-2)² + (d² - 3) S - (d - 2) S² ≤ d (d-1)² ρ`;
2. averaging the splits over `3`-element sets gives `3 (d - 3) (d - S) ≤ ρ d (d - 1)`;
3. the contraction bounds give `3 S ≤ 2 ρ d`;
4. the left side of 1 is a concave quadratic in `S`, positive (beyond the right side) at both ends of
   the interval allowed by 2 and 3, for every `d ≥ 6`.  At `d = 6` the left end reduces exactly to
   `8 ρ² + 18 ρ - 27 < 0`.
-/

open Finset

namespace Delta5

variable {d : ℕ}

/-- A concave quadratic which is positive at both ends of an interval is positive inside it. -/
lemma concave_pos {a b x c β γ : ℝ} (hc : 0 ≤ c) (hax : a ≤ x) (hxb : x ≤ b)
    (ha : 0 < -c * a ^ 2 + β * a + γ) (hb : 0 < -c * b ^ 2 + β * b + γ) :
    0 < -c * x ^ 2 + β * x + γ := by
  by_cases h : 0 ≤ β - c * (x + a)
  · have h1 : 0 ≤ (x - a) * (β - c * (x + a)) := mul_nonneg (by linarith) h
    have e : -c * x ^ 2 + β * x + γ = (-c * a ^ 2 + β * a + γ) + (x - a) * (β - c * (x + a)) := by
      ring
    linarith
  · have h' : β - c * (x + b) ≤ 0 := by
      have : c * (x + a) ≤ c * (x + b) := mul_le_mul_of_nonneg_left (by linarith) hc
      linarith
    have h1 : 0 ≤ (x - b) * (β - c * (x + b)) := mul_nonneg_of_nonpos_of_nonpos (by linarith) h'
    have e : -c * x ^ 2 + β * x + γ = (-c * b ^ 2 + β * b + γ) + (x - b) * (β - c * (x + b)) := by
      ring
    linarith

/-- The summed move inequality for one row, after Cauchy–Schwarz. -/
lemma stab_row (g : Fin d → Fin d → ℝ) (hrow : ∀ i, ∑ j, g i j = 1) (ρ : ℝ)
    (hmove : ∀ i j, i ≠ j → 1 + (1 - g i i) * g j j - 2 * g i j + (g i j) ^ 2 ≤ ρ) (i : Fin d) :
    (((d : ℝ) - 1) ^ 2 + ((d : ℝ) - 1) * (∑ k, g k k) - 2 * (d : ℝ) + 3)
      + g i i * (((d : ℝ) - 1) * (1 - ∑ k, g k k) - 2) + (d : ℝ) * (g i i) ^ 2
      ≤ ((d : ℝ) - 1) ^ 2 * ρ := by
  set r := g i i with hr
  set S := ∑ k, g k k with hS
  set s := (univ : Finset (Fin d)).erase i with hs
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact Fin.elim0 i)
  have hs_card : (s.card : ℝ) = (d : ℝ) - 1 := by
    rw [hs, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.cast_sub hd1]
    simp
  have hsumS : ∑ j ∈ s, g j j = S - r := by
    have := add_sum_erase (univ : Finset (Fin d)) (fun k => g k k) (mem_univ i)
    rw [hs, hS, hr]; linarith
  have hsumrow : ∑ j ∈ s, g i j = 1 - r := by
    have := add_sum_erase (univ : Finset (Fin d)) (fun k => g i k) (mem_univ i)
    rw [hrow i] at this
    rw [hs, hr]; linarith
  have hsum : ∑ j ∈ s, (1 + (1 - r) * g j j - 2 * g i j + (g i j) ^ 2) ≤ ∑ j ∈ s, ρ := by
    apply sum_le_sum
    intro j hj
    exact hmove i j (ne_of_mem_erase hj).symm
  rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hsumS, hsumrow,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hs_card] at hsum
  have hcs := sum_mul_sq_le_sq_mul_sq s (fun j => g i j) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, sum_const, nsmul_eq_mul] at hcs
  rw [hsumrow, hs_card] at hcs
  set Q := ∑ j ∈ s, g i j ^ 2 with hQ
  have hdnn : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    linarith
  have h1 := mul_le_mul_of_nonneg_left hsum hdnn
  nlinarith [h1, hcs]

/-- Step 4 of `stab_real`: the polynomial contradiction, with `D = n + 6`. -/
lemma stab_poly (n S ρ : ℝ) (hn : 0 ≤ n) (hρ1 : 1 ≤ ρ) (hρ : 8 * ρ ^ 2 + 18 * ρ - 27 < 0)
    (h2 : 3 * (n + 6 - 3) * (n + 6 - S) ≤ ρ * (n + 6) * (n + 6 - 1))
    (h3 : 3 * S ≤ 2 * ρ * (n + 6))
    (hq : (n + 6) * (n + 6 - 2) ^ 2 + ((n + 6) ^ 2 - 3) * S - (n + 6 - 2) * S ^ 2
      - (n + 6) * (n + 6 - 1) ^ 2 * ρ ≤ 0) : False := by
  -- the coefficients in `ρ`
  have k1 : 10 * ρ ^ 2 + 36 * ρ - 54 < 0 := by nlinarith [sq_nonneg ρ]
  have k2 : ρ ^ 2 + 6 * ρ - 9 < 0 := by nlinarith [sq_nonneg ρ]
  have k4 : 40 * ρ ^ 2 + 18 * ρ - 72 < 0 := by nlinarith [sq_nonneg ρ]
  have k5 : 4 * ρ ^ 2 + 3 * ρ - 9 < 0 := by nlinarith [sq_nonneg ρ]
  have k3 : 32 * ρ ^ 2 + 9 * ρ - 48 < 0 := by nlinarith [sq_nonneg ρ]
  have hNneg : 3 * (8 * ρ ^ 2 + 18 * ρ - 27) + n * (10 * ρ ^ 2 + 36 * ρ - 54)
      + n ^ 2 * (ρ ^ 2 + 6 * ρ - 9) < 0 := by
    have t1 : n * (10 * ρ ^ 2 + 36 * ρ - 54) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn k1.le
    have t2 : n ^ 2 * (ρ ^ 2 + 6 * ρ - 9) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) k2.le
    linarith
  have hWneg : 3 * (32 * ρ ^ 2 + 9 * ρ - 48) + n * (40 * ρ ^ 2 + 18 * ρ - 72)
      + n ^ 2 * (4 * ρ ^ 2 + 3 * ρ - 9) < 0 := by
    have t1 : n * (40 * ρ ^ 2 + 18 * ρ - 72) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn k4.le
    have t2 : n ^ 2 * (4 * ρ ^ 2 + 3 * ρ - 9) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) k5.le
    linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = n + 6 := ⟨_, rfl⟩
  rw [← hD] at h2 h3 hq
  -- the scaled variable `y = 3 (D - 3) S` and the ends of its interval
  have hD3 : (0 : ℝ) < D - 3 := by rw [hD]; linarith
  have hay : 3 * (D - 3) * D - ρ * D * (D - 1) ≤ 3 * (D - 3) * S := by nlinarith [h2]
  have hyb : 3 * (D - 3) * S ≤ 2 * ρ * D * (D - 3) := by
    have := mul_le_mul_of_nonneg_left h3 hD3.le
    nlinarith [this]
  have hc0 : (0 : ℝ) ≤ D - 2 := by rw [hD]; linarith
  have hDpos : (0 : ℝ) < D := by rw [hD]; linarith
  have hD1 : (0 : ℝ) < (D - 1) ^ 2 := by
    have : (0 : ℝ) < D - 1 := by rw [hD]; linarith
    positivity
  have hD3' : (0 : ℝ) < (D - 3) ^ 2 := by positivity
  have pa : 0 < -(D - 2) * (3 * (D - 3) * D - ρ * D * (D - 1)) ^ 2
      + 3 * (D - 3) * (D ^ 2 - 3) * (3 * (D - 3) * D - ρ * D * (D - 1))
      + 9 * (D - 3) ^ 2 * (D * (D - 2) ^ 2 - D * (D - 1) ^ 2 * ρ) := by
    have e : -(D - 2) * (3 * (D - 3) * D - ρ * D * (D - 1)) ^ 2
        + 3 * (D - 3) * (D ^ 2 - 3) * (3 * (D - 3) * D - ρ * D * (D - 1))
        + 9 * (D - 3) ^ 2 * (D * (D - 2) ^ 2 - D * (D - 1) ^ 2 * ρ)
        = -(D * (D - 1) ^ 2 * (3 * (8 * ρ ^ 2 + 18 * ρ - 27) + n * (10 * ρ ^ 2 + 36 * ρ - 54)
          + n ^ 2 * (ρ ^ 2 + 6 * ρ - 9))) := by
      rw [hD]; ring
    rw [e]
    have := mul_pos (mul_pos hDpos hD1) (neg_pos.2 hNneg)
    linarith
  have pb : 0 < -(D - 2) * (2 * ρ * D * (D - 3)) ^ 2
      + 3 * (D - 3) * (D ^ 2 - 3) * (2 * ρ * D * (D - 3))
      + 9 * (D - 3) ^ 2 * (D * (D - 2) ^ 2 - D * (D - 1) ^ 2 * ρ) := by
    have e : -(D - 2) * (2 * ρ * D * (D - 3)) ^ 2
        + 3 * (D - 3) * (D ^ 2 - 3) * (2 * ρ * D * (D - 3))
        + 9 * (D - 3) ^ 2 * (D * (D - 2) ^ 2 - D * (D - 1) ^ 2 * ρ)
        = -(D * (D - 3) ^ 2 * (3 * (32 * ρ ^ 2 + 9 * ρ - 48) + n * (40 * ρ ^ 2 + 18 * ρ - 72)
          + n ^ 2 * (4 * ρ ^ 2 + 3 * ρ - 9))) := by
      rw [hD]; ring
    rw [e]
    have := mul_pos (mul_pos hDpos hD3') (neg_pos.2 hWneg)
    linarith
  have py := concave_pos hc0 hay hyb pa pb
  have e : -(D - 2) * (3 * (D - 3) * S) ^ 2 + 3 * (D - 3) * (D ^ 2 - 3) * (3 * (D - 3) * S)
      + 9 * (D - 3) ^ 2 * (D * (D - 2) ^ 2 - D * (D - 1) ^ 2 * ρ)
      = 9 * (D - 3) ^ 2
        * (D * (D - 2) ^ 2 + (D ^ 2 - 3) * S - (D - 2) * S ^ 2 - D * (D - 1) ^ 2 * ρ) := by ring
  rw [e] at py
  have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hD3') hq
  linarith

/-- **The stability inequality.** -/
theorem stab_real (hd : 6 ≤ d) (g : Fin d → Fin d → ℝ) (hrow : ∀ i, ∑ j, g i j = 1)
    (ρ : ℝ) (hρ1 : 1 ≤ ρ) (hρ : 8 * ρ ^ 2 + 18 * ρ - 27 < 0)
    (hmove : ∀ i j, i ≠ j → 1 + (1 - g i i) * g j j - 2 * g i j + (g i j) ^ 2 ≤ ρ)
    (hcon : ∀ i, 3 * g i i ≤ 2 * ρ)
    (hsplit : ∀ A : Finset (Fin d), cut g A ≤ ρ) : False := by
  set S := ∑ k, g k k with hS
  set Q := ∑ k, (g k k) ^ 2 with hQ
  -- 1. moves
  have h1 := sum_le_sum (s := (univ : Finset (Fin d))) (fun i _ => stab_row g hrow ρ hmove i)
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← mul_sum] at h1
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  rw [← hS, ← hQ] at h1
  have hcs : S ^ 2 ≤ (d : ℝ) * Q := by
    have := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin d)) (fun k => g k k) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at this
    rw [hS, hQ]; linarith
  -- 2. splits
  have hsum : ∑ A ∈ (univ : Finset (Fin d)).powersetCard 3, cut g A
      ≤ (((univ : Finset (Fin d)).powersetCard 3).card : ℝ) * ρ := by
    calc ∑ A ∈ (univ : Finset (Fin d)).powersetCard 3, cut g A
        ≤ ∑ A ∈ (univ : Finset (Fin d)).powersetCard 3, ρ := sum_le_sum (fun A _ => hsplit A)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  rw [sum_cut_three g hrow, card_powersetCard, card_univ, Fintype.card_fin] at hsum
  -- 3. contraction
  have h3 : 3 * S ≤ 2 * ρ * d := by
    have := sum_le_sum (s := (univ : Finset (Fin d))) (fun i _ => hcon i)
    rw [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [hS]; linarith
  -- 4. the polynomial contradiction, with `d = n + 6`
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
  have e1 : 6 + n - 2 = n + 4 := by omega
  rw [e1] at hsum
  obtain ⟨c2, c3⟩ := choose_closed n
  have c3' : (((6 + n).choose 3 : ℕ) : ℝ)
      = ((n : ℝ) + 6) * ((n : ℝ) + 5) * ((n : ℝ) + 4) / 6 := by
    rw [Nat.add_comm 6 n]; exact c3
  rw [c2, c3'] at hsum
  push_cast at h1 h3 hsum hcs
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- the split bound: `3 (D - 3) (D - S) ≤ ρ D (D - 1)` with `D = n + 6`
  have h2 : 3 * ((n : ℝ) + 6 - 3) * ((n : ℝ) + 6 - S) ≤ ρ * ((n : ℝ) + 6) * ((n : ℝ) + 6 - 1) := by
    have hpos : (0 : ℝ) < ((n : ℝ) + 4) / 6 := by positivity
    refine le_of_mul_le_mul_left ?_ hpos
    nlinarith [hsum]
  -- the move bound: `q(S) ≤ 0`
  have hq : ((n : ℝ) + 6) * ((n : ℝ) + 6 - 2) ^ 2 + (((n : ℝ) + 6) ^ 2 - 3) * S
      - ((n : ℝ) + 6 - 2) * S ^ 2 - ((n : ℝ) + 6) * ((n : ℝ) + 6 - 1) ^ 2 * ρ ≤ 0 := by
    nlinarith [h1, hcs]
  exact stab_poly n S ρ hn hρ1 hρ h2 (by linarith) hq

end Delta5
