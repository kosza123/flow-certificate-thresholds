module

public import Wheatstone.Nested

/-!
# Theorem 9.37 (root chains without hypotheses), arithmetic form

Paper, Theorem 9.37: *Let `G` be `K_4` on `u_1, …, u_4` with root chains, not all single edges.
Then `G` has a PHC.*

The vertices are numbered so that the root chain `N_{e_0}` of `e_0 = u_1 u_2` is non-trivial; it is
written `N_{e_0} = (u_1 x_1) N'` with `N' = A_1 e A_2 ⋯ A_k e` (`k ≥ 1`).  In our encoding
`N_{e_0} = Chain.cons A_1 N_rest` (`e A_1 N_rest`), and `N'` is the series composition
`A_1 N_rest`, which starts with a piece.  `S_0 = K(N_13, N_14, N_34, N_32, N_42)` is `G` without the
inner vertices of `N_{e_0}`, with ports `x = u_1`, `y = u_2` and middle vertices `a = u_3`, `b = u_4`.
Then `r = R(N_{e_0}) - 1 + R(S_0)` and `t = 1/(1 + r)`.

We prove that the currents of the paper's construction
(`t` into `S_0` at `u_1`, `r t` on the wire `u_1 x_1`, `-t` along `N'` from `x_1` to `u_2`)
satisfy harmonicity modulo 1 at `u_1`, `x_1`, `u_2`, that the potential drops close up around the
cycle `u_1 → x_1 → u_2 → u_1`, that the wire `u_1 x_1` carries `r/(1+r) ∈ [3/4, 1)`, not an integer,
and that `S_0` has a witness at `t` and `N'` has a witness at `-t` (by Corollary 9.36 and
Lemma 9.31).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Wheatstone

namespace Net

/-- `K_4` on `u_1, …, u_4` with root chains, numbered so that the root chain of `e_0 = u_1 u_2` is
non-trivial: `N_{e_0} = e A_1 N_rest`.  The other five root chains are named by their ends, in the
direction in which `S_0 = K(N_13, N_14, N_34, N_32, N_42)` traverses them. -/
structure RootK4 : Type where
  A1 : Piece
  Nrest : Chain
  N13 : Chain
  N14 : Chain
  N34 : Chain
  N32 : Chain
  N42 : Chain

namespace RootK4

variable (G : RootK4)

/-- The non-trivial root chain `N_{e_0} = (u_1 x_1) N'`. -/
def Ne0 : Chain := .cons G.A1 G.Nrest

/-- `N' = A_1 e A_2 ⋯ A_k e`, the rest of `N_{e_0}` after its first wire `u_1 x_1`. -/
def N' : Series := .piece G.A1 :: G.Nrest.toSeries

/-- `S_0 = K(N_13, N_14, N_34, N_32, N_42)`: ports `x = u_1`, `y = u_2`, middle vertices
`a = u_3`, `b = u_4`. -/
def S0 : Piece := .mk G.N13 G.N14 G.N34 G.N32 G.N42

variable (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `r = R(N_{e_0}) - 1 + R(S_0)`, the effective resistance between `x_1` and `u_1` in
`G - u_1 x_1`. -/
def r : K := G.Ne0.res - 1 + G.S0.res

/-- The port current `t = 1/(1 + r)` of `S_0`. -/
def t : K := 1 / (1 + G.r K)

/-- Arithmetic content of a PHC of `G` assembled as in the proof of Theorem 9.37: a witness of `S_0`
at port current `t` (from `u_1` to `u_2`), a current `J ∉ ℤ` on the wire `u_1 x_1`, and a witness of
`N'` at current `s` (from `x_1` to `u_2`), such that the colouring is harmonic modulo 1 at `u_1`,
`x_1`, `u_2`, and such that the drops `c(u_1) - c(x_1) = J`, `c(x_1) - c(u_2) = R(N') s` and
`c(u_1) - c(u_2) = R(S_0) t` agree modulo 1. -/
def Witness : Prop :=
  ∃ t J s : K, G.S0.Wit t ∧ ¬ IsInt J ∧ Series.Wit G.N' s ∧
    IsInt (t + J) ∧ IsInt (-J + s) ∧ IsInt (-t - s) ∧
    IsInt (J + Series.res G.N' * s - G.S0.res * t)

variable {K}

theorem res_N' : (Series.res G.N' : K) = G.Ne0.res - 1 := by
  simp only [N', Ne0, Series.res, List.map_cons, List.sum_cons, Member.res]
  have := Chain.res_toSeries (K := K) G.Nrest
  simp only [Series.res] at this
  rw [this, Chain.res_cons]; ring

theorem three_le_r : (3 : K) ≤ G.r K := by
  unfold r Ne0
  linarith [Chain.three_le_res_cons (K := K) G.A1 G.Nrest, Piece.one_le_res (K := K) G.S0]

theorem t_pos : (0 : K) < G.t K := by
  unfold t; have := G.three_le_r (K := K); apply div_pos one_pos; linarith

theorem t_le : G.t K ≤ (1 : K) / 4 := by
  unfold t; have := G.three_le_r (K := K)
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

theorem one_add_r_mul_t : (1 + G.r K) * G.t K = 1 := by
  unfold t; have := G.three_le_r (K := K)
  rw [mul_one_div, div_self (by linarith)]

theorem r_mul_t : G.r K * G.t K = G.r K / (1 + G.r K) := by
  unfold t; rw [mul_one_div]

theorem wire_ge : (3 : K) / 4 ≤ G.r K * G.t K := by
  rw [r_mul_t]; have := G.three_le_r (K := K)
  rw [le_div_iff₀ (by linarith)]; linarith

theorem wire_lt_one : G.r K * G.t K < 1 := by
  rw [r_mul_t]; have := G.three_le_r (K := K)
  rw [div_lt_one (by linarith)]; linarith

theorem wire_not_isInt : ¬ IsInt (G.r K * G.t K) :=
  not_isInt_of_pos_lt_one (by linarith [G.wire_ge (K := K)]) G.wire_lt_one

/-- **Theorem 9.37**, arithmetic form, with the explicit values of the construction. -/
theorem theorem_9_37 :
    -- `r ≥ 3` and `0 < t ≤ 1/4`
    (3 : K) ≤ G.r K ∧ 0 < G.t K ∧ G.t K ≤ 1 / 4 ∧
    -- `S_0` has a witness for `(R(S_0) t, t)` (Corollary 9.36)
    G.S0.Wit (G.t K) ∧
    -- `N'` has a witness at the current `-t` from `x_1` to `u_2` (Lemma 9.31, Corollary 9.36)
    Series.Wit G.N' (-G.t K) ∧
    -- `R(N') = R(N_{e_0}) - 1`, and the drops close up exactly:
    -- `c(x_1) - c(u_2) = (c(u_1) - c(u_2)) - r t = R(S_0) t - r t = -R(N') t`
    Series.res G.N' = G.Ne0.res - (1 : K) ∧
    G.S0.res * G.t K - G.r K * G.t K = Series.res G.N' * (-G.t K) ∧
    -- harmonic modulo 1 at `u_1` (outflow `t + r t = 1`), at `x_1` (`-r t - t = -1`) and at `u_2`
    -- (`-t + t = 0`)
    IsInt (G.t K + G.r K * G.t K) ∧ IsInt (-(G.r K * G.t K) + -G.t K) ∧
    IsInt (-G.t K + G.t K) ∧
    -- the wire `u_1 x_1` carries `r/(1+r) ∈ [3/4, 1)`, which is not an integer
    G.r K * G.t K = G.r K / (1 + G.r K) ∧ 3 / 4 ≤ G.r K * G.t K ∧ G.r K * G.t K < 1 ∧
    ¬ IsInt (G.r K * G.t K) := by
  have hr := G.three_le_r (K := K)
  have ht0 := G.t_pos (K := K)
  have ht1 := G.t_le (K := K)
  have habs0 : 0 < |G.t K| := by rw [abs_of_pos ht0]; exact ht0
  have habs1 : |G.t K| < 1 / 2 := by rw [abs_of_pos ht0]; linarith
  have h1 := G.one_add_r_mul_t (K := K)
  refine ⟨hr, ht0, ht1, corollary_9_36 G.S0 _ habs0 habs1, ?_, G.res_N', ?_, ?_, ?_, ?_,
    G.r_mul_t, G.wire_ge, G.wire_lt_one, G.wire_not_isInt⟩
  · apply lemma_9_31 _ (fun A _ => corollary_9_36 A)
    right; rw [abs_neg]; exact ⟨habs0, habs1⟩
  · rw [G.res_N']; unfold r; ring
  · exact isInt_one.of_eq (by linear_combination -h1)
  · exact (isInt_one.neg).of_eq (by linear_combination h1)
  · exact isInt_zero.of_eq (by ring)

/-- **Theorem 9.37**, arithmetic form: every `K_4` with root chains, one of them non-trivial, has
a witness assembled as in the paper (`t = 1/(1+r)`, `J = r t`, `s = -t`). -/
theorem theorem_9_37_witness : G.Witness K := by
  obtain ⟨-, -, -, hS, hN, -, hdrop, hu1, hx1, hu2, -, -, -, hJ⟩ := G.theorem_9_37 (K := K)
  refine ⟨G.t K, G.r K * G.t K, -G.t K, hS, hJ, hN, hu1, ?_, ?_, ?_⟩
  · exact hx1.of_eq (by ring)
  · exact hu2.of_eq (by ring)
  · exact isInt_zero.of_eq (by linear_combination hdrop)

end RootK4

end Net

end Wheatstone
