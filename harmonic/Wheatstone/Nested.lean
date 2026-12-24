module

public import Wheatstone.Bridge

/-!
# Nested chains and pieces; Corollary 9.36 ("every piece has (R1)"), arithmetic form

Paper, §9.8 (Port sets of nested pieces) and §9.9.

* A *chain* is a series composition `N = e A_1 e A_2 ⋯ A_k e` (`k ≥ 0`) of `k + 1` wires and `k`
  pieces.  We encode it by `Chain.wire` (`e`, `k = 0`) and `Chain.cons A N` (`e A N`: a wire,
  then the piece `A`, then the chain `N`); `Chain.pieces` lists `A_1, …, A_k` and `Chain.ofList`
  rebuilds the chain from that list.
* A *piece* `Piece.mk N_xa N_xb N_ab N_ay N_by` is `K(N_xa, N_xb, N_ab, N_ay, N_by)`;
  the plain diamond is `K(e, e, e, e, e)`.
* `R(chain) = (k + 1) + Σ R(A_i)` and `R(piece)` = the Wheatstone formula `Reff` of the five chain
  resistances (`Bridge.lean`).
* `Chain.Wit N J` and `Piece.Wit A t` are the recursive *witness* predicates: the arithmetic
  content of "a proper harmonic colouring of `N` (resp. `A`) with port current `J` (resp. `t`) and
  port drop `R(N) J` (resp. `R(A) t`) exists", mirroring Lemma 9.31 (series composition) and
  Lemma 9.32 (assembly).
* `Piece.R1 K A`: `A.Wit t` for all `0 < |t| < 1/2`.

Main results: `Chain.chainRes` (`R(N) ∈ {1} ∪ [3, ∞)`), `Piece.one_le_res` (`R(A) ≥ 1`),
`lemma_9_31` (series compositions), `lemma_9_32_wit` (assembly), and `corollary_9_36`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Wheatstone

namespace Net

mutual
/-- A chain `e A_1 e A_2 ⋯ A_k e`: `wire` is a single wire `e` (`k = 0`), and `cons A N` is
`e A N`, a wire followed by the piece `A` and then by the chain `N`. -/
inductive Chain : Type where
  | wire : Chain
  | cons : Piece → Chain → Chain
/-- A piece `K(N_xa, N_xb, N_ab, N_ay, N_by)`: `K_4 - xy` on `x, a, b, y` with each of its five
edges replaced by a chain; its ports are `x` and `y`. -/
inductive Piece : Type where
  | mk : Chain → Chain → Chain → Chain → Chain → Piece
end

/-- The plain diamond `K(e, e, e, e, e)`. -/
def Piece.diamond : Piece := .mk .wire .wire .wire .wire .wire

/-- The top-level pieces `A_1, …, A_k` of a chain. -/
def Chain.pieces : Chain → List Piece
  | .wire => []
  | .cons A N => A :: N.pieces

/-- The chain `e A_1 e ⋯ A_k e` with the given pieces. -/
def Chain.ofList : List Piece → Chain
  | [] => .wire
  | A :: l => .cons A (Chain.ofList l)

theorem Chain.ofList_pieces : ∀ N : Chain, Chain.ofList N.pieces = N
  | .wire => rfl
  | .cons A N => by simp only [Chain.pieces, Chain.ofList, Chain.ofList_pieces N]

theorem Chain.pieces_ofList : ∀ l : List Piece, (Chain.ofList l).pieces = l
  | [] => rfl
  | A :: l => by simp only [Chain.ofList, Chain.pieces, Chain.pieces_ofList l]

/-- The number of wires of a chain (`k + 1`). -/
def Chain.numWires : Chain → ℕ
  | .wire => 1
  | .cons _ N => N.numWires + 1

theorem Chain.numWires_eq : ∀ N : Chain, N.numWires = N.pieces.length + 1
  | .wire => rfl
  | .cons A N => by simp only [Chain.numWires, Chain.pieces, List.length_cons, N.numWires_eq]

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The Wheatstone formula as a function of the five resistances. -/
def bridge (a b c d e : K) : K := (Wheatstone.Piece.mk a b c d e).Reff

mutual
/-- `R(N) = (k + 1) + Σ R(A_i)`, computed recursively: `R(e) = 1`, `R(e A N) = 1 + R(A) + R(N)`. -/
def Chain.res : Chain → K
  | .wire => 1
  | .cons A N => 1 + A.res + N.res
/-- `R(K(N_xa, …, N_by))` is the Wheatstone formula of the five chain resistances. -/
def Piece.res : Piece → K
  | .mk nxa nxb nab nay nby => bridge nxa.res nxb.res nab.res nay.res nby.res
end

/-- The resistance data `(R(N_xa), …, R(N_by))` of a piece, as an element of `Wheatstone.Piece K`. -/
def Piece.data : Piece → Wheatstone.Piece K
  | .mk nxa nxb nab nay nby => ⟨nxa.res, nxb.res, nab.res, nay.res, nby.res⟩

theorem Chain.res_wire : (Chain.wire.res : K) = 1 := by simp [Chain.res]

theorem Chain.res_cons (A : Piece) (N : Chain) : ((Chain.cons A N).res : K) = 1 + A.res + N.res := by
  simp [Chain.res]

theorem Piece.res_mk (nxa nxb nab nay nby : Chain) :
    ((Piece.mk nxa nxb nab nay nby).res : K) = (Piece.mk nxa nxb nab nay nby).data.Reff := by
  simp [Piece.res, Piece.data, bridge]

theorem Piece.res_eq_reff (A : Piece) : (A.res : K) = A.data.Reff := by
  cases A; exact Piece.res_mk ..

/-- `R(N) = (k + 1) + Σ_i R(A_i)`. -/
theorem Chain.res_eq : ∀ N : Chain,
    (N.res : K) = (N.pieces.length + 1 : ℕ) + (N.pieces.map Piece.res).sum
  | .wire => by simp [Chain.res, Chain.pieces]
  | .cons A N => by
    rw [Chain.res_cons, Chain.res_eq N]
    simp only [Chain.pieces, List.length_cons, List.map_cons, List.sum_cons]
    push_cast; ring

/-! ### Resistances: `R(A) ≥ 1` and `R(N) ∈ {1} ∪ [3, ∞)` -/

mutual
theorem Chain.one_le_res : ∀ N : Chain, (1 : K) ≤ N.res
  | .wire => by rw [Chain.res_wire]
  | .cons A N => by
    have h1 := Piece.one_le_res A
    have h2 := Chain.one_le_res N
    rw [Chain.res_cons]; linarith
theorem Piece.one_le_res : ∀ A : Piece, (1 : K) ≤ A.res
  | .mk nxa nxb nab nay nby => by
    rw [Piece.res_mk]
    exact Wheatstone.Piece.OneLe.one_le_reff
      ⟨Chain.one_le_res nxa, Chain.one_le_res nxb, Chain.one_le_res nab, Chain.one_le_res nay,
        Chain.one_le_res nby⟩
end

/-- A non-trivial chain (at least one piece) has resistance at least `3`. -/
theorem Chain.three_le_res_cons (A : Piece) (N : Chain) : (3 : K) ≤ (Chain.cons A N).res := by
  rw [Chain.res_cons]; linarith [Piece.one_le_res (K := K) A, Chain.one_le_res (K := K) N]

/-- All chain resistances lie in `{1} ∪ [3, ∞)` (`R = 1` exactly for single wires). -/
theorem Chain.chainRes (N : Chain) : ChainRes (N.res : K) := by
  cases N with
  | wire => exact Or.inl Chain.res_wire
  | cons A N => exact Or.inr (Chain.three_le_res_cons A N)

/-- The resistance data of every piece is valid in the sense of `Wheatstone.Piece.Valid`. -/
theorem Piece.data_valid (A : Piece) : (A.data : Wheatstone.Piece K).Valid := by
  cases A with
  | mk nxa nxb nab nay nby =>
    exact ⟨nxa.chainRes, nxb.chainRes, nab.chainRes, nay.chainRes, nby.chainRes⟩

/-- A chain is light (`R = 1`) exactly when it is a single wire. -/
theorem Chain.res_eq_one_iff (N : Chain) : (N.res : K) = 1 ↔ N = .wire := by
  cases N with
  | wire => simp [Chain.res_wire]
  | cons A N =>
    simp only [reduceCtorEq, iff_false]
    intro h; have := Chain.three_le_res_cons (K := K) A N; rw [h] at this; norm_num at this

/-- The plain diamond has resistance `1`. -/
theorem Piece.diamond_res : (Piece.diamond.res : K) = 1 := by
  rw [Piece.diamond, Piece.res_mk]
  simp only [Piece.data, Chain.res_wire, Wheatstone.Piece.Reff, Wheatstone.Piece.Num,
    Wheatstone.Piece.Den, Wheatstone.Piece.Lx, Wheatstone.Piece.Ly]
  norm_num

/-- The plain diamond is Wheatstone-balanced. -/
theorem Piece.diamond_balanced : (Piece.diamond.data : Wheatstone.Piece K).Balanced := by
  simp only [Piece.diamond, Piece.data, Wheatstone.Piece.Balanced]

/-- For a Wheatstone-balanced piece, `R(A)` is the paper's closed formula
`R_xa R_xb / L_x + R_ay R_by / L_y`. -/
theorem Piece.res_eq_RA_of_balanced (A : Piece) (hb : (A.data : Wheatstone.Piece K).Balanced) :
    (A.res : K) = A.data.RA := by
  rw [Piece.res_eq_reff]; exact A.data_valid.pos.reff_eq_RA hb

/-! ### Witnesses -/

mutual
/-- `N.Wit J`: the chain `N` has a witness with current `J` (and drop `R(N) J`): every wire
carries `J ∉ ℤ` and every top-level piece has a witness at current `J` (Lemma 9.31). -/
def Chain.Wit : Chain → K → Prop
  | .wire, J => ¬ IsInt J
  | .cons A N, J => ¬ IsInt J ∧ A.Wit J ∧ N.Wit J
/-- `A.Wit t`: the piece `A` has a witness for `(R(A) t, t)`: there are chain currents `J_e`
satisfying (K), (C), (O) of Lemma 9.32 with `R_A = R(A)` such that every chain `N_e` has a witness
at its current `J_e`. -/
def Piece.Wit : Piece → K → Prop
  | .mk nxa nxb nab nay nby, t => ∃ c : Currents K,
      CondK t c ∧ (Piece.mk nxa nxb nab nay nby).data.CondC c ∧
      (Piece.mk nxa nxb nab nay nby).data.CondOeff t c ∧
      nxa.Wit c.jxa ∧ nxb.Wit c.jxb ∧ nab.Wit c.jab ∧ nay.Wit c.jay ∧ nby.Wit c.jby
end

variable (K) in
/-- Property (R1), arithmetic form: `A` has a witness at every `t` with `0 < |t| < 1/2`. -/
def Piece.R1 (A : Piece) : Prop := ∀ t : K, 0 < |t| → |t| < 1 / 2 → A.Wit t

theorem Chain.wit_wire {J : K} : Chain.wire.Wit J ↔ ¬ IsInt J := by simp [Chain.Wit]

theorem Chain.wit_cons {A : Piece} {N : Chain} {J : K} :
    (Chain.cons A N).Wit J ↔ ¬ IsInt J ∧ A.Wit J ∧ N.Wit J := by simp [Chain.Wit]

/-- A chain has a witness at `J` iff every wire carries `J ∉ ℤ` and every top-level piece has a
witness at `J`. -/
theorem Chain.wit_iff : ∀ (N : Chain) {J : K}, N.Wit J ↔ ¬ IsInt J ∧ ∀ A ∈ N.pieces, A.Wit J
  | .wire, J => by simp [Chain.Wit, Chain.pieces]
  | .cons A N, J => by
    rw [Chain.wit_cons, Chain.wit_iff N]
    simp only [Chain.pieces, List.mem_cons, forall_eq_or_imp]
    tauto

theorem Piece.wit_mk {nxa nxb nab nay nby : Chain} {t : K} :
    (Piece.mk nxa nxb nab nay nby).Wit t ↔ ∃ c : Currents K,
      CondK t c ∧ (Piece.mk nxa nxb nab nay nby).data.CondC c ∧
      (Piece.mk nxa nxb nab nay nby).data.CondOeff t c ∧
      nxa.Wit c.jxa ∧ nxb.Wit c.jxb ∧ nab.Wit c.jab ∧ nay.Wit c.jay ∧ nby.Wit c.jby := by
  simp [Piece.Wit]

/-- The witness predicate of a piece, fully unfolded: currents `J_e` satisfying (K), (C), (O) of
Lemma 9.32 with `R_e = R(N_e)` and `R_A = R(A)`, and witnesses of the five chains at their
currents. -/
theorem Piece.wit_mk_iff {nxa nxb nab nay nby : Chain} {t : K} :
    (Piece.mk nxa nxb nab nay nby).Wit t ↔ ∃ jxa jxb jab jay jby : K,
      (jxa + jxb = t ∧ jxa = jab + jay ∧ jxb + jab = jby) ∧
      IsInt (nxa.res * jxa + nab.res * jab - nxb.res * jxb) ∧
      IsInt (nab.res * jab + nby.res * jby - nay.res * jay) ∧
      IsInt (nxa.res * jxa + nay.res * jay - (Piece.mk nxa nxb nab nay nby).res * t) ∧
      nxa.Wit jxa ∧ nxb.Wit jxb ∧ nab.Wit jab ∧ nay.Wit jay ∧ nby.Wit jby := by
  rw [Piece.wit_mk, Piece.res_mk]
  constructor
  · rintro ⟨⟨a, b, c, d, e⟩, hK, hC, hO, h⟩
    exact ⟨a, b, c, d, e, hK, hC.1, hC.2, hO, h⟩
  · rintro ⟨a, b, c, d, e, hK, hC1, hC2, hO, h⟩
    exact ⟨⟨a, b, c, d, e⟩, hK, ⟨hC1, hC2⟩, hO, h⟩

/-! ### Lemma 9.31 (series compositions) -/

/-- A member of a series composition: a wire or a piece. -/
inductive Member : Type where
  | wire : Member
  | piece : Piece → Member

/-- A series composition of wires and pieces between two ends, in any order. -/
abbrev Series : Type := List Member

def Member.res : Member → K
  | .wire => 1
  | .piece A => A.res

def Member.Wit : Member → K → Prop
  | .wire, J => ¬ IsInt J
  | .piece A, J => A.Wit J

/-- `R` of a series composition: the number of wires plus the sum of the resistances of the
pieces. -/
def Series.res (s : Series) : K := (s.map Member.res).sum

/-- A series composition has a witness at current `J` (drop `R(s) J`) if every member does. -/
def Series.Wit (s : Series) (J : K) : Prop := ∀ m ∈ s, m.Wit J

/-- A chain as a series composition `e A_1 e ⋯ A_k e`. -/
def Chain.toSeries : Chain → Series
  | .wire => [.wire]
  | .cons A N => .wire :: .piece A :: N.toSeries

theorem Chain.res_toSeries : ∀ N : Chain, (Series.res N.toSeries : K) = N.res
  | .wire => by simp [Chain.toSeries, Series.res, Member.res, Chain.res_wire]
  | .cons A N => by
    have := Chain.res_toSeries N
    simp only [Series.res] at this ⊢
    simp only [Chain.toSeries, List.map_cons, List.sum_cons, Member.res, this, Chain.res_cons]
    ring

theorem Chain.wit_iff_toSeries : ∀ (N : Chain) {J : K}, N.Wit J ↔ Series.Wit N.toSeries J
  | .wire, J => by simp [Chain.Wit, Chain.toSeries, Series.Wit, Member.Wit]
  | .cons A N, J => by
    rw [Chain.wit_cons, Chain.wit_iff_toSeries N]
    simp [Chain.toSeries, Series.Wit, Member.Wit]

theorem Chain.mem_pieces_of_mem_toSeries : ∀ (N : Chain) {B : Piece},
    Member.piece B ∈ N.toSeries → B ∈ N.pieces
  | .wire, B, h => by simp [Chain.toSeries] at h
  | .cons A N, B, h => by
    simp only [Chain.toSeries, List.mem_cons, reduceCtorEq, false_or, Member.piece.injEq] at h
    simp only [Chain.pieces, List.mem_cons]
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Chain.mem_pieces_of_mem_toSeries N h)

/-- **Lemma 9.31** (series compositions), arithmetic form.  Let `s` be a series composition of
wires and pieces, every piece of which has (R1).  Let `J ∉ ℤ` if `s`
contains no piece, and `0 < |J| < 1/2` otherwise.  Then `s` has a witness at `J`. -/
theorem lemma_9_31 (s : Series) (hR1 : ∀ A, Member.piece A ∈ s → A.R1 K) {J : K}
    (hJ : ((∀ A, Member.piece A ∉ s) ∧ ¬ IsInt J) ∨ (0 < |J| ∧ |J| < 1 / 2)) : Series.Wit s J := by
  have hJ' : ¬ IsInt J := by
    rcases hJ with ⟨-, h⟩ | ⟨h0, h1⟩
    · exact h
    · exact not_isInt_of_ne_zero_abs_lt_one (abs_pos.mp h0) (by linarith)
  intro m hm
  cases m with
  | wire => exact hJ'
  | piece A =>
    rcases hJ with ⟨h, -⟩ | ⟨h0, h1⟩
    · exact absurd hm (h A)
    · exact hR1 A hm J h0 h1

/-- Lemma 9.31 for chains: if every top-level piece of `N` has (R1), then `N` has a witness at
every admissible current `J ∈ Adm(N)`. -/
theorem Chain.wit_of_adm (N : Chain) (hR1 : ∀ A ∈ N.pieces, A.R1 K) {J : K} (hJ : Adm N.res J) :
    N.Wit J := by
  cases N with
  | wire =>
    rw [Chain.wit_wire]
    rcases hJ with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · rw [Chain.res_wire] at h; norm_num at h
  | cons A N =>
    rw [Chain.wit_iff_toSeries]
    apply lemma_9_31
    · exact fun B hB => hR1 B (Chain.mem_pieces_of_mem_toSeries _ hB)
    · right
      rcases hJ with ⟨h, -⟩ | ⟨-, h⟩
      · have := Chain.three_le_res_cons (K := K) A N; rw [h] at this; norm_num at this
      · exact h

/-! ### Lemma 9.32 (assembly), arithmetic form -/

/-- **Lemma 9.32** (assembly), arithmetic form.  Let `A = K(N_xa, …, N_by)` be a piece such that
every piece of its five chains has (R1), and let `J_e ∈ Adm(N_e)` satisfy (K), (C), (O) with
`R_A = R(A)`.  Then `A` has a witness at `t`. -/
theorem lemma_9_32_wit (nxa nxb nab nay nby : Chain)
    (hR1 : ∀ N ∈ [nxa, nxb, nab, nay, nby], ∀ B ∈ N.pieces, B.R1 K) {t : K} (c : Currents K)
    (hA : (Piece.mk nxa nxb nab nay nby).data.AllAdm c) (hK : CondK t c)
    (hC : (Piece.mk nxa nxb nab nay nby).data.CondC c)
    (hO : (Piece.mk nxa nxb nab nay nby).data.CondOeff t c) :
    (Piece.mk nxa nxb nab nay nby).Wit t := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hA
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hR1
  obtain ⟨r1, r2, r3, r4, r5⟩ := hR1
  exact Piece.wit_mk.mpr ⟨c, hK, hC, hO, Chain.wit_of_adm nxa r1 a1, Chain.wit_of_adm nxb r2 a2,
    Chain.wit_of_adm nab r3 a3, Chain.wit_of_adm nay r4 a4, Chain.wit_of_adm nby r5 a5⟩

/-! ### Corollary 9.36 -/

/-- Non-recursive step: a chain whose small currents all have witnesses has a witness at every
admissible current. -/
theorem Chain.wit_of_adm_of_small (N : Chain)
    (hs : ∀ J : K, 0 < |J| → |J| < 1 / 2 → N.Wit J) {J : K} (hJ : Adm N.res J) : N.Wit J := by
  cases N with
  | wire =>
    rw [Chain.wit_wire]
    rcases hJ with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · rw [Chain.res_wire] at h; norm_num at h
  | cons A N =>
    rcases hJ with ⟨h, -⟩ | ⟨-, h0, h1⟩
    · have := Chain.three_le_res_cons (K := K) A N; rw [h] at this; norm_num at this
    · exact hs J h0 h1

mutual
/-- Every chain has a witness at every `J` with `0 < |J| < 1/2`. -/
theorem Chain.wit_of_small : ∀ (N : Chain) (J : K), 0 < |J| → |J| < 1 / 2 → N.Wit J
  | .wire, J, h0, h1 => Chain.wit_wire.mpr
      (not_isInt_of_ne_zero_abs_lt_one (abs_pos.mp h0) (by linarith))
  | .cons A N, J, h0, h1 => Chain.wit_cons.mpr
      ⟨not_isInt_of_ne_zero_abs_lt_one (abs_pos.mp h0) (by linarith),
        Piece.wit_of_small A J h0 h1, Chain.wit_of_small N J h0 h1⟩
/-- Every piece has (R1) (Corollary 9.36), by induction on the nesting depth: balanced pieces by
Theorem 9.35, unbalanced ones by the (R1) half of Lemma 9.26. -/
theorem Piece.wit_of_small : ∀ (A : Piece) (t : K), 0 < |t| → |t| < 1 / 2 → A.Wit t
  | .mk nxa nxb nab nay nby, t, h0, h1 => by
    obtain ⟨c, ⟨a1, a2, a3, a4, a5⟩, hK, hC, hO⟩ :=
      Wheatstone.Piece.assembly_exists (Piece.data_valid (.mk nxa nxb nab nay nby)) h0 h1
    exact Piece.wit_mk.mpr ⟨c, hK, hC, hO,
      Chain.wit_of_adm_of_small nxa (Chain.wit_of_small nxa) a1,
      Chain.wit_of_adm_of_small nxb (Chain.wit_of_small nxb) a2,
      Chain.wit_of_adm_of_small nab (Chain.wit_of_small nab) a3,
      Chain.wit_of_adm_of_small nay (Chain.wit_of_small nay) a4,
      Chain.wit_of_adm_of_small nby (Chain.wit_of_small nby) a5⟩
end

/-- **Corollary 9.36** (arithmetic form): every piece has (R1). -/
theorem corollary_9_36 (A : Piece) : A.R1 K := fun t h0 h1 => Piece.wit_of_small A t h0 h1

/-- Every chain has a witness at every admissible current. -/
theorem Chain.wit_of_adm' (N : Chain) {J : K} (hJ : Adm N.res J) : N.Wit J :=
  N.wit_of_adm (fun A _ => corollary_9_36 A) hJ

end Net

end Wheatstone
