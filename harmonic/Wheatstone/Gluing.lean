module

public import Wheatstone.Root
public import Wheatstone.Graph
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.EquivFin

/-!
# The explicit graphs of chains, pieces and `K_4` with root chains; Lemmas 9.31, 9.32 and
# Theorem 9.37 on graphs

Paper, §9.8–9.9.  For every chain `N` and piece `A` (the inductive types of `Nested.lean`) we build
the explicit two-terminal multigraph, recursively:

* `Chain.Inner N`, `Piece.Inner A` : the types of inner vertices;  the vertex type is `TV _`
  (ports `p`, `q`; for a piece `x = p`, `y = q`);
* `Chain.E N`, `Piece.E A` : the edge lists.  A wire is the single edge `pq`; `e A N` is the
  series composition (`consE`): a wire, then `A`, then `N`, glued at terminals; a piece
  `K(N_xa, …, N_by)` is `K_4 - xy` on `x, a, b, y` with the five chain graphs glued at the
  corresponding terminals (`pieceE`).  The plain diamond is `K_4 - xy` (`Piece.diamond_E`).
* `RootK4.V G`, `RootK4.E G` : `K_4` on `u_1, …, u_4` with each edge `u_i u_j` replaced by its root
  chain (`k4E`).

Main results:
* `Chain.isCol_of_wit`, `Piece.isCol_of_wit` (Lemmas 9.31/9.32 on graphs): a chain witness at `J`
  gives a colouring of the chain graph that is harmonic at every inner vertex, proper on every edge,
  has port currents `≡ J`, `≡ -J` and drop `≡ R(N) J`; likewise for pieces with drop `≡ R(A) t`.
* `Piece.isCol_of_small` (with Corollary 9.36): every piece has such a colouring for every
  `0 < |t| < 1/2`.
* `RootK4.phc` (Theorem 9.37 on graphs): `K_4` with root chains, `N_12 = e A_1 N_rest`
  non-trivial, has a proper harmonic circle colouring.
* `RootK4.cubic`, `RootK4.simple`: that graph is `3`-regular and simple.
* `RootK4.phc_fin`: the same for the graph relabelled onto `Fin n`, `n = |V(G)|` (all vertex types
  are finite: `Chain.fintypeInner`, `Piece.fintypeInner`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Wheatstone

namespace Net

open Graph

/-! ### Sanity check: `K_4` itself has no PHC -/

section NoPHC

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem flowAt_nil {V : Type*} (c : V → K) (v : V) : flowAt c [] v = 0 := incSum_nil _ v

theorem emod_four_ne_zero_of_not_isInt {x : K} {n : ℤ} (hx : 4 * x = n) (h : ¬ IsInt x) :
    n % 4 ≠ 0 := by
  intro hn
  apply h
  refine ⟨n / 4, ?_⟩
  have h1 : n = 4 * (n / 4) := by omega
  have h2 : (n : K) = 4 * ((n / 4 : ℤ) : K) := by exact_mod_cast h1
  linear_combination (1 / 4 : K) * hx + (1 / 4 : K) * h2

/-- **Sanity check of the definitions.**  `K_4` (all six root chains single wires) has no proper
harmonic circle colouring, as in the paper (Theorem 3.2: `K_n` with `n` even has no PHC).  So the
hypothesis of Theorem 9.37 that some root chain is non-trivial cannot be dropped, and the
conditions "harmonic" and "proper" are not vacuous. -/
theorem k4_wires_no_phc (c : K4V Empty Empty Empty Empty Empty Empty → K) :
    ¬ ((∀ v, IsInt (flowAt c (k4E (wireE Empty) (wireE Empty) (wireE Empty) (wireE Empty)
        (wireE Empty) (wireE Empty)) v)) ∧
      Proper c (k4E (wireE Empty) (wireE Empty) (wireE Empty) (wireE Empty) (wireE Empty)
        (wireE Empty))) := by
  classical
  rintro ⟨hh, hp⟩
  have hE : (k4E (wireE Empty) (wireE Empty) (wireE Empty) (wireE Empty) (wireE Empty)
      (wireE Empty) : List (K4V Empty Empty Empty Empty Empty Empty ×
        K4V Empty Empty Empty Empty Empty Empty)) =
      [(.u1, .u2), (.u1, .u3), (.u1, .u4), (.u3, .u4), (.u3, .u2), (.u4, .u2)] := rfl
  rw [hE] at hh hp
  have f1 := hh .u1
  have f2 := hh .u2
  have f3 := hh .u3
  have f4 := hh .u4
  simp only [flowAt_cons, flowAt_nil, reduceCtorEq, ↓reduceIte] at f1 f2 f3 f4
  have p12 := hp (.u1, .u2) (by simp)
  have p13 := hp (.u1, .u3) (by simp)
  have p14 := hp (.u1, .u4) (by simp)
  have p34 := hp (.u3, .u4) (by simp)
  have p32 := hp (.u3, .u2) (by simp)
  have p42 := hp (.u4, .u2) (by simp)
  obtain ⟨n2, hn2⟩ := f1.sub f2
  obtain ⟨n3, hn3⟩ := f1.sub f3
  obtain ⟨n4, hn4⟩ := f1.sub f4
  obtain ⟨m, hm⟩ := f1
  have q12 := emod_four_ne_zero_of_not_isInt (n := n2) (by linear_combination hn2) p12
  have q13 := emod_four_ne_zero_of_not_isInt (n := n3) (by linear_combination hn3) p13
  have q14 := emod_four_ne_zero_of_not_isInt (n := n4) (by linear_combination hn4) p14
  have q34 := emod_four_ne_zero_of_not_isInt (n := n4 - n3)
    (by push_cast; linear_combination hn4 - hn3) p34
  have q32 := emod_four_ne_zero_of_not_isInt (n := n2 - n3)
    (by push_cast; linear_combination hn2 - hn3) p32
  have q42 := emod_four_ne_zero_of_not_isInt (n := n2 - n4)
    (by push_cast; linear_combination hn2 - hn4) p42
  have hsum : ((n2 + n3 + n4 : ℤ) : K) = ((4 * m : ℤ) : K) := by
    push_cast; linear_combination -hn2 - hn3 - hn4 + 4 * hm
  have hsum' : n2 + n3 + n4 = 4 * m := by exact_mod_cast hsum
  -- the residues of `n2, n3, n4` mod 4 are distinct and non-zero, so they sum to `6 ≢ 0`
  have r2 : n2 % 4 = 1 ∨ n2 % 4 = 2 ∨ n2 % 4 = 3 := by omega
  have r3 : n3 % 4 = 1 ∨ n3 % 4 = 2 ∨ n3 % 4 = 3 := by omega
  have r4 : n4 % 4 = 1 ∨ n4 % 4 = 2 ∨ n4 % 4 = 3 := by omega
  rcases r2 with r2 | r2 | r2 <;> rcases r3 with r3 | r3 | r3 <;>
    rcases r4 with r4 | r4 | r4 <;> omega

end NoPHC

/-! ### The explicit graphs -/

mutual
/-- The inner vertices of the graph of a chain: none for a wire; for `e A N` the ports `x`, `y`
of `A`, the inner vertices of `A` and those of `N`. -/
def Chain.Inner : Chain → Type
  | .wire => Empty
  | .cons A N => CInner A.Inner N.Inner
/-- The inner vertices of the graph of a piece `K(N_xa, …, N_by)`: `a`, `b`, and the inner
vertices of the five chains. -/
def Piece.Inner : Piece → Type
  | .mk nxa nxb nab nay nby => PInner nxa.Inner nxb.Inner nab.Inner nay.Inner nby.Inner
end

mutual
/-- The edge list of the graph of a chain, a two-terminal multigraph on `TV N.Inner` with ports
`p`, `q`. -/
def Chain.E : (N : Chain) → List (TV N.Inner × TV N.Inner)
  | .wire => wireE Empty
  | .cons A N => consE A.E N.E
/-- The edge list of the graph of a piece, a two-terminal multigraph on `TV A.Inner` with ports
`x = p`, `y = q`. -/
def Piece.E : (A : Piece) → List (TV A.Inner × TV A.Inner)
  | .mk nxa nxb nab nay nby => pieceE nxa.E nxb.E nab.E nay.E nby.E
end

theorem Chain.E_wire : (Chain.wire.E : List (TV Empty × TV Empty)) = [(.p, .q)] := rfl

theorem Chain.E_cons (A : Piece) (N : Chain) :
    ((Chain.cons A N).E : List (TV (CInner A.Inner N.Inner) × TV (CInner A.Inner N.Inner))) =
      (.p, .inn .x) :: (emap embA A.E ++ emap embN N.E) := rfl

theorem Piece.E_mk (nxa nxb nab nay nby : Chain) :
    ((Piece.mk nxa nxb nab nay nby).E : List (TV (PInner nxa.Inner nxb.Inner nab.Inner nay.Inner
      nby.Inner) × TV (PInner nxa.Inner nxb.Inner nab.Inner nay.Inner nby.Inner))) =
      emap emb1 nxa.E ++ emap emb2 nxb.E ++ emap emb3 nab.E ++ emap emb4 nay.E ++
        emap emb5 nby.E := rfl

/-- The plain diamond is `K_4 - xy` on `x = p`, `a`, `b`, `y = q`. -/
theorem Piece.diamond_E :
    (Piece.diamond.E : List (TV (PInner Empty Empty Empty Empty Empty) ×
      TV (PInner Empty Empty Empty Empty Empty))) =
      [(.p, .inn .a), (.p, .inn .b), (.inn .a, .inn .b), (.inn .a, .q), (.inn .b, .q)] := rfl

/-! ### Finiteness -/

deriving instance Fintype for Graph.TV
deriving instance Fintype for Graph.CInner
deriving instance Fintype for Graph.PInner
deriving instance Fintype for Graph.K4V

mutual
/-- The graph of a chain has finitely many vertices. -/
@[instance_reducible]
def Chain.fintypeInner : (N : Chain) → Fintype N.Inner
  | .wire => (inferInstance : Fintype Empty)
  | .cons A N =>
    letI := A.fintypeInner; letI := N.fintypeInner
    (inferInstance : Fintype (CInner A.Inner N.Inner))
/-- The graph of a piece has finitely many vertices. -/
@[instance_reducible]
def Piece.fintypeInner : (A : Piece) → Fintype A.Inner
  | .mk nxa nxb nab nay nby =>
    letI := nxa.fintypeInner; letI := nxb.fintypeInner; letI := nab.fintypeInner
    letI := nay.fintypeInner; letI := nby.fintypeInner
    (inferInstance : Fintype (PInner nxa.Inner nxb.Inner nab.Inner nay.Inner nby.Inner))
end

instance (N : Chain) : Fintype N.Inner := N.fintypeInner

instance (A : Piece) : Fintype A.Inner := A.fintypeInner

/-! ### Degrees and simplicity -/

mutual
/-- In the graph of a chain the ports have degree `1` and the inner vertices degree `3`. -/
theorem Chain.chainDeg : ∀ N : Chain, ChainDeg N.E
  | .wire => wire_chainDeg
  | .cons A N => cons_chainDeg (Piece.pieceDeg A) (Chain.chainDeg N)
/-- In the graph of a piece the ports have degree `2` and the inner vertices degree `3`. -/
theorem Piece.pieceDeg : ∀ A : Piece, PieceDeg A.E
  | .mk nxa nxb nab nay nby => piece_pieceDeg (Chain.chainDeg nxa) (Chain.chainDeg nxb)
      (Chain.chainDeg nab) (Chain.chainDeg nay) (Chain.chainDeg nby)
end

mutual
/-- The graph of a chain is simple. -/
theorem Chain.simple : ∀ N : Chain, Simple N.E
  | .wire => wire_simple Empty
  | .cons A N => cons_simple (Piece.simple A) (Chain.simple N)
/-- The graph of a piece is simple. -/
theorem Piece.simple : ∀ A : Piece, Simple A.E
  | .mk nxa nxb nab nay nby => piece_simple (Chain.simple nxa) (Chain.simple nxb)
      (Chain.simple nab) (Chain.simple nay) (Chain.simple nby)
end

/-! ### Lemmas 9.31 and 9.32 on graphs -/

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

mutual
/-- **Lemma 9.31 on graphs.**  A chain witness at `J` yields a colouring `c` of the graph of `N`
that is harmonic at every inner vertex, proper on every edge, has port current `≡ J` at `p` and
`≡ -J` at `q`, and drop `c(p) - c(q) ≡ R(N) J` (all modulo 1). -/
theorem Chain.isCol_of_wit : ∀ (N : Chain) {J : K}, N.Wit J →
    ∃ c : TV N.Inner → K, IsCol N.E c (N.res * J) J
  | .wire, J, h =>
    ⟨wireColour J, (wire_isCol (Chain.wit_wire.mp h)).mono
      (isInt_zero.of_eq (by rw [Chain.res_wire]; ring))⟩
  | .cons A N, J, h => by
    obtain ⟨hJ, hA, hN⟩ := Chain.wit_cons.mp h
    obtain ⟨cA, hcA⟩ := Piece.isCol_of_wit A hA
    obtain ⟨cN, hcN⟩ := Chain.isCol_of_wit N hN
    exact ⟨consColour cA cN J, (cons_isCol hcA hcN hJ (isInt_zero.of_eq (by ring))).mono
      (isInt_zero.of_eq (by rw [Chain.res_cons]; ring))⟩
/-- **Lemma 9.32 on graphs.**  A piece witness at `t` yields a colouring `c` of the graph of `A`
that is harmonic at every inner vertex (including `a` and `b`), proper on every edge, has port
current `≡ t` at `x` and `≡ -t` at `y`, and drop `c(x) - c(y) ≡ R(A) t` (all modulo 1). -/
theorem Piece.isCol_of_wit : ∀ (A : Piece) {t : K}, A.Wit t →
    ∃ c : TV A.Inner → K, IsCol A.E c (A.res * t) t
  | .mk nxa nxb nab nay nby, t, h => by
    obtain ⟨j1, j2, j3, j4, j5, hK, hC1, hC2, hO, h1, h2, h3, h4, h5⟩ := Piece.wit_mk_iff.mp h
    obtain ⟨c1, hc1⟩ := Chain.isCol_of_wit nxa h1
    obtain ⟨c2, hc2⟩ := Chain.isCol_of_wit nxb h2
    obtain ⟨c3, hc3⟩ := Chain.isCol_of_wit nab h3
    obtain ⟨c4, hc4⟩ := Chain.isCol_of_wit nay h4
    obtain ⟨c5, hc5⟩ := Chain.isCol_of_wit nby h5
    exact ⟨_, (piece_isCol hc1 hc2 hc3 hc4 hc5 hK hC1 hC2).mono hO⟩
end

/-- **Corollary 9.36 on graphs.**  Every (nested) piece `A` has, for every `t` with
`0 < |t| < 1/2`, a colouring of its graph that is harmonic at every inner vertex, proper on every
edge, has port currents `≡ t`, `≡ -t` and drop `≡ R(A) t`. -/
theorem Piece.isCol_of_small (A : Piece) {t : K} (h0 : 0 < |t|) (h1 : |t| < 1 / 2) :
    ∃ c : TV A.Inner → K, IsCol A.E c (A.res * t) t :=
  A.isCol_of_wit (corollary_9_36 A t h0 h1)

/-- Every chain has such a colouring for every admissible current `J ∈ Adm(N)`. -/
theorem Chain.isCol_of_adm (N : Chain) {J : K} (hJ : Adm N.res J) :
    ∃ c : TV N.Inner → K, IsCol N.E c (N.res * J) J :=
  N.isCol_of_wit (N.wit_of_adm' hJ)

/-! ### Theorem 9.37 on graphs -/

namespace RootK4

variable (G : RootK4)

/-- The vertices of `G`: `u_1, …, u_4` and the inner vertices of the six root chains. -/
abbrev V : Type :=
  K4V G.Ne0.Inner G.N13.Inner G.N14.Inner G.N34.Inner G.N32.Inner G.N42.Inner

/-- The edges of `G`: `K_4` on `u_1, …, u_4` with `u_1 u_2` replaced by `N_12 = e A_1 N_rest` and
`u_i u_j` replaced by `N_ij` (from `u_i` to `u_j`) for the other five edges. -/
def E : List (G.V × G.V) := k4E G.Ne0.E G.N13.E G.N14.E G.N34.E G.N32.E G.N42.E

theorem res_N'_eq : (Series.res G.N' : K) = G.A1.res + G.Nrest.res := by
  rw [G.res_N', Ne0, Chain.res_cons]; ring

/-- **Theorem 9.37 on graphs.**  `K_4` with root chains, `N_12` non-trivial, has a proper harmonic
circle colouring: a map `c` from its vertices to `K` (read modulo 1) that is harmonic modulo 1 at
every vertex and proper on every edge. -/
theorem phc : ∃ c : G.V → K, (∀ v, IsInt (flowAt c G.E v)) ∧ Proper c G.E := by
  obtain ⟨t, J, s, hS, hJ, hN', h1, h2, -, h4⟩ := G.theorem_9_37_witness (K := K)
  obtain ⟨cS, hcS⟩ := G.S0.isCol_of_wit hS
  have hA1 : G.A1.Wit s := hN' (.piece G.A1) List.mem_cons_self
  have hNr : G.Nrest.Wit s :=
    (Chain.wit_iff_toSeries G.Nrest).mpr (fun m hm => hN' m (List.mem_cons_of_mem _ hm))
  obtain ⟨cA, hcA⟩ := G.A1.isCol_of_wit hA1
  obtain ⟨cN, hcN⟩ := G.Nrest.isCol_of_wit hNr
  have h0 := cons_isCol hcA hcN hJ (h2.of_eq (by ring))
  exact ⟨k4Colour (consColour cA cN J) cS,
    k4_phc h0 hcS h1 (h4.neg.of_eq (by rw [G.res_N'_eq]; ring))⟩

/-- `G` is `3`-regular: every vertex has degree `3`, counting multiplicity. -/
theorem cubic : ∀ v : G.V, degAt G.E v = 3 :=
  k4_cubic (Chain.chainDeg _) (Piece.pieceDeg G.S0)

/-- `G` is simple: no loops and no parallel edges. -/
theorem simple : Simple G.E :=
  k4_simple (Chain.simple _) (Chain.simple _) (Chain.simple _) (Chain.simple _) (Chain.simple _)
    (Chain.simple _)

/-- Theorem 9.37 on graphs, all together: `G` is a simple cubic graph with a proper harmonic
circle colouring. -/
theorem phc_cubic : Simple G.E ∧ (∀ v : G.V, degAt G.E v = 3) ∧
    ∃ c : G.V → K, (∀ v, IsInt (flowAt c G.E v)) ∧ Proper c G.E :=
  ⟨G.simple, G.cubic, G.phc⟩

/-- Theorem 9.37 on graphs for the graph relabelled onto `Fin n`, `n = |V(G)|`: under the
bijection `e : V(G) ≃ Fin n` the edge list of `G` becomes a list of pairs in `Fin n` that is a
simple cubic graph with a proper harmonic circle colouring. -/
theorem phc_fin : ∃ e : G.V ≃ Fin (Fintype.card G.V), ∃ c : Fin (Fintype.card G.V) → K,
    Simple (emap e G.E) ∧ (∀ v, degAt (emap e G.E) v = 3) ∧
      (∀ v, IsInt (flowAt c (emap e G.E) v)) ∧ Proper c (emap e G.E) := by
  obtain ⟨c0, hh, hp⟩ := G.phc (K := K)
  let e := Fintype.equivFin G.V
  have hc : (c0 ∘ e.symm) ∘ e = c0 := funext fun u => by simp
  refine ⟨e, c0 ∘ e.symm, simple_emap e.injective G.simple, fun v => ?_, fun v => ?_, ?_⟩
  · rw [← e.apply_symm_apply v, degAt_emap e.injective]; exact G.cubic _
  · rw [← e.apply_symm_apply v, flowAt_emap _ e.injective, hc]; exact hh _
  · exact hp.emap (k := 0) fun u => isInt_zero.of_eq (by simp)

end RootK4

end Net

end Wheatstone
