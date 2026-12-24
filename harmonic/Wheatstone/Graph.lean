module

public import Wheatstone.Basic

/-!
# Explicit multigraphs, harmonic colourings modulo 1, and gluing of two-terminal networks

Paper, Section 2 (harmonic maps, PHC) and the gluing arguments of Lemmas 9.31, 9.32 and
Theorem 9.37.

A (finite, loopless in our applications) multigraph on a vertex type `V` is a list `E` of ordered
pairs `(u, v)`; a pair listed `k` times is an edge of multiplicity `k`, and the orientation of a
pair is irrelevant for everything below.  A *colouring* is a map `c : V → K` (we use `K = ℚ` in
the end), read modulo `1`.

* `incSum f E v` : `Σ_{edges vu} f v u`, counting multi-edges with multiplicity.
* `flowAt c E v` : the outflow `Σ_{edges vu} (c v - c u)` at `v`, i.e. `(L c)(v)` for the
  Laplacian `L` of the multigraph.  `c` is *harmonic at `v`* if `flowAt c E v ∈ ℤ`.
* `degAt E v`    : the degree of `v`, counting multiplicity.
* `Proper c E`   : `c u - c v ∉ ℤ` for every edge `uv`.
* `Simple E`     : no loops and no two edges with the same two ends.
* `emap g E`     : the image of `E` under a vertex map `g` (used to glue graphs).

Two-terminal networks have vertex type `TV I` (ports `p`, `q`, inner vertices `inn i`, `i : I`).
`IsCol E c U J` says that `c` is harmonic at every inner vertex, proper, has port currents
`≡ J` at `p` and `≡ -J` at `q`, and drop `c p - c q ≡ U` (all modulo 1), i.e. `c` witnesses
`(U, J) ∈ Π(E)` in the notation of the paper.

The three gluing constructions, with the corresponding colouring lemmas:
* `wireE` (a single edge `pq`), `wire_isCol`;
* `consE EA EN` (the chain `e A N`: a wire, then `A`, then `N`), `cons_isCol` (Lemma 9.31);
* `pieceE E₁ … E₅` (`K_4 - xy` with its five edges replaced by networks), `piece_isCol`
  (Lemma 9.32);
* `k4E E₁₂ … E₄₂` (`K_4` with its six edges replaced by networks), `k4_phc` (the gluing step of
  Theorem 9.37).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Wheatstone

namespace Graph

open Function

variable {V W X : Type*}

/-! ### Edge lists and incidence sums -/

/-- The image of the edge list `E` under the vertex map `g`. -/
def emap (g : V → W) (E : List (V × V)) : List (W × W) := E.map fun e => (g e.1, g e.2)

theorem emap_nil (g : V → W) : emap g [] = [] := rfl

theorem emap_cons (g : V → W) (e : V × V) (E : List (V × V)) :
    emap g (e :: E) = (g e.1, g e.2) :: emap g E := rfl

theorem emap_append (g : V → W) (E₁ E₂ : List (V × V)) :
    emap g (E₁ ++ E₂) = emap g E₁ ++ emap g E₂ := by
  simp [emap]

theorem emap_emap (g : V → W) (h : W → X) (E : List (V × V)) :
    emap h (emap g E) = emap (h ∘ g) E := by
  simp [emap, Function.comp_def]

theorem mem_emap {g : V → W} {E : List (V × V)} {f : W × W} :
    f ∈ emap g E ↔ ∃ e ∈ E, (g e.1, g e.2) = f := by
  simp [emap]

open Classical in
/-- `incSum f E v = Σ_{edges vu} f v u`: every listed pair `(a, b)` contributes `f a b` if `a = v`
and `f b a` if `b = v` (so multi-edges count with multiplicity). -/
noncomputable def incSum {M : Type*} [AddCommMonoid M] (f : V → V → M) (E : List (V × V))
    (v : V) : M :=
  (E.map fun e => (if e.1 = v then f e.1 e.2 else 0) + (if e.2 = v then f e.2 e.1 else 0)).sum

section incSum

variable {M : Type*} [AddCommMonoid M]

theorem incSum_nil (f : V → V → M) (v : V) : incSum f [] v = 0 := by simp [incSum]

open Classical in
theorem incSum_cons (f : V → V → M) (a b : V) (E : List (V × V)) (v : V) :
    incSum f ((a, b) :: E) v =
      ((if a = v then f a b else 0) + (if b = v then f b a else 0)) + incSum f E v := by
  classical
  simp [incSum]

theorem incSum_append (f : V → V → M) (E₁ E₂ : List (V × V)) (v : V) :
    incSum f (E₁ ++ E₂) v = incSum f E₁ v + incSum f E₂ v := by
  simp [incSum]

theorem incSum_emap (f : W → W → M) {g : V → W} (hg : Injective g) (E : List (V × V)) (v : V) :
    incSum f (emap g E) (g v) = incSum (fun a b => f (g a) (g b)) E v := by
  classical
  induction E with
  | nil => simp [incSum, emap]
  | cons e E ih =>
    obtain ⟨a, b⟩ := e
    rw [emap_cons, incSum_cons, incSum_cons, ih]
    have h1 : ∀ x y : V, (if g x = g v then f (g x) (g y) else 0) =
        (if x = v then f (g x) (g y) else 0) := by
      intro x y
      by_cases hx : x = v
      · simp [hx]
      · have hx' : ¬ g x = g v := fun h => hx (hg h)
        simp [hx, hx']
    rw [h1 a b, h1 b a]

theorem incSum_emap_of_ne (f : W → W → M) {g : V → W} {w : W} (h : ∀ u, g u ≠ w)
    (E : List (V × V)) : incSum f (emap g E) w = 0 := by
  induction E with
  | nil => simp [incSum, emap]
  | cons e E ih =>
    obtain ⟨a, b⟩ := e
    rw [emap_cons, incSum_cons, ih]
    simp [h]

end incSum

/-! ### Outflow, degree, properness, simplicity -/

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The outflow `Σ_{edges vu} (c v - c u) = (L c)(v)` of the colouring `c` at `v`.  The colouring
is harmonic (modulo 1) at `v` iff this is an integer; at a port it is the port current. -/
noncomputable def flowAt (c : V → K) (E : List (V × V)) (v : V) : K :=
  incSum (fun a b => c a - c b) E v

/-- The degree of `v`, counting multi-edges with multiplicity (a loop counts twice). -/
noncomputable def degAt (E : List (V × V)) (v : V) : ℕ := incSum (fun _ _ => 1) E v

/-- `c` is proper: `c u - c v ∉ ℤ` for every edge `uv`. -/
def Proper (c : V → K) (E : List (V × V)) : Prop := ∀ e ∈ E, ¬ IsInt (c e.1 - c e.2)

/-- No loops. -/
def Loopless (E : List (V × V)) : Prop := ∀ e ∈ E, e.1 ≠ e.2

/-- Two listed pairs are the same edge (in either orientation). -/
def SameEdge (e f : V × V) : Prop := (e.1 = f.1 ∧ e.2 = f.2) ∨ (e.1 = f.2 ∧ e.2 = f.1)

/-- A simple graph: no loops, and no two listed pairs with the same two ends. -/
def Simple (E : List (V × V)) : Prop := Loopless E ∧ E.Pairwise fun e f => ¬ SameEdge e f

open Classical in
theorem flowAt_cons (c : V → K) (a b : V) (E : List (V × V)) (v : V) :
    flowAt c ((a, b) :: E) v =
      ((if a = v then c a - c b else 0) + (if b = v then c b - c a else 0)) + flowAt c E v :=
  incSum_cons _ a b E v

theorem flowAt_append (c : V → K) (E₁ E₂ : List (V × V)) (v : V) :
    flowAt c (E₁ ++ E₂) v = flowAt c E₁ v + flowAt c E₂ v := incSum_append _ _ _ _

theorem flowAt_emap (c : W → K) {g : V → W} (hg : Injective g) (E : List (V × V)) (v : V) :
    flowAt c (emap g E) (g v) = flowAt (c ∘ g) E v := incSum_emap _ hg E v

theorem flowAt_emap_of_ne (c : W → K) {g : V → W} {w : W} (h : ∀ u, g u ≠ w)
    (E : List (V × V)) : flowAt c (emap g E) w = 0 := incSum_emap_of_ne _ h E

open Classical in
theorem degAt_cons (a b : V) (E : List (V × V)) (v : V) :
    degAt ((a, b) :: E) v = ((if a = v then 1 else 0) + (if b = v then 1 else 0)) + degAt E v :=
  incSum_cons _ a b E v

theorem degAt_append (E₁ E₂ : List (V × V)) (v : V) :
    degAt (E₁ ++ E₂) v = degAt E₁ v + degAt E₂ v := incSum_append _ _ _ _

theorem degAt_emap {g : V → W} (hg : Injective g) (E : List (V × V)) (v : V) :
    degAt (emap g E) (g v) = degAt E v := incSum_emap _ hg E v

theorem degAt_emap_of_ne {g : V → W} {w : W} (h : ∀ u, g u ≠ w) (E : List (V × V)) :
    degAt (emap g E) w = 0 := incSum_emap_of_ne _ h E

theorem isInt_ite {p : Prop} [Decidable p] {x : K} (hx : IsInt x) :
    IsInt (if p then x else 0) := by
  split_ifs
  · exact hx
  · exact isInt_zero

/-- Changing a colouring by integers and a global translation changes every outflow by an
integer. -/
theorem isInt_flowAt_sub {c c' : V → K} {k : K} (h : ∀ u, IsInt (c u - c' u - k))
    (E : List (V × V)) (v : V) : IsInt (flowAt c E v - flowAt c' E v) := by
  classical
  have hd : ∀ a b, IsInt ((c a - c b) - (c' a - c' b)) :=
    fun a b => ((h a).sub (h b)).of_eq (by ring)
  induction E with
  | nil => exact isInt_zero.of_eq (by simp [flowAt, incSum])
  | cons e E ih =>
    obtain ⟨a, b⟩ := e
    rw [flowAt_cons, flowAt_cons]
    have e1 : IsInt ((if a = v then c a - c b else 0) - (if a = v then c' a - c' b else 0)) := by
      split_ifs
      · exact hd a b
      · exact isInt_zero.of_eq (by ring)
    have e2 : IsInt ((if b = v then c b - c a else 0) - (if b = v then c' b - c' a else 0)) := by
      split_ifs
      · exact hd b a
      · exact isInt_zero.of_eq (by ring)
    exact ((e1.add e2).add ih).of_eq (by ring)

/-- Pull-back of an outflow along an injective vertex map, modulo 1. -/
theorem isInt_flowAt_emap {c : W → K} {c' : V → K} {g : V → W} {k : K} (hg : Injective g)
    (h : ∀ u, IsInt (c (g u) - c' u - k)) (E : List (V × V)) (v : V) :
    IsInt (flowAt c (emap g E) (g v) - flowAt c' E v) := by
  rw [flowAt_emap c hg]; exact isInt_flowAt_sub h E v

/-- `isInt_flowAt_emap` with the vertex `w = g v` named explicitly. -/
theorem isInt_flowAt_emap' {c : W → K} {c' : V → K} {g : V → W} {k : K} (hg : Injective g)
    (h : ∀ u, IsInt (c (g u) - c' u - k)) (E : List (V × V)) (v : V) (w : W) (hw : g v = w) :
    IsInt (flowAt c (emap g E) w - flowAt c' E v) := hw ▸ isInt_flowAt_emap hg h E v

/-- `degAt_emap` with the vertex `w = g v` named explicitly. -/
theorem degAt_emap' {g : V → W} (hg : Injective g) (E : List (V × V)) (v : V) (w : W)
    (hw : g v = w) : degAt (emap g E) w = degAt E v := hw ▸ degAt_emap hg E v

theorem proper_append {c : V → K} {E₁ E₂ : List (V × V)} :
    Proper c (E₁ ++ E₂) ↔ Proper c E₁ ∧ Proper c E₂ := by
  simp only [Proper, List.mem_append]
  constructor
  · intro h; exact ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩
  · rintro ⟨h1, h2⟩ e (he | he)
    · exact h1 e he
    · exact h2 e he

theorem proper_cons {c : V → K} {a b : V} {E : List (V × V)} :
    Proper c ((a, b) :: E) ↔ ¬ IsInt (c a - c b) ∧ Proper c E := by
  simp [Proper]

/-- Properness is invariant under integer changes and translation, and pulls back along `emap`. -/
theorem Proper.emap {c : W → K} {c' : V → K} {g : V → W} {k : K} {E : List (V × V)}
    (hp : Proper c' E) (h : ∀ u, IsInt (c (g u) - c' u - k)) : Proper c (emap g E) := by
  intro f hf hint
  obtain ⟨⟨a, b⟩, he, rfl⟩ := mem_emap.mp hf
  exact hp _ he ((hint.sub ((h a).sub (h b))).of_eq (by ring))

theorem simple_emap {g : V → W} (hg : Injective g) {E : List (V × V)} (h : Simple E) :
    Simple (emap g E) := by
  obtain ⟨hl, hp⟩ := h
  refine ⟨?_, ?_⟩
  · intro f hf
    obtain ⟨⟨a, b⟩, he, rfl⟩ := mem_emap.mp hf
    exact fun hab => hl _ he (hg hab)
  · unfold emap
    rw [List.pairwise_map]
    refine hp.imp ?_
    rintro ⟨a, b⟩ ⟨a', b'⟩ hn hs
    apply hn
    simp only [SameEdge, hg.eq_iff] at hs ⊢
    exact hs

theorem simple_append {E₁ E₂ : List (V × V)} (h₁ : Simple E₁) (h₂ : Simple E₂)
    (h : ∀ e ∈ E₁, ∀ f ∈ E₂, ¬ SameEdge e f) : Simple (E₁ ++ E₂) := by
  refine ⟨?_, List.pairwise_append.mpr ⟨h₁.2, h₂.2, h⟩⟩
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact h₁.1 e he
  · exact h₂.1 e he

theorem simple_cons {a b : V} {E : List (V × V)} (hab : a ≠ b) (hE : Simple E)
    (h : ∀ f ∈ E, ¬ SameEdge (a, b) f) : Simple ((a, b) :: E) := by
  refine ⟨?_, List.pairwise_cons.mpr ⟨h, hE.2⟩⟩
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact hab
  · exact hE.1 e he

/-- Two glued pieces of a graph whose vertex sets meet in at most one vertex `w` share no edge. -/
theorem not_sameEdge_emap {g₁ : V → X} {g₂ : W → X} {w : X} (hg₁ : Injective g₁)
    (h : ∀ u v, g₁ u = g₂ v → g₁ u = w) {E₁ : List (V × V)} {E₂ : List (W × W)}
    (hl : Loopless E₁) : ∀ e ∈ emap g₁ E₁, ∀ f ∈ emap g₂ E₂, ¬ SameEdge e f := by
  intro e he f hf hs
  obtain ⟨⟨a, b⟩, he', rfl⟩ := mem_emap.mp he
  obtain ⟨⟨a', b'⟩, -, rfl⟩ := mem_emap.mp hf
  apply hl _ he'
  simp only [SameEdge] at hs ⊢
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hg₁ ((h _ _ h1).trans (h _ _ h2).symm)
  · exact hg₁ ((h _ _ h1).trans (h _ _ h2).symm)

theorem not_sameEdge_append_left {E₁ E₂ E₃ : List (V × V)}
    (h₁ : ∀ e ∈ E₁, ∀ f ∈ E₃, ¬ SameEdge e f) (h₂ : ∀ e ∈ E₂, ∀ f ∈ E₃, ¬ SameEdge e f) :
    ∀ e ∈ E₁ ++ E₂, ∀ f ∈ E₃, ¬ SameEdge e f := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact h₁ e he
  · exact h₂ e he

/-! ### Two-terminal networks -/

/-- Vertices of a two-terminal network: the ports `p`, `q` and the inner vertices `inn i`. -/
inductive TV (I : Type) : Type where
  | p : TV I
  | q : TV I
  | inn : I → TV I

/-- `c` witnesses `(U, J) ∈ Π(E)`: it is harmonic (mod 1) at every inner vertex, proper on every
edge, has port current `≡ J` at `p` and `≡ -J` at `q`, and drop `c p - c q ≡ U` (mod 1). -/
structure IsCol {I : Type} (E : List (TV I × TV I)) (c : TV I → K) (U J : K) : Prop where
  harm : ∀ i : I, IsInt (flowAt c E (.inn i))
  proper : Proper c E
  port_p : IsInt (flowAt c E .p - J)
  port_q : IsInt (flowAt c E .q + J)
  drop : IsInt (c .p - c .q - U)

theorem IsCol.mono {I : Type} {E : List (TV I × TV I)} {c : TV I → K} {U U' J : K}
    (h : IsCol E c U J) (hU : IsInt (U - U')) : IsCol E c U' J :=
  ⟨h.harm, h.proper, h.port_p, h.port_q, (h.drop.add hU).of_eq (by ring)⟩

/-- Degree pattern of a chain: ports of degree `1`, inner vertices of degree `3`. -/
structure ChainDeg {I : Type} (E : List (TV I × TV I)) : Prop where
  deg_p : degAt E .p = 1
  deg_q : degAt E .q = 1
  deg_inn : ∀ i, degAt E (.inn i) = 3

/-- Degree pattern of a piece: ports of degree `2`, inner vertices of degree `3`. -/
structure PieceDeg {I : Type} (E : List (TV I × TV I)) : Prop where
  deg_p : degAt E .p = 2
  deg_q : degAt E .q = 2
  deg_inn : ∀ i, degAt E (.inn i) = 3

/-! ### A wire -/

/-- A single wire `pq`. -/
def wireE (I : Type) : List (TV I × TV I) := [(.p, .q)]

/-- The colouring of a wire with drop `J`. -/
def wireColour {I : Type} (J : K) : TV I → K
  | .p => J
  | .q => 0
  | .inn _ => 0

theorem wire_isCol {I : Type} {J : K} (hJ : ¬ IsInt J) :
    IsCol (wireE I) (wireColour J) J J := by
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_⟩
  · exact isInt_zero.of_eq (by simp [wireE, flowAt, incSum])
  · rw [wireE, proper_cons]
    exact ⟨by simpa [wireColour] using hJ, fun e he => by simp at he⟩
  · exact isInt_zero.of_eq (by simp [wireE, flowAt, incSum, wireColour])
  · exact isInt_zero.of_eq (by simp [wireE, flowAt, incSum, wireColour])
  · exact isInt_zero.of_eq (by simp [wireColour])

theorem wire_simple (I : Type) : Simple (wireE I) :=
  simple_cons (by simp) ⟨fun e he => by simp at he, List.Pairwise.nil⟩ (fun f hf => by simp at hf)

theorem wire_chainDeg : ChainDeg (wireE Empty) :=
  ⟨by simp [wireE, degAt, incSum], by simp [wireE, degAt, incSum],
    fun i => i.elim⟩

/-! ### Series composition `e A N` (Lemma 9.31) -/

/-- Inner vertices of `e A N`: the ports `x`, `y` of `A`, the inner vertices of `A`, and the inner
vertices of `N`. -/
inductive CInner (IA IN : Type) : Type where
  | x : CInner IA IN
  | y : CInner IA IN
  | inA : IA → CInner IA IN
  | inN : IN → CInner IA IN

section cons

variable {IA IN : Type}

/-- `A` sits between `x` and `y`. -/
def embA : TV IA → TV (CInner IA IN)
  | .p => .inn .x
  | .q => .inn .y
  | .inn i => .inn (.inA i)

/-- `N` sits between `y` and the port `q`. -/
def embN : TV IN → TV (CInner IA IN)
  | .p => .inn .y
  | .q => .q
  | .inn i => .inn (.inN i)

/-- The series composition `e A N`: the wire `p x`, then `A` from `x` to `y`, then `N` from `y`
to `q`. -/
def consE (EA : List (TV IA × TV IA)) (EN : List (TV IN × TV IN)) :
    List (TV (CInner IA IN) × TV (CInner IA IN)) :=
  (.p, .inn .x) :: (emap embA EA ++ emap embN EN)

theorem embA_injective : Injective (embA : TV IA → TV (CInner IA IN)) := by
  intro u v h; cases u <;> cases v <;> simp_all [embA]

theorem embN_injective : Injective (embN : TV IN → TV (CInner IA IN)) := by
  intro u v h; cases u <;> cases v <;> simp_all [embN]

/-- The glued colouring of `e A N`: `c_A` on `A`; `c_N`, translated to agree with `c_A` at `y`,
on `N`; and `c(p) = c(x) + J`. -/
def consColour (cA : TV IA → K) (cN : TV IN → K) (J : K) : TV (CInner IA IN) → K
  | .p => cA .p + J
  | .q => cN .q + (cA .q - cN .p)
  | .inn .x => cA .p
  | .inn .y => cA .q
  | .inn (.inA i) => cA (.inn i)
  | .inn (.inN i) => cN (.inn i) + (cA .q - cN .p)

/-- **Lemma 9.31 on graphs** (one step).  If `A` and `N` have colourings for the current `s`, the
wire carries `J ∉ ℤ` and `J ≡ s` (mod 1), then the glued colouring of `e A N` is harmonic at all
inner vertices (at `x` the outflow is `-J + s`), proper, has port current `≡ J`, and drop
`≡ J + U_A + U_N`. -/
theorem cons_isCol {EA : List (TV IA × TV IA)} {EN : List (TV IN × TV IN)} {cA : TV IA → K}
    {cN : TV IN → K} {UA UN s J : K} (hA : IsCol EA cA UA s) (hN : IsCol EN cN UN s)
    (hJ : ¬ IsInt J) (hsJ : IsInt (s - J)) :
    IsCol (consE EA EN) (consColour cA cN J) (J + UA + UN) J := by
  classical
  set c := consColour cA cN J
  have rA : ∀ u, IsInt (c (embA u) - cA u - 0) := by
    intro u; cases u <;> exact isInt_zero.of_eq (by simp [c, consColour, embA])
  have rN : ∀ u, IsInt (c (embN u) - cN u - (cA .q - cN .p)) := by
    intro u; cases u <;> exact isInt_zero.of_eq (by simp [c, consColour, embN])
  have fA := isInt_flowAt_emap (embA_injective (IN := IN)) rA EA
  have fN := isInt_flowAt_emap (embN_injective (IA := IA)) rN EN
  have flow : ∀ w, flowAt c (consE EA EN) w =
      ((if (.p : TV (CInner IA IN)) = w then c .p - c (.inn .x) else 0) +
        (if (.inn .x : TV (CInner IA IN)) = w then c (.inn .x) - c .p else 0)) +
      (flowAt c (emap embA EA) w + flowAt c (emap embN EN) w) := by
    intro w; rw [consE, flowAt_cons, flowAt_append]
  have hcpx : c .p - c (.inn .x) = J := by simp [c, consColour]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i with
    | x =>
      rw [flow, flowAt_emap_of_ne c (g := embN) (w := .inn .x) (by intro u; cases u <;> simp [embN])]
      have h1 := fA .p
      have h2 := hA.port_p
      simp only [reduceCtorEq, ↓reduceIte, embA] at h1 ⊢
      rw [show c (.inn .x) - c .p = -J by linear_combination -hcpx]
      exact ((h1.add h2).add hsJ).of_eq (by ring)
    | y =>
      rw [flow]
      have h1 := fA .q
      have h2 := hA.port_q
      have h3 := fN .p
      have h4 := hN.port_p
      simp only [TV.inn.injEq, reduceCtorEq, ↓reduceIte, embA, embN] at h1 h3 ⊢
      exact (((h1.add h2).add h3).add h4).of_eq (by ring)
    | inA i =>
      rw [flow, flowAt_emap_of_ne c (g := embN) (w := .inn (.inA i)) (by intro u; cases u <;> simp [embN])]
      have h1 := fA (.inn i)
      have h2 := hA.harm i
      simp only [TV.inn.injEq, reduceCtorEq, ↓reduceIte, embA] at h1 ⊢
      exact (h1.add h2).of_eq (by ring)
    | inN i =>
      rw [flow, flowAt_emap_of_ne c (g := embA) (w := .inn (.inN i)) (by intro u; cases u <;> simp [embA])]
      have h1 := fN (.inn i)
      have h2 := hN.harm i
      simp only [TV.inn.injEq, reduceCtorEq, ↓reduceIte, embN] at h1 ⊢
      exact (h1.add h2).of_eq (by ring)
  · rw [consE, proper_cons, proper_append]
    exact ⟨by rw [hcpx]; exact hJ, hA.proper.emap rA, hN.proper.emap rN⟩
  · rw [flow, flowAt_emap_of_ne c (g := embA) (w := .p) (by intro u; cases u <;> simp [embA]),
      flowAt_emap_of_ne c (g := embN) (w := .p) (by intro u; cases u <;> simp [embN])]
    simp only [reduceCtorEq, ↓reduceIte, hcpx]
    exact isInt_zero.of_eq (by ring)
  · rw [flow, flowAt_emap_of_ne c (g := embA) (w := .q) (by intro u; cases u <;> simp [embA])]
    have h1 := fN .q
    have h2 := hN.port_q
    simp only [reduceCtorEq, ↓reduceIte, embN] at h1 ⊢
    exact ((h1.add h2).sub hsJ).of_eq (by ring)
  · have h1 := hA.drop
    have h2 := hN.drop
    exact (h1.add h2).of_eq (by simp [c, consColour]; ring)

theorem cons_simple {EA : List (TV IA × TV IA)} {EN : List (TV IN × TV IN)} (hA : Simple EA)
    (hN : Simple EN) : Simple (consE EA EN) := by
  refine simple_cons (by simp) (simple_append (simple_emap embA_injective hA)
    (simple_emap embN_injective hN) ?_) ?_
  · exact not_sameEdge_emap (w := .inn .y) embA_injective
      (by intro u v h; cases u <;> cases v <;> simp [embA, embN] at h ⊢) hA.1
  · intro f hf hs
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨⟨a, b⟩, -, rfl⟩ := mem_emap.mp hf
      simp only [SameEdge] at hs
      rcases hs with ⟨h, -⟩ | ⟨h, -⟩
      · cases a <;> simp [embA] at h
      · cases b <;> simp [embA] at h
    · obtain ⟨⟨a, b⟩, -, rfl⟩ := mem_emap.mp hf
      simp only [SameEdge] at hs
      rcases hs with ⟨h, -⟩ | ⟨h, -⟩
      · cases a <;> simp [embN] at h
      · cases b <;> simp [embN] at h

theorem cons_chainDeg {EA : List (TV IA × TV IA)} {EN : List (TV IN × TV IN)} (hA : PieceDeg EA)
    (hN : ChainDeg EN) : ChainDeg (consE EA EN) := by
  have dA := degAt_emap (embA_injective (IN := IN)) EA
  have dN := degAt_emap (embN_injective (IA := IA)) EN
  refine ⟨?_, ?_, ?_⟩
  · rw [consE, degAt_cons, degAt_append, degAt_emap_of_ne (g := embA) (by intro u; cases u <;> simp [embA]),
      degAt_emap_of_ne (g := embN) (by intro u; cases u <;> simp [embN])]
    simp
  · rw [consE, degAt_cons, degAt_append, degAt_emap_of_ne (g := embA) (by intro u; cases u <;> simp [embA])]
    have := dN .q
    simp only [embN] at this
    simp [this, hN.deg_q]
  · intro i
    cases i with
    | x =>
      rw [consE, degAt_cons, degAt_append,
        degAt_emap_of_ne (g := embN) (w := .inn .x) (by intro u; cases u <;> simp [embN])]
      have := dA .p
      simp only [embA] at this
      simp [this, hA.deg_p]
    | y =>
      rw [consE, degAt_cons, degAt_append]
      have h1 := dA .q
      have h2 := dN .p
      simp only [embA, embN] at h1 h2
      simp [h1, h2, hA.deg_q, hN.deg_p]
    | inA i =>
      rw [consE, degAt_cons, degAt_append,
        degAt_emap_of_ne (g := embN) (w := .inn (.inA i)) (by intro u; cases u <;> simp [embN])]
      have := dA (.inn i)
      simp only [embA] at this
      simp [this, hA.deg_inn]
    | inN i =>
      rw [consE, degAt_cons, degAt_append,
        degAt_emap_of_ne (g := embA) (w := .inn (.inN i)) (by intro u; cases u <;> simp [embA])]
      have := dN (.inn i)
      simp only [embN] at this
      simp [this, hN.deg_inn]

end cons

/-! ### Pieces `K(N_xa, N_xb, N_ab, N_ay, N_by)` (Lemma 9.32) -/

/-- Inner vertices of a piece: the middle vertices `a`, `b` and the inner vertices of the five
chains `N_xa, N_xb, N_ab, N_ay, N_by` (in this order).  The ports are `x = p` and `y = q`. -/
inductive PInner (I1 I2 I3 I4 I5 : Type) : Type where
  | a : PInner I1 I2 I3 I4 I5
  | b : PInner I1 I2 I3 I4 I5
  | i1 : I1 → PInner I1 I2 I3 I4 I5
  | i2 : I2 → PInner I1 I2 I3 I4 I5
  | i3 : I3 → PInner I1 I2 I3 I4 I5
  | i4 : I4 → PInner I1 I2 I3 I4 I5
  | i5 : I5 → PInner I1 I2 I3 I4 I5

section piece

variable {I1 I2 I3 I4 I5 : Type}

/-- `N_xa` sits between `x = p` and `a`. -/
def emb1 : TV I1 → TV (PInner I1 I2 I3 I4 I5)
  | .p => .p
  | .q => .inn .a
  | .inn i => .inn (.i1 i)

/-- `N_xb` sits between `x = p` and `b`. -/
def emb2 : TV I2 → TV (PInner I1 I2 I3 I4 I5)
  | .p => .p
  | .q => .inn .b
  | .inn i => .inn (.i2 i)

/-- `N_ab` sits between `a` and `b`. -/
def emb3 : TV I3 → TV (PInner I1 I2 I3 I4 I5)
  | .p => .inn .a
  | .q => .inn .b
  | .inn i => .inn (.i3 i)

/-- `N_ay` sits between `a` and `y = q`. -/
def emb4 : TV I4 → TV (PInner I1 I2 I3 I4 I5)
  | .p => .inn .a
  | .q => .q
  | .inn i => .inn (.i4 i)

/-- `N_by` sits between `b` and `y = q`. -/
def emb5 : TV I5 → TV (PInner I1 I2 I3 I4 I5)
  | .p => .inn .b
  | .q => .q
  | .inn i => .inn (.i5 i)

/-- The piece `K(N_xa, N_xb, N_ab, N_ay, N_by)`: `K_4 - xy` on `x, a, b, y` with its five edges
replaced by the networks `E₁, …, E₅`, glued at the corresponding terminals. -/
def pieceE (E1 : List (TV I1 × TV I1)) (E2 : List (TV I2 × TV I2)) (E3 : List (TV I3 × TV I3))
    (E4 : List (TV I4 × TV I4)) (E5 : List (TV I5 × TV I5)) :
    List (TV (PInner I1 I2 I3 I4 I5) × TV (PInner I1 I2 I3 I4 I5)) :=
  emap emb1 E1 ++ emap emb2 E2 ++ emap emb3 E3 ++ emap emb4 E4 ++ emap emb5 E5

theorem emb1_injective : Injective (emb1 : TV I1 → TV (PInner I1 I2 I3 I4 I5)) := by
  intro u v h; cases u <;> cases v <;> simp_all [emb1]

theorem emb2_injective : Injective (emb2 : TV I2 → TV (PInner I1 I2 I3 I4 I5)) := by
  intro u v h; cases u <;> cases v <;> simp_all [emb2]

theorem emb3_injective : Injective (emb3 : TV I3 → TV (PInner I1 I2 I3 I4 I5)) := by
  intro u v h; cases u <;> cases v <;> simp_all [emb3]

theorem emb4_injective : Injective (emb4 : TV I4 → TV (PInner I1 I2 I3 I4 I5)) := by
  intro u v h; cases u <;> cases v <;> simp_all [emb4]

theorem emb5_injective : Injective (emb5 : TV I5 → TV (PInner I1 I2 I3 I4 I5)) := by
  intro u v h; cases u <;> cases v <;> simp_all [emb5]

/-- The glued colouring of a piece: `c(y) = 0`, `c(a) = U_ay`, `c(b) = U_by`, `c(x) = U_xa + U_ay`,
and each chain colouring translated so that it agrees with `c` at its second terminal. -/
def pieceColour (c1 : TV I1 → K) (c2 : TV I2 → K) (c3 : TV I3 → K) (c4 : TV I4 → K)
    (c5 : TV I5 → K) (U1 U4 U5 : K) : TV (PInner I1 I2 I3 I4 I5) → K
  | .p => U1 + U4
  | .q => 0
  | .inn .a => U4
  | .inn .b => U5
  | .inn (.i1 i) => c1 (.inn i) + (U4 - c1 .q)
  | .inn (.i2 i) => c2 (.inn i) + (U5 - c2 .q)
  | .inn (.i3 i) => c3 (.inn i) + (U5 - c3 .q)
  | .inn (.i4 i) => c4 (.inn i) + (0 - c4 .q)
  | .inn (.i5 i) => c5 (.inn i) + (0 - c5 .q)

/-- **Lemma 9.32 on graphs** (assembly).  Let the five chains carry colourings for
`(U_e, J_e)`, with (K) for the currents and (C) for the drops.  Then the glued colouring of the
piece is harmonic at `a`, `b` and at all inner vertices of the chains, proper, has port current
`≡ t` at `x` and `≡ -t` at `y`, and drop `U_xa + U_ay`. -/
theorem piece_isCol {E1 : List (TV I1 × TV I1)} {E2 : List (TV I2 × TV I2)}
    {E3 : List (TV I3 × TV I3)} {E4 : List (TV I4 × TV I4)} {E5 : List (TV I5 × TV I5)}
    {c1 : TV I1 → K} {c2 : TV I2 → K} {c3 : TV I3 → K} {c4 : TV I4 → K} {c5 : TV I5 → K}
    {U1 U2 U3 U4 U5 j1 j2 j3 j4 j5 t : K}
    (h1 : IsCol E1 c1 U1 j1) (h2 : IsCol E2 c2 U2 j2) (h3 : IsCol E3 c3 U3 j3)
    (h4 : IsCol E4 c4 U4 j4) (h5 : IsCol E5 c5 U5 j5)
    (hK : j1 + j2 = t ∧ j1 = j3 + j4 ∧ j2 + j3 = j5)
    (hC1 : IsInt (U1 + U3 - U2)) (hC2 : IsInt (U3 + U5 - U4)) :
    IsCol (pieceE E1 E2 E3 E4 E5) (pieceColour c1 c2 c3 c4 c5 U1 U4 U5) (U1 + U4) t := by
  classical
  set c := pieceColour c1 c2 c3 c4 c5 U1 U4 U5
  obtain ⟨hK1, hK2, hK3⟩ := hK
  have r1 : ∀ u, IsInt (c (emb1 u) - c1 u - (U4 - c1 .q)) := by
    intro u; cases u
    · exact h1.drop.neg.of_eq (by simp only [c, pieceColour, emb1]; ring)
    all_goals exact isInt_zero.of_eq (by simp only [c, pieceColour, emb1]; ring)
  have r2 : ∀ u, IsInt (c (emb2 u) - c2 u - (U5 - c2 .q)) := by
    intro u; cases u
    · exact ((hC1.sub hC2).sub h2.drop).of_eq (by simp only [c, pieceColour, emb2]; ring)
    all_goals exact isInt_zero.of_eq (by simp only [c, pieceColour, emb2]; ring)
  have r3 : ∀ u, IsInt (c (emb3 u) - c3 u - (U5 - c3 .q)) := by
    intro u; cases u
    · exact (hC2.neg.sub h3.drop).of_eq (by simp only [c, pieceColour, emb3]; ring)
    all_goals exact isInt_zero.of_eq (by simp only [c, pieceColour, emb3]; ring)
  have r4 : ∀ u, IsInt (c (emb4 u) - c4 u - (0 - c4 .q)) := by
    intro u; cases u
    · exact h4.drop.neg.of_eq (by simp only [c, pieceColour, emb4]; ring)
    all_goals exact isInt_zero.of_eq (by simp only [c, pieceColour, emb4]; ring)
  have r5 : ∀ u, IsInt (c (emb5 u) - c5 u - (0 - c5 .q)) := by
    intro u; cases u
    · exact h5.drop.neg.of_eq (by simp only [c, pieceColour, emb5]; ring)
    all_goals exact isInt_zero.of_eq (by simp only [c, pieceColour, emb5]; ring)
  have F1 := isInt_flowAt_emap' emb1_injective r1 E1
  have F2 := isInt_flowAt_emap' emb2_injective r2 E2
  have F3 := isInt_flowAt_emap' emb3_injective r3 E3
  have F4 := isInt_flowAt_emap' emb4_injective r4 E4
  have F5 := isInt_flowAt_emap' emb5_injective r5 E5
  have flow : ∀ w, flowAt c (pieceE E1 E2 E3 E4 E5) w =
      flowAt c (emap emb1 E1) w + flowAt c (emap emb2 E2) w + flowAt c (emap emb3 E3) w +
        flowAt c (emap emb4 E4) w + flowAt c (emap emb5 E5) w := by
    intro w; simp only [pieceE, flowAt_append]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i with
    | a =>
      rw [flow]
      simp (disch := (intro u; cases u <;> simp [emb2, emb5])) only [flowAt_emap_of_ne]
      have e1 := F1 (v := .q) (w := .inn .a) rfl
      have e3 := F3 (v := .p) (w := .inn .a) rfl
      have e4 := F4 (v := .p) (w := .inn .a) rfl
      exact (((((e1.add h1.port_q).add e3).add h3.port_p).add e4).add h4.port_p).of_eq
        (by linear_combination hK2)
    | b =>
      rw [flow]
      simp (disch := (intro u; cases u <;> simp [emb1, emb4])) only [flowAt_emap_of_ne]
      have e2 := F2 (v := .q) (w := .inn .b) rfl
      have e3 := F3 (v := .q) (w := .inn .b) rfl
      have e5 := F5 (v := .p) (w := .inn .b) rfl
      exact (((((e2.add h2.port_q).add e3).add h3.port_q).add e5).add h5.port_p).of_eq
        (by linear_combination hK3)
    | i1 i =>
      rw [flow]
      simp (disch := (intro u; cases u <;> simp [emb2, emb3, emb4, emb5])) only
        [flowAt_emap_of_ne]
      exact ((F1 (v := .inn i) (w := .inn (.i1 i)) rfl).add (h1.harm i)).of_eq (by ring)
    | i2 i =>
      rw [flow]
      simp (disch := (intro u; cases u <;> simp [emb1, emb3, emb4, emb5])) only
        [flowAt_emap_of_ne]
      exact ((F2 (v := .inn i) (w := .inn (.i2 i)) rfl).add (h2.harm i)).of_eq (by ring)
    | i3 i =>
      rw [flow]
      simp (disch := (intro u; cases u <;> simp [emb1, emb2, emb4, emb5])) only
        [flowAt_emap_of_ne]
      exact ((F3 (v := .inn i) (w := .inn (.i3 i)) rfl).add (h3.harm i)).of_eq (by ring)
    | i4 i =>
      rw [flow]
      simp (disch := (intro u; cases u <;> simp [emb1, emb2, emb3, emb5])) only
        [flowAt_emap_of_ne]
      exact ((F4 (v := .inn i) (w := .inn (.i4 i)) rfl).add (h4.harm i)).of_eq (by ring)
    | i5 i =>
      rw [flow]
      simp (disch := (intro u; cases u <;> simp [emb1, emb2, emb3, emb4])) only
        [flowAt_emap_of_ne]
      exact ((F5 (v := .inn i) (w := .inn (.i5 i)) rfl).add (h5.harm i)).of_eq (by ring)
  · simp only [pieceE, proper_append]
    exact ⟨⟨⟨⟨h1.proper.emap r1, h2.proper.emap r2⟩, h3.proper.emap r3⟩, h4.proper.emap r4⟩,
      h5.proper.emap r5⟩
  · rw [flow]
    simp (disch := (intro u; cases u <;> simp [emb3, emb4, emb5])) only [flowAt_emap_of_ne]
    have e1 := F1 (v := .p) (w := .p) rfl
    have e2 := F2 (v := .p) (w := .p) rfl
    exact (((e1.add h1.port_p).add e2).add h2.port_p).of_eq (by linear_combination -hK1)
  · rw [flow]
    simp (disch := (intro u; cases u <;> simp [emb1, emb2, emb3])) only [flowAt_emap_of_ne]
    have e4 := F4 (v := .q) (w := .q) rfl
    have e5 := F5 (v := .q) (w := .q) rfl
    exact (((e4.add h4.port_q).add e5).add h5.port_q).of_eq
      (by linear_combination hK1 - hK2 - hK3)
  · exact isInt_zero.of_eq (by simp only [c, pieceColour]; ring)

theorem piece_simple {E1 : List (TV I1 × TV I1)} {E2 : List (TV I2 × TV I2)}
    {E3 : List (TV I3 × TV I3)} {E4 : List (TV I4 × TV I4)} {E5 : List (TV I5 × TV I5)}
    (h1 : Simple E1) (h2 : Simple E2) (h3 : Simple E3) (h4 : Simple E4) (h5 : Simple E5) :
    Simple (pieceE E1 E2 E3 E4 E5) := by
  have i1 := emb1_injective (I1 := I1) (I2 := I2) (I3 := I3) (I4 := I4) (I5 := I5)
  have i2 := emb2_injective (I1 := I1) (I2 := I2) (I3 := I3) (I4 := I4) (I5 := I5)
  have i3 := emb3_injective (I1 := I1) (I2 := I2) (I3 := I3) (I4 := I4) (I5 := I5)
  have i4 := emb4_injective (I1 := I1) (I2 := I2) (I3 := I3) (I4 := I4) (I5 := I5)
  have x12 := not_sameEdge_emap (g₂ := emb2) (E₂ := E2) (w := .p) i1
    (by intro u v h; cases u <;> cases v <;> simp [emb1, emb2] at h ⊢) h1.1
  have x13 := not_sameEdge_emap (g₂ := emb3) (E₂ := E3) (w := .inn .a) i1
    (by intro u v h; cases u <;> cases v <;> simp [emb1, emb3] at h ⊢) h1.1
  have x14 := not_sameEdge_emap (g₂ := emb4) (E₂ := E4) (w := .inn .a) i1
    (by intro u v h; cases u <;> cases v <;> simp [emb1, emb4] at h ⊢) h1.1
  have x15 := not_sameEdge_emap (g₂ := emb5) (E₂ := E5) (w := .p) i1
    (by intro u v h; cases u <;> cases v <;> simp [emb1, emb5] at h ⊢) h1.1
  have x23 := not_sameEdge_emap (g₂ := emb3) (E₂ := E3) (w := .inn .b) i2
    (by intro u v h; cases u <;> cases v <;> simp [emb2, emb3] at h ⊢) h2.1
  have x24 := not_sameEdge_emap (g₂ := emb4) (E₂ := E4) (w := .p) i2
    (by intro u v h; cases u <;> cases v <;> simp [emb2, emb4] at h ⊢) h2.1
  have x25 := not_sameEdge_emap (g₂ := emb5) (E₂ := E5) (w := .inn .b) i2
    (by intro u v h; cases u <;> cases v <;> simp [emb2, emb5] at h ⊢) h2.1
  have x34 := not_sameEdge_emap (g₂ := emb4) (E₂ := E4) (w := .inn .a) i3
    (by intro u v h; cases u <;> cases v <;> simp [emb3, emb4] at h ⊢) h3.1
  have x35 := not_sameEdge_emap (g₂ := emb5) (E₂ := E5) (w := .inn .b) i3
    (by intro u v h; cases u <;> cases v <;> simp [emb3, emb5] at h ⊢) h3.1
  have x45 := not_sameEdge_emap (g₂ := emb5) (E₂ := E5) (w := .q) i4
    (by intro u v h; cases u <;> cases v <;> simp [emb4, emb5] at h ⊢) h4.1
  refine simple_append (simple_append (simple_append (simple_append (simple_emap i1 h1)
    (simple_emap i2 h2) x12) (simple_emap i3 h3) (not_sameEdge_append_left x13 x23))
    (simple_emap i4 h4) (not_sameEdge_append_left (not_sameEdge_append_left x14 x24) x34))
    (simple_emap emb5_injective h5)
    (not_sameEdge_append_left (not_sameEdge_append_left (not_sameEdge_append_left x15 x25) x35)
      x45)

theorem piece_pieceDeg {E1 : List (TV I1 × TV I1)} {E2 : List (TV I2 × TV I2)}
    {E3 : List (TV I3 × TV I3)} {E4 : List (TV I4 × TV I4)} {E5 : List (TV I5 × TV I5)}
    (h1 : ChainDeg E1) (h2 : ChainDeg E2) (h3 : ChainDeg E3) (h4 : ChainDeg E4)
    (h5 : ChainDeg E5) : PieceDeg (pieceE E1 E2 E3 E4 E5) := by
  have D1 := degAt_emap' (emb1_injective (I2 := I2) (I3 := I3) (I4 := I4) (I5 := I5)) E1
  have D2 := degAt_emap' (emb2_injective (I1 := I1) (I3 := I3) (I4 := I4) (I5 := I5)) E2
  have D3 := degAt_emap' (emb3_injective (I1 := I1) (I2 := I2) (I4 := I4) (I5 := I5)) E3
  have D4 := degAt_emap' (emb4_injective (I1 := I1) (I2 := I2) (I3 := I3) (I5 := I5)) E4
  have D5 := degAt_emap' (emb5_injective (I1 := I1) (I2 := I2) (I3 := I3) (I4 := I4)) E5
  refine ⟨?_, ?_, ?_⟩
  · simp (disch := (intro u; cases u <;> simp [emb3, emb4, emb5])) only
      [pieceE, degAt_append, degAt_emap_of_ne]
    rw [D1 .p .p rfl, D2 .p .p rfl, h1.deg_p, h2.deg_p]
  · simp (disch := (intro u; cases u <;> simp [emb1, emb2, emb3])) only
      [pieceE, degAt_append, degAt_emap_of_ne]
    rw [D4 .q .q rfl, D5 .q .q rfl, h4.deg_q, h5.deg_q]
  · intro i
    cases i with
    | a =>
      simp (disch := (intro u; cases u <;> simp [emb2, emb5])) only
        [pieceE, degAt_append, degAt_emap_of_ne]
      rw [D1 .q (.inn .a) rfl, D3 .p (.inn .a) rfl, D4 .p (.inn .a) rfl, h1.deg_q, h3.deg_p, h4.deg_p]
    | b =>
      simp (disch := (intro u; cases u <;> simp [emb1, emb4])) only
        [pieceE, degAt_append, degAt_emap_of_ne]
      rw [D2 .q (.inn .b) rfl, D3 .q (.inn .b) rfl, D5 .p (.inn .b) rfl, h2.deg_q, h3.deg_q, h5.deg_p]
    | i1 i =>
      simp (disch := (intro u; cases u <;> simp [emb2, emb3, emb4, emb5])) only
        [pieceE, degAt_append, degAt_emap_of_ne]
      rw [D1 (.inn i) (.inn (.i1 i)) rfl, h1.deg_inn]
    | i2 i =>
      simp (disch := (intro u; cases u <;> simp [emb1, emb3, emb4, emb5])) only
        [pieceE, degAt_append, degAt_emap_of_ne]
      rw [D2 (.inn i) (.inn (.i2 i)) rfl, h2.deg_inn]
    | i3 i =>
      simp (disch := (intro u; cases u <;> simp [emb1, emb2, emb4, emb5])) only
        [pieceE, degAt_append, degAt_emap_of_ne]
      rw [D3 (.inn i) (.inn (.i3 i)) rfl, h3.deg_inn]
    | i4 i =>
      simp (disch := (intro u; cases u <;> simp [emb1, emb2, emb3, emb5])) only
        [pieceE, degAt_append, degAt_emap_of_ne]
      rw [D4 (.inn i) (.inn (.i4 i)) rfl, h4.deg_inn]
    | i5 i =>
      simp (disch := (intro u; cases u <;> simp [emb1, emb2, emb3, emb4])) only
        [pieceE, degAt_append, degAt_emap_of_ne]
      rw [D5 (.inn i) (.inn (.i5 i)) rfl, h5.deg_inn]

end piece

/-! ### `K_4` with its six edges replaced by networks (Theorem 9.37) -/

/-- Vertices of `K_4` on `u_1, …, u_4` with each edge `u_i u_j` replaced by a network: the four
branch vertices and the inner vertices of the six networks `N_12, N_13, N_14, N_34, N_32, N_42`
(`N_ij` runs from `u_i` to `u_j`). -/
inductive K4V (I12 I13 I14 I34 I32 I42 : Type) : Type where
  | u1 : K4V I12 I13 I14 I34 I32 I42
  | u2 : K4V I12 I13 I14 I34 I32 I42
  | u3 : K4V I12 I13 I14 I34 I32 I42
  | u4 : K4V I12 I13 I14 I34 I32 I42
  | i12 : I12 → K4V I12 I13 I14 I34 I32 I42
  | i13 : I13 → K4V I12 I13 I14 I34 I32 I42
  | i14 : I14 → K4V I12 I13 I14 I34 I32 I42
  | i34 : I34 → K4V I12 I13 I14 I34 I32 I42
  | i32 : I32 → K4V I12 I13 I14 I34 I32 I42
  | i42 : I42 → K4V I12 I13 I14 I34 I32 I42

section k4

variable {I12 I13 I14 I34 I32 I42 : Type}

/-- `N_12` from `u_1` to `u_2`. -/
def g12 : TV I12 → K4V I12 I13 I14 I34 I32 I42
  | .p => .u1
  | .q => .u2
  | .inn i => .i12 i

/-- `N_13` from `u_1` to `u_3`. -/
def g13 : TV I13 → K4V I12 I13 I14 I34 I32 I42
  | .p => .u1
  | .q => .u3
  | .inn i => .i13 i

/-- `N_14` from `u_1` to `u_4`. -/
def g14 : TV I14 → K4V I12 I13 I14 I34 I32 I42
  | .p => .u1
  | .q => .u4
  | .inn i => .i14 i

/-- `N_34` from `u_3` to `u_4`. -/
def g34 : TV I34 → K4V I12 I13 I14 I34 I32 I42
  | .p => .u3
  | .q => .u4
  | .inn i => .i34 i

/-- `N_32` from `u_3` to `u_2`. -/
def g32 : TV I32 → K4V I12 I13 I14 I34 I32 I42
  | .p => .u3
  | .q => .u2
  | .inn i => .i32 i

/-- `N_42` from `u_4` to `u_2`. -/
def g42 : TV I42 → K4V I12 I13 I14 I34 I32 I42
  | .p => .u4
  | .q => .u2
  | .inn i => .i42 i

/-- `K_4` on `u_1, …, u_4` with the edge `u_i u_j` replaced by the network `E_ij` (from `u_i` to
`u_j`), glued at the branch vertices. -/
def k4E (E12 : List (TV I12 × TV I12)) (E13 : List (TV I13 × TV I13))
    (E14 : List (TV I14 × TV I14)) (E34 : List (TV I34 × TV I34))
    (E32 : List (TV I32 × TV I32)) (E42 : List (TV I42 × TV I42)) :
    List (K4V I12 I13 I14 I34 I32 I42 × K4V I12 I13 I14 I34 I32 I42) :=
  emap g12 E12 ++ emap g13 E13 ++ emap g14 E14 ++ emap g34 E34 ++ emap g32 E32 ++ emap g42 E42

/-- The piece `S_0 = K(N_13, N_14, N_34, N_32, N_42)` inside `K_4` (`x = u_1`, `a = u_3`,
`b = u_4`, `y = u_2`). -/
def hS : TV (PInner I13 I14 I34 I32 I42) → K4V I12 I13 I14 I34 I32 I42
  | .p => .u1
  | .q => .u2
  | .inn .a => .u3
  | .inn .b => .u4
  | .inn (.i1 i) => .i13 i
  | .inn (.i2 i) => .i14 i
  | .inn (.i3 i) => .i34 i
  | .inn (.i4 i) => .i32 i
  | .inn (.i5 i) => .i42 i

theorem g12_injective : Injective (g12 : TV I12 → K4V I12 I13 I14 I34 I32 I42) := by
  intro u v h; cases u <;> cases v <;> simp_all [g12]

theorem g13_injective : Injective (g13 : TV I13 → K4V I12 I13 I14 I34 I32 I42) := by
  intro u v h; cases u <;> cases v <;> simp_all [g13]

theorem g14_injective : Injective (g14 : TV I14 → K4V I12 I13 I14 I34 I32 I42) := by
  intro u v h; cases u <;> cases v <;> simp_all [g14]

theorem g34_injective : Injective (g34 : TV I34 → K4V I12 I13 I14 I34 I32 I42) := by
  intro u v h; cases u <;> cases v <;> simp_all [g34]

theorem g32_injective : Injective (g32 : TV I32 → K4V I12 I13 I14 I34 I32 I42) := by
  intro u v h; cases u <;> cases v <;> simp_all [g32]

theorem g42_injective : Injective (g42 : TV I42 → K4V I12 I13 I14 I34 I32 I42) := by
  intro u v h; cases u <;> cases v <;> simp_all [g42]

theorem hS_injective : Injective (hS : TV (PInner I13 I14 I34 I32 I42) → K4V I12 I13 I14 I34 I32 I42) := by
  intro u v h
  rcases u with _ | _ | (_ | _ | _ | _ | _ | _ | _) <;>
    rcases v with _ | _ | (_ | _ | _ | _ | _ | _ | _) <;> simp_all [hS]

/-- `K_4` with root chains is `N_12` glued to the piece `S_0` at `u_1` and `u_2`. -/
theorem k4E_eq (E12 : List (TV I12 × TV I12)) (E13 : List (TV I13 × TV I13))
    (E14 : List (TV I14 × TV I14)) (E34 : List (TV I34 × TV I34))
    (E32 : List (TV I32 × TV I32)) (E42 : List (TV I42 × TV I42)) :
    k4E E12 E13 E14 E34 E32 E42 = emap g12 E12 ++ emap hS (pieceE E13 E14 E34 E32 E42) := by
  have e1 : (hS ∘ emb1 : TV I13 → K4V I12 I13 I14 I34 I32 I42) = g13 := by
    funext u; cases u <;> rfl
  have e2 : (hS ∘ emb2 : TV I14 → K4V I12 I13 I14 I34 I32 I42) = g14 := by
    funext u; cases u <;> rfl
  have e3 : (hS ∘ emb3 : TV I34 → K4V I12 I13 I14 I34 I32 I42) = g34 := by
    funext u; cases u <;> rfl
  have e4 : (hS ∘ emb4 : TV I32 → K4V I12 I13 I14 I34 I32 I42) = g32 := by
    funext u; cases u <;> rfl
  have e5 : (hS ∘ emb5 : TV I42 → K4V I12 I13 I14 I34 I32 I42) = g42 := by
    funext u; cases u <;> rfl
  simp only [k4E, pieceE, emap_append, emap_emap, e1, e2, e3, e4, e5, List.append_assoc]

/-- The glued colouring of `K_4` with root chains: `c_S` on `S_0`, and `c_0`, translated to agree
with `c_S` at `u_1`, on the inner vertices of `N_12`. -/
def k4Colour (c0 : TV I12 → K) (cS : TV (PInner I13 I14 I34 I32 I42) → K) :
    K4V I12 I13 I14 I34 I32 I42 → K
  | .u1 => cS .p
  | .u2 => cS .q
  | .u3 => cS (.inn .a)
  | .u4 => cS (.inn .b)
  | .i12 i => c0 (.inn i) + (cS .p - c0 .p)
  | .i13 i => cS (.inn (.i1 i))
  | .i14 i => cS (.inn (.i2 i))
  | .i34 i => cS (.inn (.i3 i))
  | .i32 i => cS (.inn (.i4 i))
  | .i42 i => cS (.inn (.i5 i))

/-- **Gluing step of Theorem 9.37** (the gluing law, Lemma 3.13 of the paper, at `{u_1, u_2}`).  If
`N_12` has a colouring for `(U_0, J)` and `S_0` one for `(U_S, t)` with `t + J ≡ 0` and
`U_S ≡ U_0` (mod 1), then the glued colouring of `K_4` with root chains is harmonic at every
vertex and proper on every edge. -/
theorem k4_phc {E12 : List (TV I12 × TV I12)} {E13 : List (TV I13 × TV I13)}
    {E14 : List (TV I14 × TV I14)} {E34 : List (TV I34 × TV I34)}
    {E32 : List (TV I32 × TV I32)} {E42 : List (TV I42 × TV I42)}
    {c0 : TV I12 → K} {cS : TV (PInner I13 I14 I34 I32 I42) → K} {U0 US J t : K}
    (h0 : IsCol E12 c0 U0 J) (hS' : IsCol (pieceE E13 E14 E34 E32 E42) cS US t)
    (hu : IsInt (t + J)) (hU : IsInt (US - U0)) :
    (∀ v, IsInt (flowAt (k4Colour c0 cS) (k4E E12 E13 E14 E34 E32 E42) v)) ∧
      Proper (k4Colour c0 cS) (k4E E12 E13 E14 E34 E32 E42) := by
  classical
  set c := k4Colour c0 cS
  rw [k4E_eq]
  have r0 : ∀ u, IsInt (c (g12 u) - c0 u - (cS .p - c0 .p)) := by
    intro u; cases u
    · exact isInt_zero.of_eq (by simp only [c, k4Colour, g12]; ring)
    · exact ((h0.drop.sub hS'.drop).sub hU).of_eq (by simp only [c, k4Colour, g12]; ring)
    · exact isInt_zero.of_eq (by simp only [c, k4Colour, g12]; ring)
  have rS : ∀ u, IsInt (c (hS u) - cS u - 0) := by
    intro u
    rcases u with _ | _ | (_ | _ | _ | _ | _ | _ | _) <;>
      exact isInt_zero.of_eq (by simp only [c, k4Colour, hS]; ring)
  have F0 := isInt_flowAt_emap' g12_injective r0 E12
  have FS := isInt_flowAt_emap' hS_injective rS (pieceE E13 E14 E34 E32 E42)
  refine ⟨fun v => ?_, ?_⟩
  · rw [flowAt_append]
    cases v with
    | u1 =>
      have e0 := F0 (v := .p) (w := .u1) rfl
      have eS := FS (v := .p) (w := .u1) rfl
      exact ((((e0.add h0.port_p).add eS).add hS'.port_p).add hu).of_eq (by ring)
    | u2 =>
      have e0 := F0 (v := .q) (w := .u2) rfl
      have eS := FS (v := .q) (w := .u2) rfl
      exact ((((e0.add h0.port_q).add eS).add hS'.port_q).sub hu).of_eq (by ring)
    | u3 =>
      rw [flowAt_emap_of_ne c (g := g12) (by intro u; cases u <;> simp [g12])]
      exact ((FS (v := .inn .a) (w := .u3) rfl).add (hS'.harm .a)).of_eq (by ring)
    | u4 =>
      rw [flowAt_emap_of_ne c (g := g12) (by intro u; cases u <;> simp [g12])]
      exact ((FS (v := .inn .b) (w := .u4) rfl).add (hS'.harm .b)).of_eq (by ring)
    | i12 i =>
      rw [flowAt_emap_of_ne c (g := hS) (by
        intro u; rcases u with _ | _ | (_ | _ | _ | _ | _ | _ | _) <;> simp [hS])]
      exact ((F0 (v := .inn i) (w := .i12 i) rfl).add (h0.harm i)).of_eq (by ring)
    | i13 i =>
      rw [flowAt_emap_of_ne c (g := g12) (by intro u; cases u <;> simp [g12])]
      exact ((FS (v := .inn (.i1 i)) (w := .i13 i) rfl).add (hS'.harm _)).of_eq (by ring)
    | i14 i =>
      rw [flowAt_emap_of_ne c (g := g12) (by intro u; cases u <;> simp [g12])]
      exact ((FS (v := .inn (.i2 i)) (w := .i14 i) rfl).add (hS'.harm _)).of_eq (by ring)
    | i34 i =>
      rw [flowAt_emap_of_ne c (g := g12) (by intro u; cases u <;> simp [g12])]
      exact ((FS (v := .inn (.i3 i)) (w := .i34 i) rfl).add (hS'.harm _)).of_eq (by ring)
    | i32 i =>
      rw [flowAt_emap_of_ne c (g := g12) (by intro u; cases u <;> simp [g12])]
      exact ((FS (v := .inn (.i4 i)) (w := .i32 i) rfl).add (hS'.harm _)).of_eq (by ring)
    | i42 i =>
      rw [flowAt_emap_of_ne c (g := g12) (by intro u; cases u <;> simp [g12])]
      exact ((FS (v := .inn (.i5 i)) (w := .i42 i) rfl).add (hS'.harm _)).of_eq (by ring)
  · rw [proper_append]
    exact ⟨h0.proper.emap r0, hS'.proper.emap rS⟩

/-- `K_4` with root chains whose chains have the chain degree pattern is `3`-regular. -/
theorem k4_cubic {E12 : List (TV I12 × TV I12)} {E13 : List (TV I13 × TV I13)}
    {E14 : List (TV I14 × TV I14)} {E34 : List (TV I34 × TV I34)}
    {E32 : List (TV I32 × TV I32)} {E42 : List (TV I42 × TV I42)}
    (h12 : ChainDeg E12) (hS' : PieceDeg (pieceE E13 E14 E34 E32 E42)) :
    ∀ v, degAt (k4E E12 E13 E14 E34 E32 E42) v = 3 := by
  have D0 := degAt_emap' (g12_injective (I13 := I13) (I14 := I14) (I34 := I34) (I32 := I32)
    (I42 := I42)) E12
  have DS := degAt_emap' (hS_injective (I12 := I12)) (pieceE E13 E14 E34 E32 E42)
  intro v
  rw [k4E_eq, degAt_append]
  cases v with
  | u1 => rw [D0 .p .u1 rfl, DS .p .u1 rfl, h12.deg_p, hS'.deg_p]
  | u2 => rw [D0 .q .u2 rfl, DS .q .u2 rfl, h12.deg_q, hS'.deg_q]
  | u3 =>
    rw [degAt_emap_of_ne (g := g12) (by intro u; cases u <;> simp [g12]),
      DS (.inn .a) .u3 rfl, hS'.deg_inn]
  | u4 =>
    rw [degAt_emap_of_ne (g := g12) (by intro u; cases u <;> simp [g12]),
      DS (.inn .b) .u4 rfl, hS'.deg_inn]
  | i12 i =>
    rw [degAt_emap_of_ne (g := hS) (by
      intro u; rcases u with _ | _ | (_ | _ | _ | _ | _ | _ | _) <;> simp [hS]),
      D0 (.inn i) (.i12 i) rfl, h12.deg_inn]
  | i13 i =>
    rw [degAt_emap_of_ne (g := g12) (by intro u; cases u <;> simp [g12]),
      DS (.inn (.i1 i)) (.i13 i) rfl, hS'.deg_inn]
  | i14 i =>
    rw [degAt_emap_of_ne (g := g12) (by intro u; cases u <;> simp [g12]),
      DS (.inn (.i2 i)) (.i14 i) rfl, hS'.deg_inn]
  | i34 i =>
    rw [degAt_emap_of_ne (g := g12) (by intro u; cases u <;> simp [g12]),
      DS (.inn (.i3 i)) (.i34 i) rfl, hS'.deg_inn]
  | i32 i =>
    rw [degAt_emap_of_ne (g := g12) (by intro u; cases u <;> simp [g12]),
      DS (.inn (.i4 i)) (.i32 i) rfl, hS'.deg_inn]
  | i42 i =>
    rw [degAt_emap_of_ne (g := g12) (by intro u; cases u <;> simp [g12]),
      DS (.inn (.i5 i)) (.i42 i) rfl, hS'.deg_inn]

/-- `K_4` with simple root networks is simple. -/
theorem k4_simple {E12 : List (TV I12 × TV I12)} {E13 : List (TV I13 × TV I13)}
    {E14 : List (TV I14 × TV I14)} {E34 : List (TV I34 × TV I34)}
    {E32 : List (TV I32 × TV I32)} {E42 : List (TV I42 × TV I42)}
    (h12 : Simple E12) (h13 : Simple E13) (h14 : Simple E14) (h34 : Simple E34)
    (h32 : Simple E32) (h42 : Simple E42) : Simple (k4E E12 E13 E14 E34 E32 E42) := by
  have i12 := g12_injective (I12 := I12) (I13 := I13) (I14 := I14) (I34 := I34) (I32 := I32)
    (I42 := I42)
  have i13 := g13_injective (I12 := I12) (I13 := I13) (I14 := I14) (I34 := I34) (I32 := I32)
    (I42 := I42)
  have i14 := g14_injective (I12 := I12) (I13 := I13) (I14 := I14) (I34 := I34) (I32 := I32)
    (I42 := I42)
  have i34 := g34_injective (I12 := I12) (I13 := I13) (I14 := I14) (I34 := I34) (I32 := I32)
    (I42 := I42)
  have i32 := g32_injective (I12 := I12) (I13 := I13) (I14 := I14) (I34 := I34) (I32 := I32)
    (I42 := I42)
  have x1 := not_sameEdge_emap (g₂ := g13) (E₂ := E13) (w := .u1) i12
    (by intro u v h; cases u <;> cases v <;> simp [g12, g13] at h ⊢) h12.1
  have x2 := not_sameEdge_emap (g₂ := g14) (E₂ := E14) (w := .u1) i12
    (by intro u v h; cases u <;> cases v <;> simp [g12, g14] at h ⊢) h12.1
  have x3 := not_sameEdge_emap (g₂ := g34) (E₂ := E34) (w := .u1) i12
    (by intro u v h; cases u <;> cases v <;> simp [g12, g34] at h ⊢) h12.1
  have x4 := not_sameEdge_emap (g₂ := g32) (E₂ := E32) (w := .u2) i12
    (by intro u v h; cases u <;> cases v <;> simp [g12, g32] at h ⊢) h12.1
  have x5 := not_sameEdge_emap (g₂ := g42) (E₂ := E42) (w := .u2) i12
    (by intro u v h; cases u <;> cases v <;> simp [g12, g42] at h ⊢) h12.1
  have y2 := not_sameEdge_emap (g₂ := g14) (E₂ := E14) (w := .u1) i13
    (by intro u v h; cases u <;> cases v <;> simp [g13, g14] at h ⊢) h13.1
  have y3 := not_sameEdge_emap (g₂ := g34) (E₂ := E34) (w := .u3) i13
    (by intro u v h; cases u <;> cases v <;> simp [g13, g34] at h ⊢) h13.1
  have y4 := not_sameEdge_emap (g₂ := g32) (E₂ := E32) (w := .u3) i13
    (by intro u v h; cases u <;> cases v <;> simp [g13, g32] at h ⊢) h13.1
  have y5 := not_sameEdge_emap (g₂ := g42) (E₂ := E42) (w := .u1) i13
    (by intro u v h; cases u <;> cases v <;> simp [g13, g42] at h ⊢) h13.1
  have z3 := not_sameEdge_emap (g₂ := g34) (E₂ := E34) (w := .u4) i14
    (by intro u v h; cases u <;> cases v <;> simp [g14, g34] at h ⊢) h14.1
  have z4 := not_sameEdge_emap (g₂ := g32) (E₂ := E32) (w := .u1) i14
    (by intro u v h; cases u <;> cases v <;> simp [g14, g32] at h ⊢) h14.1
  have z5 := not_sameEdge_emap (g₂ := g42) (E₂ := E42) (w := .u4) i14
    (by intro u v h; cases u <;> cases v <;> simp [g14, g42] at h ⊢) h14.1
  have w4 := not_sameEdge_emap (g₂ := g32) (E₂ := E32) (w := .u3) i34
    (by intro u v h; cases u <;> cases v <;> simp [g34, g32] at h ⊢) h34.1
  have w5 := not_sameEdge_emap (g₂ := g42) (E₂ := E42) (w := .u4) i34
    (by intro u v h; cases u <;> cases v <;> simp [g34, g42] at h ⊢) h34.1
  have v5 := not_sameEdge_emap (g₂ := g42) (E₂ := E42) (w := .u2) i32
    (by intro u v h; cases u <;> cases v <;> simp [g32, g42] at h ⊢) h32.1
  refine simple_append (simple_append (simple_append (simple_append (simple_append
    (simple_emap i12 h12) (simple_emap i13 h13) x1) (simple_emap i14 h14)
    (not_sameEdge_append_left x2 y2)) (simple_emap i34 h34)
    (not_sameEdge_append_left (not_sameEdge_append_left x3 y3) z3)) (simple_emap i32 h32)
    (not_sameEdge_append_left (not_sameEdge_append_left (not_sameEdge_append_left x4 y4) z4) w4))
    (simple_emap g42_injective h42)
    (not_sameEdge_append_left (not_sameEdge_append_left (not_sameEdge_append_left
      (not_sameEdge_append_left x5 y5) z5) w5) v5)

end k4

end Graph

end Wheatstone
