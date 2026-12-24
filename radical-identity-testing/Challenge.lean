module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Radical identity testing modulo random primes

This independent Challenge imports only Mathlib. The seven statements below
concern the algebraic detection bound and its quantitative application to the basic sampler
in Filip Majchrzak's *Radical identity testing is in coRP*, v1.6.0,
https://doi.org/10.5281/zenodo.25557363.

The CRT character estimate is unconditional. The prime count and the specialization of
the density hypothesis use an explicit analytic premise, ProgressionEstimate. No GRH
assumption is needed. The numerical error inequality assumes a bound on one trial.
The normalization algorithm, a full probability model and the running time are outside
this formalization, so the complexity-class claim itself is outside its scope.
-/

@[expose] public section

namespace Rit

/-- Division-free integer arithmetic circuits with `n` inputs, as expression trees: integer
constants, inputs indexed by `Fin n`, and the gates `add`, `sub`, `mul`.
(A circuit with shared gates evaluates to the same value as its unfolded tree.) -/
inductive Circuit (n : ℕ) : Type where
  | const : ℤ → Circuit n
  | input : Fin n → Circuit n
  | add : Circuit n → Circuit n → Circuit n
  | sub : Circuit n → Circuit n → Circuit n
  | mul : Circuit n → Circuit n → Circuit n

namespace Circuit

variable {n : ℕ}

/-- Evaluation of a circuit in a commutative ring at the input vector `v` (constants are mapped
by the canonical ring homomorphism `ℤ → S`). -/
def eval {S : Type*} [CommRing S] (v : Fin n → S) : Circuit n → S
  | const c => (c : S)
  | input i => v i
  | add C₁ C₂ => eval v C₁ + eval v C₂
  | sub C₁ C₂ => eval v C₁ - eval v C₂
  | mul C₁ C₂ => eval v C₁ * eval v C₂

end Circuit

/-- Number of nodes of a circuit (expression tree). -/
def Circuit.size {n : ℕ} : Circuit n → ℕ
  | .const _ => 1
  | .input _ => 1
  | .add C₁ C₂ => Circuit.size C₁ + Circuit.size C₂ + 1
  | .sub C₁ C₂ => Circuit.size C₁ + Circuit.size C₂ + 1
  | .mul C₁ C₂ => Circuit.size C₁ + Circuit.size C₂ + 1

/-- Largest absolute value of a constant of the circuit (`0` if there is none). -/
def Circuit.maxConst {n : ℕ} : Circuit n → ℕ
  | .const c => c.natAbs
  | .input _ => 0
  | .add C₁ C₂ => max (Circuit.maxConst C₁) (Circuit.maxConst C₂)
  | .sub C₁ C₂ => max (Circuit.maxConst C₁) (Circuit.maxConst C₂)
  | .mul C₁ C₂ => max (Circuit.maxConst C₁) (Circuit.maxConst C₂)

/-- The nonnegative real `D`-th root `x ^ (1/D)` of a natural number `x` (real power). -/
noncomputable def realRoot (D : ℕ) (x : ℕ) : ℝ := (x : ℝ) ^ ((D : ℝ)⁻¹)

section

variable (m D : ℕ) (b : Fin m → ℕ)

/-- Coherent realization of the original inputs from a family `z` of roots of the bases:
input `i` is `c_i * ∏_j z_j ^ (r i j)`. -/
def coherentInput {S : Type*} [CommRing S] {n : ℕ} (c : Fin n → ℤ) (r : Fin n → Fin m → ℕ)
    (z : Fin m → S) : Fin n → S :=
  fun i => (c i : S) * ∏ j, z j ^ r i j

variable {m D b}

/-- Data of a coherent presentation of the original inputs `a_i ^ (1/d_i)` over the basis `b`
with common root degree `D`: for every `i`, `d_i > 0` and either `a_i = 0` and `c_i = 0`, or
`c_i = 1`, `a_i = ∏_j b_j ^ (e i j)` and `d_i * r i j = D * e i j` for all `j`. -/
def IsCoherentPresentation {n : ℕ} (a d : Fin n → ℕ) (c : Fin n → ℤ) (e r : Fin n → Fin m → ℕ) :
    Prop :=
  ∀ i, 0 < d i ∧ ((a i = 0 ∧ c i = 0) ∨
    (c i = 1 ∧ a i = ∏ j, b j ^ e i j ∧ ∀ j, d i * r i j = D * e i j))

end

/-- **Besicovitch's theorem for primes** (as a proposition): for every finite set `P` of primes
and every `D ≥ 1`, the `D ^ |P|` real numbers `∏_{q ∈ P} q ^ (e_q / D)`, `0 ≤ e_q < D`, are
linearly independent over `ℚ`. -/
def BesicovitchPrimes : Prop :=
  ∀ (P : Finset ℕ) (D : ℕ), (∀ q ∈ P, q.Prime) → 0 < D →
    LinearIndependent ℚ (fun e : P → Fin D => ∏ q : P, realRoot D (q : ℕ) ^ (e q : ℕ))

/-- The `k`-th candidate `B' * k - 1` (truncated subtraction in `ℕ`). -/
def candidate (B' k : ℕ) : ℕ := B' * k - 1

/-- Admissible candidates: `p = B' * k - 1` is prime and `gcd (p - 1, D0) = 1`. -/
def Admissible (B' D0 k : ℕ) : Prop :=
  (candidate B' k).Prime ∧ Nat.Coprime (candidate B' k - 1) D0

/-- Decidability of admissibility (primality and coprimality of natural numbers). -/
instance (B' D0 : ℕ) : DecidablePred (Admissible B' D0) := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _))

/-- Number of admissible `k ∈ [1, K]`. -/
def admissibleCount (B' D0 K : ℕ) : ℕ :=
  ((Finset.Icc 1 K).filter (Admissible B' D0)).card

/-- **The density hypothesis (counting form).** At least `θ * K` of the candidates `k ∈ [1, K]`
are admissible. The sampler theorem below derives this premise from ProgressionEstimate. -/
def DensityHypothesis (B' D0 K : ℕ) (θ : ℝ) : Prop :=
  θ * K ≤ admissibleCount B' D0 K

/-- The progression modulus `B' = max (2 ^ s) 4 = 2 ^ (max s 2)`. -/
def progModulus (s : ℕ) : ℕ := 2 ^ max s 2

/-- The field with `p ^ 2` elements used by a trial (`GaloisField p 2`, for a prime `p`). -/
abbrev Fp2 (p : ℕ) (hp : p.Prime) : Type := @GaloisField p ⟨hp⟩ 2

end Rit

namespace RitPrimeDensity

/-- Primes up to and including x whose least nonnegative residues modulo q lie in classes. -/
def primesInClasses (q x : ℕ) (classes : Finset ℕ) : Finset ℕ :=
  (Finset.range (x + 1)).filter fun p => p.Prime ∧ p % q ∈ classes

/-- The sum of log p over primes up to x in a single residue class. -/
noncomputable def classWeight (q x a : ℕ) : ℝ :=
  ∑ p ∈ primesInClasses q x {a}, Real.log (p : ℝ)

/-- The sum of log p over the union of the specified classes. -/
noncomputable def totalWeight (q x : ℕ) (classes : Finset ℕ) : ℝ :=
  ∑ p ∈ primesInClasses q x classes, Real.log (p : ℝ)

/-- Uniform error shape in Thorner–Zaman, Corollary 1.4. -/
noncomputable def progressionError (d : ℝ) (q x : ℕ) : ℝ :=
  Real.exp (-d * (Real.log (x : ℝ) / Real.log (q : ℝ))) +
    Real.exp (-d * ((Real.log (x : ℝ)) ^ (3 / 5 : ℝ) /
      (Real.log (Real.log (x : ℝ))) ^ (1 / 5 : ℝ)))

/-- Residues of classes used by the algorithm, with the radical of D₀ as odd part. -/
def admissibleClasses (B N : ℕ) : Finset ℕ :=
  (Finset.range (B * N)).filter fun a =>
    a % B = B - 1 ∧ Nat.Coprime (a - 1) N ∧ Nat.Coprime a (B * N)

/-- Data allowed for a possible exceptional real zero close to 1 of a nonprincipal
quadratic Dirichlet character at modulus q. No existence of such a zero is asserted. -/
structure ExceptionalZero (q : ℕ) [NeZero q] where
  beta : ℝ
  character : DirichletCharacter ℂ q
  nonprincipal : character ≠ 1
  quadratic : character ^ 2 = 1
  zero : character.LFunction (beta : ℂ) = 0
  lt_one : beta < 1
  cutoff : 1 - 1 / (13 * Real.log (3 * (q : ℝ))) ≤ beta

/-- Relative main term in a reduced class, with an optional exceptional-zero correction. -/
noncomputable def mainTerm {q : ℕ} [NeZero q] (e : Option (ExceptionalZero q))
    (x a : ℕ) : ℝ :=
  match e with
  | none => 1
  | some z => 1 - (z.character (a : ZMod q)).re * ((x : ℝ) ^ (z.beta - 1) / z.beta)

/-- The integer-x specialization of the relative estimate in Thorner–Zaman,
    Corollary 1.4 and Remark 1.5, with the data for McCurley's exceptional zero.
    The same constants and the same exceptional data are used across all x and a. -/
def ProgressionEstimate : Prop :=
  ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
    ∀ q : ℕ, ∀ [NeZero q], 4 ≤ q →
      ∃ e : Option (ExceptionalZero q), ∀ x a : ℕ, q ^ 12 ≤ x → Nat.Coprime a q →
        |classWeight q x (a % q) - mainTerm e x a * ((x : ℝ) / q.totient)| ≤
          mainTerm e x a * ((x : ℝ) / q.totient) * (c * progressionError d q x)

/-- Required fraction of admissible indices for size s and prime cutoff x. -/
noncomputable def samplerDensity (s x : ℕ) : ℝ :=
  1 / (2 * ((s : ℝ) + 1) * Real.log (x : ℝ))

end RitPrimeDensity

namespace PalomarRit

open Rit

/-- **Besicovitch's theorem for primes, without hypotheses.** For distinct primes `q ∈ P` and
`D ≥ 1`, the products `∏_{q ∈ P} q ^ (e_q / D)` with `0 ≤ e_q < D` (positive real roots) are
linearly independent over `ℚ`. -/
theorem besicovitchPrimes : BesicovitchPrimes := by
  sorry

/-- **Roots in the field with `p ^ 2` elements.** Let `p` be prime with `2 ^ t ∣ p + 1` for some
`t ≥ 2`, let `D0` be odd with `gcd (p - 1, D0) = 1`, and let `s ≤ t`. Then every element `a` of
`ZMod p` has a `(2 ^ s * D0)`-th root in `GaloisField p 2`. (The zero element is included.) -/
theorem exists_root_galoisField (p : ℕ) [Fact p.Prime] (t : ℕ) (_ht : 2 ≤ t)
    (hpt : 2 ^ t ∣ p + 1) (D0 : ℕ) (hodd : Odd D0) (hcop : Nat.Coprime (p - 1) D0)
    (s : ℕ) (hst : s ≤ t) (a : ZMod p) :
    ∃ z : GaloisField p 2, z ^ (2 ^ s * D0) = algebraMap (ZMod p) (GaloisField p 2) a := by
  sorry

open Classical in
/-- **Assembled algebraic statement, with the density of admissible primes as the only
hypothesis that is not elementary data.**

Data: a basis `b_1, …, b_m` of integers `> 1`, pairwise coprime and not perfect powers
(`c ^ k = b_j` forces `k = 1`); a circuit `C` with `n` inputs; radicands `a_i` and root indices
`d_i`; a coherent presentation over `b` with root degree `D = 2 ^ s * D0`, `D0` odd; one size
parameter `σ ≥ 1` bounding `m`, and bounding by `2 ^ σ` the numbers `D`, `∏_j b_j`, every `a_i`,
`∏_i d_i`, every constant of `C` and the number of nodes of `C`; and `K`, `θ` with the density
hypothesis for the candidates `p_k = B' * k - 1`, `B' = 2 ^ (max s 2)`. Write `Λ = 3σ·4^σ` and
`α = C(a_1^(1/d_1), …, a_n^(1/d_n))` (real value, nonnegative real roots). Then:

1. if `α = 0`, then for every prime `p` and every family `w` of `D`-th roots of the `b_j` in
   `GaloisField p 2`, the circuit evaluated at the coherent inputs built from `w` is `0`;
2. for every admissible candidate `p_k`, such a root family exists in the field with `p_k ^ 2`
   elements;
3. if `α ≠ 0`, then for every choice `z` of root families at the admissible candidates, at least
   `θ K - Λ` of the `k ∈ [1, K]` are admissible and give a nonzero value, and at most
   `(1 - θ) K + Λ` of them do not (they are not admissible, or give the value `0`).

For arbitrary K and θ, this statement uses the finite counting hypothesis hdens.
The sampler specialization below provides this condition for its chosen K and θ from
the explicit progression estimate. The normalization data and size bounds are hypotheses. -/
theorem rit_main_density_only_size (s : ℕ) {D0 : ℕ} (hD0 : Odd D0) {m n : ℕ} (b : Fin m → ℕ)
    (hcop : Pairwise fun i j => Nat.Coprime (b i) (b j)) (hb : ∀ j, 1 < b j)
    (hnp : ∀ j, ∀ c k : ℕ, c ^ k = b j → k = 1)
    (C : Circuit n) (a d : Fin n → ℕ) (c : Fin n → ℤ) (e r : Fin n → Fin m → ℕ)
    (hpres : IsCoherentPresentation (D := 2 ^ s * D0) (b := b) a d c e r)
    (σ : ℕ) (hσ : 1 ≤ σ) (hm : m ≤ σ) (hδ : 2 ^ s * D0 ≤ 2 ^ σ) (hbase : ∏ j, b j ≤ 2 ^ σ)
    (hrad : ∀ i, a i ≤ 2 ^ σ) (hdeg : ∏ i, d i ≤ 2 ^ σ) (hconst : C.maxConst ≤ 2 ^ σ)
    (hsize : C.size ≤ 2 ^ σ)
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
        θ * K - ((3 * σ * 4 ^ σ : ℕ) : ℝ) ≤
          (((Finset.Icc 1 K).filter (fun k => ∃ hk : Admissible (progModulus s) D0 k,
            C.eval (coherentInput m c r (z k hk)) ≠ 0)).card : ℝ) ∧
        (((Finset.Icc 1 K).filter (fun k => ¬ ∃ hk : Admissible (progModulus s) D0 k,
            C.eval (coherentInput m c r (z k hk)) ≠ 0)).card : ℝ) ≤
          (1 - θ) * K + ((3 * σ * 4 ^ σ : ℕ) : ℝ)) := by
  sorry

open RitPrimeDensity

/-- The sum of a Dirichlet character over the admissible classes has norm at most
one third of their cardinality whenever a prime at least five divides its conductor. -/
theorem admissible_character_sum_norm_le {t N : ℕ} (ht : 2 ≤ t) (hN : Odd N)
    (hs : Squarefree N) [NeZero (2^t*N)]
    (χ : DirichletCharacter ℂ (2^t*N))
    (he : ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ χ.conductor) :
    ‖∑ a ∈ admissibleClasses (2^t) N, χ (a : ZMod (2^t*N))‖ ≤
      ((admissibleClasses (2^t) N).card : ℝ) / 3 := by
  sorry

/-- Given the explicit progression estimate, a single exponent works for all
allowed moduli and cutoffs, both for log-weight and for prime count. -/
theorem admissiblePrimeDensity_from_progressions (hTZ : ProgressionEstimate) :
    ∃ C : ℕ, 12 ≤ C ∧ ∀ t N x : ℕ, 2 ≤ t → Odd N → Squarefree N →
      (2^t*N)^C ≤ x →
      let q := 2^t*N
      let classes := admissibleClasses (2^t) N
      (classes.card : ℝ) / q.totient * x / 4 ≤ totalWeight q x classes ∧
        (classes.card : ℝ) / q.totient * x / (4 * Real.log (x : ℝ)) ≤
          (primesInClasses q x classes).card := by
  sorry

/-- At the sampling parameters for the radical degree 2^t D₀ and size s,
the progression estimate supplies the density premise of the algebraic theorem.
Here s plays the role of σ and t plays the role of s in that theorem. -/
theorem basicSampler_density_from_progressions (hTZ : ProgressionEstimate) :
    ∃ C : ℕ, 12 ≤ C ∧ ∀ s t D₀ : ℕ, Odd D₀ → 2^t*D₀ ≤ 2^s →
      let B := Rit.progModulus t
      let J := C*(s+2)
      let K := 2^J
      let x := B*K
      Rit.DensityHypothesis B D₀ K (samplerDensity s x) ∧
        0 < Real.log (x : ℝ) ∧ Real.log (x : ℝ) < (751/1000 : ℝ)*J := by
  sorry

/-- Numerical amplification bound. The count of detecting indices and the lower
bound on a single-trial probability ρ are explicit hypotheses. Interpreting the
power as failure after repeated trials requires independent trials. -/
theorem basicSampler_error_of_detection_count
    {s J x good : ℕ} (hJ : 12*(s+2) ≤ J)
    (hlog : 0 < Real.log (x : ℝ))
    (hlogJ : Real.log (x : ℝ) < (751/1000 : ℝ)*J)
    (hcount : samplerDensity s x * (2^J : ℕ) - ((3*s*4^s : ℕ) : ℝ) ≤ good)
    {ρ : ℝ} (hρ₁ : ρ ≤ 1) (htrial : (4/5 : ℝ) * (good / ((2^J : ℕ) : ℝ)) ≤ ρ) :
    (1-ρ) ^ (5*(s+1)*J) < 1 / 3 := by
  sorry

end PalomarRit
