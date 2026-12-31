module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Matrix.PosDef
set_option autoImplicit false

/-!
# Shared Definitions for `QLDPCEncodingBarriers`

Mirror of the exact definitions in `Challenge.lean` used across the modular
proof files of `QLDPCEncodingBarriers`.
-/
@[expose] public section
namespace QLDPCEncodingBarriers
open Matrix TensorProduct
noncomputable section

/-- Hamming weight of a vector over any type with zero and decidable equality. -/
def wt {K I : Type*} [Zero K] [DecidableEq K] [Fintype I] (v : I → K) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card

/-- Number of nonzero entries of a matrix. -/
def nnz {K α β : Type*} [Zero K] [DecidableEq K] [Fintype α] [Fintype β]
    (A : Matrix α β K) : ℕ :=
  (Finset.univ.filter fun p : α × β => A p.1 p.2 ≠ 0).card

/-- Hamming weight of row `i` of `A`. -/
def rowWt {K : Type*} [Zero K] [DecidableEq K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (i : Fin m) : ℕ := wt (A i)

/-- Hamming weight of column `j` of `A`. -/
def colWt {K : Type*} [Zero K] [DecidableEq K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (j : Fin n) : ℕ := wt (fun i => A i j)

/-- Extension by zero along an injection `e : Fin b ↪ Fin n`. -/
def extZero {b n : ℕ} (e : Fin b ↪ Fin n) (y : Fin b → ZMod 2) : Fin n → ZMod 2 :=
  Function.extend e y 0

/-- Weak `κ`-expansion up to scale `σ`: `κ * |x| ≤ |A x|` for all `0 < |x| ≤ σ`. -/
def WeaklyExpanding {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) (κ σ : ℝ) : Prop :=
  ∀ x : Fin n → ZMod 2, x ≠ 0 → (wt x : ℝ) ≤ σ → κ * (wt x : ℝ) ≤ (wt (A.mulVec x) : ℝ)

/-- Coordinate-projection matrix selecting coordinates indexed by `J : Fin r ↪ Fin n`. -/
def projMat {r n : ℕ} (J : Fin r ↪ Fin n) : Matrix (Fin r) (Fin n) (ZMod 2) :=
  Matrix.of fun i j => if j = J i then 1 else 0

/-- One parallel layer of pairwise wire-disjoint two-qubit gates on `Fin N`. -/
structure EntanglingLayer (N : ℕ) where
  /-- List of two-qubit gate wire pairs `(u, v)`. -/
  gates : List (Fin N × Fin N)
  /-- All endpoints across the layer are pairwise distinct (disjoint 2-qubit gates). -/
  nodup : (gates.flatMap fun p => [p.1, p.2]).Nodup

/-- Total two-qubit gate count `G₂(C)`. -/
def gateCount {N : ℕ} (C : List (EntanglingLayer N)) : ℕ :=
  (C.map (·.gates.length)).sum

/-- Apply one two-qubit gate to a causal light-cone set. -/
def stepGate {N : ℕ} (p : Fin N × Fin N) (S : Finset (Fin N)) : Finset (Fin N) :=
  if p.1 ∈ S ∨ p.2 ∈ S then insert p.1 (insert p.2 S) else S

/-- Forward causal light-cone after a single entangling layer. -/
def stepLayer {N : ℕ} (L : EntanglingLayer N) (S : Finset (Fin N)) : Finset (Fin N) :=
  L.gates.foldr stepGate S

/-- Forward causal light-cone of input wire `j` through circuit `C`. -/
def forwardCone {N : ℕ} (C : List (EntanglingLayer N)) (j : Fin N) : Finset (Fin N) :=
  C.foldl (fun S L => stepLayer L S) {j}

/-- Operational erasure-distance light-cone floor: every logical wire reaches `≥ d` data wires. -/
def HasLightConeFloor {N : ℕ} (C : List (EntanglingLayer N)) (k n d : ℕ) : Prop :=
  ∀ j : Fin N, j.val < k →
    d ≤ (Finset.univ.filter fun o : Fin N => o.val < n ∧ o ∈ forwardCone C j).card

/-- Cut-demand excess `b_m⁺ = max(0, k·d / 2^(T - m) - k)`. -/
def bPlus (k d T m : ℕ) : ℝ := max 0 ((k * d : ℝ) / (2 : ℝ) ^ (T - m) - k)

/-- Capped Abel-summation lower bound `Φ_cap(k, d, T)` with `w_t = min(k, 2^t)`. -/
def phiCap (k d T : ℕ) : ℝ :=
  let w t := min (k : ℝ) ((2 : ℝ) ^ t)
  bPlus k d T T / w T + ∑ m ∈ Finset.Ico 1 T, bPlus k d T m * (1 / w m - 1 / w (m + 1))

/-- Unified closed-form uncapped bound `Φ_uncap(k, d, T)` (`s* = ⌈log₂ d⌉`). -/
def phiUncap (k d T : ℕ) : ℝ :=
  let s := Nat.clog 2 d
  (k : ℝ) * (((s : ℝ) + 1) * d - (2 : ℝ) ^ s) / (2 : ℝ) ^ (T + 1)

/-- A finite-dimensional commutative `𝔽₂`-algebra with a monomial basis containing `1`. -/
structure MonomialAlg (R : Type) [CommRing R] [Algebra (ZMod 2) R] where
  /-- Index type of the monomial basis. -/
  ι : Type
  /-- Finiteness of the basis index type. -/
  [fin : Fintype ι]
  /-- Decidable equality on the basis index type. -/
  [dec : DecidableEq ι]
  /-- The monomial `𝔽₂`-basis. -/
  basis : Module.Basis ι (ZMod 2) R
  /-- The identity `1` belongs to the basis. -/
  one_mem : ∃ i, basis i = 1
  /-- The product of any two basis elements is `0` or a basis element. -/
  mul_mem : ∀ i j, basis i * basis j = 0 ∨ ∃ k, basis i * basis j = basis k

/-- Type (i): some Frobenius power maps every basis element into `{0, 1}`. -/
def MonomialAlg.IsTypeI {R : Type} [CommRing R] [Algebra (ZMod 2) R] (S : MonomialAlg R) : Prop :=
  ∃ t₀ : ℕ, ∀ i, S.basis i ^ (2 ^ t₀) = 0 ∨ S.basis i ^ (2 ^ t₀) = 1

/-- Type (ii): squaring acts as a permutation on the basis. -/
def MonomialAlg.IsTypeII {R : Type} [CommRing R] [Algebra (ZMod 2) R] (S : MonomialAlg R) : Prop :=
  ∃ p : Equiv.Perm S.ι, ∀ i, S.basis i ^ 2 = S.basis (p i)

/-- A square `𝔽₂`-matrix is a direct sum of mixed-type monomial-algebra unit multiplications
    with every unit having basis weight at most `w`. -/
def IsMixedMonomialBlock {α : Type} [Fintype α] [DecidableEq α]
    (T : Matrix α α (ZMod 2)) (w : ℕ) : Prop :=
  ∃ (R₁ R₂ : Type) (_ : CommRing R₁) (_ : Algebra (ZMod 2) R₁)
    (_ : CommRing R₂) (_ : Algebra (ZMod 2) R₂)
    (S₁ : MonomialAlg R₁) (S₂ : MonomialAlg R₂)
    (f : (R₁ ⊗[ZMod 2] R₂)ˣ)
    (φ ψ : α ≃ S₁.ι × S₂.ι),
    S₁.IsTypeI ∧ S₂.IsTypeII ∧
    letI := S₁.fin; letI := S₁.dec; letI := S₂.fin; letI := S₂.dec
    let B := S₁.basis.tensorProduct S₂.basis
    (B.repr (f : R₁ ⊗[ZMod 2] R₂)).support.card ≤ w ∧
    ∀ r c, T r c = B.repr ((f : R₁ ⊗[ZMod 2] R₂) * B (ψ c)) (φ r)

/-- A square block-diagonal matrix where every block is mixed-type commutative-monomial. -/
def IsCommMonomialMat {α : Type} [Fintype α] [DecidableEq α]
    (T : Matrix α α (ZMod 2)) (w : ℕ) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (blk : α → β),
    (∀ r c, blk r ≠ blk c → T r c = 0) ∧
    (∀ b : β, Nonempty {r : α // blk r = b} →
      IsMixedMonomialBlock (T.toSquareBlock blk b) w)

end
end QLDPCEncodingBarriers
end
