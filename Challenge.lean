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
# Structural Encoding Barriers for Quantum LDPC Codes:
# Machine-Verified Layer Bounds, Gap Lower Bounds, and Depth--Gate Trade-Offs

Self-contained definitions and formal statements of the four pillars:
1. Syndrome-inverter density and coordinate-projection left-inverse proposition (Prop. III.4).
2. Finite-depth gate--depth--rate--distance uncertainty and grouped-butterfly bottleneck (Prop. IV.7).
3. Expansion-vs-factorization cancellation lemma and accumulate layer barrier (Thm. V.5).
4. Direct Richardson--Urbanke gap bound (Thm. VI.1) and cyclic-feedback rewriting (Prop. VI.2).

Contains definitions and statements only (no proof tactics).
-/
@[expose] public section
namespace QLDPCEncodingBarriers
open Matrix TensorProduct
open scoped ComplexOrder
noncomputable section

/-- Hamming weight of a vector. -/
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
  gates : List (Fin N × Fin N)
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

/-- Erasure-distance light-cone floor: every logical wire reaches `≥ d` data wires. -/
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

/-- Finite-dimensional commutative `𝔽₂`-algebra with a monomial basis containing `1`. -/
structure MonomialAlg (R : Type) [CommRing R] [Algebra (ZMod 2) R] where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  basis : Module.Basis ι (ZMod 2) R
  one_mem : ∃ i, basis i = 1
  mul_mem : ∀ i j, basis i * basis j = 0 ∨ ∃ k, basis i * basis j = basis k

/-- Type (i): some Frobenius power sends every basis element into `{0, 1}`. -/
def MonomialAlg.IsTypeI {R : Type} [CommRing R] [Algebra (ZMod 2) R] (S : MonomialAlg R) : Prop :=
  ∃ t₀ : ℕ, ∀ i, S.basis i ^ (2 ^ t₀) = 0 ∨ S.basis i ^ (2 ^ t₀) = 1

/-- Type (ii): squaring acts as a permutation on the basis. -/
def MonomialAlg.IsTypeII {R : Type} [CommRing R] [Algebra (ZMod 2) R] (S : MonomialAlg R) : Prop :=
  ∃ p : Equiv.Perm S.ι, ∀ i, S.basis i ^ 2 = S.basis (p i)

/-- Square matrix representing multiplication by a weight-`≤ w` unit in a mixed monomial algebra. -/
def IsMixedMonomialBlock {α : Type} [Fintype α] [DecidableEq α]
    (T : Matrix α α (ZMod 2)) (w : ℕ) : Prop :=
  ∃ (R₁ R₂ : Type) (_ : CommRing R₁) (_ : Algebra (ZMod 2) R₁)
    (_ : CommRing R₂) (_ : Algebra (ZMod 2) R₂)
    (S₁ : MonomialAlg R₁) (S₂ : MonomialAlg R₂)
    (f : (R₁ ⊗[ZMod 2] R₂)ˣ) (φ ψ : α ≃ S₁.ι × S₂.ι),
    S₁.IsTypeI ∧ S₂.IsTypeII ∧
    letI := S₁.fin; letI := S₁.dec; letI := S₂.fin; letI := S₂.dec
    let B := S₁.basis.tensorProduct S₂.basis
    (B.repr (f : R₁ ⊗[ZMod 2] R₂)).support.card ≤ w ∧
    ∀ r c, T r c = B.repr ((f : R₁ ⊗[ZMod 2] R₂) * B (ψ c)) (φ r)

/-- Block-diagonal matrix of mixed-type commutative-monomial blocks of weight `≤ w`. -/
def IsCommMonomialMat {α : Type} [Fintype α] [DecidableEq α]
    (T : Matrix α α (ZMod 2)) (w : ℕ) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (blk : α → β),
    (∀ r c, blk r ≠ blk c → T r c = 0) ∧
    (∀ b : β, Nonempty {r : α // blk r = b} →
      IsMixedMonomialBlock (T.toSquareBlock blk b) w)

/-! ## Pillar 1: Syndrome-Inverter Density & Coordinate-Projection No-Go -/

/-- **Theorem III.2 (Syndrome-Inverter Density):** `(finrank ker H - finrank SX) * (d - 1) ≤ w * nnz R`. -/
theorem syndrome_inverter_dense {m N : ℕ}
    (H : Matrix (Fin m) (Fin N) (ZMod 2))
    (SX : Submodule (ZMod 2) (Fin N → ZMod 2))
    (hSX : SX ≤ LinearMap.ker H.mulVecLin) (w d : ℕ)
    (hrow : ∀ c, rowWt H c ≤ w)
    (hdist : ∀ x ∈ LinearMap.ker H.mulVecLin, x ∉ SX → d ≤ wt x)
    (R : Matrix (Fin N) (Fin m) (ZMod 2)) (hR : H * R * H = H) :
    (Module.finrank (ZMod 2) (LinearMap.ker H.mulVecLin) -
      Module.finrank (ZMod 2) SX) * (d - 1) ≤ w * nnz R := by
  sorry

/-- **Theorem III.3 (Heavy Columns):** At least `(finrank ker H - finrank SX) / w` columns of `R` have weight
    at least `⌈(d - 1) / q⌉`. -/
theorem syndrome_inverter_heavy_cols {m N : ℕ}
    (H : Matrix (Fin m) (Fin N) (ZMod 2))
    (SX : Submodule (ZMod 2) (Fin N → ZMod 2))
    (hSX : SX ≤ LinearMap.ker H.mulVecLin) (w q d : ℕ)
    (hrow : ∀ c, rowWt H c ≤ w) (hcol : ∀ i, colWt H i ≤ q) (hq : 1 ≤ q) (hd : 2 ≤ d)
    (hdist : ∀ x ∈ LinearMap.ker H.mulVecLin, x ∉ SX → d ≤ wt x)
    (R : Matrix (Fin N) (Fin m) (ZMod 2)) (hR : H * R * H = H) :
    Module.finrank (ZMod 2) (LinearMap.ker H.mulVecLin) - Module.finrank (ZMod 2) SX ≤
      w * (Finset.univ.filter fun c : Fin m => (d - 1 + q - 1) / q ≤ colWt R c).card := by
  sorry

/-- **Proposition III.4 (No Coordinate-Projection Left-Inverse):** Every nontrivial `uᵀ D_L` lies in `ker H_X \ rowsp H_Z`
    with weight `≥ d_Z`; hence no coordinate-projection left-inverse exists for `k ≥ 1, d_Z ≥ 2`. -/
theorem no_coord_proj_left_inverse {mX mZ N rX k : ℕ}
    (HX : Matrix (Fin mX) (Fin N) (ZMod 2)) (HZ : Matrix (Fin mZ) (Fin N) (ZMod 2))
    (ES : Matrix (Fin N) (Fin rX) (ZMod 2)) (EL : Matrix (Fin N) (Fin k) (ZMod 2))
    (hES : LinearMap.range ES.mulVecLin = LinearMap.range HXᵀ.mulVecLin)
    (hEL : ∀ j, HZ.mulVec (fun i => EL i j) = 0)
    (dZ : ℕ) (hdZ_def : ∀ z, HX.mulVec z = 0 → z ∉ LinearMap.range HZᵀ.mulVecLin → dZ ≤ wt z) :
    (∀ (DS : Matrix (Fin rX) (Fin N) (ZMod 2)) (DL : Matrix (Fin k) (Fin N) (ZMod 2)),
      DS * ES = 1 → DS * EL = 0 → DL * ES = 0 → DL * EL = 1 →
      ∀ u : Fin k → ZMod 2, u ≠ 0 →
        let z := DLᵀ.mulVec u
        HX.mulVec z = 0 ∧ z ∉ LinearMap.range HZᵀ.mulVecLin ∧ dZ ≤ wt z) ∧
    (1 ≤ k → 2 ≤ dZ →
      ∀ J : Fin (rX + k) ↪ Fin N, projMat J * Matrix.of (fun (i : Fin N) (j : Fin (rX + k)) =>
        Fin.addCases (motive := fun _ => ZMod 2) (fun a => ES i a) (fun b => EL i b) j) ≠ 1) := by
  sorry

/-! ## Pillar 2: Finite-Depth Encoding Uncertainty & Grouped-Butterfly Bottleneck -/

/-- **Theorem IV.4 (Capped):** `d - 1 ≤ Φ_cap(k, d, T) ≤ G₂(C)`. -/
theorem encoding_uncertainty_capped {N k n d : ℕ}
    (C : List (EntanglingLayer N)) (hk : 1 ≤ k) (hkn : k ≤ n) (hnN : n ≤ N) (hd : 1 ≤ d)
    (hcone : HasLightConeFloor C k n d) :
    phiCap k d C.length ≤ (gateCount C : ℝ) ∧ (d - 1 : ℝ) ≤ phiCap k d C.length := by
  sorry

/-- **Theorem IV.5 (Uncapped):** `k·d·log₂(d) / 2^(T+1) ≤ Φ_uncap(k, d, T) ≤ G₂(C)`. -/
theorem encoding_uncertainty_uncapped {N k n d : ℕ}
    (C : List (EntanglingLayer N)) (hk : 1 ≤ k) (hkn : k ≤ n) (hnN : n ≤ N) (hd : 1 ≤ d)
    (hcone : HasLightConeFloor C k n d) :
    (k : ℝ) * (d : ℝ) * Real.logb 2 (d : ℝ) / (2 : ℝ) ^ (C.length + 1) ≤ phiUncap k d C.length ∧
    phiUncap k d C.length ≤ (gateCount C : ℝ) := by
  sorry

/-- **Proposition IV.6 (Two-Cut):** Forward--backward joint uncertainty bound. -/
theorem encoding_uncertainty_two_cut {N k n d : ℕ}
    (C : List (EntanglingLayer N)) (hk : 1 ≤ k) (hkn : k ≤ n) (hnN : n ≤ N) (hd : 1 ≤ d)
    (hcone : HasLightConeFloor C k n d) :
    ((d : ℝ) + (k : ℝ) * (d : ℝ) / (n : ℝ) - 2) /
      min 2 (1 + (2 : ℝ) ^ (C.length + 1) / ((k : ℝ) * (n : ℝ))) ≤ (gateCount C : ℝ) := by
  sorry

/-- **Proposition IV.7(1) (Grouped-Butterfly Quantum Bottleneck, Algebraic Core):** If `k > m`,
    some group holds `k_g ≥ 2` logical inputs, forcing any `*-preserving` map to a 1-qubit root to
    equate distinct density matrices. (Circuit-to-channel reduction is prose-only.) -/
theorem grouped_butterfly_bottleneck {k m : ℕ} (hkm : m < k) (grp : Fin k → Fin m) :
    ∃ g : Fin m, let kg := (Finset.univ.filter fun j => grp j = g).card
      2 ≤ kg ∧
      ∀ (Φ : Matrix (Fin (2 ^ kg)) (Fin (2 ^ kg)) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ),
        (∀ A, Φ Aᴴ = (Φ A)ᴴ) →
        ∃ ρ₁ ρ₂ : Matrix (Fin (2 ^ kg)) (Fin (2 ^ kg)) ℂ,
          ρ₁.PosSemidef ∧ ρ₂.PosSemidef ∧ ρ₁.trace = 1 ∧ ρ₂.trace = 1 ∧
          ρ₁ ≠ ρ₂ ∧ Φ ρ₁ = Φ ρ₂ := by
  sorry

/-- **Proposition IV.7(2) (Grouped-Butterfly Classical Bottleneck, Pigeonhole Core):** If `k > m`,
    some group holds `k_g ≥ 2` logical bits, forcing every 1-bit root map to collide on distinct inputs. -/
theorem grouped_butterfly_classical_bottleneck {k m : ℕ} (hkm : m < k) (grp : Fin k → Fin m) :
    ∃ g : Fin m, let kg := (Finset.univ.filter fun j => grp j = g).card
      2 ≤ kg ∧ ∀ φ : (Fin kg → ZMod 2) → ZMod 2, ∃ x y, x ≠ y ∧ φ x = φ y := by
  sorry

/-! ## Pillar 3: Cancellation Lemma & Accumulate Layer Barrier -/

/-- **Cancellation Lemma:** If `A` is weakly `(κ, σ)`-expanding and `A|_{:, e} = F · T` with `T`
    invertible, then for `y ≠ 0`, either `|T⁻¹ y| > σ` or `κ |T⁻¹ y| ≤ |F y|`. -/
theorem cancellation_lemma {m n b : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (κ σ : ℝ) (hA : WeaklyExpanding A κ σ)
    (e : Fin b ↪ Fin n) (F : Matrix (Fin m) (Fin b) (ZMod 2))
    (T : Matrix (Fin b) (Fin b) (ZMod 2)) (hT : IsUnit T.det)
    (hM : A.submatrix id e = F * T) (y : Fin b → ZMod 2) (hy : y ≠ 0) :
    σ < (wt (T⁻¹.mulVec y) : ℝ) ∨ κ * (wt (T⁻¹.mulVec y) : ℝ) ≤ (wt (F.mulVec y) : ℝ) := by
  sorry

/-- **Accumulate Theorem:** `σ < (w³ / κ²) · (1 + D / κ)^h` for mixed commutative-monomial layers. -/
theorem accumulate_layer_bound {m n h D w : ℕ} {κ σ : ℝ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (hmn : m < n) (hD : ∀ j, colWt A j ≤ D) (hw : 1 ≤ w)
    (hκ : 0 < κ) (hσ : 1 ≤ σ) (hA : WeaklyExpanding A κ σ)
    (col : Fin m ↪ Fin n) (lay : Fin m → Fin h)
    (hlow : ∀ r c, lay r < lay c → A r (col c) = 0)
    (hblock : ∀ l : Fin h, IsCommMonomialMat ((A.submatrix id col).toSquareBlock lay l) w) :
    σ < ((w : ℝ) ^ 3 / κ ^ 2) * (1 + (D : ℝ) / κ) ^ h := by
  sorry

/-! ## Pillar 4: Direct Richardson--Urbanke Gap & Cyclic-Feedback Collapse -/

/-- **Direct Richardson--Urbanke Gap:** `g > κ·(α·n - 1) / max(D, 2) - 1`. -/
theorem richardson_urbanke_gap {m n D u g : ℕ} {κ α : ℝ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (hcol : ∀ j, colWt H j ≤ D)
    (hker : ∃ c : Fin n → ZMod 2, c ≠ 0 ∧ H.mulVec c = 0)
    (hκ : 0 < κ) (hαn : 1 ≤ α * (n : ℝ)) (hexp : WeaklyExpanding H κ (α * (n : ℝ)))
    (hug : u + g = m) (rowEmb : Fin u ↪ Fin m) (pivEmb : Fin u ↪ Fin n)
    (hdiag : ∀ i : Fin u, H (rowEmb i) (pivEmb i) = 1)
    (hlow : ∀ i j : Fin u, i < j → H (rowEmb i) (pivEmb j) = 0) :
    κ * (α * (n : ℝ) - 1) / (max D 2 : ℝ) - 1 < (g : ℝ) := by
  sorry

/-- **Proposition VI.2 (Cyclic-Feedback Rewriting):** Every `w`-row-sparse `P ∈ GL_N(K)` admits a cyclic
    feedback inversion system `z_i = d_i x_i - (B z)_i`, `y_{σ(i)} = z_i`, with `nnz B ≤ (w - 1) N`. -/
theorem cyclic_feedback_collapse {K : Type*} [Field K] [DecidableEq K] {N w : ℕ}
    (P : Matrix (Fin N) (Fin N) K) (hP : IsUnit P.det) (hrow : ∀ i, rowWt P i ≤ w) :
    ∃ (σ : Equiv.Perm (Fin N)) (d : Fin N → K) (B : Matrix (Fin N) (Fin N) K),
      (∀ i, d i ≠ 0) ∧ (∀ i, rowWt B i ≤ w - 1) ∧ nnz B ≤ (w - 1) * N ∧
      (∀ x y : Fin N → K,
        P.mulVec y = x ↔ ∀ i, y (σ i) = d i * x i - B.mulVec (fun j => y (σ j)) i) := by
  sorry

end
end QLDPCEncodingBarriers
end
