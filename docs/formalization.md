# Formalization Specification & Prose-to-Lean Guide

This document describes the Lean 4 specification in `Challenge.lean` and `QLDPCEncodingBarriers/Defs.lean`, maps every theorem and supporting lemma in [`manuscript/main.pdf`](../manuscript/main.pdf) strictly 1-to-1 to its Lean 4 declaration, and logs all minor bookkeeping bridges identically to Appendix A of [`manuscript/main.tex`](../manuscript/main.tex).

## Toolchain & Integrity Digests

| Item | Value |
| --- | --- |
| Lean toolchain | `leanprover/lean4:v4.36.0` (`autoImplicit = false`, Lean 4 `module` system) |
| Mathlib4 commit | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| `Challenge.lean` | 276 lines, 14,831 bytes, Mathlib-only imports, 12 target declarations (`:= by sorry`) |
| `Challenge.lean` SHA-256 (LF) | `439d52a5193651b7d154450b6b511e314cb35bdfc2d944effe3f52afd5d1e9a6` |
| `QLDPCEncodingBarriers/Defs.lean` | 142 lines, 6,713 bytes (shared definitions mirror `Challenge.lean`) |
| `Defs.lean` SHA-256 (LF) | `6056bd4d0c365d6d579bea8ed128cb2a754d7ae4a5c36feafee0e83c72b60084` |
| Permitted axioms | Subset of `[propext, Classical.choice, Quot.sound]` |
| `comparator.json` | 12 theorem targets |

## Shared Vocabulary (`Challenge.lean` / `QLDPCEncodingBarriers/Defs.lean`)

All twelve target theorems share one compact vocabulary over `ZMod 2` (and arbitrary field `K` for `cyclic_feedback_collapse`):

- **Hamming weights and projections:** `wt`, `nnz`, `rowWt`, `colWt`, `extZero` (zero-extension along an injection $e : \mathrm{Fin}\thinspace b \hookrightarrow \mathrm{Fin}\thinspace n$), and `projMat` (coordinate projection onto $J : \mathrm{Fin}\thinspace r \hookrightarrow \mathrm{Fin}\thinspace N$).
- **Weak expansion:** `WeaklyExpanding A κ σ` asserts that $\kappa \cdot \mathrm{wt}(x) \le \mathrm{wt}(Ax)$ for every nonzero $x$ with $\mathrm{wt}(x) \le \sigma$ (the strict positivity guard `hκ : 0 < κ` is passed as a separate hypothesis on `accumulate_layer_bound` and `richardson_urbanke_gap`).
- **Layered entangling circuits and light cones:** `EntanglingLayer N` stores a list of wire pairs whose flattened endpoint list is `Nodup` (disjoint 2-qubit gates, no self-loops). `stepGate`, `stepLayer`, `forwardCone`, and `gateCount` (plus helper functions `fwdAt` and `bwdAt` in `EncodingUncertainty.lean`) define causal cones and two-qubit gate count $G_2(C)$. `HasLightConeFloor C k n d` states that $|\mathrm{forwardCone}(C, j) \cap [n]| \ge d$ for every $j < k$ (the explicit bounds `hk : 1 ≤ k`, `hkn : k ≤ n`, `hnN : n ≤ N`, and `hd : 1 ≤ d` are hypotheses on the three `encoding_uncertainty_*` theorems).
- **Closed-form uncertainty functions:** `bPlus k d T m`, `phiCap k d T`, and `phiUncap k d T`.
- **Mixed-type commutative monomial algebras:** `MonomialAlg` (finite-dimensional commutative `ZMod 2`-algebra with basis containing $1$ and closed under multiplication up to $0$), `IsTypeI`, `IsTypeII`, `IsMixedMonomialBlock`, and `IsCommMonomialMat` (block-diagonal matrix whose nonempty blocks act as multiplication by a unit of basis weight $\le w$ in a mixed-type algebra $`\mathcal{A}_1 \otimes \mathcal{A}_2`$).
- **Approximate lower-triangular form:** `richardson_urbanke_gap` passes the triangulation data directly via `hug : u + g = m`, row injection `rowEmb`, column pivot injection `pivEmb`, unit diagonal entries `hdiag`, and vanishing entries above the diagonal `hlow`.

## Prose-to-Lean Correspondence Table

| Prose Item | Lean Declaration | Module | Status |
| --- | --- | --- | --- |
| Lemma III.1 (`lem:proj_setup`) | `syndrome_proj_setup` | `SyndromeInverter` | Proved (private helper) |
| Theorem III.2 (`thm:syndrome_dense`) | `syndrome_inverter_dense` | `SyndromeInverter` | Lean 4 |
| Theorem III.3 (`thm:syndrome_cols`) | `syndrome_inverter_heavy_cols` | `SyndromeInverter` | Lean 4 |
| Proposition III.4 (`thm:no_proj`) | `no_coord_proj_left_inverse` | `SyndromeInverter` | Lean 4 |
| Lemma IV.1 (`lem:erasure_decoupling`) | — | — | Prose-only motivation |
| Lemma IV.2 (`lem:cut_counting`) | `lightcone_cuts` | `EncodingUncertainty` | Proved (private helper) |
| Lemma IV.3 (`lem:abel`) | `abel_sum_eq`, `abel_lower_bound` | `EncodingUncertainty` | Proved (private helper) |
| Theorem IV.4 (`thm:unc_cap`) | `encoding_uncertainty_capped` | `EncodingUncertainty` | Lean 4 |
| Theorem IV.5 (`thm:unc_uncap`) | `encoding_uncertainty_uncapped` | `EncodingUncertainty` | Lean 4 |
| Proposition IV.6 (`thm:unc_twocut`) | `encoding_uncertainty_two_cut` | `EncodingUncertainty` | Lean 4 |
| Proposition IV.7(1) (`thm:gb_bottleneck`) | `grouped_butterfly_bottleneck` | `EncodingUncertainty` | Hybrid (alg. core in Lean; circuit reduction prose) |
| Proposition IV.7(2) (`thm:gb_bottleneck`) | `grouped_butterfly_classical_bottleneck` | `EncodingUncertainty` | Hybrid (pigeonhole in Lean; circuit reduction prose) |
| Lemma V.1 (`lem:cancel`) | `cancellation_lemma` | `CancellationAccumulate` | Lean 4 |
| Lemma V.3 (`lem:frob_witness`) | `frob_witness_step` (with inline $\pi$) | `CancellationAccumulate` | Proved (private helper) |
| Lemma V.4 (`lem:sparse_last`) | `sparse_last_inverse_block` | `CancellationAccumulate` | Proved (private helper) |
| Theorem V.5 (`thm:accumulate`) | `accumulate_layer_bound` | `CancellationAccumulate` | Lean 4 |
| Theorem VI.1 (`thm:ru_gap`) | `richardson_urbanke_gap` | `CertificateFeedback` | Lean 4 |
| Remark VI.1 (`rem:cert_dag`) | — | — | Prose-only context |
| Proposition VI.2 (`thm:cyclic`) | `cyclic_feedback_collapse` | `CertificateFeedback` | Hybrid (alg. rewrite in Lean; circuit model prose) |

## Minor Bookkeeping Bridges

This list matches Appendix A of `manuscript/main.tex`:

1. **Truncated `Nat` subtraction and dimension:** In `syndrome_inverter_dense` and `syndrome_inverter_heavy_cols`, $\dim$ is formalized as `Module.finrank (ZMod 2)`, and `finrank (ker H) - finrank SX` and `d - 1` use `Nat` subtraction (valid because `SX ≤ ker H` and both sides are monotone; `d = 0` makes the left side `0`). In `syndrome_inverter_heavy_cols`, `⌈(d - 1) / q⌉` is encoded as `(d - 1 + q - 1) / q` under `q ≥ 1, d ≥ 2`. In `cyclic_feedback_collapse`, `w - 1` is exact whenever `N ≥ 1` because a nonzero entry in row `i` forces `w ≥ 1`, and trivial when `N = 0`.
2. **Operational light-cone guard:** The three `encoding_uncertainty_*` theorems carry explicit hypotheses `hk : 1 ≤ k`, `hkn : k ≤ n`, `hnN : n ≤ N`, and `hd : 1 ≤ d` alongside `HasLightConeFloor C k n d` (which states the forward-cone cardinality floor only) so the input and output filter sets have exact cardinalities $k$ and $n$ without vacuous truncation; safe indexing `layerGates` avoids dependent proofs inside `Finset.sum`.
3. **Typeclass and scoping instances:** `open scoped ComplexOrder` supplies the partial order on $\mathbb{C}$ for `Matrix.PosSemidef`; `Classical.decPred` supplies decidability for subspace membership $Pv \notin S_X$; `Fin.addCases` takes explicit `motive := fun _ => ZMod 2`; Lemma V.3(ii) uses Mathlib's `Algebra.ofId (ZMod 2) (ZMod 2)`.
4. **Monomial algebras and peeling:** Universe-0 types ($`R_1, R_2, \iota : \mathrm{Type}`$) avoid universe polymorphism in the public specification interface. Layer peeling generalizes to arbitrary `Fintype` subtypes $\alpha_k = \lbrace r : \ell(r) < k \rbrace$ and $\beta_k = \lbrace c : \forall r, k \le \ell(r) \implies e(r) \neq c \rbrace$ so deleting a layer requires no `Fin` reindexing. Empty layers are allowed and skipped vacuously.
5. **Convexity self-containment:** In `encoding_uncertainty_uncapped`, $t \ln t \le 2(t - 1) \ln 2$ on $[1, 2]$ is proved directly via `convexOn_of_deriv2_nonneg` on $f(x) = x \ln x$ ($f''(x) = x^{-1} \ge 0$).
6. **Prose-only and hybrid scope:** Lemma IV.1 (quantum partial-trace decoupling) and Remark VI.1 (spacetime certificate diameter note) are prose-only; in Proposition IV.7, Lean 4 verifies the algebraic channel-kernel and pigeonhole steps while the circuit-to-channel reduction in Fig. 2 is prose-only; in Proposition VI.2, Lean 4 verifies the algebraic matrix equivalence while the unique-solution cyclic linear circuit interpretation is prose-only.
