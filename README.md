# Structural Encoding Barriers for Quantum LDPC Codes

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.36.0-blue.svg)](lean-toolchain)
[![License](https://img.shields.io/badge/License-Apache--2.0-green.svg)](LICENSE)
[![CI](https://github.com/sjbevins/qldpc-encoding-barriers-lean4/actions/workflows/lean_ci.yml/badge.svg)](https://github.com/sjbevins/qldpc-encoding-barriers-lean4/actions/workflows/lean_ci.yml)

Unified Lean 4 formalization (`leanprover/lean4:v4.36.0`, Mathlib4 `fc4f59e5`) and bundled REVTeX 4.2 manuscript ([`manuscript/main.pdf`](manuscript/main.pdf): *Machine-Verified Layer Bounds, Gap Lower Bounds, and Depth–Gate Trade-Offs*) proving four structural barriers constraining unitary encoders for asymptotically good binary CSS quantum LDPC codes. The bundled manuscript is being prepared for arXiv submission, and feedback on the Lean proof or preprint is welcome via [GitHub Issues](https://github.com/sjbevins/qldpc-encoding-barriers-lean4/issues).

## Why This Remains Central After `arXiv:2612.26879`

| Result | Gate count | Depth | Extra ancillas | Status for `op_62c9d73ced040f87` |
| --- | --- | --- | --- | --- |
| Aaronson–Gottesman / Patel–Markov–Hayes | $O(N^2 / \log N)$ | $O(N / \log N)$ | $0$ | Baseline |
| Zhu, Lin, Zheng, Wang (`arXiv:2612.26879`, Dec 2026) | $N (\log N)^{1/2 + o(1)}$ | $\Theta(\log N)$ | $0$ | Best known good qLDPC encoder |
| QIQCOP Open Problem `op_62c9d73ced040f87` | $O(N)$ | $O(\log N)$ | $0$ | **Open** (gap: $(\log N)^{1/2 + o(1)}$) |

[QIQCOP Open Problem `op_62c9d73ced040f87`](https://qiqc-op.com/problem/op_62c9d73ced040f87/) asks whether some infinite family of asymptotically good binary CSS qLDPC codes admits unitary encoders with $O(N)$ gates and $O(\log N)$ depth. The four pillars formalized here explain why sparse destabilizers, coordinate-projection left-inverses, sub-logarithmic light cones, long accumulators, and small Richardson–Urbanke gaps all fail—and why cyclic feedback collapse rules out static feedback-compatible lower bounds against closing the remaining $(\log N)^{1/2 + o(1)}$ gap.

## Main Formalized Results

| Pillar | Result (Lean name) | Statement summary | Scope |
| --- | --- | --- | --- |
| 1 | Thm. III.2 (`syndrome_inverter_dense`) | $(\dim \ker H - \dim S_X)(d - 1) \le w \cdot \mathrm{nnz}(R)$ | Lean 4 |
| 1 | Thm. III.3 (`syndrome_inverter_heavy_cols`) | $\ge (\dim \ker H - \dim S_X) / w$ cols wt $\ge \lceil (d - 1) / q \rceil$ | Lean 4 |
| 1 | Prop. III.4 (`no_coord_proj_left_inverse`) | No coord.-proj. left-inverse ($k \ge 1, d_Z \ge 2$) | Lean 4 |
| 2 | Thm. IV.4 (`encoding_uncertainty_capped`) | $`d - 1 \le \Phi_{\mathrm{cap}}(k, d, T) \le G_2(C)`$ | Lean 4 |
| 2 | Thm. IV.5 (`encoding_uncertainty_uncapped`) | $`kd \log_2 d / 2^{T + 1} \le \Phi_{\mathrm{uncap}} \le G_2(C)`$ | Lean 4 |
| 2 | Prop. IV.6 (`encoding_uncertainty_two_cut`) | $(d + kd / n - 2) / \min(2, 1 + 2^{T + 1} / (kn)) \le G_2(C)$ | Lean 4 |
| 2 | Prop. IV.7(1) (`grouped_butterfly_bottleneck`) | $`\ast`$-preserving $`M_{2^{k_{g^{\ast}}}}(\mathbb{C}) \to M_2(\mathbb{C})`$ identifies two states | Hybrid |
| 2 | Prop. IV.7(2) (`grouped_butterfly_classical_bottleneck`) | Boolean $`\mathbb{F}_2^{k_{g^{\ast}}} \to \mathbb{F}_2`$ collides ($k_{g^{\ast}} \ge 2$) | Hybrid |
| 3 | Lem. V.1 (`cancellation_lemma`) | Weak $(\kappa, \sigma)$-exp. $A\vert_{:,e} = FT$: $\mathrm{wt}(T^{-1}y) > \sigma$ or $\kappa\thinspace\mathrm{wt}(T^{-1}y) \le \mathrm{wt}(Fy)$ | Lean 4 |
| 3 | Thm. V.5 (`accumulate_layer_bound`) | Layered monomial pivots obey $\sigma < (w^3 / \kappa^2)(1 + D / \kappa)^h$ | Lean 4 |
| 4 | Thm. VI.1 (`richardson_urbanke_gap`) | Ordering-independent gap $g > \kappa(\alpha n - 1) / \max(D, 2) - 1$ | Lean 4 |
| 4 | Prop. VI.2 (`cyclic_feedback_collapse`) | $w$-row-sparse $P \in \mathrm{GL}_N(K)$ has cyclic rewrite $\mathrm{nnz}(B) \le (w - 1)N$ | Hybrid |

Prose-only and hybrid boundaries are documented transparently in [`docs/formalization.md`](docs/formalization.md) and [`formalization.yaml`](formalization.yaml): Lemma IV.1 (erasure decoupling motivating `HasLightConeFloor`) and Remark VI.1 (qualitative spacetime certificate note) are prose-only; *Hybrid* entries verify the algebraic statement in Lean 4 while the circuit interpretation (Fig. 2 channel reduction and unique-solution cyclic circuit model) is prose-only.

## Repository Layout

- [`Challenge.lean`](Challenge.lean) — self-contained Mathlib-only specification (276 lines, 14,831 bytes, SHA-256 `439d52a5193651b7d154450b6b511e314cb35bdfc2d944effe3f52afd5d1e9a6`), 12 target declarations ending in `:= by sorry`.
- [`Solution.lean`](Solution.lean) — re-exports the 12 proved theorems from `QLDPCEncodingBarriers.Main` with zero `sorry`, zero `admit`, and zero custom axioms.
- [`QLDPCEncodingBarriers/Defs.lean`](QLDPCEncodingBarriers/Defs.lean) — shared definitions mirroring `Challenge.lean` (142 lines, 6,713 bytes, SHA-256 `6056bd4d0c365d6d579bea8ed128cb2a754d7ae4a5c36feafee0e83c72b60084`).
- `QLDPCEncodingBarriers/{SyndromeInverter,EncodingUncertainty,CancellationAccumulate,CertificateFeedback}.lean` — complete Lean 4 proofs for Pillars 1–4.
- [`comparator.json`](comparator.json), [`formalization.yaml`](formalization.yaml), [`CITATION.cff`](CITATION.cff), & [`LICENSE`](LICENSE) — target theorem manifest, structured formalization metadata, citation metadata, and Apache-2.0 license.
- [`docs/formalization.md`](docs/formalization.md) — specification guide, prose-to-Lean table, and minor bookkeeping bridges.
- `manuscript/{main.tex,references.bib,main.bbl,main.pdf}` — REVTeX 4.2 preprint in strict 1-to-1 correspondence with the Lean 4 proofs (includes precompiled `main.bbl` so `pdflatex` x2 builds without `bibtex`).
- `scripts/{check_lean_sources.py,verify_all.sh,verify_comparator.sh}` — automated validation, checksum, axiom, and optional external-checker scripts.

## Reproducing the Verification

```bash
git clone https://github.com/sjbevins/qldpc-encoding-barriers-lean4.git
cd qldpc-encoding-barriers-lean4
python3 scripts/check_lean_sources.py
./scripts/verify_all.sh
```

To rebuild the manuscript:

```bash
cd manuscript
pdflatex main.tex && bibtex main && pdflatex main.tex && pdflatex main.tex
```

Every `.lean` file uses the Lean 4 `module` system (`module`, `public import`, `@[expose] public section`) and `autoImplicit = false`. Axiom footprint of all twelve theorems is strictly within `[propext, Classical.choice, Quot.sound]`.

## Authors

- **Samuel Bevins** — Department of Physics, William & Mary
- **Yunus Bidav** — Independent Researcher

Released under the [Apache-2.0 License](LICENSE).

## Acknowledgments

We thank the Mathlib4 community and the Lean FRO for open-source formal verification infrastructure. We acknowledge assistance from the Gemini 4 Neon / Antigravity multi-agent swarm for proof synthesis, simplification, and Lean 4 formalization.
