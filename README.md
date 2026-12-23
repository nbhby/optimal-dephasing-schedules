# Optimal dephasing schedules with individual return

For s labeled ports with steps p and p−n over n ticks, p and n coprime and 0<p<n, one nested schedule realizes every row minimum of the same-sign Gaussian log loss. At fixed n and private variance v>0, when s uₛ tends to infinity and uₛ/s tends to zero, every optimum has vanishing common cost per port and limiting private cost v n(n²−1)/6. For odd n this is twice the isolated optimum.

If a residue increases without wrapping, the set assigned to the lower representative grows. At a wrap it shrinks. Keeping labels in a fixed order makes every change legal. This is the compatibility step between a row calculation and an actual history. Comparing an optimum with its cost at half the common variance isolates its common part without requiring uniqueness.

## Statement and scope

Each port returns to mode zero up to phase. There is no transfer or feedback. Noise is independent across ticks, with a common centered Gaussian and independent private Gaussians per tick. Visibility takes the norm after averaging the product. The cost is −2 log visibility. The formal period condition is p<n with coprime natural numbers, also covering the degenerate period one. The limit equalities allow v=0. Inverse walks, finite crossover, gcd simplification and the even-period sum are outside the recorded statements.

- Section 2, legality of nesting → `Clock.nested`
- Section 2, counts on each label → `Clock.counts`
- Theorem 1, attained minimum and counts → `Clock.exact`
- Equation (1), Gaussian expectation → `Clock.log_cost`
- Equations (1) and (2), optimum of negative log visibility → `Clock.physical_optimum`
- Theorem 2, both limits for every optimizer → `Clock.separate`
- Theorem 2, odd period → `Clock.doubled`

Read Challenge.lean first. Each intentional statement placeholder there is assigned to a proof in Solution.lean. The files are separate modules. They must not be imported together. The proof file contains no placeholders or custom axioms.

## Reproduce

Use Git, Elan and the exact toolchain in lean-toolchain. From this directory run

~~~sh
lake exe cache get Mathlib.Analysis.SpecialFunctions.Exp Mathlib.Data.Nat.ModEq Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Tactic.FieldSimp Mathlib.Data.Finset.Max Mathlib.Probability.Distributions.Gaussian.Real Mathlib.MeasureTheory.Integral.Pi
lake build
~~~

The cache command fetches the necessary Mathlib modules. Lake builds both targets and reports the expected statement placeholders only in Challenge. For independent comparison on Linux with bubblewrap available, follow the [starter verification script at the recorded revision](https://github.com/PalomarRegistry/PalomarTemplate/blob/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6/scripts/verify-comparator.sh) in a clean checkout. It adds the bundled NanoDa and con-ron kernels to the local verifier configuration. Local testing on Windows used separate compilation and export, followed by a statement comparison, an axiom check and all three kernels without Linux isolation. No registry verification is claimed.

## Mathematical background

- OpenAI model, [Arithmetic tensor geometry (11 December 2026)](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/README.md). Inspiration for arithmetic restrictions and operational costs; the Lean statements do not assume its theorems.

- Zanardi, P., Rasetti, M.. [Noiseless Quantum Codes](https://arxiv.org/abs/quant-ph/9705044).
- Szańkowski, Piotr, Trippenbach, Marek, Cywiński, Łukasz. [Spectroscopy of cross-correlations of environmental noises with two qubits](https://arxiv.org/abs/1507.03897).
- Jean Berstel, Aldo de Luca. [Sturmian words, Lyndon words and trees](https://doi.org/10.1016/S0304-3975(96)00101-6).
- Donald E. Knuth. [Two-Way Rounding](https://doi.org/10.1137/S0895480194264757).

The source note and its fingerprint, the exact proof mapping and the review record are in formalization.yaml. The configuration follows [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate/tree/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6) under its own [Apache-2.0 terms](https://github.com/PalomarRegistry/PalomarTemplate/blob/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6/LICENSE). The Lean repository is licensed under Apache-2.0. The standalone manuscript is not included in this repository or covered by that license. Bo Zhou ([ORCID](https://orcid.org/0009-0002-2407-244X)), Shanghai Jiao Tong University, initiated and directed the broader research and coordinated the exploration. Astra agents materially contributed to problem formulation, derivations, examples, formal proofs, literature searches and writing. The review is AI-led and machine-checked; no independent full human proof review or journal review is claimed.
