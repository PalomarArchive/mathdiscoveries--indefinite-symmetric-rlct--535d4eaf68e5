# IndefiniteSymmetricRlct (Lean 4)

> Generated and machine-checked by AI systems. No human mathematician has yet refereed the proof.

Standalone pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization of the exact Real Log Canonical Threshold (RLCT), global and pointwise rank-stratum multiplicity, compact-domain scaling, and signature phase transitions for indefinite symmetric matrix factorization `K_{p,q,M_0}(U, V) = ||U^T U - V^T V - M_0||_F^2`, pure PSD Gram factorization (recovering Treisman 2026, Proposition 5.1, and the noiseless Gram exponent corresponding to the undercomplete PPCA slice of Drton, McCormack, and Windisch 2026 minus the scalar-noise contribution of `1/2`), bias-free fixed-unit-readout zero-target two-matrix bilinear models, and homogeneous fixed-sign quadratic networks under standard Gaussian squared L^2 loss.

Companion write-up and archive: <https://mathdiscoveries.org/results/indefinite-symmetric-rlct>.

## Compared Declarations (12 Main Results + 2 Supporting Propositions = 14 of 14 Exact)

All 14 declarations listed in `comparator.json` (12 main theorems/corollaries plus 2 supporting propositions, `zeroTarget_psd_base` and `gaussianQuadPopLoss_eq_integral`, marked as supporting below) are specified in `Challenge.lean` and proved in `IndefiniteSymmetricRlct` (re-exported by `Solution.lean`). In `IndefiniteSymmetricRlct/fidelity.json`, all 14 compared declarations carry `is_main: true` to track full 14-of-14 Comparator coverage rather than main-vs-supporting result role:

1. `IndefiniteSymmetricRlct.zeroTarget_psd_base` *(supporting Proposition 4)*
2. `IndefiniteSymmetricRlct.zeroTarget_global_rlct` *(Theorem 5)*
3. `IndefiniteSymmetricRlct.nonzeroTarget_zero_rank_classification` *(Theorem 6)*
4. `IndefiniteSymmetricRlct.nonzeroTarget_local_rlct_stratum` *(Theorem 7)*
5. `IndefiniteSymmetricRlct.nonzeroTarget_global_compact_rlct` *(Theorem 8)*
6. `IndefiniteSymmetricRlct.nonzeroTarget_cube_rlct` *(Corollary 9)*
7. `IndefiniteSymmetricRlct.nonzeroTarget_maximalRank_compact_rlct` *(Theorem 10)*
8. `IndefiniteSymmetricRlct.gaussianQuadPopLoss_eq_integral` *(supporting Proposition 12)*
9. `IndefiniteSymmetricRlct.psdGram_exact_rlct` *(Corollary 13)*
10. `IndefiniteSymmetricRlct.bilinearMLP_exact_rlct` *(Corollary 14)*
11. `IndefiniteSymmetricRlct.fixedSignQuadNN_exact_rlct` *(Corollary 15)*
12. `IndefiniteSymmetricRlct.real_gt_half_symDim_iff` *(Corollary 16)*
13. `IndefiniteSymmetricRlct.negative_neuron_strict_decrease` *(Corollary 17)*
14. `IndefiniteSymmetricRlct.target_signature_splitting_witnesses` *(Corollary 18)*

## Verification Surface

- `Challenge.lean`: Frozen specification containing all 21 Challenge definitions (the public specification surface, distinct from the 70 custom definitions across the broader implementation library inventoried in `IndefiniteSymmetricRlct/receipt.json`) and all 14 compared declarations (12 main results and 2 supporting propositions).
- `Solution.lean`: Re-exports `IndefiniteSymmetricRlct` without introducing additional axioms or `sorry`.
- `comparator.json`: Lists all 14 compared declarations under permitted axioms `propext`, `Classical.choice`, and `Quot.sound` (`0 sorry` outside `Challenge.lean`, `0 native_decide`).
- `IndefiniteSymmetricRlct/Sanity.lean`: 50 named theorems: 16 affirmative and 23 negative definition checks across the 21 specification definitions, plus 11 hypothesis-satisfiability witnesses covering all 11 binder-bearing compared declarations (the remaining 3 are closed propositions).
- `IndefiniteSymmetricRlct/Verify.lean` and `IndefiniteSymmetricRlct/axioms.out`: `#print axioms` reports for 261 explicitly listed public theorems and lemmas (14 compared + 247 helper lemmas, excluding the 50 `Sanity.lean` declarations).
- `IndefiniteSymmetricRlct/receipt.json` and `IndefiniteSymmetricRlct/fidelity.json`: Recorded package-side Lean 4 kernel verification receipt (`14` theorem statements and `21` Challenge definitions compared against `Challenge.lean`, `70` custom definitions inventoried across the broader implementation library; official Palomar Comparator verification pending) and automated statement-fidelity assessment (`14 of 14` compared declarations exact, `0` blocking findings, `21 of 21` Challenge definition domain-model checks exact, `32 of 32` merged footguns verified safe; `fidelity.json` sets `is_main: true` on all 14 compared declarations to track full 14-of-14 Comparator coverage, while the companion preprint and release metadata distinguish 12 main results and 2 supporting propositions, `zeroTarget_psd_base` and `gaussianQuadPopLoss_eq_integral`).

## Build and Comparator Replay

```sh
lake build IndefiniteSymmetricRlct Challenge Solution IndefiniteSymmetricRlct.Sanity
lake env lean IndefiniteSymmetricRlct/Verify.lean
```

To verify `Challenge.lean` against `Solution.lean` via `comparator.json`, run the Lean `comparator` tool on `comparator.json` after building `Challenge` and `Solution`.

## Prior Work

Key motivating and related works logged in the literature search:

- Z. Treisman, *Arcs, varieties of complexes, and the learning coefficient of reduced-rank regression* (2026), `arXiv:2612.21638` (Theorems A and A' prove pointwise local RLCTs and rank-dependent multiplicity drops `2 -> 1` at constant `lambda` for rectangular reduced-rank regression, where at `H = 1, M = N` and zero target, setting `x = u - v, y = u + v` gives `(1/2)||xy^T||_F^2 <= K_{1,1,0} <= ||xy^T||_F^2` with the same zero set; Proposition 5.1 proves the exact local RLCT and multiplicity `m = 1` for pure PSD symmetric Gram factorization `||WW^T - C||_F^2` across all feasible ranks and widths, including overcomplete `p >= N`, matching `psdGram_exact_rlct`; general indefinite signatures `p, q >= 1` are not treated).
- M. Drton, A. McCormack, and D. Windisch, *Asymptotics for Model Selection in Probabilistic Principal Component Analysis* (2026), `arXiv:2608.23513` (Theorem 4.1 proves the pure PSD `q = 0, p < N` PPCA slice with isotropic noise).
- M. Drton, E. Gross, D. Kosta, A. Leykin, A. McCormack, S. Sullivant, and D. Windisch, *Singular Learning Theory for Factor Analysis* (2025/2026), `arXiv:2511.15419` (studies learning coefficients for pure PSD factor analysis with free diagonal noise at generic `r`-factor targets; Theorems 1.1 and 4.8 state `[p(k+2)+r(p-k+1)]/4` alongside saturated cases in Lemma 3.4(2) and Proposition 5.1 such as `p = 2, k = r = 1` giving `3/2`).
- M. Aoyagi and S. Watanabe, *Stochastic complexities of reduced rank regression in Bayesian estimation*, Neural Networks 18(7) (2005), 924-933, `doi:10.1016/j.neunet.2005.03.014`.
- M. Aoyagi, *Consideration on the learning efficiency of multiple-layered neural networks with linear units*, Neural Networks 172 (2024), 106132, `doi:10.1016/j.neunet.2024.106132` (primary source for bias-free deep linear network RLCTs).
- M. Aoyagi, *Singular leaning coefficients and efficiency in learning theory* (2025), `arXiv:2501.12747` (Section 4, Theorem 4 extends Aoyagi 2024 with affine output-bias thresholds adding `H^(1)/2`, and Section 5 treats ReLU layers).
- B. Cullen, S. Estan-Ruiz, R. Danait, and J. Li, *A Basin-Selection Perspective on Grokking via Singular Learning Theory* (2026), `arXiv:2603.01192` (Section 4, Theorem 4.1 and Appendix G, Theorems G.1, G.2, and G.9 derive generic smooth secant-variety local learning coefficients for quadratic networks with trainable output weights and biased scalar models, matching the homogeneous symmetric tangent dimension `r(2N-r+1)/4` at full-rank smooth points without excess-width cancellation strata, balanced-signature logarithms, or the radius dichotomy).
- A. Mnih and G. Hinton, *Three new graphical models for statistical language modelling*, Proceedings of the 24th International Conference on Machine Learning (ICML 2007), 641-648, `doi:10.1145/1273496.1273577` (early bilinear/multiplicative gating units in language modeling, cited by Dauphin et al. 2017 and Shazeer 2020).
- Y. N. Dauphin, A. Fan, M. Auli, and D. Grangier, *Language Modeling with Gated Convolutional Networks* (2016; ICML 2017), `arXiv:1612.08083` (Section 5.3 formulates bilinear layers `(X * W + b) odot (X * V + c)` as a product of two affine branches).
- N. Shazeer, *GLU Variants Improve Transformer* (2020), `arXiv:2002.05202` (Section 2, eq. (6) formulates bias-free projected bilinear feed-forward sublayers `(xW odot xV)W_2`).
- M. T. Pearce, T. Dooms, A. Rigg, J. M. Oramas, and L. Sharkey, *Bilinear MLPs enable weight-based mechanistic interpretability* (2024; ICLR 2025), `arXiv:2410.08417` (Section 2 analyzes weight-based mechanistic interpretability via symmetric quadratic interaction matrices).
- M. Saito, *On real log canonical thresholds* (2007), `arXiv:0707.2308`.
- T. Jaudon, *Real log canonical thresholds and real log canonical thresholds with signs* (2026), `arXiv:2611.17004`.
- S. Watanabe, *Algebraic Geometry and Statistical Learning Theory*, Cambridge University Press (2009), `doi:10.1017/CBO9780511800474`.
- K. Rao, *Evidence Slopes and Effective Dimension in Singular Linear Models* (2026), `arXiv:2601.01238`.
- G. Sergeant-Perthuis, E. Tsigaridas, and J. Tsukahara, *Exact Algebraic Computation of Learning Coefficients for Two-Dimensional Singular Models* (2026), `arXiv:2608.20183`.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
