# Classical $3x+1$ Collatz Infinite Stopping Times: Conditional Two-Window Ineffective Upper Bound $N_T(X) = O(X^{0.94476})$ (Under Three-Place Subspace Hypothesis)

Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization proving, conditionally on the explicit three-place $\{\infty, 2, 3\}$ Subspace Theorem parameter `ThreePlaceSubspaceHypothesis` (never axiomatized; instantiated outside Lean by Evertse–Ferretti 2013 Theorem 3.1), the two-window ineffective upper bounds $N_T(X) = O(X^{0.94476})$, $N_T(X) = O(X^{0.945})$, and Stage-1 fixed-height bound $\#\mathcal{N}_k = O(2^{0.9484 k})$, $N_T(X) = O(X^{0.9484})$ for the count $N_T(X)$ of integers $1 \le n \le X$ with infinite stopping time under the classical shortcut Collatz map $T(n) = n/2$ ($n$ even), $(3n+1)/2$ ($n$ odd), together with unconditional proofs of all structural propositions, saddle-sharpness certificates, and five-slack trade-off covers.

- **Author / Maintainer:** Tyler B. Hughes
- **Provenance & review status:** Generated and checked by AI systems. Unrefereed. No human mathematician has yet refereed the proof. Local Lean 4 kernel checks (`lake build`, `CollatzTwoWindow/Verify.lean`, and local specification comparisons recorded in `CollatzTwoWindow/receipt.json`) have been run; independent Palomar Comparator verification of `Solution.lean` against `Challenge.lean` and automated editorial review take place in the Palomar submission pipeline after submission.
- **Companion page & working draft:** https://mathdiscoveries.org/results/collatz-two-window-non-descent

## What is formally verified (10/10 topics, 11 numbered results, 19 compared declarations)

- `CollatzTwoWindowChallenge.collatz_two_window_tight_094476_master`: Four-part bound at exponent `0.94476` (via a 401-leaf `decide +kernel` BSP cover), parameterized explicitly by `ThreePlaceSubspaceHypothesis (1 / 20000000) H₀ R` and `H₀ ≤ 2^((49597 / 100000) * 2^40)`.
- `CollatzTwoWindowChallenge.collatz_two_window_wide_0945_master`: Four-part bound at exponent `0.945` (via a 202-leaf BSP cover), parameterized explicitly by `ThreePlaceSubspaceHypothesis (1 / 20000) H₀ R` and `H₀ ≤ 2^((49597 / 100000) * 2^40)`.
- `CollatzTwoWindowChallenge.collatz_stage1_fixed_height_master`: Stage-1 fixed-height shell bound `#𝒩_k ≤ C 2^(0.9484 k)` (`k ≥ k₀`) and `N_T(X) ≤ C X^0.9484`, parameterized explicitly by `ThreePlaceSubspaceHypothesis (1 / 20000) H₀ R` and `H₀ ≤ 2^((49597 / 100000) * 2^40)`.
- `CollatzTwoWindowChallenge.all_shell_neverDrops_le`: Unconditional all-shell bound `shellNeverDrops k ≤ 2^(0.94995558 k)` for every `k ≥ 24`.
- `CollatzTwoWindowChallenge.two_pow_mul_iterate`, `parityWord_bijective_shell`, `suffix_shifted_bernoulli_far_bound`, and `wrap_separation_failure_witness`: Unconditional shortcut affine trajectory, 2-adic shell parity bijection, shifted Bernoulli tree suffix coupling bound, and wrap-separation failure witness.
- `CollatzTwoWindowChallenge.prop_limits`: Unconditional pigeonhole onset floors and `k = 300,000,000` cutoff, dyadic-subgroup prefix equivalence and balanced-slice pair exponent `E ∈ (0.998695, 0.998698)`, shift-1 coalescence and autocorrelation, and cycle-lemma / Cauchy–Schwarz self-collision floors.
- `CollatzTwoWindowChallenge.prop_saddle_sharpness` and `prop_saddle_tradeoff`: Unconditional exact continuous saddle sharpness at `(0.01030, 0.00806)` (`∈ (0.944756372, 0.944756373)`) and balanced minimax ridge `(0.010300, 0.008046)` (`> 0.94475618`), plus across all five Subspace slacks `σ ∈ {10^{-7}, 10^{-4}, 10^{-3}, 5·10^{-3}, 10^{-2}}`, the arithmetic of the transcribed Evertse–Ferretti line-cap formula (`ef2013Cap`), five pure-kernel 2D BSP uniform covers (`0.94476, 0.9449, 0.9452, 0.9463, 0.9476`), five matching 2D minimax ridge peak lower bounds, and the labeled single-slice direct evaluation at `(0.00660, 0.00400)`, `σ = 10^{-2}`.
- Eight non-vacuity sanity checks: `neverDrops_one`, `not_neverDrops_three`, `three_mem_stage1Survivors_one`, `three_mem_firstWindowSurvivors_one`, `three_mem_twoWindowSurvivors_one`, `zero_mem_candidateShifts`, `twoWindowEligible_200061`, and `stage1Eligible_400290`.

All 308 audited declarations in `CollatzTwoWindow/Verify.lean` (289 library `CollatzTwoWindow.*` declarations plus 19 `CollatzTwoWindowChallenge.*` API bridge declarations in `Solution.lean` and the proof library) compile with zero `sorry` (`Challenge.lean` holds the intentional Palomar Comparator `sorry` placeholders), zero `native_decide`, zero custom axioms, and depend solely on Lean's three standard axioms `{propext, Classical.choice, Quot.sound}`. The quantitative three-place Subspace Theorem (Schlickewei 1990/1992; Evertse–Ferretti 2013 Theorem 3.1) is passed explicitly as a `structure` parameter and is not axiomatized or proved inside Lean (nor is `ef2013Cap` linked to `R` inside Lean).

## Build & verify

```sh
lake build
lake env lean CollatzTwoWindow/Verify.lean
lake comparator --inadvisably-no-sandbox --config comparator.json
```

## Prior Work and Antecedents

- **Jan-Hendrik Evertse and Roberto G. Ferretti**, *"A further improvement of the Quantitative Subspace Theorem"* (`https://doi.org/10.4007/annals.2013.177.2.4`) — Read Theorem 3.1 (pp. 522-525) in open-access full text. Provides the external quantitative three-place Subspace Theorem instantiation parameterized as ThreePlaceSubspaceHypothesis (never axiomatized in Lean).
- **Jeffrey C. Lagarias**, *"The 3x + 1 Problem and Its Generalizations"* (`https://doi.org/10.1080/00029890.1985.11971528`) — Read in primary scanned journal pages (pp. 9, 11-12, Theorems D and F). Establishes the effective one-window benchmark N_T(X) <= c_1 X^(H_2(log_3 2)) improved here via the two-window Subspace method.
- **Riho Terras**, *"A stopping time problem on the positive integers"* (`https://doi.org/10.4064/aa-30-3-241-252`) — Read in open-access full text (pp. 241-252). Introduces the 2-adic parity bijection and proves density-one finite stopping time.
- **Hans Peter Schlickewei**, *"The number of subspaces occurring in the p-adic subspace theorem in diophantine approximation"* (`https://doi.org/10.1515/crll.1990.406.44`) — Read Section 1 (pp. 44-47) in open-access full text. Earlier quantitative p-adic Subspace Theorem yielding explicit exceptional-subspace counts.
- **H. Nashida**, *"A strict improvement of the Terras-type bound for integers with long Collatz stopping times"* (`https://doi.org/10.5281/zenodo.23019994`, Zenodo preprint rev. 7, 2026) — Background benchmark (Proposition 15.5, Corollary 17.4, Section 14) reporting an effective exponent saving of `5.84 × 10^{-11}` over Lagarias (1985, Theorem F). Lean checks only the pure real-arithmetic ratios against the transcribed constant `584 / 10^13`; attribution and comparability rest on the cited preprint outside Lean.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `source_sha256` records reader-copy edits, and `dossier_sha256` records Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts are reissued on each recertification, so their digests can differ from the printed ones.
