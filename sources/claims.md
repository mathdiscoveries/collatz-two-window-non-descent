# Mathematical Claims and Definitions: Two-Window Upper Bounds for Classical `3x + 1` Collatz Infinite Stopping Times

This document is the canonical mathematical claim specification for `collatz-two-window-non-descent`. It states every definition, numbered mathematical result (**11 numbered claims across 10 mathematical topics**: Theorems 1, 2, 4; Propositions 5, 6(a), 6(b); Lemmas 10–14), and **8 definition-instance non-vacuity checks** (which test individual definitions and are not counted as numbered results), together with the declared external dependency boundary and the mandatory errata against the frozen legacy Draft 3 manuscript.

---

## 1. Core Definitions

### 1.1 Shortcut Collatz Map and Parity Words

- **Shortcut map `T : ℕ → ℕ`:** `T(n) = n / 2` if `n` is even (`n % 2 = 0`), and `T(n) = (3n + 1) / 2` if `n` is odd.
- **Step parity `ε(n)` (`stepParity`):** Boolean parity bit `true` iff `n % 2 = 1`.
- **Length-`k` parity word `parityWord k n : Fin k → Bool`:** Bit `i` (`0 ≤ i < k`) is `ε(T^i(n))`.
- **Odd-step count `s_k(n)` (`oddCount`):** Recursively `s_0(n) = 0` and `s_{k+1}(n) = s_k(n) + 1_{T^k(n) ≡ 1 (mod 2)}`, counting odd inputs among `T^0(n), …, T^{k-1}(n)`.
- **Affine intercept `B_k(n)` (`affineOffset`):** Recursively `B_0(n) = 0` and `B_{k+1}(n) = 3 B_k(n) + 2^k` if `T^k(n)` is odd, else `B_k(n)`.
- **Infinite stopping time (`NeverDrops n`):** Non-strict condition `T^j(n) ≥ n` for every integer `j ≥ 1`.
- **Counting functions:**
  - `N_T(X) = #{n ∈ {1, …, X} : NeverDrops(n)}`.
  - `shellNeverDrops(k) = #{n ∈ [2^k, 2^{k+1}) : NeverDrops(n)}`.

### 1.2 Tilted Measures, Suffix Hamming Distance, and Disagreement Contraction

- **Bernoulli tilted mass (`tiltedMass p k n`):** `μ_p(k, n) = p^{s_k(n)} (1 - p)^{k - s_k(n)}`.
- **Suffix tilted mass (`suffixTiltedMass p r L n`):** `tiltedMass p L (T^r(n))`.
- **Parity-word Hamming distance (`hammingDist k a b`):** Number of indices `0 ≤ i < k` where `ε(T^i(a)) ≠ ε(T^i(b))`.
- **Suffix Hamming distance (`suffixHammingDist r L a b`):** `hammingDist L (T^r(a)) (T^r(b))`.
- **Coupling contraction factor (`couplingLambda p`):** `λ(p) = 2 √(p (1 - p))`.
- **Entropy functions:** With `p_0 = log_3 2 = (ln 2) / (ln 3)`:
  - Cross-entropy `crossEntropy(a, j, z) = j (-log_2 z) + (a - j) (-log_2 (1 - z))`.
  - Binary entropy `H_2(p) = crossEntropy(1, p, p) = -p log_2 p - (1 - p) log_2 (1 - p)` (with `0 log_2 0 = 0`).

### 1.3 Three-Place `{∞, 2, 3}` Subspace Hypothesis (Sole External Mathematical Dependency)

- **Normalized `p`-adic absolute value (`padicAbs p x`):** `0` for `x = 0`, and `p^{-v_p(|x|)}` for nonzero `x ∈ ℤ`.
- **Three-place linear-form product (`threePlaceProduct X Z`):** `|X - Z| · |Z| · |X Z|_2 · |X Z|_3`.
- **Quantitative three-place Subspace hypothesis `Subspace₃(δ, H₀, R)` (`ThreePlaceSubspaceHypothesis δ H₀ R`):** There exist `R` rational slopes `slopes : Fin R → ℚ` such that every primitive integer pair `(x, z) ∈ ℤ²` with `gcd(|x|, |z|) = 1`, `x ≠ 0`, `z ≠ 0`, `x ≠ z`, `max(|x|, |z|) ≥ H₀`, and
  `|x - z| · |z| · |x z|_2 · |x z|_3 < (x² + z²)^{-δ / 2}`
  lies on one of the `R` lines `z / x = slopes(i)`.
- **Trust boundary:** `Subspace₃(δ, H₀, R)` is an explicit theorem hypothesis (never an axiom). It encodes exclusively the conclusion of the quantitative `S`-adic Subspace Theorem of Schmidt (1972, 1989), Schlickewei (1990, 1992), Evertse (1996), and Evertse–Ferretti (*Annals of Mathematics* 177 (2013), 513–590, Theorem 3.1, pp. 522–525) for `n = 2`, `S = {∞, 2, 3}`, forms `{X - Z, Z}` at `∞` and `{X, Z}` at `2` and `3`. Instantiating `(H₀, R)` from Evertse–Ferretti (`R < 10^{58}`, `H₀ = 2^{80,000,000}` at `δ = 1 / 20,000,000`; `R < 10^{43}`, `H₀ = 2^{80,000}` at `δ = 1 / 20,000`) remains outside the formalization (`R` is an arbitrary finite natural number in the formal master theorems).

### 1.4 Survivor Sets, Candidate Shifts, Dyadic Pairs, and Wrap Separation

Let `e = 10^{-7}` and `p = log_3 2 = ln 2 / ln 3`.

- **Stage-1 fixed-height survivors `𝒩_k` (`stage1Survivors k`):** Starts `n ∈ [2^k, 2^{k+1})` satisfying `T^j(n) ≥ 2^{(1 - e) k}` for all `0 ≤ j ≤ k + ⌊0.515 k⌋`.
- **Untrimmed first-window survivors `A_k` (`firstWindowSurvivors k`):** Starts `n ∈ [2^k, 2^{k+1})` satisfying `2^i ≤ 3^{s_i(n)}` for every `0 ≤ i ≤ k`.
- **Balanced slice `A_{k, ⌈p k⌉}` (`balancedSlice k`):** `{n ∈ A_k : s_k(n) = ⌈p k⌉}`.
- **Dyadic-subgroup pair count `P_k` (`dyadicPairCount k`):** Number of pairs `(n, n') ∈ A_{k, ⌈p k⌉}²` with `(n - n') mod 2^k` lying in the subgroup `G_k = 2^{⌊H_2(p) k⌋} ℤ / 2^k ℤ` of `ℤ / 2^k ℤ`.
- **Collision count `C(A, f)` (`collisionCount A f`):** `#{(a, a') ∈ A × A : f(a) = f(a')}`.
- **Two-window product-prefix survivors `S_k` (`twoWindowSurvivors k`):** Starts `n ∈ [2^k, 2^{k+1})` satisfying `2^{(1 - e) i} ≤ 3^{s_i(n)}` for every `0 ≤ i ≤ k + ⌊0.508 k⌋`.
- **Candidate-shift geometry:**
  - `shiftRadius(k, e) = k · 2^{e k}`,
  - `shiftCenterBound(s, m) = (3 / 4) · 3^s / 2^m`,
  - `shiftSpacing(k, s, m) = 2^{k + m} / 3^s`,
  - `candidateShifts(k, s, m, e) = {d ∈ (-2^k, 2^k) ∩ ℤ : ∃ ν ∈ ℤ, |ν| ≤ shiftCenterBound(s, m) ∧ |d - ν · shiftSpacing(k, s, m)| ≤ shiftRadius(k, e)}`,
  - `CanInjectShifts(k, s, m, r, e)`: `d ↦ d mod 2^r` (Euclidean integer remainder) is injective on `candidateShifts(k, s, m, e)`.
- **Prefix split and slice eligibility:**
  - `twoWindowSplitR(σ, k, s) = ⌈(0.492 + (s / (p k) - 1) + 3 · 10^{-7} + σ) k⌉`,
  - `TwoWindowEligible(k, s)`: `2^{(1 - 10^{-7}) k} ≤ 3^s < 2^{1.012 k}`,
  - `Stage1Eligible(k, s)`: `2^{(1 - 10^{-7}) k} ≤ 3^s ≤ 2^{(1 + 0.0032) k}`.
- **Wrap separation `Sep_σ(k)` (`HasWrapSeparation σ k`):** With `m = ⌊0.508 k⌋` and `p = ln 2 / ln 3`, for every `s ≤ k` with `2^{(1 - 10^{-7}) k} ≤ 3^s < 2^{1.012 k}`, letting `δ = s / (p k) - 1` and `r = ⌈(0.492 + δ + 3 · 10^{-7} + σ) k⌉`, for any `n₁, n₁', n₂, n₂' ∈ S_k` all having `s_k(·) = s` such that `T^k(n₁) ≡ T^k(n₁') (mod 2^m)`, `T^k(n₂) ≡ T^k(n₂') (mod 2^m)`, and the integer shifts agree modulo `2^r`, namely `((n₁' - n₁) mod 2^r) = ((n₂' - n₂) mod 2^r)`, the exact integer shifts are equal: `n₁' - n₁ = n₂' - n₂`.

### 1.5 Continuous Two-Window Slice Exponents and Evertse–Ferretti Cap Formula

For slack `σ`, slice surplus `δ`, prefix surplus `d_r`, and `p = ln 2 / ln 3`:

- `ρ(σ, δ) = sliceRho(σ, δ) = 0.492 + δ + 3 · 10^{-7} + σ`,
- `ℓ(σ, δ) = sliceLen(σ, δ) = 1 - ρ(σ, δ)`,
- `A = slicePref(σ, δ, d_r, p) = p (ρ + d_r)`, `J = sliceSuf(σ, δ, d_r, p) = p (1 + δ) - A`,
- **Direct tilt exponent (`sliceDirect`):** `U(δ, d_r; σ; x, y) = crossEntropy(ρ, A, x) + crossEntropy(ℓ, J, y)`.
- **Near-collision tilt exponent (`sliceNear`):** `N(δ, d_r; σ; x, y, ξ, w₁, w₀) = U(δ, d_r; σ; x, y) + crossEntropy(J, ξ ℓ / 2, w₁) + crossEntropy(ℓ - J, ξ ℓ / 2, w₀) + max(0, ρ + d_r - 0.508) + 10^{-7}`.
- **Far-collision tilt exponent (`sliceFar`):** `F(δ, d_r; σ; x, ξ, q) = 2 crossEntropy(ρ, A, x) + ξ ℓ + crossEntropy(ℓ - ξ ℓ, J - ξ ℓ / 2, q)`.
- **Residue-menu tilt exponent (`sliceMenu`):** `M₂(δ; z₂) = crossEntropy(0.508, p (0.508 - δ - 1.508 · 10^{-7}), z₂)`.
- **Gibbs-optimal continuous branches:** With `y = J / ℓ`:
  - `U*(δ, d_r; σ) = contDirect = ρ H_2(A / ρ) + ℓ H_2(J / ℓ)`,
  - `M₂*(δ) = contMenu = 0.508 H_2(p (0.508 - δ - 1.508 · 10^{-7}) / 0.508)`,
  - `contNearMenu(σ, δ, d_r, p, ξ) = (U* + J H_2(ξ / (2 y)) + (ℓ - J) H_2(ξ / (2 (1 - y))) + max(0, ρ + d_r - 0.508) + 10^{-7} + M₂*) / 2`,
  - `contFarMenu(σ, δ, d_r, p, ξ) = (2 ρ H_2(A / ρ) + ξ ℓ + (1 - ξ) ℓ H_2((y - ξ / 2) / (1 - ξ)) + M₂*) / 2`.
- **Transcribed Evertse–Ferretti (2013, Theorem 3.1, `n = 2`, `|S| = 3`) exceptional-line cap formula (`ef2013Cap Q`):**
  `ef2013Cap(Q) = 4 · C(32 Q + 10, 2) · 10^9 · 2^{18} · (2 Q)^3 · ln(18 Q) · ln(2 Q ln 9)`.
  (Formal bounds on `ef2013Cap` certify the arithmetic of this transcribed formula; linking `ef2013Cap(Q)` to the hypothesis parameter `R` remains outside the formalization.)

---

## 2. Numbered Mathematical Results (11 Claims Across 10 Topics)

### Claim 1 — Theorem 1 (Tight-Slack `0.94476` Four-Part Master Theorem, Main)

Assuming solely `Subspace₃(1 / 20,000,000, H₀, R)` with `H₀ ≤ 2^{(49597 / 100000) · 2^{40}}`, there exist `R` integer band endpoints `K_i ≥ 2^{40}` (`i ∈ Fin R`) such that: (i) for every integer `k ≥ 2^{40}` outside `⋃_i [K_i, 3.041 K_i]`, `shellNeverDrops(k) ≤ 2^{0.94476 k}`; (ii) for every integer `X ≥ 2^{2 · 2^{40}}` outside `⋃_i [2^{K_i}, (2^{K_i})^{3.06}]`, `N_T(X) ≤ 5 X^{0.94476}`; (iii) for every real `X₁ ≥ 2^{2 · 2^{40}}`, there exists an integer `x ∈ [X₁, X₁^{3.2^{R + 1}}]` with `N_T(x) ≤ 5 x^{0.94476}`; and (iv) there exists a constant `C > 0` such that `N_T(X) ≤ C X^{0.94476}` for every integer `X ≥ 1`.

### Claim 2 — Theorem 2 (Wide-Slack `0.945` Four-Part Master Theorem, Main)

Assuming solely `Subspace₃(1 / 20,000, H₀, R)` with `H₀ ≤ 2^{(49597 / 100000) · 2^{40}}`, there exist `R` integer band endpoints `K_i ≥ 2^{40}` (`i ∈ Fin R`) such that: (i) for every integer `k ≥ 2^{40}` outside `⋃_i [K_i, 3.041 K_i]`, `shellNeverDrops(k) ≤ 2^{0.945 k}`; (ii) for every integer `X ≥ 2^{2 · 2^{40}}` outside `⋃_i [2^{K_i}, (2^{K_i})^{3.06}]`, `N_T(X) ≤ 5 X^{0.945}`; (iii) for every real `X₁ ≥ 2^{2 · 2^{40}}`, there exists an integer `x ∈ [X₁, X₁^{3.2^{R + 1}}]` with `N_T(x) ≤ 5 x^{0.945}`; and (iv) there exists a constant `C > 0` such that `N_T(X) ≤ C X^{0.945}` for every integer `X ≥ 1`.

### Claim 3 — Lemma 14 (Unconditional All-Shell Lagarias Bound, Main)

Unconditionally, for every integer `k ≥ 24`, `shellNeverDrops(k) ≤ 2^{(94995558 / 10^8) k}` (i.e., `2^{0.94995558 k}`).

### Claim 4 — Lemma 10 (Exact `k`-Step Shortcut Affine Formula, Supporting Lemma)

Unconditionally, for all natural numbers `k` and `n`, `2^k · T^k(n) = 3^{s_k(n)} · n + B_k(n)`.

### Claim 5 — Lemma 11 (2-Adic Dyadic-Shell Parity-Word Bijection, Supporting Lemma)

Unconditionally, for every natural number `k`, the map `r ↦ parityWord k (2^k + r)` from `Fin (2^k)` to `Fin k → Bool` is a bijection.

### Claim 6 — Lemma 12 (Shifted Bernoulli Suffix Coupling Bound, Supporting Lemma)

Unconditionally, for every real `q ∈ (0, 1)` and all natural numbers `r, L, a, d, H`, the sum over `u ∈ {0, …, 2^L - 1}` with `suffixHammingDist r L (a + u 2^r) (a + u 2^r + d) ≥ H` of `√(suffixTiltedMass q r L (a + u 2^r) · suffixTiltedMass q r L (a + u 2^r + d))` is at most `(λ(q))^H`.

### Claim 7 — Theorem 4 (Stage-1 Fixed-Height Shell Bound, Main)

Assuming solely `Subspace₃(1 / 20,000, H₀, R)` with `H₀ ≤ 2^{(49597 / 100000) · 2^{40}}`, there exist `k₀ ≥ 1` and `C > 0` such that `#𝒩_k ≤ C · 2^{0.9484 k}` for every `k ≥ k₀`, and there exists `C > 0` such that `N_T(X) ≤ C · X^{0.9484}` for every integer `X ≥ 1`.

### Claim 8 — Proposition 5 (Structural Obstructions and Quantitative Floors, Main)

Unconditionally, with `p = ln 2 / ln 3`, `H = H_2(p)`, and `θ = 1 - H`:
(a) Any rank `k₀` above which candidate shifts inject modulo `2^r` for all eligible slices exceeds `200,061` (two-window `σ = 10^{-4}`), `400,290` (Stage-1 `ρ₁ = 0.4882501`), `92,000,000` (two-window `σ = 10^{-7}`), and `290,000,000` (Stage-1 `ρ₁ = 0.4882002`); and at `k = 300,000,000`, for every `s` with `3^s ≥ 2^{(1 - 10^{-7}) k}`, `#candidateShifts(k, s, ⌊0.508 k⌋, 10^{-7}) / 2^{twoWindowSplitR(10^{-7}, k, s)} < 2^{-56}`.
(b) For all `k, a, b ∈ ℕ`, `⌊H k⌋ ≤ k` and `(a - b) mod 2^k ∈ G_k` holds iff `parityWord ⌊H k⌋ a = parityWord ⌊H k⌋ b`; there exist `p_*, q_* ∈ (0, 1)` satisfying `p_* = q_*² / (q_*² + (1 - q_*)²)` and `H p_* + θ q_* = p` maximizing `H H_2(u) + 2 θ H_2(v)` over `u, v ∈ [0, 1]` with `H u + θ v = p`, with `q_* ∈ (0.5683675, 0.5683676)`, `E = H H_2(p_*) + 2 θ H_2(q_*) ∈ (0.998695, 0.998698)` exceeding `1 - θ²`, `P_k ≤ 2 (k + 1) 2^{E k}` for all `k`, `c 2^{E k} ≤ (k + 1)^6 P_k` for some `c > 0` and all `k ≥ k₀`, and `(log_2 P_k) / k → E` as `k → ∞`; for every `t ∈ ℕ`, `T^3(8t + 4) = T^3(8t + 5) = 3t + 2`; and for every `k ≥ 3` and every real `u > 0`, `u (1 + u)^{k - 3} ≤ ∑_{0 ≤ n < 2^k} u^{(s_k(n) + s_k(n + 1)) / 2}`.
(c) For every `k ≥ 1`, `C(k, ⌈p k⌉) / k ≤ #A_k`; for every `k ≥ 10`, every `A ⊇ A_k`, every nonempty finite set `S`, and every map `f : ℕ → β`, `2^{(H / 2) k - log_2(k + 1) - 1} ≤ √(|S| · C(A, f))`; and `H / 2 ∈ (0.4749775, 0.474978)`.

### Claim 9 — Lemma 13 (Wrap-Separation Failure Produces a 3-Place Subspace Witness, Supporting Lemma)

Unconditionally, for `σ ∈ {10^{-4}, 10^{-7}}`, `H₀ ≤ 2^{(49597 / 100000) · 2^{40}}`, and every integer shell `k ≥ 2^{40}`, either `Sep_σ(k)` (`HasWrapSeparation σ k`) holds or there exist nonzero integers `X ≠ Z` such that, letting `g = gcd(|X|, |Z|)`, `max(|X / g|, |Z / g|) ≥ H₀`, `threePlaceProduct(X, Z) < ((X / g)² + (Z / g)²)^{-(σ / 2) / 2}`, `|X| ≤ 2^{1.50801 k}`, and `|Z / X - 1| ≤ 2^{-0.49597 k}`.

### Claim 10 — Proposition 6(a) (Continuous Saddle Sharpness of `0.94476`, Main)

Unconditionally, at `σ = 10^{-7}` and `p = ln 2 / ln 3`:
1. At the critical ridge `(δ, d_r) = (0.01030, 0.00806)`, letting `y = J / ℓ`, there exists a unique crossing `ξ_* ∈ (0, 2 y (1 - y))` where `contNearMenu(σ, δ, d_r, p, ξ_*) = contFarMenu(σ, δ, d_r, p, ξ_*)`, satisfying `0.944756372 < contNearMenu(σ, δ, d_r, p, ξ_*) < 0.944756373` (hence collision-branch gap `0.94476 - V_coll < 3.63 × 10^{-6}`), `contDirect(σ, δ, d_r, p) > 0.94475578`, and `V_coll ≤ max((N + M₂)/2, (F + M₂)/2)` over all valid collision tilt tuples `(x, y, ξ, w₁, w₀, q, z₂)` (`x, y, w₁, w₀, q, z₂ ∈ (0, 1)`, `w₁ + w₀ ≤ 1`, `ξ ∈ ℝ`).
2. At the balanced minimax ridge `(δ, d_r) = (0.010300, 0.008046)`, for every valid tilt tuple `(x, y, ξ, w₁, w₀, q, z₂)` (`x, y, w₁, w₀, q, z₂ ∈ (0, 1)`, `w₁ + w₀ ≤ 1`, `ξ ∈ ℝ`), the full two-window slice exponent satisfies `min(U, max((N + M₂)/2, (F + M₂)/2)) > 0.94475618` (certifying scheme-level sharpness `0.94476 - V_scheme < 3.82 × 10^{-6} < 4.5 × 10^{-6}`).

### Claim 11 — Proposition 6(b) (Quantitative `σ`-Trade-Off Curve and Negative Resolution of `0.947`, Main)

Unconditionally, with `p = ln 2 / ln 3`, across the five Subspace slacks `σ ∈ {10^{-7}, 10^{-4}, 10^{-3}, 5 · 10^{-3}, 10^{-2}}`:
1. **Transcribed Evertse–Ferretti line-cap arithmetic:** `ef2013Cap(20,000,000) < 10^{58}`, `ef2013Cap(20,000) < 10^{43}`, `ef2013Cap(2,000) < 10^{38}`, `ef2013Cap(400) < 10^{34}`, `ef2013Cap(200) < 10^{32} < 3 · 10^{32}`, `ef2013Cap(20,000) / ef2013Cap(200) > 10^{10}`, `4 · 20,000 = 80,000`, and `4 · 200 = 800`.
2. **Uniform 2D covers across all five slacks:** For every `(δ, d_r) ∈ [-10^{-7}, 0.012] × [-10^{-7}, 1]` and each `σ ∈ {10^{-7}, 10^{-4}, 10^{-3}, 5 · 10^{-3}, 10^{-2}}`, there exists a valid tilt tuple `(x, y, ξ, w₁, w₀, q, z₂)` (`x, y, ξ, w₁, w₀, q ∈ (0, 1)`, `w₁ + w₀ ≤ 1`, `z₂ ∈ [1/2, 1)`) giving `min(U, max((N + M₂)/2, (F + M₂)/2))` strictly below `0.94476`, `0.9449`, `0.9452`, `0.9463`, and `0.9476` respectively.
3. **Uniform 2D saving at `σ = 10^{-2}`:** `H_2(p) - 0.9476 > 0.002355` and `H_2(p) - 0.9476 > 40,300,000 × (5.84 × 10^{-11})` (`> 4.03 × 10^7 ×` Nashida's saving).
4. **Matching global 2D minimax ridge peak lower bounds across all five slacks:** For every valid tilt tuple (`x, y, w₁, w₀, q, z₂ ∈ (0, 1)`, `w₁ + w₀ ≤ 1`, `ξ ∈ ℝ`), `min(U, max((N + M₂)/2, (F + M₂)/2))` strictly exceeds `0.94475618` at `(σ, δ, d_r) = (10^{-7}, 0.010300, 0.008046)`, `0.944783` at `(10^{-4}, 0.010219, 0.008483)`, `0.945038` at `(10^{-3}, 0.009711, 0.008377)`, `0.946162` at `(5 · 10^{-3}, 0.007491, 0.007466)`, and `0.947532` at `(10^{-2}, 0.004701, 0.006898)` (settling negatively the question of whether a uniform 2D cover below `0.947` exists at `σ = 10^{-2}`).
5. **Labeled single-slice direct-branch evaluation at `(0.00660, 0.00400)`, `σ = 10^{-2}`:** There exist `x, y ∈ (0, 1)` with `sliceDirect(10^{-2}, 0.00660, 0.00400, p, x, y) < 94667843 / 10^8`, giving a single-slice direct difference `H_2(p) - sliceDirect > 0.003277 > 56,000,000 × (5.84 × 10^{-11})` (this is a single-slice direct-branch value only and does not yield a uniform 2D saving).

---

## 3. Definition-Instance Non-Vacuity Checks (8 Checks; Not Counted as Numbered Results)

1. **Sanity 1 (`NeverDrops 1`):** `1` has infinite stopping time under `T` (`T(1) = 2`, `T(2) = 1`, so `T^j(1) ≥ 1` for all `j ≥ 1`).
2. **Sanity 2 (`¬ NeverDrops 3`):** `3` has finite stopping time under `T` (`T^4(3) = 2 < 3`).
3. **Sanity 3 (`3 ∈ 𝒩_1`):** `3` belongs to the Stage-1 fixed-height survivor set `stage1Survivors(1)`.
4. **Sanity 4 (`3 ∈ A_1`):** `3` belongs to the untrimmed first-window survivor set `firstWindowSurvivors(1)`.
5. **Sanity 5 (`0 ∈ candidateShifts`):** For all `k, s, m ∈ ℕ` and `e ∈ ℝ`, `0` belongs to `candidateShifts(k, s, m, e)`.
6. **Sanity 6 (`TwoWindowEligible 200061 126225`):** The witness slice `(k, s) = (200061, 126225)` satisfies `TwoWindowEligible(200061, 126225)`.
7. **Sanity 7 (`Stage1Eligible 400290 253363`):** The witness slice `(k, s) = (400290, 253363)` satisfies `Stage1Eligible(400290, 253363)`.
8. **Sanity 8 (`3 ∈ S_1`):** `3` belongs to the two-window product-prefix survivor set `twoWindowSurvivors(1)`.

---

## 4. Legacy Draft 3 Errata and Prior Trust-Boundary Supersession (Mandatory Stage B Draft 4 Fixes)

The frozen legacy manuscript `paper/draft3/hughes-collatz-two-window-draft3.tex` and its pinned `paper/draft3/trust-boundary.json` (which recorded `7/10` main claims in Lean, listing `thm_stage1` and `prop_limits` as `written` and `prop_saddle` as `cert_only`) are superseded by this hardened pure-kernel Lean 4 formalization: all **10 of 10** main topics (**11 numbered claims**: Theorems 1, 2, 4; Propositions 5, 6(a), 6(b); Lemmas 10–14) plus all **8** non-vacuity checks (**19 compared declarations total**) are now proved in pure-kernel Lean 4 (`0` avoidable written or cert-only main claims; `ThreePlaceSubspaceHypothesis` is the sole irreducible external literature hypothesis). In addition, `paper/draft3/hughes-collatz-two-window-draft3.tex` contains specific discrepancies caught during formalization and audit that Stage B must correct in Draft 4:

1. **RED-2 (Proposition 6(a) precision & degenerate interval):**
   - Draft 3 printed `[0.944756372, 0.944756372]` (truncated identical endpoints from `recompute.py`'s downward truncation `fmt_dec`); Draft 4 must print the open interval `(0.944756372, 0.944756373)`.
   - Draft 3 attributed the `3.63 × 10^{-6}` sharpness figure to the entire `β = 0.508` Cauchy–Schwarz scheme; at `(0.01030, 0.00806)`, the direct branch satisfies `U* ≈ 0.94475578 < V_coll` (`gap ≈ 4.22 × 10^{-6}`). Draft 4 must attribute `< 3.63 × 10^{-6}` specifically to the collision branch `V_coll`, and state the scheme-level sharpness as `< 3.82 × 10^{-6} < 4.5 × 10^{-6}` at the balanced minimax ridge `(0.010300, 0.008046)` (`V > 0.94475618`).
2. **RED-3 & N6 (Proposition 6(b), Table 2, Figure 4, and Open Question #4):**
   - Draft 3 claimed a "saddle saving `≥ 0.003277`" (`> 5.6 × 10^7 ×` Nashida) at `σ = 10^{-2}`, printed five "Saddle `V(σ) ≤`" entries in Table 2 (`0.944755, 0.944774, 0.944968, 0.945753, 0.946678`) that ALL sit below the proved 2D minimax ridge lower bounds (`> 0.94475618, > 0.944783, > 0.945038, > 0.946162, > 0.947532`), and posed Open Question #4 asking for a uniform 2D cover below `0.947` at `σ = 10^{-2}`.
   - Claim 11 Part 4 refutes Open Question #4 (`V > 0.947532` at `(0.004701, 0.006898)` for every valid tilt tuple), proving no uniform 2D cover below `0.947` exists. Draft 4 must replace Table 2's trade-off row, Proposition 6(b), its proof, and Figure 4's saving axis with the certified uniform 2D covers (`< 0.94476, < 0.9449, < 0.9452, < 0.9463, < 0.9476`), the matching ridge lower bounds, the certified uniform `σ = 10^{-2}` saving `> 0.002355 > 4.03 × 10^7 ×` Nashida, and report Open Question #4 as settled negatively (either removing or clearly labeling the `0.94667843` value at `(0.00660, 0.00400)` as a single-slice direct evaluation only).
3. **RED-1 (Lemma 13 `Sep_σ(k)` alignment — already resolved in the formal specification):**
   - `HasWrapSeparation` has been strengthened from two prefix congruences to the exact single shift congruence `((n₁' - n₁) mod 2^r) = ((n₂' - n₂) mod 2^r)` stated in Draft 3 Lemma 13 and Table 1, eliminating the discrepancy completely.
4. **Non-blocking G1/G2 disclosure notes for Draft 4 (N1, N2, N3, N4):**
   - **N1:** State `Subspace₃(1 / 20,000, H₀, R)` explicitly in the theorem statement of Theorem 4 (matching Theorems 1 and 2).
   - **N2:** Note clearly in Proposition 5 which printed digits are formally enclosed (`q_* ∈ (0.5683675, 0.5683676)`, `E ∈ (0.998695, 0.998698)`, `H / 2 ∈ (0.4749775, 0.474978)`) versus high-precision numerical expansions (`recompute.py`).
   - **N3:** Describe the formal verification of `ef2013Cap` as certifying the arithmetic of the transcribed Evertse–Ferretti (2013, Theorem 3.1) bound formula (not deriving Theorem 3.1 from first principles or linking `ef2013Cap` to `R`).
   - **N4:** Keep explicit that instantiating `R < 10^{58}` and `R < 10^{43}` from Evertse–Ferretti lies outside the formalization.
