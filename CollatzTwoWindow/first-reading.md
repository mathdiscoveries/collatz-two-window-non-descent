# Blind first reading: `CollatzTwoWindowChallenge` (module `Challenge`)

Seat: lean-backtranslator-blind (claude-opus-5-5, anthropic). Source read: `fidelity-packet.json` only.

## 1. Packet identity

| Item | Value |
|---|---|
| Canonical JSON SHA-256 (recomputed) | `0d255647363d558b1d4021ce9744e9e6e9e63b07829f736ec5492f91a56b2223` (matches the brief) |
| Raw file SHA-256 (recomputed) | `6cfd11de158c9adaf4c14e6febc1293a9bbebfbe6133c9691f1335ab9c9eeb11` (matches the brief) |
| Definitions / structures | 46 (45 `def` + 1 `structure`) |
| Theorems | 19 |
| Kernel footguns | 49 |

Full per-item English is in `backtranslation.json` (46 definitions, 19 renderings, validated programmatically).

## 2. Definitions, grouped

**Shortcut Collatz map and parity words.** `T n = n/2` for even n, `(3n+1)/2` for odd n (Nat floor division, exact on the odd branch). `T 0 = 0`. `stepParity` means "is odd". `parityWord k n : Fin k → Bool` lists the parities of `n, T n, …, T^[k-1] n`. `oddCount k n` counts the odd values among those k (so it is always at most k). `affineOffset` is the additive offset, defined by recursion, in `2^k T^[k] n = 3^{oddCount} n + offset`. `hammingDist k a b` counts the positions where two parity words differ. `suffixHammingDist r L a b` does the same after r steps. `NeverDrops n` means `∀ j ≥ 1, n ≤ T^[j] n`, with a weak inequality. `N_T X` counts `n ∈ [1, X]` and `shellNeverDrops k` counts `n ∈ [2^k, 2^{k+1})`.

**Tilted measures and Hamming coupling.** `tiltedMass p k n = p^{oddCount}(1-p)^{k - oddCount}` uses Nat subtraction, which never truncates here because `oddCount ≤ k`. `p` is unconstrained. `suffixTiltedMass` is the same after r steps. `couplingLambda p = 2√(p(1-p))`, and `Real.sqrt` gives 0 on negative inputs.

**Entropy primitives.** `crossEntropy a j z = j(-log₂ z) + (a-j)(-log₂(1-z))` and `binEntropy p = crossEntropy 1 p p`. `Real.logb 2` is 0 at 0 and uses `log|x|` for negative x. No `0 ≤ j ≤ a` guard exists: if j falls outside `[0, a]`, then `crossEntropy` is unbounded below for `z ∈ (0,1)`.

**3-place product and `ThreePlaceSubspaceHypothesis`.** `padicAbs p x = p^{-v_p(|x|)}` for x ≠ 0 and 0 at 0, computed with `padicValNat` on `natAbs`. `threePlaceProduct X Z = |X−Z|·|Z|·|XZ|₂·|XZ|₃` is asymmetric (it has no `|X|` factor). `ThreePlaceSubspaceHypothesis δ H₀ R` is a **`structure` (Type), not a proved statement**. Three master theorems take it as the hypothesis parameter `hsub`. It has two fields. `slopes : Fin R → ℚ`. `covers`: for all `x z : ℤ`, if `Int.gcd x z = 1`, `x ≠ 0`, `z ≠ 0`, `x ≠ z`, `H₀ ≤ max |x| |z|` and `threePlaceProduct x z < (x²+z²)^(−δ/2)`, then `∃ i : Fin R, (z:ℚ)/(x:ℚ) = slopes i`. The packet contains no inhabitant and no proof that one exists. With R = 0 the structure would assert that no such pair exists at all.

**Survivor sets, eligibility, candidate shifts, dyadic pairs, wrap separation.**
- `Stage1Eligible k s` is `2^{(1−10⁻⁷)k} ≤ 3^s ≤ 2^{1.0032k}`, with both inequalities weak.
- `TwoWindowEligible k s` is `2^{(1−10⁻⁷)k} ≤ 3^s < 2^{1.012k}`, with a strict upper inequality.
- `firstWindowSurvivors k` is the set of shell elements with `2^i ≤ 3^{oddCount i n}` for all `i ≤ k`, evaluated in ℕ.
- `twoWindowSurvivors k` uses the slackened real condition `2^{(1−10⁻⁷)i} ≤ 3^{oddCount i n}` for all `i ≤ k + ⌊0.508k⌋`.
- `stage1Survivors k` requires `T^[j] n ≥ 2^{(1−10⁻⁷)k}` for all `j ≤ k + ⌊0.515k⌋`. The threshold depends on k, not on j.
- `balancedSlice k` is the set of first-window survivors with `oddCount k n = ⌈k log₃2⌉`.
- `candidateShifts k s m e` is the set of integers `d ∈ (−2^k, 2^k)` within distance `k·2^{ek}` of some `ν·2^{k+m}/3^s` with `|ν| ≤ (3/4)3^s/2^m`. It always contains 0.
- `CanInjectShifts` says that `d ↦ d % 2^r` (Int Euclidean modulo) is injective on that set.
- `twoWindowSplitR σ k s = ⌈(0.492 + δ + 3·10⁻⁷ + σ)k⌉₊` with `δ = s/(k log₃2) − 1`. At k = 0 the real division by 0 gives 0, so the result is 0.
- `HasWrapSeparation σ k`: for every `s ≤ k` that is two-window eligible, and for any four same-odd-count two-window survivors, if `T^[k]` collides mod `2^{⌊0.508k⌋}` within each pair and the integer differences agree mod `2^r`, then the differences are equal.
- `collisionCount A f` counts ordered pairs, diagonal included, so it is at least `|A|`.
- `dyadicPairCount k` counts ordered pairs in `balancedSlice k` that are congruent mod `2^{⌊H k⌋}`, with H = binEntropy(log₃2) ≈ 0.949956. The test is done in `ZMod 2^k` through `zmultiples`.

**Continuous two-window slice exponents.**
- `sliceRho = 0.492 + δ + 3·10⁻⁷ + σ` and `sliceLen = 1 − sliceRho`.
- `slicePref = p(sliceRho + d_r)` and `sliceSuf = p(1+δ) − slicePref`.
- `sliceDirect`, `sliceNear`, `sliceFar` and `sliceMenu` are cross-entropy functionals with free model parameters. `sliceNear` adds `max 0 (sliceRho + d_r − 0.508) + 10⁻⁷`. `sliceFar` doubles the prefix block and adds `xi·sliceLen`.
- `contDirect`, `contMenu`, `contNearMenu` and `contFarMenu` are the entropy-optimised closed forms. `contFarMenu` divides by `1 − xi`, which gives junk 0 at xi = 1, multiplied by 0.

**`ef2013Cap Q`** is `4·C(32Q+10,2)·10⁹·2¹⁸·(2Q)³·ln(18Q)·ln(2Q ln 9)`, with the binomial computed in ℕ and cast. It is 0 at Q = 0.

## 3. Theorems: blind reading and observations

**Witnesses and identities.**
- `neverDrops_one` holds only through the trivial cycle 1 → 2 → 1 and the weak `≤`. `not_neverDrops_three` holds because `T^[4] 3 = 2`. These show that NeverDrops is neither empty nor trivial.
- `three_mem_*Survivors_one`: all three non-emptiness witnesses are at k = 1, where `⌊0.508⌋ = ⌊0.515⌋ = 0`. So they never exercise the second-window constraints. They are non-vacuity witnesses at a degenerate size only.
- `twoWindowEligible_200061` (126225) and `stage1Eligible_400290` (253363) are concrete eligible pairs. A numerical spot-check confirms both. The Stage-1 upper inequality has only ≈ 0.074 of slack in the base-2 exponent.
- `zero_mem_candidateShifts` is trivial for every parameter (take ν = 0).
- `two_pow_mul_iterate` says `2^k T^[k] n = 3^{oddCount k n} n + affineOffset k n` in ℕ. Checked for k < 12 and n < 300.
- `parityWord_bijective_shell` says the length-k parity words of the shell `[2^k, 2^{k+1})` form a bijection onto `Fin k → Bool`. Checked for k < 12.
- `suffix_shifted_bernoulli_far_bound`: for `q ∈ (0,1)` and the progression `a + u·2^r` with `u < 2^L`, the sum of `√(mass·mass)` over pairs at suffix-Hamming distance at least H is at most `(2√(q(1−q)))^H`. The shift d is a natural number (non-negative).

**Unconditional counting.** `all_shell_neverDrops_le`: for k ≥ 24, `shellNeverDrops k ≤ 2^{0.94995558k}`. The exponent is just above H ≈ 0.94995553.

**Conditional masters (all take `hsub : ThreePlaceSubspaceHypothesis δ H₀ R`).**
- `H₀ ≤ 2^{0.49597·2^40}` is the only constraint on H₀; it has no lower bound. Because a smaller H₀ makes `hsub` a stronger assumption, the theorem's weakest-hypothesis instance is H₀ at that upper bound. A missing lower bound therefore does not make the theorems weaker.
- `collatz_stage1_fixed_height_master` (δ = 1/20000): it gives `|stage1Survivors k| ≤ C·2^{0.9484k}` for k ≥ k₀ and `N_T X ≤ C·X^{0.9484}` for all X ≥ 1. The constants k₀ and C are existential, not explicit.
- `collatz_two_window_wide_0945_master` (δ = 1/20000, exponent 0.945) and `collatz_two_window_tight_094476_master` (δ = 1/20000000, exponent 0.94476) say the following. There exist R window starts `leftEnds ≥ 2^40` such that:
  - shell bounds hold for k ≥ 2^40 outside the windows `[L, 3.041L]`;
  - `N_T X ≤ 5X^c` holds for X ≥ 2^{2^41} outside the windows `[2^L, (2^L)^{3.06}]`;
  - every range `[X₁, X₁^{3.2^{R+1}}]` with X₁ ≥ 2^{2^41} contains a good x;
  - there is a non-explicit C with `N_T X ≤ C X^c` for all X ≥ 1.
- The window positions are existential and depend on `hsub`. All three masters are vacuous if the structure is uninhabited for the given (δ, H₀, R).

**`wrap_separation_failure_witness` (unconditional disjunction).** Assume `σ ∈ {10⁻⁴, 10⁻⁷}`, `H₀ ≤ 2^{0.49597·2^40}` and `k ≥ 2^40`. Then either `HasWrapSeparation σ k` holds, or there exist X, Z ∈ ℤ with X, Z ≠ 0 and X ≠ Z satisfying all of the following:
- the height `max(|X/g|, |Z/g|) ≥ H₀`, using real division by `g = Int.gcd X Z`;
- `threePlaceProduct X Z < ((X/g)² + (Z/g)²)^{−σ/4}`, using integer division, which is exact because g divides X and Z and g ≥ 1, so it agrees with the real quotient;
- `|X| ≤ 2^{1.50801k}` and `|Z/X − 1| ≤ 2^{−0.49597k}`.

The exponent `−σ/4` corresponds to δ = σ/2, which matches the masters' 1/20000 and 1/20000000. Coprimality is not required of (X, Z). The product uses the unreduced pair, which is at least the reduced pair's product, so the reduced pair satisfies the `covers` premises.

**`prop_limits` (12 conjuncts).**
- **(1)–(4)** No uniform `CanInjectShifts` threshold k₀ exists at or below 200061, 400290, 92000000 or 290000000 respectively: two-window with σ = 10⁻⁴; Stage-1 with r = ⌈0.4882501k⌉; two-window with σ = 10⁻⁷; Stage-1 with r = ⌈0.4882002k⌉. These conjuncts do not say that any threshold works.
- **(5)** At k = 3·10⁸ (m = 152400000 exactly), for every s with `3^s ≥ 2^{(1−10⁻⁷)k}` (no upper bound on s, no s ≤ k), the candidate count divided by `2^{twoWindowSplitR}` is below `2^{−56}`.
- **(6)** For arbitrary naturals a and b, `⌊Hk⌋ ≤ k`, and `a ≡ b mod 2^{⌊Hk⌋}` iff their parity words of that length agree.
- **(7)** There is a saddle `(p_s, q_s)` with `p_s = q_s²/(q_s²+(1−q_s)²)` and `H p_s + θ q_s = p`. Its value `V = H h(p_s) + 2θ h(q_s)` is the constrained maximum over the closed set `u, v ∈ [0,1]`, and `1−θ² < V`. Also `q_s ∈ (0.5683675, 0.5683676)` (numerically ≈ 0.56836757) and `V ∈ (0.998695, 0.998698)` (≈ 0.99869633). The dyadic pair count satisfies:
  - the upper bound `2(k+1)2^{Vk}` for every k, including k = 0;
  - the lower bound `c 2^{Vk} ≤ (k+1)^6 · count`;
  - `log₂(count)/k → V`.
- **(8)** `T^[3](8t+4) = T^[3](8t+5) = 3t+2`.
- **(9)** The shift-1 autocorrelation bound requires u > 0 strictly and k ≥ 3. The sum runs over n ∈ [0, 2^k), including n = 0. The exponent is `(oddCount k n + oddCount k (n+1))/2`, a real rpow.
- **(10)** `C(k, ⌈k log₃2⌉)/k ≤ |firstWindowSurvivors k|` for k ≥ 1.
- **(11)** The "Cauchy–Schwarz" conjunct has S and f uncoupled (f need not map into S). Since `collisionCount A f ≥ |A|` and `|S| ≥ 1`, it is equivalent to `|firstWindowSurvivors k| ≥ 2^{Hk − 2log₂(k+1) − 2}` for k ≥ 10. The S/f wrapper adds no strength.
- **(12)** `0.4749775 < H/2 < 0.474978`, with H/2 ≈ 0.47497776.

**`prop_saddle_sharpness`** (σ = 10⁻⁷, p = log₃2).
- (A) uses δ = 0.0103 and d_r = 0.00806. There is a crossing `contNearMenu = contFarMenu` at ξ_s ∈ (0, 2y(1−y)), with y ≈ 0.63377 and upper end ≈ 0.4642, and that crossing is unique there. Its value lies in `(0.944756372, 0.944756373)`, the gap below 0.94476 is less than 3.63·10⁻⁶, and `contDirect > 0.94475578`. Numerically ξ_s ≈ 0.363770, the value ≈ 0.9447563727 and contDirect ≈ 0.94475578051. The contDirect margin is only about 5·10⁻¹².
- (A) also contains a universal weak lower bound `contNearMenu(ξ_s) ≤ max(near-avg, far-avg)` with **ξ unrestricted in ℝ**.
- (B) uses a **different** d_r = 0.008046 and gives a strict universal bound `0.94475618 < min(sliceDirect, max(…))`, again with ξ ∈ ℝ unrestricted and z₂ ∈ (0,1).
- I probed (B) and the four other lower-bound points numerically, with ξ ranging over [−4, 8]. The bounds hold, and the binding term is contDirect, with margins of about 10⁻⁹. For large ξ, `sliceFar` is unbounded below, but `sliceNear` stays bounded below thanks to the constraint `w₁ + w₀ ≤ 1`. That constraint is what keeps the ξ-unrestricted universal bounds true.

**`prop_saddle_tradeoff`.**
- (A) The `ef2013Cap` numeric caps hold numerically: about 4.95e57, 2.00e42, 1.31e37, 2.92e33 and 7.65e31, with ratio ≈ 2.6e10. This block also contains a redundant `< 3·10³²` and trivial `4·20000 = 80000`, `4·200 = 800`.
- (B) For all `(δ, d_r) ∈ [−10⁻⁷, 0.012] × [−10⁻⁷, 1]` and each σ ∈ {10⁻⁷, 10⁻⁴, 10⁻³, 5·10⁻³, 10⁻²}, there exist tilts with xi ∈ (0,1) and **z₂ ∈ [1/2, 1)** whose min-max value is below 0.94476, 0.9449, 0.9452, 0.9463 and 0.9476 respectively. Two caveats:
  - Because of `min`, sliceDirect alone can satisfy the existential.
  - For d_r ≳ 0.29, `slicePref > sliceRho`, and `crossEntropy` is unbounded below in x. That part of the box is met through out-of-range junk rather than through a meaningful entropy value.
- (C) `binEntropy p − 0.9476 > 0.002355` (actual ≈ 0.0023555) and `> 4.03e7 · 5.84e−11`.
- (D) Five universal strict lower bounds, each at a single (σ, δ, d_r) point, with ξ ∈ ℝ unrestricted and z₂ ∈ (0,1).
- (E) An explicit sliceDirect value below 0.94667843 at (10⁻², 0.0066, 0.004), giving an H-gap greater than 0.003277 and greater than `5.6e7 · 5.84e−11`. Numerically the value is ≈ 0.94667837.

## 4. Kernel footguns (49), checked against the expressions

| Kind | Count | Assessment |
|---|---|---|
| `division_operator` | 32 | **Nat floor division** (`HasWrapSeparation`, `T`, `prop_limits`, `stage1Survivors`, `twoWindowSurvivors`): `(508k)/1000` and `(515k)/1000` are floors, intentional and stated. `(3n+1)/2` in `T` is exact on odd n. **Real division** (`Stage1Eligible`, `TwoWindowEligible`, the masters, `all_shell_neverDrops_le`, slice and cont functions, `shiftCenterBound`, `shiftSpacing`, `sliceRho`, `balancedSlice`, `dyadicPairCount`, `twoWindowSplitR`, `prop_saddle_*`): the literals have nonzero denominators. Variable denominators: `s/(p·k)` gives 0 at k = 0 (harmless after `·k` or for k ≥ 2^40); `pref/rho`, `suf/len`, `xi/(2y)` and `(y−xi/2)/(1−xi)` are nonzero at the evaluated points; `ef2013Cap 20000/ef2013Cap 200` has a nonzero denominator. **Rat/Real division** in `ThreePlaceSubspaceHypothesis.mk`, `.mk.inj`, `.mk.injEq`, `.rec` (4 entries): `(z:ℚ)/(x:ℚ)` is guarded by `x ≠ 0`, and `−δ/2` is a literal. **Int division** in `wrap_separation_failure_witness`: `X / gcd` is exact because the gcd divides X and is at least 1 when X ≠ 0. `padicAbs` has `Inv.inv`, guarded by `x = 0 → 0`, and `p^v ≥ 1` for p = 2, 3. No junk division affects a stated claim. |
| `junk_value_api` | 11 | `Real.log` (`HasWrapSeparation`, `balancedSlice`, `dyadicPairCount`, `ef2013Cap`, `twoWindowSplitR`, `prop_limits`, `prop_saddle_*`) is applied to log 2, log 3, log 9, 18Q and 2Q·log 9, all positive at the evaluated Q values. `Real.logb` in `crossEntropy` is junk for z ∉ (0,1), but every quantified use constrains z, w and q to (0,1). Unconstrained ξ shifts counts out of range and makes branches unbounded below (see `prop_saddle_*`). In `prop_limits`, `logb 2 (dyadicPairCount k)` is 0 if the count were 0, which does not affect the limit. `Real.sqrt` (`couplingLambda`, `suffix_shifted_bernoulli_far_bound`, `prop_limits`) has non-negative arguments in every use with q ∈ (0,1) or with counts. |
| `modulo_operator` | 4 | `CanInjectShifts`: Int Euclidean `d % 2^r` gives values in [0, 2^r), so injectivity means distinct residues. `HasWrapSeparation`: Nat `% 2^m` and Int `% 2^r` on differences are both Euclidean, so a congruence check is sound. `T` and `stepParity`: `n % 2` is ordinary parity. |
| `nat_truncating_sub` | 2 | `tiltedMass`: `k − oddCount k n` never truncates because `oddCount ≤ k`. `prop_limits` (9): `k − 3` is guarded by `3 ≤ k`. Benign. |

Every one of the 49 footguns is either guarded in the Lean expression or inert at the values used. The substantive edge cases are not footgun entries. They are: (i) ξ unrestricted in the universal saddle bounds, which holds numerically but only because of `w₁ + w₀ ≤ 1`; (ii) out-of-range junk satisfying the large-d_r part of `prop_saddle_tradeoff` (B); (iii) the uncoupled S and f in `prop_limits` (11); (iv) the k = 1 non-vacuity witnesses, which do not exercise the second windows; (v) the masters being conditional on a structure the packet never inhabits.

## 5. Whole-file verdict

Verdict: complete blind reading. All 46 definitions and 19 theorems are rendered, and all 49 footguns are checked and found guarded or inert. Bounded spot-checks of every concrete numeric constant I could evaluate found no statement false. The points above for the fidelity comparison to weigh are: the masters depend on `ThreePlaceSubspaceHypothesis`; `wrap_separation_failure_witness` is a disjunction; `prop_limits` (1)–(4) are thresholds that must exceed a number; `prop_limits` (11) is weak; and the junk-satisfiable region in `prop_saddle_tradeoff` (B).
