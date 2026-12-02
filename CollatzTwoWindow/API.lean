module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic
public import CollatzTwoWindow.Saddle
public import CollatzTwoWindow.Witnesses

@[expose] public section

namespace CollatzTwoWindowChallenge

/-- Classical Collatz shortcut map: `n / 2` for even `n`, `(3 * n + 1) / 2` for odd `n`. -/
def T (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Parity bit of `n`: `true` iff `n` is odd. -/
def stepParity (n : ℕ) : Bool :=
  decide (n % 2 = 1)

/-- Length-`k` shortcut parity word of `n`: bit `i` is the parity of `T^[i] n`. -/
def parityWord (k n : ℕ) : Fin k → Bool :=
  fun i => stepParity (T^[i.val] n)

/-- Number of odd inputs among `T^[0] n, ..., T^[k - 1] n`. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => oddCount k n + if T^[k] n % 2 = 1 then 1 else 0

/-- Integral affine intercept `B_k(n)` in `2^k * T^[k] n = 3^(s_k(n)) * n + B_k(n)`. -/
def affineOffset : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n =>
      if T^[k] n % 2 = 1 then 3 * affineOffset k n + 2 ^ k else affineOffset k n

/-- `n` has infinite stopping time under `T`: `T^[j] n ≥ n` for all `j ≥ 1`. -/
def NeverDrops (n : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → n ≤ T^[j] n

/-- Count of positive integers `1 ≤ n ≤ X` whose shortcut orbit never drops below `n`. -/
noncomputable def N_T (X : ℕ) : ℕ :=
  letI : DecidablePred NeverDrops := Classical.decPred NeverDrops
  ((Finset.Icc 1 X).filter NeverDrops).card

/-- Count of integers in the dyadic shell `[2^k, 2^(k+1))` that never drop below themselves. -/
noncomputable def shellNeverDrops (k : ℕ) : ℕ :=
  letI : DecidablePred NeverDrops := Classical.decPred NeverDrops
  ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter NeverDrops).card

/-- Bernoulli tilted weight `p^(s_k(n)) * (1 - p)^(k - s_k(n))`. -/
def tiltedMass (p : ℝ) (k n : ℕ) : ℝ :=
  p ^ oddCount k n * (1 - p) ^ (k - oddCount k n)

/-- Suffix Bernoulli tilted weight over steps `r, ..., r + L - 1`. -/
def suffixTiltedMass (p : ℝ) (r L n : ℕ) : ℝ :=
  tiltedMass p L (T^[r] n)

/-- Hamming distance between length-`k` parity words of `a` and `b`. -/
def hammingDist : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, a, b =>
      hammingDist k a b + if stepParity (T^[k] a) ≠ stepParity (T^[k] b) then 1 else 0

/-- Suffix Hamming distance between parity words of `a` and `b` on steps `r .. r + L - 1`. -/
def suffixHammingDist (r L a b : ℕ) : ℕ :=
  hammingDist L (T^[r] a) (T^[r] b)

/-- Disagreement coupling contraction factor `λ(p) = 2 * √(p * (1 - p))`. -/
noncomputable def couplingLambda (p : ℝ) : ℝ :=
  2 * Real.sqrt (p * (1 - p))

/-- Normalized `p`-adic absolute value `|x|_p = p^(-v_p(x))` for nonzero `x : ℤ`, and `0` at `0`. -/
noncomputable def padicAbs (p : ℕ) (x : ℤ) : ℝ :=
  if x = 0 then 0 else ((p : ℝ) ^ padicValNat p x.natAbs)⁻¹

/-- The 3-place `{∞, 2, 3}` linear-form product `|X - Z| * |Z| * |X * Z|_2 * |X * Z|_3`. -/
noncomputable def threePlaceProduct (X Z : ℤ) : ℝ :=
  |(X : ℝ) - (Z : ℝ)| * |(Z : ℝ)| * padicAbs 2 (X * Z) * padicAbs 3 (X * Z)

/-- Explicit interface to the quantitative 3-place `{∞, 2, 3}` Subspace Theorem
(never axiomatized). -/
structure ThreePlaceSubspaceHypothesis (δ H₀ : ℝ) (R : ℕ) where
  slopes : Fin R → ℚ
  covers :
    ∀ x z : ℤ, Int.gcd x z = 1 → x ≠ 0 → z ≠ 0 → x ≠ z →
      H₀ ≤ max |(x : ℝ)| |(z : ℝ)| →
      threePlaceProduct x z < ((x : ℝ) ^ 2 + (z : ℝ) ^ 2) ^ (-δ / 2) →
      ∃ i : Fin R, (z : ℚ) / (x : ℚ) = slopes i

/-- Stage-1 fixed-height survivor set `𝒩_k`: starts `n ∈ [2^k, 2^(k+1))` whose shortcut orbit
satisfies `T^j(n) ≥ 2^((1 - 10^{-7}) k)` for every `0 ≤ j ≤ k + ⌊0.515 k⌋`. -/
noncomputable def stage1Survivors (k : ℕ) : Finset ℕ :=
  letI := Classical.propDecidable
  (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (fun n =>
    ∀ j : ℕ, j ≤ k + (515 * k) / 1000 →
      (2 : ℝ) ^ ((1 - (1 : ℝ) / 10 ^ 7) * (k : ℝ)) ≤ (T^[j] n : ℝ))

/-- Cross-entropy `j (-log₂ z) + (a - j) (-log₂ (1 - z))`. -/
noncomputable def crossEntropy (a j z : ℝ) : ℝ :=
  j * (-Real.logb 2 z) + (a - j) * (-Real.logb 2 (1 - z))

/-- Binary entropy `H_2(p) = -p * log_2(p) - (1 - p) * log_2(1 - p)` in `ℝ`. -/
noncomputable def binEntropy (p : ℝ) : ℝ :=
  crossEntropy 1 p p

/-- Radius `R = k 2^(e k)` of each candidate-shift window. -/
noncomputable def shiftRadius (k : ℕ) (e : ℝ) : ℝ :=
  (k : ℝ) * (2 : ℝ) ^ (e * (k : ℝ))

/-- Center-index bound `T_ctr = (3/4) 3^s / 2^m`. -/
noncomputable def shiftCenterBound (s m : ℕ) : ℝ :=
  (3 / 4) * (3 : ℝ) ^ s / (2 : ℝ) ^ m

/-- Center spacing `2^(k+m) / 3^s`. -/
noncomputable def shiftSpacing (k s m : ℕ) : ℝ :=
  (2 : ℝ) ^ (k + m) / (3 : ℝ) ^ s

/-- Candidate shifts at `(k, s, m)` with radius exponent `e`: integers `d ∈ (-2^k, 2^k)` within
`k 2^(e k)` of some center `ν 2^(k+m) / 3^s` with `|ν| ≤ (3/4) 3^s / 2^m`. -/
noncomputable def candidateShifts (k s m : ℕ) (e : ℝ) : Finset ℤ :=
  letI := Classical.propDecidable
  (Finset.Ioo (-(2 : ℤ) ^ k) ((2 : ℤ) ^ k)).filter (fun d =>
    ∃ ν : ℤ, |(ν : ℝ)| ≤ shiftCenterBound s m ∧
      |(d : ℝ) - (ν : ℝ) * shiftSpacing k s m| ≤ shiftRadius k e)

/-- Candidate shifts inject modulo `2^r`. -/
def CanInjectShifts (k s m r : ℕ) (e : ℝ) : Prop :=
  Set.InjOn (fun d : ℤ => d % (2 : ℤ) ^ r) (candidateShifts k s m e : Set ℤ)

/-- Two-window prefix split `r = ⌈(0.492 + δ + 3e + σ) k⌉` at slice `s`, `δ = s / (p k) - 1`. -/
noncomputable def twoWindowSplitR (σ : ℝ) (k s : ℕ) : ℕ :=
  Nat.ceil ((492 / 1000 + ((s : ℝ) / ((Real.log 2 / Real.log 3) * (k : ℝ)) - 1) +
    3 / 10 ^ 7 + σ) * (k : ℝ))

/-- Eligible two-window slice: `2^((1 - e) k) ≤ 3^s < 2^(1.012 k)`. -/
def TwoWindowEligible (k s : ℕ) : Prop :=
  (2 : ℝ) ^ ((1 - (1 : ℝ) / 10 ^ 7) * (k : ℝ)) ≤ (3 : ℝ) ^ s ∧
    (3 : ℝ) ^ s < (2 : ℝ) ^ ((1012 / 1000 : ℝ) * (k : ℝ))

/-- Eligible Stage-1 slice: `2^((1 - e) k) ≤ 3^s ≤ 2^((1 + η) k)`, `η = 0.0032`. -/
def Stage1Eligible (k s : ℕ) : Prop :=
  (2 : ℝ) ^ ((1 - (1 : ℝ) / 10 ^ 7) * (k : ℝ)) ≤ (3 : ℝ) ^ s ∧
    (3 : ℝ) ^ s ≤ (2 : ℝ) ^ ((1 + 32 / 10 ^ 4 : ℝ) * (k : ℝ))

/-- Untrimmed first-window survivors: starts `n ∈ [2^k, 2^(k+1))` with `2^i ≤ 3^(s_i(n))` for
every prefix `i ≤ k` (nonnegative prefix surplus). -/
noncomputable def firstWindowSurvivors (k : ℕ) : Finset ℕ :=
  letI := Classical.propDecidable
  (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
    (fun n => ∀ i : ℕ, i ≤ k → 2 ^ i ≤ 3 ^ oddCount i n)

/-- Balanced slice `A_{k,⌈p k⌉}`: first-window survivors with exactly `⌈p k⌉` odd steps among
their first `k` shortcut steps, `p = log₃ 2`. -/
noncomputable def balancedSlice (k : ℕ) : Finset ℕ :=
  (firstWindowSurvivors k).filter
    (fun n => oddCount k n = ⌈(Real.log 2 / Real.log 3) * (k : ℝ)⌉₊)

/-- Dyadic-subgroup pair count `P_k = #{(n, n') ∈ A_{k,⌈p k⌉}² : n - n' ∈ G_k}` with
`G_k = 2^⌊H k⌋ ℤ / 2^k ℤ` inside `ZMod (2^k)`, `H = H₂(log₃ 2)`. -/
noncomputable def dyadicPairCount (k : ℕ) : ℕ :=
  letI := Classical.propDecidable
  ((balancedSlice k ×ˢ balancedSlice k).filter (fun q =>
    (q.1 : ZMod (2 ^ k)) - (q.2 : ZMod (2 ^ k)) ∈ AddSubgroup.zmultiples
      ((2 ^ ⌊binEntropy (Real.log 2 / Real.log 3) * (k : ℝ)⌋₊ : ℕ) : ZMod (2 ^ k)))).card

/-- Collision count `C(A, f) = #{(a, a') ∈ A × A : f a = f a'}`. -/
def collisionCount {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → β) : ℕ :=
  ((A ×ˢ A).filter (fun p => f p.1 = f p.2)).card

/-- Two-window product-prefix survivor set `S_k` on dyadic shell `[2^k, 2^(k+1))`
(`e = 10^{-7}`, `m = ⌊0.508 k⌋ = (508 * k) / 1000`). -/
noncomputable def twoWindowSurvivors (k : ℕ) : Finset ℕ :=
  letI := Classical.propDecidable
  (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (fun n =>
    ∀ i : ℕ, i ≤ k + (508 * k) / 1000 →
      (2 : ℝ) ^ ((1 - (1 : ℝ) / 10 ^ 7) * (i : ℝ)) ≤ (3 : ℝ) ^ oddCount i n)

/-- Prefix-residue shift injectivity on shell `k` at separation slack `σ`. -/
def HasWrapSeparation (σ : ℝ) (k : ℕ) : Prop :=
  let m : ℕ := (508 * k) / 1000
  let p : ℝ := Real.log 2 / Real.log 3
  ∀ s : ℕ, s ≤ k →
    (2 : ℝ) ^ ((1 - (1 : ℝ) / 10 ^ 7) * (k : ℝ)) ≤ (3 : ℝ) ^ s →
    (3 : ℝ) ^ s < (2 : ℝ) ^ ((1012 / 1000 : ℝ) * (k : ℝ)) →
    let δ : ℝ := (s : ℝ) / (p * (k : ℝ)) - 1
    let r : ℕ := Nat.ceil ((492 / 1000 + δ + 3 / 10 ^ 7 + σ) * (k : ℝ))
    ∀ n₁ ∈ twoWindowSurvivors k, ∀ n₁' ∈ twoWindowSurvivors k,
    ∀ n₂ ∈ twoWindowSurvivors k, ∀ n₂' ∈ twoWindowSurvivors k,
      oddCount k n₁ = s → oddCount k n₁' = s →
      oddCount k n₂ = s → oddCount k n₂' = s →
      T^[k] n₁ % 2 ^ m = T^[k] n₁' % 2 ^ m →
      T^[k] n₂ % 2 ^ m = T^[k] n₂' % 2 ^ m →
      ((n₁' : ℤ) - (n₁ : ℤ)) % (2 : ℤ) ^ r = ((n₂' : ℤ) - (n₂ : ℤ)) % (2 : ℤ) ^ r →
      (n₁' : ℤ) - (n₁ : ℤ) = (n₂' : ℤ) - (n₂ : ℤ)

/-- Prefix fraction `ρ(σ, δ) = 0.492 + δ + 3·10⁻⁷ + σ`. -/
noncomputable def sliceRho (σ δ : ℝ) : ℝ :=
  492 / 1000 + δ + 3 / 10 ^ 7 + σ

/-- Suffix fraction `ℓ(σ, δ) = 1 - ρ(σ, δ)`. -/
noncomputable def sliceLen (σ δ : ℝ) : ℝ :=
  1 - sliceRho σ δ

/-- Prefix odd-count share `A = p (ρ + d_r)`. -/
noncomputable def slicePref (σ δ d_r p : ℝ) : ℝ :=
  p * (sliceRho σ δ + d_r)

/-- Suffix odd-count share `J = p (1 + δ) - A`. -/
noncomputable def sliceSuf (σ δ d_r p : ℝ) : ℝ :=
  p * (1 + δ) - slicePref σ δ d_r p

/-- Direct slice count upper exponent `U(δ, d_r; σ; x, y)`. -/
noncomputable def sliceDirect (σ δ d_r p x y : ℝ) : ℝ :=
  crossEntropy (sliceRho σ δ) (slicePref σ δ d_r p) x +
  crossEntropy (sliceLen σ δ) (sliceSuf σ δ d_r p) y

/-- Near-collision exponent `N(δ, d_r; σ; x, y, ξ, w₁, w₀)`. -/
noncomputable def sliceNear (σ δ d_r p x y xi w₁ w₀ : ℝ) : ℝ :=
  sliceDirect σ δ d_r p x y +
  crossEntropy (sliceSuf σ δ d_r p) (xi * sliceLen σ δ / 2) w₁ +
  crossEntropy (sliceLen σ δ - sliceSuf σ δ d_r p) (xi * sliceLen σ δ / 2) w₀ +
  max 0 (sliceRho σ δ + d_r - 508 / 1000) + 1 / 10 ^ 7

/-- Far-collision exponent `F(δ, d_r; σ; x, ξ, q)`. -/
noncomputable def sliceFar (σ δ d_r p x xi q : ℝ) : ℝ :=
  2 * crossEntropy (sliceRho σ δ) (slicePref σ δ d_r p) x +
  xi * sliceLen σ δ +
  crossEntropy (sliceLen σ δ - xi * sliceLen σ δ)
    (sliceSuf σ δ d_r p - xi * sliceLen σ δ / 2) q

/-- Residue-menu exponent `M₂(δ; z₂)`. -/
noncomputable def sliceMenu (δ p z₂ : ℝ) : ℝ :=
  crossEntropy (508 / 1000) (p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000))) z₂

/-- Gibbs-optimal continuous direct exponent `U*(δ, d_r; σ)`. -/
noncomputable def contDirect (σ δ d_r p : ℝ) : ℝ :=
  sliceRho σ δ * binEntropy (slicePref σ δ d_r p / sliceRho σ δ) +
  sliceLen σ δ * binEntropy (sliceSuf σ δ d_r p / sliceLen σ δ)

/-- Gibbs-optimal continuous menu exponent `M₂*(δ)`. -/
noncomputable def contMenu (δ p : ℝ) : ℝ :=
  (508 / 1000) * binEntropy (p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)) / (508 / 1000))

/-- Gibbs-optimal continuous near-collision Cauchy–Schwarz branch `(N*(ξ) + M₂*) / 2`. -/
noncomputable def contNearMenu (σ δ d_r p xi : ℝ) : ℝ :=
  let y := sliceSuf σ δ d_r p / sliceLen σ δ
  (contDirect σ δ d_r p +
    sliceSuf σ δ d_r p * binEntropy (xi / (2 * y)) +
    (sliceLen σ δ - sliceSuf σ δ d_r p) * binEntropy (xi / (2 * (1 - y))) +
    max 0 (sliceRho σ δ + d_r - 508 / 1000) + 1 / 10 ^ 7 +
    contMenu δ p) / 2

/-- Gibbs-optimal continuous far-collision Cauchy–Schwarz branch `(F*(ξ) + M₂*) / 2`. -/
noncomputable def contFarMenu (σ δ d_r p xi : ℝ) : ℝ :=
  let y := sliceSuf σ δ d_r p / sliceLen σ δ
  (2 * (sliceRho σ δ * binEntropy (slicePref σ δ d_r p / sliceRho σ δ)) +
    xi * sliceLen σ δ +
    (1 - xi) * sliceLen σ δ * binEntropy ((y - xi / 2) / (1 - xi)) +
    contMenu δ p) / 2

/-- Evertse–Ferretti (2013, Theorem 3.1, `n = 2`, `|S| = 3`) exceptional-line cap at grid `Q`. -/
noncomputable def ef2013Cap (Q : ℕ) : ℝ :=
  (4 : ℝ) * (Nat.choose (32 * Q + 10) 2 : ℝ) * 10 ^ 9 * 2 ^ 18 * (2 * (Q : ℝ)) ^ 3 *
    Real.log (18 * (Q : ℝ)) * Real.log (2 * (Q : ℝ) * Real.log 9)

private lemma T_eq : T = CollatzTwoWindow.T := rfl

private lemma stepParity_eq : stepParity = CollatzTwoWindow.stepParity := rfl

private lemma parityWord_eq : parityWord = CollatzTwoWindow.parityWord := rfl

private lemma oddCount_eq (k n : ℕ) : oddCount k n = CollatzTwoWindow.oddCount k n := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp [oddCount, CollatzTwoWindow.oddCount, ih, T_eq]
      split_ifs <;> simp_all

private lemma affineOffset_eq (k n : ℕ) : affineOffset k n = CollatzTwoWindow.affineOffset k n := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp [affineOffset, CollatzTwoWindow.affineOffset, ih, T_eq]

private lemma NeverDrops_eq : NeverDrops = CollatzTwoWindow.NeverDrops := rfl

private lemma N_T_eq (X : ℕ) : N_T X = CollatzTwoWindow.N_T X := by
  unfold N_T CollatzTwoWindow.N_T
  congr 1

private lemma shellNeverDrops_eq (k : ℕ) :
    shellNeverDrops k = CollatzTwoWindow.shellNeverDrops k := by
  unfold shellNeverDrops CollatzTwoWindow.shellNeverDrops
  congr 1

private lemma tiltedMass_eq (p : ℝ) (k n : ℕ) :
    tiltedMass p k n = CollatzTwoWindow.tiltedMass p k n := by
  simp only [tiltedMass, CollatzTwoWindow.tiltedMass, oddCount_eq]

private lemma suffixTiltedMass_eq (p : ℝ) (r L n : ℕ) :
    suffixTiltedMass p r L n = CollatzTwoWindow.suffixTiltedMass p r L n := by
  simp only [suffixTiltedMass, CollatzTwoWindow.suffixTiltedMass, tiltedMass_eq, T_eq]

private lemma hammingDist_eq (k a b : ℕ) :
    hammingDist k a b = CollatzTwoWindow.hammingDist k a b := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp [hammingDist, CollatzTwoWindow.hammingDist, ih, stepParity_eq, T_eq]
      split_ifs <;> simp_all

private lemma suffixHammingDist_eq (r L a b : ℕ) :
    suffixHammingDist r L a b = CollatzTwoWindow.suffixHammingDist r L a b := by
  simp only [suffixHammingDist, CollatzTwoWindow.suffixHammingDist, hammingDist_eq, T_eq]

private lemma couplingLambda_eq : couplingLambda = CollatzTwoWindow.couplingLambda := rfl

private lemma padicAbs_eq : padicAbs = CollatzTwoWindow.padicAbs := rfl

private lemma threePlaceProduct_eq :
    threePlaceProduct = CollatzTwoWindow.threePlaceProduct := rfl

private lemma stage1Survivors_eq (k : ℕ) :
    stage1Survivors k = CollatzTwoWindow.stage1Survivors k := by
  ext n
  rw [CollatzTwoWindow.mem_stage1Survivors]
  unfold stage1Survivors
  simp only [Finset.mem_filter]
  simp only [T_eq]

private lemma crossEntropy_eq : crossEntropy = CollatzTwoWindow.crossEntropy := rfl

private lemma binEntropy_eq : binEntropy = CollatzTwoWindow.binEntropy := rfl

private lemma shiftRadius_eq : shiftRadius = CollatzTwoWindow.shiftRadius := rfl

private lemma shiftCenterBound_eq : shiftCenterBound = CollatzTwoWindow.shiftCenterBound := rfl

private lemma shiftSpacing_eq : shiftSpacing = CollatzTwoWindow.shiftSpacing := rfl

private lemma candidateShifts_eq : candidateShifts = CollatzTwoWindow.candidateShifts := by
  funext k s m e
  ext d
  unfold candidateShifts CollatzTwoWindow.candidateShifts
  simp only [Finset.mem_filter]
  simp only [shiftCenterBound_eq, shiftSpacing_eq, shiftRadius_eq]

private lemma CanInjectShifts_eq : CanInjectShifts = CollatzTwoWindow.CanInjectShifts := rfl

private lemma twoWindowSplitR_eq : twoWindowSplitR = CollatzTwoWindow.twoWindowSplitR := rfl

private lemma TwoWindowEligible_eq : TwoWindowEligible = CollatzTwoWindow.TwoWindowEligible := rfl

private lemma Stage1Eligible_eq : Stage1Eligible = CollatzTwoWindow.Stage1Eligible := rfl

private lemma firstWindowSurvivors_eq (k : ℕ) :
    firstWindowSurvivors k = CollatzTwoWindow.firstWindowSurvivors k := by
  ext n
  simp only [firstWindowSurvivors, CollatzTwoWindow.firstWindowSurvivors, Finset.mem_filter,
    oddCount_eq]

private lemma balancedSlice_eq (k : ℕ) :
    balancedSlice k = CollatzTwoWindow.balancedSlice k := by
  ext n
  simp only [balancedSlice, CollatzTwoWindow.balancedSlice, Finset.mem_filter,
    firstWindowSurvivors_eq, oddCount_eq]

private lemma dyadicPairCount_eq (k : ℕ) :
    dyadicPairCount k = CollatzTwoWindow.dyadicPairCount k := by
  unfold dyadicPairCount CollatzTwoWindow.dyadicPairCount
  rw [balancedSlice_eq, binEntropy_eq]

private lemma collisionCount_eq {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → β) :
    collisionCount A f = CollatzTwoWindow.collisionCount A f := rfl

private lemma twoWindowSurvivors_eq (k : ℕ) :
    twoWindowSurvivors k = CollatzTwoWindow.twoWindowSurvivors k := by
  ext n
  rw [CollatzTwoWindow.mem_twoWindowSurvivors]
  unfold twoWindowSurvivors
  simp only [Finset.mem_filter, oddCount_eq]

private lemma HasWrapSeparation_eq (σ : ℝ) (k : ℕ) :
    HasWrapSeparation σ k ↔ CollatzTwoWindow.HasWrapSeparation σ k := by
  unfold HasWrapSeparation CollatzTwoWindow.HasWrapSeparation
  simp only [twoWindowSurvivors_eq, oddCount_eq, T_eq]

private lemma sliceRho_eq : sliceRho = CollatzTwoWindow.sliceRho := rfl
private lemma sliceLen_eq : sliceLen = CollatzTwoWindow.sliceLen := rfl
private lemma slicePref_eq : slicePref = CollatzTwoWindow.slicePref := rfl
private lemma sliceSuf_eq : sliceSuf = CollatzTwoWindow.sliceSuf := rfl
private lemma sliceDirect_eq : sliceDirect = CollatzTwoWindow.sliceDirect := rfl
private lemma sliceNear_eq : sliceNear = CollatzTwoWindow.sliceNear := rfl
private lemma sliceFar_eq : sliceFar = CollatzTwoWindow.sliceFar := rfl
private lemma sliceMenu_eq : sliceMenu = CollatzTwoWindow.sliceMenu := rfl
private lemma contDirect_eq : contDirect = CollatzTwoWindow.contDirect := rfl
private lemma contMenu_eq : contMenu = CollatzTwoWindow.contMenu := rfl
private lemma contNearMenu_eq : contNearMenu = CollatzTwoWindow.contNearMenu := rfl
private lemma contFarMenu_eq : contFarMenu = CollatzTwoWindow.contFarMenu := rfl
private lemma ef2013Cap_eq : ef2013Cap = CollatzTwoWindow.ef2013Cap := rfl

private def toLibSubspace {δ H₀ : ℝ} {R : ℕ}
    (h : ThreePlaceSubspaceHypothesis δ H₀ R) :
    CollatzTwoWindow.ThreePlaceSubspaceHypothesis δ H₀ R where
  slopes := h.slopes
  covers := by
    intro x z hg hx hz hxz hH hprod
    exact h.covers x z hg hx hz hxz hH (by simpa [threePlaceProduct_eq] using hprod)

/-- Tight-slack `0.94476` four-part master theorem parameterized solely by
`ThreePlaceSubspaceHypothesis (1 / 20000000) H₀ R`. -/
theorem collatz_two_window_tight_094476_master {H₀ : ℝ} {R : ℕ}
    (hH₀ : H₀ ≤ (2 : ℝ) ^ ((49597 / 100000 : ℝ) * ((2 ^ 40 : ℕ) : ℝ)))
    (hsub : ThreePlaceSubspaceHypothesis (1 / 20000000) H₀ R) :
    ∃ leftEnds : Fin R → ℕ,
      (∀ i, 2 ^ 40 ≤ leftEnds i) ∧
      (∀ k : ℕ, 2 ^ 40 ≤ k →
        (∀ i : Fin R, ¬ (leftEnds i ≤ k ∧ (k : ℝ) ≤ (3041 / 1000 : ℝ) * (leftEnds i : ℝ))) →
        (shellNeverDrops k : ℝ) ≤ (2 : ℝ) ^ ((94476 / 10 ^ 5 : ℝ) * (k : ℝ))) ∧
      (∀ X : ℕ, 2 ^ (2 * 2 ^ 40) ≤ X →
        (∀ i : Fin R, ¬ ((2 : ℝ) ^ (leftEnds i) ≤ (X : ℝ) ∧
          (X : ℝ) ≤ ((2 : ℝ) ^ (leftEnds i)) ^ ((306 : ℝ) / 100))) →
        (N_T X : ℝ) ≤ 5 * (X : ℝ) ^ (94476 / 10 ^ 5 : ℝ)) ∧
      (∀ X₁ : ℝ, ((2 ^ (2 * 2 ^ 40) : ℕ) : ℝ) ≤ X₁ →
        ∃ x : ℕ, X₁ ≤ (x : ℝ) ∧ (x : ℝ) ≤ X₁ ^ (((32 : ℝ) / 10) ^ (R + 1)) ∧
          (N_T x : ℝ) ≤ 5 * (x : ℝ) ^ (94476 / 10 ^ 5 : ℝ)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → (N_T X : ℝ) ≤ C * (X : ℝ) ^ (94476 / 10 ^ 5 : ℝ)) := by
  simpa only [shellNeverDrops_eq, N_T_eq] using
    CollatzTwoWindow.collatz_two_window_tight_094476_master hH₀ (toLibSubspace hsub)

/-- Wide-slack `0.945` four-part master theorem parameterized solely by
`ThreePlaceSubspaceHypothesis (1 / 20000) H₀ R`. -/
theorem collatz_two_window_wide_0945_master {H₀ : ℝ} {R : ℕ}
    (hH₀ : H₀ ≤ (2 : ℝ) ^ ((49597 / 100000 : ℝ) * ((2 ^ 40 : ℕ) : ℝ)))
    (hsub : ThreePlaceSubspaceHypothesis (1 / 20000) H₀ R) :
    ∃ leftEnds : Fin R → ℕ,
      (∀ i, 2 ^ 40 ≤ leftEnds i) ∧
      (∀ k : ℕ, 2 ^ 40 ≤ k →
        (∀ i : Fin R, ¬ (leftEnds i ≤ k ∧ (k : ℝ) ≤ (3041 / 1000 : ℝ) * (leftEnds i : ℝ))) →
        (shellNeverDrops k : ℝ) ≤ (2 : ℝ) ^ ((945 / 1000 : ℝ) * (k : ℝ))) ∧
      (∀ X : ℕ, 2 ^ (2 * 2 ^ 40) ≤ X →
        (∀ i : Fin R, ¬ ((2 : ℝ) ^ (leftEnds i) ≤ (X : ℝ) ∧
          (X : ℝ) ≤ ((2 : ℝ) ^ (leftEnds i)) ^ ((306 : ℝ) / 100))) →
        (N_T X : ℝ) ≤ 5 * (X : ℝ) ^ (945 / 1000 : ℝ)) ∧
      (∀ X₁ : ℝ, ((2 ^ (2 * 2 ^ 40) : ℕ) : ℝ) ≤ X₁ →
        ∃ x : ℕ, X₁ ≤ (x : ℝ) ∧ (x : ℝ) ≤ X₁ ^ (((32 : ℝ) / 10) ^ (R + 1)) ∧
          (N_T x : ℝ) ≤ 5 * (x : ℝ) ^ (945 / 1000 : ℝ)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → (N_T X : ℝ) ≤ C * (X : ℝ) ^ (945 / 1000 : ℝ)) := by
  simpa only [shellNeverDrops_eq, N_T_eq] using
    CollatzTwoWindow.collatz_two_window_wide_0945_master hH₀ (toLibSubspace hsub)

/-- Unconditional all-shell bound `shellNeverDrops k ≤ 2^(0.94995558 k)` for every `k ≥ 24`. -/
theorem all_shell_neverDrops_le {k : ℕ} (hk : 24 ≤ k) :
    (shellNeverDrops k : ℝ) ≤ (2 : ℝ) ^ ((94995558 / 10 ^ 8 : ℝ) * (k : ℝ)) := by
  simpa only [shellNeverDrops_eq] using CollatzTwoWindow.all_shell_neverDrops_le hk

/-- Exact `k`-step affine formula: `2^k * T^[k] n = 3^(s_k(n)) * n + B_k(n)`. -/
theorem two_pow_mul_iterate (k n : ℕ) :
    2 ^ k * T^[k] n = 3 ^ oddCount k n * n + affineOffset k n := by
  simpa only [T_eq, oddCount_eq, affineOffset_eq] using
    CollatzTwoWindow.two_pow_mul_iterate k n

/-- Bijection between the dyadic shell `[2^k, 2^(k+1))` and parity words `Fin k → Bool`. -/
theorem parityWord_bijective_shell (k : ℕ) :
    Function.Bijective (fun r : Fin (2 ^ k) => parityWord k (2 ^ k + r.val)) :=
  CollatzTwoWindow.parityWord_bijective_shell k

/-- Distant-pair suffix shifted Bernoulli coupling bound `≤ λ(q)^H`. -/
theorem suffix_shifted_bernoulli_far_bound {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (r L a d H : ℕ) :
    ∑ u ∈ (Finset.range (2 ^ L)).filter
        (fun u => H ≤ suffixHammingDist r L (a + u * 2 ^ r) (a + u * 2 ^ r + d)),
      Real.sqrt (suffixTiltedMass q r L (a + u * 2 ^ r) *
        suffixTiltedMass q r L (a + u * 2 ^ r + d)) ≤
      (couplingLambda q) ^ H := by
  simpa only [suffixHammingDist_eq, suffixTiltedMass_eq, couplingLambda_eq] using
    CollatzTwoWindow.suffix_shifted_bernoulli_far_bound hq0 hq1 r L a d H

/-- Non-vacuity check: `1` has infinite stopping time (`T 1 = 2`, `T 2 = 1`). -/
theorem neverDrops_one : NeverDrops 1 := by
  rw [NeverDrops_eq]
  exact CollatzTwoWindow.neverDrops_one

/-- Non-vacuity check: `3` has finite stopping time (`T^[4] 3 = 2 < 3`). -/
theorem not_neverDrops_three : ¬ NeverDrops 3 := by
  rw [NeverDrops_eq]
  exact CollatzTwoWindow.not_neverDrops_three

/-- **Theorem 4 (`thm:stage1`), Stage-1 fixed-height shell bound:** parameterized solely by
`ThreePlaceSubspaceHypothesis (1 / 20000) H₀ R`, there are `k₀ ≥ 1` and `C > 0` with
`#𝒩_k ≤ C 2^(0.9484 k)` for every `k ≥ k₀`, and `N_T(X) ≤ C X^0.9484` for every `X ≥ 1`. -/
theorem collatz_stage1_fixed_height_master {H₀ : ℝ} {R : ℕ}
    (hH₀ : H₀ ≤ (2 : ℝ) ^ ((49597 / 100000 : ℝ) * ((2 ^ 40 : ℕ) : ℝ)))
    (hsub : ThreePlaceSubspaceHypothesis (1 / 20000) H₀ R) :
    (∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, k₀ ≤ k →
      ((stage1Survivors k).card : ℝ) ≤ C * (2 : ℝ) ^ ((9484 / 10000 : ℝ) * (k : ℝ))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (N_T X : ℝ) ≤ C * (X : ℝ) ^ (9484 / 10000 : ℝ)) := by
  simpa only [stage1Survivors_eq, N_T_eq] using
    CollatzTwoWindow.collatz_stage1_fixed_height_master hH₀ (toLibSubspace hsub)

/-- **Proposition 5 (`prop:limits`), all three parts, unconditional:**
(a) the candidate-shift pigeonhole onset floors `k₀ > 200,061`, `400,290`, `92,000,000`,
`290,000,000` and the `k = 300,000,000` cutoff `#candidates / 2^r < 2^(-56)`;
(b) the dyadic-subgroup ↔ shared-prefix equivalence at `h = ⌊H k⌋`; the exact balanced-slice
pair exponent: the saddle `(p_*, q_*)` of `max {H H₂(u) + 2θ H₂(v) : H u + θ v = p}` exists with
`p_* = q_*²/(q_*² + (1-q_*)²)` and `q_* ∈ (0.5683675, 0.5683676)`, its value
`E = H H₂(p_*) + 2θ H₂(q_*) ∈ (0.998695, 0.998698)` exceeds `1 - θ²`, and the `G_k`-pair count
`P_k` of the balanced slice `A_{k,⌈p k⌉}` satisfies `P_k ≤ 2 (k + 1) 2^(E k)` for every `k`,
`c 2^(E k) ≤ (k + 1)^6 P_k` for `k ≥ k₀`, hence `log₂ P_k / k → E`;
`T^3(8t+4) = T^3(8t+5) = 3t+2`; and `G_k(1) ≥ u (1 + u)^(k-3)`;
(c) the cycle-lemma floor `C(k, ⌈p k⌉) / k ≤ #A_k`, the Cauchy–Schwarz floor
`√(|S| C(A, f)) ≥ 2^((H/2) k - log₂(k+1) - 1)` for `k ≥ 10`, and `H/2 ∈ (0.4749775, 0.474978)`. -/
theorem prop_limits :
    -- (a) onset floors and cutoff
    (∀ k₀ : ℕ, (∀ k : ℕ, k₀ ≤ k → ∀ s : ℕ, TwoWindowEligible k s →
        CanInjectShifts k s ((508 * k) / 1000) (twoWindowSplitR (1 / 10 ^ 4) k s)
          (1 / 10 ^ 7)) → 200061 < k₀) ∧
    (∀ k₀ : ℕ, (∀ k : ℕ, k₀ ≤ k → ∀ s : ℕ, Stage1Eligible k s →
        CanInjectShifts k s ((515 * k) / 1000) (Nat.ceil ((4882501 / 10 ^ 7 : ℝ) * (k : ℝ)))
          (1 / 10 ^ 7)) → 400290 < k₀) ∧
    (∀ k₀ : ℕ, (∀ k : ℕ, k₀ ≤ k → ∀ s : ℕ, TwoWindowEligible k s →
        CanInjectShifts k s ((508 * k) / 1000) (twoWindowSplitR (1 / 10 ^ 7) k s)
          (1 / 10 ^ 7)) → 92000000 < k₀) ∧
    (∀ k₀ : ℕ, (∀ k : ℕ, k₀ ≤ k → ∀ s : ℕ, Stage1Eligible k s →
        CanInjectShifts k s ((515 * k) / 1000) (Nat.ceil ((4882002 / 10 ^ 7 : ℝ) * (k : ℝ)))
          (1 / 10 ^ 7)) → 290000000 < k₀) ∧
    (∀ s : ℕ, (2 : ℝ) ^ ((1 - (1 : ℝ) / 10 ^ 7) * ((300000000 : ℕ) : ℝ)) ≤ (3 : ℝ) ^ s →
      ((candidateShifts 300000000 s ((508 * 300000000) / 1000) (1 / 10 ^ 7)).card : ℝ) /
        (2 : ℝ) ^ (twoWindowSplitR (1 / 10 ^ 7) 300000000 s) < (2 : ℝ) ^ (-56 : ℝ)) ∧
    -- (b) dyadic subgroup obstruction and shift-1 coalescence
    (∀ k a b : ℕ,
      ⌊binEntropy (Real.log 2 / Real.log 3) * (k : ℝ)⌋₊ ≤ k ∧
      (((a : ZMod (2 ^ k)) - (b : ZMod (2 ^ k)) ∈ AddSubgroup.zmultiples
          ((2 ^ ⌊binEntropy (Real.log 2 / Real.log 3) * (k : ℝ)⌋₊ : ℕ) : ZMod (2 ^ k))) ↔
        parityWord ⌊binEntropy (Real.log 2 / Real.log 3) * (k : ℝ)⌋₊ a =
          parityWord ⌊binEntropy (Real.log 2 / Real.log 3) * (k : ℝ)⌋₊ b)) ∧
    (let p := Real.log 2 / Real.log 3
     let H := binEntropy p
     let θ := 1 - H
     ∃ p_s q_s : ℝ, 0 < p_s ∧ p_s < 1 ∧ 0 < q_s ∧ q_s < 1 ∧
       p_s = q_s ^ 2 / (q_s ^ 2 + (1 - q_s) ^ 2) ∧ H * p_s + θ * q_s = p ∧
       1 - θ ^ 2 < H * binEntropy p_s + 2 * θ * binEntropy q_s ∧
       (∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → H * u + θ * v = p →
         H * binEntropy u + 2 * θ * binEntropy v ≤
           H * binEntropy p_s + 2 * θ * binEntropy q_s) ∧
       (5683675 / 10 ^ 7 < q_s ∧ q_s < 5683676 / 10 ^ 7) ∧
       (998695 / 10 ^ 6 < H * binEntropy p_s + 2 * θ * binEntropy q_s ∧
         H * binEntropy p_s + 2 * θ * binEntropy q_s < 998698 / 10 ^ 6) ∧
       (∀ k : ℕ, (dyadicPairCount k : ℝ) ≤
         2 * ((k : ℝ) + 1) * (2 : ℝ) ^ ((H * binEntropy p_s + 2 * θ * binEntropy q_s) * k)) ∧
       (∃ k₀ : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, k₀ ≤ k →
         c * (2 : ℝ) ^ ((H * binEntropy p_s + 2 * θ * binEntropy q_s) * k) ≤
           ((k : ℝ) + 1) ^ 6 * (dyadicPairCount k : ℝ)) ∧
       Filter.Tendsto (fun k : ℕ => Real.logb 2 (dyadicPairCount k : ℝ) / k) Filter.atTop
         (nhds (H * binEntropy p_s + 2 * θ * binEntropy q_s))) ∧
    (∀ t : ℕ, T^[3] (8 * t + 4) = 3 * t + 2 ∧ T^[3] (8 * t + 5) = 3 * t + 2) ∧
    (∀ k : ℕ, 3 ≤ k → ∀ u : ℝ, 0 < u →
      u * (1 + u) ^ (k - 3) ≤
        ∑ n ∈ Finset.range (2 ^ k), u ^ (((oddCount k n + oddCount k (n + 1) : ℕ) : ℝ) / 2)) ∧
    -- (c) cycle-lemma and Cauchy–Schwarz floors
    (∀ k : ℕ, 1 ≤ k →
      (Nat.choose k ⌈(Real.log 2 / Real.log 3) * (k : ℝ)⌉₊ : ℝ) / k ≤
        ((firstWindowSurvivors k).card : ℝ)) ∧
    (∀ k : ℕ, 10 ≤ k → ∀ (β : Type) [DecidableEq β] (A : Finset ℕ),
      firstWindowSurvivors k ⊆ A → ∀ (S : Finset β), 1 ≤ S.card → ∀ f : ℕ → β,
      (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) / 2 * (k : ℝ) -
          Real.logb 2 ((k : ℝ) + 1) - 1) ≤
        Real.sqrt ((S.card : ℝ) * (collisionCount A f : ℝ))) ∧
    (4749775 / 10 ^ 7 < binEntropy (Real.log 2 / Real.log 3) / 2 ∧
      binEntropy (Real.log 2 / Real.log 3) / 2 < 474978 / 10 ^ 6) := by
  simpa only [T_eq, oddCount_eq, parityWord_eq, binEntropy_eq, candidateShifts_eq,
    CanInjectShifts_eq, twoWindowSplitR_eq, TwoWindowEligible_eq, Stage1Eligible_eq,
    firstWindowSurvivors_eq, collisionCount_eq, dyadicPairCount_eq] using
    CollatzTwoWindow.prop_limits

/-- Non-vacuity check: `3 ∈ 𝒩_1` (`stage1Survivors`). -/
theorem three_mem_stage1Survivors_one : 3 ∈ stage1Survivors 1 := by
  simpa only [stage1Survivors_eq] using CollatzTwoWindow.three_mem_stage1Survivors_one

/-- Non-vacuity check: `3 ∈ A_1` (`firstWindowSurvivors`). -/
theorem three_mem_firstWindowSurvivors_one : 3 ∈ firstWindowSurvivors 1 := by
  simpa only [firstWindowSurvivors_eq] using CollatzTwoWindow.three_mem_firstWindowSurvivors_one

/-- Non-vacuity check: `0` is a candidate shift at every `(k, s, m, e)`. -/
theorem zero_mem_candidateShifts (k s m : ℕ) (e : ℝ) : (0 : ℤ) ∈ candidateShifts k s m e := by
  simpa only [candidateShifts_eq] using CollatzTwoWindow.zero_mem_candidateShifts k s m e

/-- Non-vacuity check: the slice of the `k₀ > 200,061` onset floor is eligible. -/
theorem twoWindowEligible_200061 : TwoWindowEligible 200061 126225 := by
  simpa only [TwoWindowEligible_eq] using CollatzTwoWindow.twoWindowEligible_200061

/-- Non-vacuity check: the slice of the `k₀ > 400,290` onset floor is eligible. -/
theorem stage1Eligible_400290 : Stage1Eligible 400290 253363 := by
  simpa only [Stage1Eligible_eq] using CollatzTwoWindow.stage1Eligible_400290

/-- **Lemma 13 (Wrap-Separation Failure Witness), unconditional:**
At any shell `k ≥ 2^40` (`σ ∈ {10^{-4}, 10^{-7}}`) and `H₀ ≤ 2^((49597/100000) * 2^40)`, either
`HasWrapSeparation σ k` holds or there exists a nonzero non-diagonal integer vector `(X, Z)` whose
primitive reduction satisfies the 3-place `{∞, 2, 3}` Subspace inequality at `δ_ST = σ / 2` with
`|X| ≤ 2^(1.50801 k)` and `|(Z / X) - 1| ≤ 2^(-0.49597 k)`. -/
theorem wrap_separation_failure_witness {σ H₀ : ℝ} {k : ℕ}
    (hσ : σ = 1 / 10 ^ 4 ∨ σ = 1 / 10 ^ 7)
    (hH₀ : H₀ ≤ (2 : ℝ) ^ ((49597 / 100000 : ℝ) * ((2 ^ 40 : ℕ) : ℝ)))
    (hk : 2 ^ 40 ≤ k) :
    HasWrapSeparation σ k ∨
    ∃ X Z : ℤ, X ≠ 0 ∧ Z ≠ 0 ∧ X ≠ Z ∧
      H₀ ≤ max |(X / (Int.gcd X Z : ℤ) : ℝ)| |(Z / (Int.gcd X Z : ℤ) : ℝ)| ∧
      threePlaceProduct X Z <
        (((X / (Int.gcd X Z : ℤ) : ℤ) : ℝ) ^ 2 +
          ((Z / (Int.gcd X Z : ℤ) : ℤ) : ℝ) ^ 2) ^ (-(σ / 2) / 2) ∧
      |(X : ℝ)| ≤ (2 : ℝ) ^ ((150801 / 100000 : ℝ) * (k : ℝ)) ∧
      |(Z : ℝ) / (X : ℝ) - 1| ≤ (2 : ℝ) ^ (-(49597 / 100000 : ℝ) * (k : ℝ)) := by
  by_cases hsep : HasWrapSeparation σ k
  · exact Or.inl hsep
  · rw [HasWrapSeparation_eq] at hsep
    exact Or.inr (by
      simpa only [threePlaceProduct_eq] using
        CollatzTwoWindow.wrap_separation_failure_witness hσ hH₀ hk hsep)

/-- Non-vacuity check: `3 ∈ S_1` (`twoWindowSurvivors`). -/
theorem three_mem_twoWindowSurvivors_one : 3 ∈ twoWindowSurvivors 1 := by
  simpa only [twoWindowSurvivors_eq] using CollatzTwoWindow.three_mem_twoWindowSurvivors_one

/-- **Proposition 6(a) (`prop:saddle`(a)), Continuous Saddle Sharpness of `0.94476`, unconditional:**
At the critical ridge `(δ, d_r) = (0.01030, 0.00806)` (`σ = 10⁻⁷`), there is a unique crossing
`ξ_* ∈ (0, 2 y (1 - y))` of the Gibbs-optimal near and far Cauchy–Schwarz branches, enclosed in
`(0.944756372, 0.944756373)` (within `3.63 × 10⁻⁶` of `0.94476`) and globally optimal over all
valid collision tilt tuples, with `contDirect > 0.94475578`; and at the balanced minimax ridge
`(0.010300, 0.008046)` (`σ = 10⁻⁷`), every valid tilt tuple gives `min(U, max((N+M₂)/2, (F+M₂)/2)) > 0.94475618`. -/
theorem prop_saddle_sharpness :
    let p := Real.log 2 / Real.log 3
    let σ : ℝ := 1 / 10 ^ 7
    -- Part 1: Critical ridge (0.01030, 0.00806)
    (let δ : ℝ := 103 / 10000
     let d_r : ℝ := 806 / 100000
     ∃ ξ_s : ℝ,
       0 < ξ_s ∧
       ξ_s < 2 * (sliceSuf σ δ d_r p / sliceLen σ δ) * (1 - sliceSuf σ δ d_r p / sliceLen σ δ) ∧
       contNearMenu σ δ d_r p ξ_s = contFarMenu σ δ d_r p ξ_s ∧
       (∀ ξ' : ℝ, 0 < ξ' →
         ξ' < 2 * (sliceSuf σ δ d_r p / sliceLen σ δ) * (1 - sliceSuf σ δ d_r p / sliceLen σ δ) →
         contNearMenu σ δ d_r p ξ' = contFarMenu σ δ d_r p ξ' → ξ' = ξ_s) ∧
       (944756372 / 10 ^ 9 : ℝ) < contNearMenu σ δ d_r p ξ_s ∧
       contNearMenu σ δ d_r p ξ_s < 944756373 / 10 ^ 9 ∧
       (94476 / 10 ^ 5 : ℝ) - contNearMenu σ δ d_r p ξ_s < 363 / 10 ^ 8 ∧
       (94475578 / 10 ^ 8 : ℝ) < contDirect σ δ d_r p ∧
       (∀ x y ξ w₁ w₀ q z₂ : ℝ,
         0 < x → x < 1 → 0 < y → y < 1 →
         0 < w₁ → w₁ < 1 → 0 < w₀ → w₀ < 1 → w₁ + w₀ ≤ 1 →
         0 < q → q < 1 → 0 < z₂ → z₂ < 1 →
         contNearMenu σ δ d_r p ξ_s ≤
           max ((sliceNear σ δ d_r p x y ξ w₁ w₀ + sliceMenu δ p z₂) / 2)
               ((sliceFar σ δ d_r p x ξ q + sliceMenu δ p z₂) / 2))) ∧
    -- Part 2: Balanced minimax ridge (0.010300, 0.008046)
    (∀ x y ξ w₁ w₀ q z₂ : ℝ,
      0 < x → x < 1 → 0 < y → y < 1 →
      0 < w₁ → w₁ < 1 → 0 < w₀ → w₀ < 1 → w₁ + w₀ ≤ 1 →
      0 < q → q < 1 → 0 < z₂ → z₂ < 1 →
      (94475618 / 10 ^ 8 : ℝ) <
        min (sliceDirect σ (10300 / 10 ^ 6) (8046 / 10 ^ 6) p x y)
          (max ((sliceNear σ (10300 / 10 ^ 6) (8046 / 10 ^ 6) p x y ξ w₁ w₀ +
                  sliceMenu (10300 / 10 ^ 6) p z₂) / 2)
               ((sliceFar σ (10300 / 10 ^ 6) (8046 / 10 ^ 6) p x ξ q +
                  sliceMenu (10300 / 10 ^ 6) p z₂) / 2))) :=
  CollatzTwoWindow.prop_saddle_sharpness

/-- **Proposition 6(b) (`prop:saddle`(b)), Quantitative σ-Trade-Off Curve, unconditional:**
Across all five Subspace slacks `σ ∈ {10⁻⁷, 10⁻⁴, 10⁻³, 5·10⁻³, 10⁻²}`:
1. All five Evertse–Ferretti (2013, Theorem 3.1, `n = 2`) exceptional-line caps hold
   (`< 10^58, < 10^43, < 10^38, < 10^34, < 10^32 < 3·10^32`), relaxing `σ` from `10⁻⁴` to `10⁻²`
   cuts the line cap by `> 10^{10}×` and collapses `4Q` from `80,000` to `800`.
2. Pure-kernel 2D BSP uniform covers hold across the entire eligible box
   `[-10⁻⁷, 0.012] × [-10⁻⁷, 1]` at all five slack levels with targets
   `0.94476, 0.9449, 0.9452, 0.9463, 0.9476`, giving a uniform 2D saving at `σ = 10⁻²` of
   `H₂(log₃ 2) - 0.9476 > 0.002355 > 4.03 × 10^7 ×` Nashida's saving (`5.84 × 10⁻¹¹`).
3. Matching global 2D minimax ridge peak lower bounds hold at all five slack levels
   (`> 0.94475618, > 0.944783, > 0.945038, > 0.946162, > 0.947532`).
4. At the Table 2 single slice `(δ, d_r) = (0.00660, 0.00400)` and `σ = 10⁻²`, the direct
   exponent is `< 94667843 / 10^8`, giving slice saving `> 0.003277 > 5.6 × 10^7 ×` Nashida. -/
theorem prop_saddle_tradeoff :
    let p := Real.log 2 / Real.log 3
    -- 1. Evertse–Ferretti line caps, >10^10x drop, and 4Q height collapse
    (ef2013Cap 20000000 < (10 : ℝ) ^ 58 ∧
     ef2013Cap 20000 < (10 : ℝ) ^ 43 ∧
     ef2013Cap 2000 < (10 : ℝ) ^ 38 ∧
     ef2013Cap 400 < (10 : ℝ) ^ 34 ∧
     ef2013Cap 200 < (10 : ℝ) ^ 32 ∧
     ef2013Cap 200 < 3 * (10 : ℝ) ^ 32 ∧
     (10 : ℝ) ^ 10 < ef2013Cap 20000 / ef2013Cap 200 ∧
     4 * 20000 = 80000 ∧ 4 * 200 = 800) ∧
    -- 2. All five pure-kernel 2D uniform BSP covers over [-10⁻⁷, 0.012] × [-10⁻⁷, 1]
    (∀ δ d_r : ℝ, -(1 / 10 ^ 7 : ℝ) ≤ δ ∧ δ ≤ 12 / 1000 → -(1 / 10 ^ 7 : ℝ) ≤ d_r ∧ d_r ≤ 1 →
      (∃ x y xi w₁ w₀ q z₂ : ℝ,
        0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ 0 < xi ∧ xi < 1 ∧
        0 < w₁ ∧ w₁ < 1 ∧ 0 < w₀ ∧ w₀ < 1 ∧ w₁ + w₀ ≤ 1 ∧
        0 < q ∧ q < 1 ∧ (1 : ℝ) / 2 ≤ z₂ ∧ z₂ < 1 ∧
        min (sliceDirect (1 / 10 ^ 7) δ d_r p x y)
          (max ((sliceNear (1 / 10 ^ 7) δ d_r p x y xi w₁ w₀ + sliceMenu δ p z₂) / 2)
               ((sliceFar (1 / 10 ^ 7) δ d_r p x xi q + sliceMenu δ p z₂) / 2)) < 94476 / 10 ^ 5) ∧
      (∃ x y xi w₁ w₀ q z₂ : ℝ,
        0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ 0 < xi ∧ xi < 1 ∧
        0 < w₁ ∧ w₁ < 1 ∧ 0 < w₀ ∧ w₀ < 1 ∧ w₁ + w₀ ≤ 1 ∧
        0 < q ∧ q < 1 ∧ (1 : ℝ) / 2 ≤ z₂ ∧ z₂ < 1 ∧
        min (sliceDirect (1 / 10 ^ 4) δ d_r p x y)
          (max ((sliceNear (1 / 10 ^ 4) δ d_r p x y xi w₁ w₀ + sliceMenu δ p z₂) / 2)
               ((sliceFar (1 / 10 ^ 4) δ d_r p x xi q + sliceMenu δ p z₂) / 2)) < 9449 / 10000) ∧
      (∃ x y xi w₁ w₀ q z₂ : ℝ,
        0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ 0 < xi ∧ xi < 1 ∧
        0 < w₁ ∧ w₁ < 1 ∧ 0 < w₀ ∧ w₀ < 1 ∧ w₁ + w₀ ≤ 1 ∧
        0 < q ∧ q < 1 ∧ (1 : ℝ) / 2 ≤ z₂ ∧ z₂ < 1 ∧
        min (sliceDirect (1 / 10 ^ 3) δ d_r p x y)
          (max ((sliceNear (1 / 10 ^ 3) δ d_r p x y xi w₁ w₀ + sliceMenu δ p z₂) / 2)
               ((sliceFar (1 / 10 ^ 3) δ d_r p x xi q + sliceMenu δ p z₂) / 2)) < 9452 / 10000) ∧
      (∃ x y xi w₁ w₀ q z₂ : ℝ,
        0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ 0 < xi ∧ xi < 1 ∧
        0 < w₁ ∧ w₁ < 1 ∧ 0 < w₀ ∧ w₀ < 1 ∧ w₁ + w₀ ≤ 1 ∧
        0 < q ∧ q < 1 ∧ (1 : ℝ) / 2 ≤ z₂ ∧ z₂ < 1 ∧
        min (sliceDirect (5 / 10 ^ 3) δ d_r p x y)
          (max ((sliceNear (5 / 10 ^ 3) δ d_r p x y xi w₁ w₀ + sliceMenu δ p z₂) / 2)
               ((sliceFar (5 / 10 ^ 3) δ d_r p x xi q + sliceMenu δ p z₂) / 2)) < 9463 / 10000) ∧
      (∃ x y xi w₁ w₀ q z₂ : ℝ,
        0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ 0 < xi ∧ xi < 1 ∧
        0 < w₁ ∧ w₁ < 1 ∧ 0 < w₀ ∧ w₀ < 1 ∧ w₁ + w₀ ≤ 1 ∧
        0 < q ∧ q < 1 ∧ (1 : ℝ) / 2 ≤ z₂ ∧ z₂ < 1 ∧
        min (sliceDirect (1 / 10 ^ 2) δ d_r p x y)
          (max ((sliceNear (1 / 10 ^ 2) δ d_r p x y xi w₁ w₀ + sliceMenu δ p z₂) / 2)
               ((sliceFar (1 / 10 ^ 2) δ d_r p x xi q + sliceMenu δ p z₂) / 2)) < 9476 / 10000)) ∧
    -- 3. Uniform 2D saving at σ = 10⁻² vs Lagarias and Nashida
    ((2355 / 10 ^ 6 : ℝ) < binEntropy p - 9476 / 10000 ∧
     (40300000 : ℝ) * (584 / 10 ^ 13 : ℝ) < binEntropy p - 9476 / 10000) ∧
    -- 4. Matching 2D minimax ridge peak lower bounds across all five slacks
    (∀ x y xi w₁ w₀ q z₂ : ℝ,
      0 < x → x < 1 → 0 < y → y < 1 →
      0 < w₁ → w₁ < 1 → 0 < w₀ → w₀ < 1 → w₁ + w₀ ≤ 1 →
      0 < q → q < 1 → 0 < z₂ → z₂ < 1 →
      (94475618 / 10 ^ 8 : ℝ) <
        min (sliceDirect (1 / 10 ^ 7) (10300 / 10 ^ 6) (8046 / 10 ^ 6) p x y)
          (max ((sliceNear (1 / 10 ^ 7) (10300 / 10 ^ 6) (8046 / 10 ^ 6) p x y xi w₁ w₀ +
                  sliceMenu (10300 / 10 ^ 6) p z₂) / 2)
               ((sliceFar (1 / 10 ^ 7) (10300 / 10 ^ 6) (8046 / 10 ^ 6) p x xi q +
                  sliceMenu (10300 / 10 ^ 6) p z₂) / 2)) ∧
      (944783 / 10 ^ 6 : ℝ) <
        min (sliceDirect (1 / 10 ^ 4) (10219 / 10 ^ 6) (8483 / 10 ^ 6) p x y)
          (max ((sliceNear (1 / 10 ^ 4) (10219 / 10 ^ 6) (8483 / 10 ^ 6) p x y xi w₁ w₀ +
                  sliceMenu (10219 / 10 ^ 6) p z₂) / 2)
               ((sliceFar (1 / 10 ^ 4) (10219 / 10 ^ 6) (8483 / 10 ^ 6) p x xi q +
                  sliceMenu (10219 / 10 ^ 6) p z₂) / 2)) ∧
      (945038 / 10 ^ 6 : ℝ) <
        min (sliceDirect (1 / 10 ^ 3) (9711 / 10 ^ 6) (8377 / 10 ^ 6) p x y)
          (max ((sliceNear (1 / 10 ^ 3) (9711 / 10 ^ 6) (8377 / 10 ^ 6) p x y xi w₁ w₀ +
                  sliceMenu (9711 / 10 ^ 6) p z₂) / 2)
               ((sliceFar (1 / 10 ^ 3) (9711 / 10 ^ 6) (8377 / 10 ^ 6) p x xi q +
                  sliceMenu (9711 / 10 ^ 6) p z₂) / 2)) ∧
      (946162 / 10 ^ 6 : ℝ) <
        min (sliceDirect (5 / 10 ^ 3) (7491 / 10 ^ 6) (7466 / 10 ^ 6) p x y)
          (max ((sliceNear (5 / 10 ^ 3) (7491 / 10 ^ 6) (7466 / 10 ^ 6) p x y xi w₁ w₀ +
                  sliceMenu (7491 / 10 ^ 6) p z₂) / 2)
               ((sliceFar (5 / 10 ^ 3) (7491 / 10 ^ 6) (7466 / 10 ^ 6) p x xi q +
                  sliceMenu (7491 / 10 ^ 6) p z₂) / 2)) ∧
      (947532 / 10 ^ 6 : ℝ) <
        min (sliceDirect (1 / 10 ^ 2) (4701 / 10 ^ 6) (6898 / 10 ^ 6) p x y)
          (max ((sliceNear (1 / 10 ^ 2) (4701 / 10 ^ 6) (6898 / 10 ^ 6) p x y xi w₁ w₀ +
                  sliceMenu (4701 / 10 ^ 6) p z₂) / 2)
               ((sliceFar (1 / 10 ^ 2) (4701 / 10 ^ 6) (6898 / 10 ^ 6) p x xi q +
                  sliceMenu (4701 / 10 ^ 6) p z₂) / 2))) ∧
    -- 5. Table 2 single-slice direct bound at (0.00660, 0.00400), σ = 10⁻²
    (∃ x y : ℝ, 0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧
      sliceDirect (1 / 10 ^ 2) (66 / 10000) (400 / 100000) p x y < 94667843 / 10 ^ 8 ∧
      (3277 / 10 ^ 6 : ℝ) < binEntropy p - sliceDirect (1 / 10 ^ 2) (66 / 10000) (400 / 100000) p x y ∧
      (56000000 : ℝ) * (584 / 10 ^ 13 : ℝ) <
        binEntropy p - sliceDirect (1 / 10 ^ 2) (66 / 10000) (400 / 100000) p x y) :=
  CollatzTwoWindow.prop_saddle_tradeoff

end CollatzTwoWindowChallenge
