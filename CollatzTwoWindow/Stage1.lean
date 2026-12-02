module

public import CollatzTwoWindow.BeyondBaseline

import Mathlib.Tactic

/-!
# Stage-1 Fixed-Height Shell Bound (Draft 3 Theorem 4)

Formalizes Draft 3 Theorem 4 (`thm:stage1`): with `e = 10^{-7}` and
`m₁(k) = ⌊0.515 k⌋`, the fixed-height survivor set

`𝒩_k = {n ∈ [2^k, 2^(k+1)) : T^j(n) ≥ 2^((1 - e) k) for 0 ≤ j ≤ k + m₁(k)}`

satisfies `#𝒩_k ≤ C 2^(0.9484 k)` for all `k ≥ k₀` (ineffective `k₀`, `C`), and consequently
`N_T(X) = O(X^0.9484)`. The theorem is parameterized solely by the explicit three-place
Subspace interface `ThreePlaceSubspaceHypothesis (1 / 20000) H₀ R` with
`H₀ ≤ 2^(0.49597 * 2^40)`, the same hypothesis as `collatz_two_window_wide_0945_master`.

Proof route (recorded for the fidelity audit): `𝒩_k` is contained in the fixed-height set
`fixedHeightSurvivors k` through only `k + ⌊0.508 k⌋` steps. For that set we prove the
fixed-height affine-offset invariant `B_i(n) ≤ (7/10) 2^(e k) s_i(n) 3^(s_i(n))`
(`affineOffset_le_of_fixed_height`), the prefix-product lower bound
`3^(s_i(n)) ≥ 2^(i - e k - 2)` (`fh_three_pow_lower`), and then rerun the two-window slice
machinery of `BeyondBaseline.lean` on it: a high-product tail class (`3^(s_k) ≥ 2^(1.012 k)`,
one-window bound), and the retained wrap-separated slices, which are bounded by the near/far
collision split and Cauchy–Schwarz against the second-window residue menu. The slice
exponents are certified by the 202-leaf wide BSP certificate, widened by a Lipschitz argument
from `[-10^{-7}, ·]` to `[-2·10^{-7}, ·]` to absorb the fixed-height `O(1/k)` slack
(`wide_slack_widened_bound`, `< 0.9459`). Wrap-separation failures are converted into
three-place Subspace witnesses (`fh_wrap_separation_failure_witness`) and confined to `R`
exceptional bands, beyond which every shell is good. This is the Theorem 2 machinery applied
to the larger fixed-height set, not the paper's 3-class Hoeffding route at `τ₁ = 0.485`; the
statement proved is the paper's.
-/

@[expose] public section

namespace CollatzTwoWindow

/-! ## 1. Fixed-height survivor sets -/

/-- Draft 3 Theorem 4 survivor set `𝒩_k`: starts `n ∈ [2^k, 2^(k+1))` whose shortcut orbit
satisfies `T^j(n) ≥ 2^((1 - 10^{-7}) k)` for every `0 ≤ j ≤ k + ⌊0.515 k⌋`. -/
noncomputable def stage1Survivors (k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (fun n =>
    ∀ j : ℕ, j ≤ k + (515 * k) / 1000 →
      (2 : ℝ) ^ ((1 - (1 : ℝ) / 10 ^ 7) * (k : ℝ)) ≤ (T^[j] n : ℝ))

/-- Auxiliary fixed-height set through `k + ⌊0.508 k⌋` steps (a superset of `𝒩_k`). -/
noncomputable def fixedHeightSurvivors (k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (fun n =>
    ∀ j : ℕ, j ≤ k + (508 * k) / 1000 →
      (2 : ℝ) ^ ((1 - (1 : ℝ) / 10 ^ 7) * (k : ℝ)) ≤ (T^[j] n : ℝ))

/-- Membership in `𝒩_k`, stated in the instance context of this file (so that downstream
statement copies can be bridged without re-synthesizing the filter's decidability instance). -/
theorem mem_stage1Survivors {k n : ℕ} :
    n ∈ stage1Survivors k ↔ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)) ∧
      ∀ j : ℕ, j ≤ k + (515 * k) / 1000 →
        (2 : ℝ) ^ ((1 - (1 : ℝ) / 10 ^ 7) * (k : ℝ)) ≤ (T^[j] n : ℝ) := by
  classical
  unfold stage1Survivors
  exact Finset.mem_filter

/-- `𝒩_k ⊆ fixedHeightSurvivors k`, since `⌊0.508 k⌋ ≤ ⌊0.515 k⌋`. -/
theorem stage1Survivors_subset (k : ℕ) : stage1Survivors k ⊆ fixedHeightSurvivors k := by
  classical
  intro n hn
  unfold stage1Survivors at hn
  unfold fixedHeightSurvivors
  rw [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, fun j hj => hn.2 j (by omega)⟩

/-- Every never-dropping start of shell `k` lies in `𝒩_k`. -/
theorem shellNeverDrops_le_stage1Survivors (k : ℕ) :
    shellNeverDrops k ≤ (stage1Survivors k).card := by
  classical
  unfold shellNeverDrops stage1Survivors
  apply Finset.card_le_card
  intro n hn
  rw [Finset.mem_filter] at hn ⊢
  refine ⟨hn.1, fun j _ => ?_⟩
  have hnI := Finset.mem_Ico.mp hn.1
  have hle : n ≤ T^[j] n := by
    cases j with
    | zero => simp
    | succ j' => exact hn.2 (j' + 1) (by omega)
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h1 : (2 : ℝ) ^ ((1 - (1 : ℝ) / 10 ^ 7) * (k : ℝ)) ≤ (2 : ℝ) ^ k := by
    rw [← Real.rpow_natCast (2 : ℝ) k]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2 : ((2 : ℝ) ^ k) ≤ (n : ℝ) := by exact_mod_cast hnI.1
  have h3 : (n : ℝ) ≤ (T^[j] n : ℝ) := by exact_mod_cast hle
  linarith

/-! ## 2. Fixed-height affine-offset invariant and prefix-product lower bounds -/

/-- `14 k 2^(e k) ≤ 2^k` for `k ≥ 2^40` (`e = 10^{-7}`). -/
lemma fh_slack {k : ℕ} (hk : 2 ^ 40 ≤ k) :
    14 * (k : ℝ) * (2 : ℝ) ^ ((1 / 10 ^ 7 : ℝ) * (k : ℝ)) ≤ (2 : ℝ) ^ k := by
  have hk_r := cast_ge_two_pow_40 hk
  have hk_pow := nat_le_two_rpow_small hk
  calc 14 * (k : ℝ) * (2 : ℝ) ^ ((1 / 10 ^ 7 : ℝ) * (k : ℝ))
      ≤ (2 : ℝ) ^ (4 : ℝ) * ((2 : ℝ) ^ ((4 / 10 ^ 9 : ℝ) * (k : ℝ)) *
          (2 : ℝ) ^ ((1 / 10 ^ 7 : ℝ) * (k : ℝ))) := by
        have h16 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
        rw [h16]
        have hE : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 / 10 ^ 7 : ℝ) * (k : ℝ)) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hk_pow hE]
    _ = (2 : ℝ) ^ (4 + (4 / 10 ^ 9 + 1 / 10 ^ 7 : ℝ) * (k : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
    _ ≤ (2 : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = (2 : ℝ) ^ k := Real.rpow_natCast 2 k

/-- **Fixed-height affine-offset invariant:** if `n < 2^(k+1)` (`k ≥ 2^40`) stays at or above
`2^((1 - e) k)` during its first `i ≤ 2k` steps, then
`B_i(n) ≤ (7/10) 2^(e k) s_i(n) 3^(s_i(n))`. -/
theorem affineOffset_le_of_fixed_height {k n : ℕ} (hk : 2 ^ 40 ≤ k) (hn : n < 2 ^ (k + 1)) :
    ∀ i : ℕ, i ≤ 2 * k →
      (∀ l : ℕ, l < i → (2 : ℝ) ^ ((1 - (1 : ℝ) / 10 ^ 7) * (k : ℝ)) ≤ (T^[l] n : ℝ)) →
      (affineOffset i n : ℝ) ≤ (7 / 10) * (2 : ℝ) ^ ((1 / 10 ^ 7 : ℝ) * (k : ℝ)) *
        (oddCount i n : ℝ) * (3 : ℝ) ^ oddCount i n := by
  intro i
  induction i with
  | zero => intro _ _; simp [affineOffset, oddCount]
  | succ i ih =>
    intro hi hfix
    have hIH := ih (by omega) (fun l hl => hfix l (by omega))
    set E : ℝ := (2 : ℝ) ^ ((1 / 10 ^ 7 : ℝ) * (k : ℝ))
    set F : ℝ := (2 : ℝ) ^ ((1 - (1 : ℝ) / 10 ^ 7) * (k : ℝ))
    have hE_pos : 0 < E := by positivity
    have hF_pos : 0 < F := by positivity
    have hEF : E * F = (2 : ℝ) ^ k := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast (2 : ℝ) k]
      congr 1; ring
    by_cases hodd : T^[i] n % 2 = 1
    · have hB : affineOffset (i + 1) n = 3 * affineOffset i n + 2 ^ i := by
        simp [affineOffset, hodd]
      have hs : oddCount (i + 1) n = oddCount i n + 1 := by simp [oddCount, hodd]
      rw [hB, hs]
      set s := oddCount i n
      set B := affineOffset i n
      have hsi : (s : ℝ) ≤ 2 * (k : ℝ) := by
        have h1 : s ≤ i := oddCount_le i n
        have h2 : ((s : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : s ≤ 2 * k)
        push_cast at h2; linarith
      have haff : (2 : ℝ) ^ i * (T^[i] n : ℝ) = (3 : ℝ) ^ s * (n : ℝ) + (B : ℝ) := by
        exact_mod_cast two_pow_mul_iterate i n
      have hfi := hfix i (by omega)
      have hn_r : (n : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
        have : (n : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast hn
        rw [pow_succ] at this; linarith
      have hslack : 14 * (k : ℝ) * E ≤ (2 : ℝ) ^ k := fh_slack hk
      have h3s_pos : (0 : ℝ) < (3 : ℝ) ^ s := by positivity
      have h2i_pos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
      -- `2^i F ≤ 3^s (n + c s)` with `c = (7/10) E`.
      have hstep1 : (2 : ℝ) ^ i * F ≤ (3 : ℝ) ^ s * ((n : ℝ) + (7 / 10) * E * (s : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hfi h2i_pos.le
        nlinarith [hIH]
      -- `n + c s ≤ 3 c F`.
      have hstep2 : (n : ℝ) + (7 / 10) * E * (s : ℝ) ≤ 3 * ((7 / 10) * E) * F := by
        have hcs : (7 / 10) * E * (s : ℝ) ≤ (7 / 10) * E * (2 * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hsi (by positivity)
        linarith [hEF, hslack, hcs, hn_r]
      have hkey : (2 : ℝ) ^ i ≤ 3 * ((7 / 10) * E) * (3 : ℝ) ^ s := by
        have h1 : (2 : ℝ) ^ i * F ≤ (3 : ℝ) ^ s * (3 * ((7 / 10) * E) * F) :=
          hstep1.trans (mul_le_mul_of_nonneg_left hstep2 h3s_pos.le)
        have h2 : (2 : ℝ) ^ i * F ≤ (3 * ((7 / 10) * E) * (3 : ℝ) ^ s) * F := by linarith
        exact le_of_mul_le_mul_right h2 hF_pos
      push_cast
      rw [pow_succ]
      nlinarith [hIH, hkey]
    · have hB : affineOffset (i + 1) n = affineOffset i n := by simp [affineOffset, hodd]
      have hs : oddCount (i + 1) n = oddCount i n := by simp [oddCount, hodd]
      rw [hB, hs]
      exact hIH

/-- Offset bound for fixed-height survivors: `B_i(n) / 3^(s_i(n)) ≤ (k / 2) 2^(e k)` whenever
`i ≤ k + ⌊0.508 k⌋` and `10 s_i(n) ≤ 7 k`. -/
theorem fh_offset_div_le {k n i : ℕ} (hk : 2 ^ 40 ≤ k) (hn : n ∈ fixedHeightSurvivors k)
    (hi : i ≤ k + (508 * k) / 1000) (hs : 10 * oddCount i n ≤ 7 * k) :
    (affineOffset i n : ℝ) / (3 : ℝ) ^ oddCount i n ≤
      ((k : ℝ) / 2) * (2 : ℝ) ^ ((1 / 10 ^ 7 : ℝ) * (k : ℝ)) := by
  classical
  unfold fixedHeightSurvivors at hn
  have hn' := Finset.mem_filter.mp hn
  have hnI := Finset.mem_Ico.mp hn'.1
  have hinv := affineOffset_le_of_fixed_height hk hnI.2 i (by omega)
    (fun l hl => hn'.2 l (by omega))
  have h3_pos : (0 : ℝ) < (3 : ℝ) ^ oddCount i n := by positivity
  have hs_r : (oddCount i n : ℝ) ≤ (7 / 10) * (k : ℝ) := by
    have : ((10 * oddCount i n : ℕ) : ℝ) ≤ ((7 * k : ℕ) : ℝ) := by exact_mod_cast hs
    push_cast at this; linarith
  rw [div_le_iff₀ h3_pos]
  have hE : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 / 10 ^ 7 : ℝ) * (k : ℝ)) := by positivity
  have h1 : (7 / 10) * (2 : ℝ) ^ ((1 / 10 ^ 7 : ℝ) * (k : ℝ)) * (oddCount i n : ℝ) ≤
      ((k : ℝ) / 2) * (2 : ℝ) ^ ((1 / 10 ^ 7 : ℝ) * (k : ℝ)) := by
    nlinarith [mul_le_mul_of_nonneg_left hs_r hE]
  calc (affineOffset i n : ℝ)
      ≤ (7 / 10) * (2 : ℝ) ^ ((1 / 10 ^ 7 : ℝ) * (k : ℝ)) * (oddCount i n : ℝ) *
          (3 : ℝ) ^ oddCount i n := hinv
    _ ≤ ((k : ℝ) / 2) * (2 : ℝ) ^ ((1 / 10 ^ 7 : ℝ) * (k : ℝ)) * (3 : ℝ) ^ oddCount i n :=
        mul_le_mul_of_nonneg_right h1 h3_pos.le

/-- Prefix-product lower bound for fixed-height survivors:
`3^(s_i(n)) ≥ 2^(i - e k - 2)` for every `i ≤ k + ⌊0.508 k⌋`. -/
theorem fh_three_pow_lower {k n : ℕ} (hk : 2 ^ 40 ≤ k) (hn : n ∈ fixedHeightSurvivors k)
    (i : ℕ) (hi : i ≤ k + (508 * k) / 1000) :
    (2 : ℝ) ^ ((i : ℝ) - (1 / 10 ^ 7 : ℝ) * (k : ℝ) - 2) ≤ (3 : ℝ) ^ oddCount i n := by
  classical
  have hn0 := hn
  unfold fixedHeightSurvivors at hn
  have hn' := Finset.mem_filter.mp hn
  have hnI := Finset.mem_Ico.mp hn'.1
  have hinv := affineOffset_le_of_fixed_height hk hnI.2 i (by omega)
    (fun l hl => hn'.2 l (by omega))
  set s := oddCount i n
  set E : ℝ := (2 : ℝ) ^ ((1 / 10 ^ 7 : ℝ) * (k : ℝ))
  set F : ℝ := (2 : ℝ) ^ ((1 - (1 : ℝ) / 10 ^ 7) * (k : ℝ))
  have hfi := hn'.2 i hi
  have haff : (2 : ℝ) ^ i * (T^[i] n : ℝ) = (3 : ℝ) ^ s * (n : ℝ) + (affineOffset i n : ℝ) := by
    exact_mod_cast two_pow_mul_iterate i n
  have hn_r : (n : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
    have : (n : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast hnI.2
    rw [pow_succ] at this; linarith
  have hsi : (s : ℝ) ≤ 2 * (k : ℝ) := by
    have h1 : s ≤ i := oddCount_le i n
    have h2 : ((s : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : s ≤ 2 * k)
    push_cast at h2; linarith
  have hslack : 14 * (k : ℝ) * E ≤ (2 : ℝ) ^ k := fh_slack hk
  have hE_pos : 0 < E := by positivity
  have h3s_pos : (0 : ℝ) < (3 : ℝ) ^ s := by positivity
  have h2i_pos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  have hcs : (7 / 10) * E * (s : ℝ) ≤ (7 / 10) * E * (2 * (k : ℝ)) :=
    mul_le_mul_of_nonneg_left hsi (by positivity)
  have hsum : (n : ℝ) + (7 / 10) * E * (s : ℝ) ≤ 4 * (2 : ℝ) ^ k := by
    linarith [hslack, hcs, hn_r]
  have hupper : (2 : ℝ) ^ i * F ≤ (3 : ℝ) ^ s * (4 * (2 : ℝ) ^ k) := by
    have h1 := mul_le_mul_of_nonneg_left hfi h2i_pos.le
    have h2 : (3 : ℝ) ^ s * (n : ℝ) + (affineOffset i n : ℝ) ≤
        (3 : ℝ) ^ s * ((n : ℝ) + (7 / 10) * E * (s : ℝ)) := by nlinarith [hinv]
    nlinarith [mul_le_mul_of_nonneg_left hsum h3s_pos.le]
  have hpow : (2 : ℝ) ^ ((i : ℝ) - (1 / 10 ^ 7 : ℝ) * (k : ℝ) - 2) * (4 * (2 : ℝ) ^ k) =
      (2 : ℝ) ^ i * F := by
    have h4 : (4 : ℝ) * (2 : ℝ) ^ k = (2 : ℝ) ^ ((2 : ℝ) + (k : ℝ)) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]; norm_num
    rw [h4, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast (2 : ℝ) i,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have h4pos : (0 : ℝ) < 4 * (2 : ℝ) ^ k := by positivity
  have hfinal : (2 : ℝ) ^ ((i : ℝ) - (1 / 10 ^ 7 : ℝ) * (k : ℝ) - 2) * (4 * (2 : ℝ) ^ k) ≤
      (3 : ℝ) ^ s * (4 * (2 : ℝ) ^ k) := by rw [hpow]; exact hupper
  exact le_of_mul_le_mul_right hfinal h4pos

/-- At `i = k`: `3^(s_k(n)) ≥ 2^((1 - 2e) k)` for fixed-height survivors. -/
theorem fh_three_pow_lower_k {k n : ℕ} (hk : 2 ^ 40 ≤ k) (hn : n ∈ fixedHeightSurvivors k) :
    (2 : ℝ) ^ ((1 - (2 : ℝ) / 10 ^ 7) * (k : ℝ)) ≤ (3 : ℝ) ^ oddCount k n := by
  have h := fh_three_pow_lower hk hn k (Nat.le_add_right k _)
  have hk_r := cast_ge_two_pow_40 hk
  refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) h
  linarith

/-- `3^s < 2^(1.012 k)` forces `10 s ≤ 7 k`. -/
lemma ten_mul_le_seven_mul_of_three_pow_lt {s k : ℕ}
    (h : (3 : ℝ) ^ s < (2 : ℝ) ^ ((1012 / 1000 : ℝ) * (k : ℝ))) : 10 * s ≤ 7 * k := by
  have hlt := oddCount_lt_of_three_pow_lt_rpow h
  have hp := log3_two_bounds
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hs : (s : ℝ) ≤ (7 / 10) * (k : ℝ) := by nlinarith
  have : ((10 * s : ℕ) : ℝ) ≤ ((7 * k : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

/-- Unconditional high-product tail for fixed-height survivors (`δ ≥ 0.012`). -/
theorem fh_high_product_tail_card_le (k : ℕ) :
    (((fixedHeightSurvivors k).filter
      (fun n => (2 : ℝ) ^ ((1012 / 1000 : ℝ) * (k : ℝ)) ≤ (3 : ℝ) ^ oddCount k n)).card : ℝ) ≤
      (2 : ℝ) ^ ((943928 / 10 ^ 6 : ℝ) * (k : ℝ)) := by
  classical
  set p := Real.log 2 / Real.log 3
  set s₀ : ℝ := (1012 / 1000 : ℝ) * p * (k : ℝ)
  have hsub :
      (fixedHeightSurvivors k).filter
        (fun n => (2 : ℝ) ^ ((1012 / 1000 : ℝ) * (k : ℝ)) ≤ (3 : ℝ) ^ oddCount k n) ⊆
      (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (fun n => s₀ ≤ (oddCount k n : ℝ)) := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    have hn1 := hn.1
    unfold fixedHeightSurvivors at hn1
    refine ⟨(Finset.mem_filter.mp hn1).1, ?_⟩
    have hge := oddCount_ge_of_rpow_le_three_pow hn.2
    dsimp [s₀, p]; linarith
  have h1 : (((fixedHeightSurvivors k).filter
      (fun n => (2 : ℝ) ^ ((1012 / 1000 : ℝ) * (k : ℝ)) ≤ (3 : ℝ) ^ oddCount k n)).card : ℝ) ≤
      (2 : ℝ) ^ crossEntropy (k : ℝ) s₀ (64 / 100) :=
    le_trans (by exact_mod_cast Finset.card_le_card hsub)
      (card_shell_filter_ge_le (by norm_num) (by norm_num))
  have hce : crossEntropy (k : ℝ) s₀ (64 / 100) =
      crossEntropy 1 ((1012 / 1000 : ℝ) * p) (64 / 100) * (k : ℝ) := by
    unfold crossEntropy; dsimp [s₀]; ring
  rw [hce] at h1
  exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (mul_le_mul_of_nonneg_right high_product_tail_bound.le (Nat.cast_nonneg k)))

/-- Prefix-residue shift injectivity on the fixed-height survivors of shell `k` at
separation slack `σ` (slices with `2^((1 - 2e) k) ≤ 3^s < 2^(1.012 k)`). -/
def HasWrapSeparationFH (σ : ℝ) (k : ℕ) : Prop :=
  let m : ℕ := (508 * k) / 1000
  let p : ℝ := Real.log 2 / Real.log 3
  ∀ s : ℕ, s ≤ k →
    (2 : ℝ) ^ ((1 - (2 : ℝ) / 10 ^ 7) * (k : ℝ)) ≤ (3 : ℝ) ^ s →
    (3 : ℝ) ^ s < (2 : ℝ) ^ ((1012 / 1000 : ℝ) * (k : ℝ)) →
    let δ : ℝ := (s : ℝ) / (p * (k : ℝ)) - 1
    let r : ℕ := Nat.ceil ((492 / 1000 + δ + 3 / 10 ^ 7 + σ) * (k : ℝ))
    ∀ n₁ ∈ fixedHeightSurvivors k, ∀ n₁' ∈ fixedHeightSurvivors k,
    ∀ n₂ ∈ fixedHeightSurvivors k, ∀ n₂' ∈ fixedHeightSurvivors k,
      oddCount k n₁ = s → oddCount k n₁' = s →
      oddCount k n₂ = s → oddCount k n₂' = s →
      T^[k] n₁ % 2 ^ m = T^[k] n₁' % 2 ^ m →
      T^[k] n₂ % 2 ^ m = T^[k] n₂' % 2 ^ m →
      n₁ % 2 ^ r = n₂ % 2 ^ r →
      n₁' % 2 ^ r = n₂' % 2 ^ r →
      (n₁' : ℤ) - (n₁ : ℤ) = (n₂' : ℤ) - (n₂ : ℤ)

/-! ## 3. Widened wide-slack certificate (`[-2·10^{-7}, 0.012] × [-2·10^{-7}, 1]`, `< 0.9459`) -/

/-- Cross-entropy perturbation: for `z ∈ [1/1024, 1023/1024]`,
`B(a, j; z) ≤ B(a', j'; z) + 10 (|a - a'| + 2 |j - j'|)`. -/
lemma crossEntropy_le_add_perturb {a j a' j' z : ℝ} (hz1 : (1 : ℝ) / 1024 ≤ z)
    (hz2 : z ≤ 1023 / 1024) :
    crossEntropy a j z ≤ crossEntropy a' j' z + 10 * (|a - a'| + 2 * |j - j'|) := by
  have hl := neg_logb2_le_ten hz1 hz2
  have hA0 : 0 ≤ -Real.logb 2 z := by
    have := Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) (by linarith : (0 : ℝ) ≤ z)
      (by linarith : z ≤ 1)
    linarith
  have hB0 : 0 ≤ -Real.logb 2 (1 - z) := by
    have := Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) (by linarith : (0 : ℝ) ≤ 1 - z)
      (by linarith : 1 - z ≤ 1)
    linarith
  unfold crossEntropy
  set A := -Real.logb 2 z
  set B := -Real.logb 2 (1 - z)
  have h1 : (j - j') * A ≤ |j - j'| * 10 :=
    calc (j - j') * A ≤ |j - j'| * A := mul_le_mul_of_nonneg_right (le_abs_self _) hA0
      _ ≤ |j - j'| * 10 := mul_le_mul_of_nonneg_left hl.1 (abs_nonneg _)
  have habs : (a - a') - (j - j') ≤ |a - a'| + |j - j'| := by
    have := le_abs_self (a - a'); have := neg_abs_le (j - j'); linarith
  have h2 : ((a - a') - (j - j')) * B ≤ (|a - a'| + |j - j'|) * 10 :=
    calc ((a - a') - (j - j')) * B ≤ (|a - a'| + |j - j'|) * B :=
          mul_le_mul_of_nonneg_right habs hB0
      _ ≤ (|a - a'| + |j - j'|) * 10 :=
          mul_le_mul_of_nonneg_left hl.2 (by positivity)
  linarith

set_option maxHeartbeats 1000000 in
/-- **Widened wide-slack certificate:** for every
`(δ, d_r) ∈ [-2·10^{-7}, 0.012] × [-2·10^{-7}, 1]` there are tilts in `[1/512, 511/512]`
with `min(U, max((N + M₂)/2, (F + M₂)/2)) < 0.9459`. Derived from
`wide_slack_0055_uniform_bound_with_floor` at the clamped point
`(max δ (-10^{-7}), max d_r (-10^{-7}))` and the perturbation bound
`crossEntropy_le_add_perturb` (total perturbation `< 10^{-4}`). -/
theorem wide_slack_widened_bound (δ d_r : ℝ)
    (hδ : -(2 / 10 ^ 7 : ℝ) ≤ δ ∧ δ ≤ 12 / 1000)
    (hd_r : -(2 / 10 ^ 7 : ℝ) ≤ d_r ∧ d_r ≤ 1) :
    let p := Real.log 2 / Real.log 3
    ∃ x y xi w₁ w₀ q z₂ : ℝ,
      (1 : ℝ) / 512 ≤ x ∧ x ≤ 511 / 512 ∧
      (1 : ℝ) / 512 ≤ y ∧ y ≤ 511 / 512 ∧
      (1 : ℝ) / 512 ≤ xi ∧ xi ≤ 511 / 512 ∧
      (1 : ℝ) / 512 ≤ w₁ ∧ w₁ ≤ 511 / 512 ∧
      (1 : ℝ) / 512 ≤ w₀ ∧ w₀ ≤ 511 / 512 ∧ w₁ + w₀ ≤ 1 ∧
      (1 : ℝ) / 512 ≤ q ∧ q ≤ 511 / 512 ∧
      (1 : ℝ) / 2 ≤ z₂ ∧ z₂ ≤ 511 / 512 ∧
      min (wideDirect δ d_r p x y)
        (max ((wideNear δ d_r p x y xi w₁ w₀ + wideMenu δ p z₂) / 2)
             ((wideFar δ d_r p x xi q + wideMenu δ p z₂) / 2)) < 9459 / 10000 := by
  intro p
  have hpdef : p = Real.log 2 / Real.log 3 := rfl
  clear_value p
  set δc := max δ (-(1 / 10 ^ 7 : ℝ)) with hδc_def
  set dc := max d_r (-(1 / 10 ^ 7 : ℝ)) with hdc_def
  have hδc : -(1 / 10 ^ 7 : ℝ) ≤ δc ∧ δc ≤ 12 / 1000 :=
    ⟨le_max_right _ _, max_le hδ.2 (by norm_num)⟩
  have hdc : -(1 / 10 ^ 7 : ℝ) ≤ dc ∧ dc ≤ 1 :=
    ⟨le_max_right _ _, max_le hd_r.2 (by norm_num)⟩
  have e1 : 0 ≤ δc - δ ∧ δc - δ ≤ 1 / 10 ^ 7 := by
    constructor
    · linarith [le_max_left δ (-(1 / 10 ^ 7 : ℝ))]
    · rcases le_total δ (-(1 / 10 ^ 7 : ℝ)) with h | h
      · rw [hδc_def, max_eq_right h]; linarith [hδ.1]
      · rw [hδc_def, max_eq_left h]; norm_num
  have e2 : 0 ≤ dc - d_r ∧ dc - d_r ≤ 1 / 10 ^ 7 := by
    constructor
    · linarith [le_max_left d_r (-(1 / 10 ^ 7 : ℝ))]
    · rcases le_total d_r (-(1 / 10 ^ 7 : ℝ)) with h | h
      · rw [hdc_def, max_eq_right h]; linarith [hd_r.1]
      · rw [hdc_def, max_eq_left h]; norm_num
  obtain ⟨x, y, xi, w₁, w₀, q, z₂, hx1, hx2, hy1, hy2, hxi1, hxi2,
    hw11, hw12, hw01, hw02, hwsum, hq1, hq2, hz21, hz22, hlt⟩ :=
    wide_slack_0055_uniform_bound_with_floor δc dc hδc hdc
  rw [← hpdef] at hlt
  refine ⟨x, y, xi, w₁, w₀, q, z₂, hx1, hx2, hy1, hy2, hxi1, hxi2,
    hw11, hw12, hw01, hw02, hwsum, hq1, hq2, hz21, hz22, ?_⟩
  have hp := log3_two_bounds
  rw [← hpdef] at hp
  have hp0 : 0 < p := by linarith [hp.1]
  have hp1 : p < 1 := by linarith [hp.2]
  -- Abbreviations for the two nonnegative perturbations (made opaque so that `linarith`
  -- never unfolds the `max` clamps).
  set u := δc - δ with hu
  set w := dc - d_r with hw
  clear_value u w δc dc
  have hxi0 : 0 ≤ xi := by linarith
  have hxi1' : xi ≤ 1 := by linarith
  have hpu : 0 ≤ p * u ∧ p * u ≤ 1 / 10 ^ 7 :=
    ⟨mul_nonneg hp0.le e1.1, (mul_le_of_le_one_left e1.1 hp1.le).trans e1.2⟩
  have hpw : 0 ≤ p * w ∧ p * w ≤ 1 / 10 ^ 7 :=
    ⟨mul_nonneg hp0.le e2.1, (mul_le_of_le_one_left e2.1 hp1.le).trans e2.2⟩
  have hxu : 0 ≤ xi * u ∧ xi * u ≤ 1 / 10 ^ 7 :=
    ⟨mul_nonneg hxi0 e1.1, (mul_le_of_le_one_left e1.1 hxi1').trans e1.2⟩
  have hxu' : 0 ≤ (1 - xi) * u ∧ (1 - xi) * u ≤ 1 / 10 ^ 7 :=
    ⟨mul_nonneg (by linarith) e1.1,
      (mul_le_of_le_one_left e1.1 (by linarith : 1 - xi ≤ 1)).trans e1.2⟩
  have hzj : p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)) -
      p * (508 / 1000 - δc - (1 / 10 ^ 7) * (1508 / 1000)) = p * u := by rw [hu]; ring
  -- Per-term cross-entropy perturbations (each argument moves by at most `3·10^{-7}`).
  have habs3 : ∀ t : ℝ, -(3 / 10 ^ 7 : ℝ) ≤ t → t ≤ 3 / 10 ^ 7 → |t| ≤ 3 / 10 ^ 7 :=
    fun t h1 h2 => abs_le.mpr ⟨h1, h2⟩
  have hce : ∀ {a j a' j' z : ℝ}, (1 : ℝ) / 512 ≤ z → z ≤ 511 / 512 →
      |a - a'| ≤ 3 / 10 ^ 7 → |j - j'| ≤ 3 / 10 ^ 7 →
      crossEntropy a j z ≤ crossEntropy a' j' z + 9 / 10 ^ 6 := by
    intro a j a' j' z hz1 hz2 ha hj
    have := crossEntropy_le_add_perturb (a := a) (j := j) (a' := a') (j' := j')
      (by linarith : (1 : ℝ) / 1024 ≤ z) (by linarith : z ≤ 1023 / 1024)
    linarith
  have hrho : wideRho δ = wideRho δc - u := by unfold wideRho; rw [hu]; ring
  have hlen : wideLen δ = wideLen δc + u := by unfold wideLen wideRho; rw [hu]; ring
  have hpref : widePref δ d_r p = widePref δc dc p - (p * u + p * w) := by
    unfold widePref wideRho; rw [hu, hw]; ring
  have hsuf : wideSuf δ d_r p = wideSuf δc dc p + p * w := by
    unfold wideSuf widePref wideRho; rw [hw]; ring
  have hCx := hce (a := wideRho δ) (j := widePref δ d_r p) (a' := wideRho δc)
    (j' := widePref δc dc p) hx1 hx2
    (habs3 _ (by rw [hrho]; linarith) (by rw [hrho]; linarith))
    (habs3 _ (by rw [hpref]; linarith) (by rw [hpref]; linarith))
  have hCy := hce (a := wideLen δ) (j := wideSuf δ d_r p) (a' := wideLen δc)
    (j' := wideSuf δc dc p) hy1 hy2
    (habs3 _ (by rw [hlen]; linarith) (by rw [hlen]; linarith))
    (habs3 _ (by rw [hsuf]; linarith) (by rw [hsuf]; linarith))
  have hCw1 := hce (a := wideSuf δ d_r p) (j := xi * wideLen δ / 2) (a' := wideSuf δc dc p)
    (j' := xi * wideLen δc / 2) hw11 hw12
    (habs3 _ (by rw [hsuf]; linarith) (by rw [hsuf]; linarith))
    (habs3 _ (by rw [hlen]; linarith) (by rw [hlen]; linarith))
  have hCw0 := hce (a := wideLen δ - wideSuf δ d_r p) (j := xi * wideLen δ / 2)
    (a' := wideLen δc - wideSuf δc dc p) (j' := xi * wideLen δc / 2) hw01 hw02
    (habs3 _ (by rw [hlen, hsuf]; linarith) (by rw [hlen, hsuf]; linarith))
    (habs3 _ (by rw [hlen]; linarith) (by rw [hlen]; linarith))
  have hCq := hce (a := wideLen δ - xi * wideLen δ)
    (j := wideSuf δ d_r p - xi * wideLen δ / 2)
    (a' := wideLen δc - xi * wideLen δc) (j' := wideSuf δc dc p - xi * wideLen δc / 2) hq1 hq2
    (habs3 _ (by rw [hlen]; linarith) (by rw [hlen]; linarith))
    (habs3 _ (by rw [hlen, hsuf]; linarith) (by rw [hlen, hsuf]; linarith))
  have hCz := hce (a := (508 / 1000 : ℝ)) (j := p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)))
    (a' := (508 / 1000 : ℝ)) (j' := p * (508 / 1000 - δc - (1 / 10 ^ 7) * (1508 / 1000)))
    (by linarith) hz22 (habs3 _ (by norm_num) (by norm_num))
    (habs3 _ (by rw [hzj]; linarith) (by rw [hzj]; linarith))
  have hmax0 : max 0 (wideRho δ + d_r - 508 / 1000) ≤ max 0 (wideRho δc + dc - 508 / 1000) :=
    max_le_max le_rfl (by rw [hrho]; linarith)
  have hxilen : xi * wideLen δ ≤ xi * wideLen δc + 1 / 10 ^ 7 := by rw [hlen]; linarith
  have hD : wideDirect δ d_r p x y ≤ wideDirect δc dc p x y + 1 / 10 ^ 4 := by
    unfold wideDirect; linarith
  have hN : wideNear δ d_r p x y xi w₁ w₀ ≤ wideNear δc dc p x y xi w₁ w₀ + 4 / 10 ^ 4 := by
    unfold wideNear; linarith
  have hF : wideFar δ d_r p x xi q ≤ wideFar δc dc p x xi q + 4 / 10 ^ 4 := by
    unfold wideFar; linarith
  have hM : wideMenu δ p z₂ ≤ wideMenu δc p z₂ + 1 / 10 ^ 4 := by
    unfold wideMenu; linarith
  have hmono : min (wideDirect δ d_r p x y)
      (max ((wideNear δ d_r p x y xi w₁ w₀ + wideMenu δ p z₂) / 2)
           ((wideFar δ d_r p x xi q + wideMenu δ p z₂) / 2)) ≤
      min (wideDirect δc dc p x y)
        (max ((wideNear δc dc p x y xi w₁ w₀ + wideMenu δc p z₂) / 2)
             ((wideFar δc dc p x xi q + wideMenu δc p z₂) / 2)) + 5 / 10 ^ 4 := by
    rcases min_choice (wideDirect δc dc p x y)
      (max ((wideNear δc dc p x y xi w₁ w₀ + wideMenu δc p z₂) / 2)
           ((wideFar δc dc p x xi q + wideMenu δc p z₂) / 2)) with h | h
    · rw [h]; exact (min_le_left _ _).trans (by linarith)
    · rw [h]
      refine (min_le_right _ _).trans ?_
      refine max_le ?_ ?_
      · have := le_max_left ((wideNear δc dc p x y xi w₁ w₀ + wideMenu δc p z₂) / 2)
          ((wideFar δc dc p x xi q + wideMenu δc p z₂) / 2)
        linarith
      · have := le_max_right ((wideNear δc dc p x y xi w₁ w₀ + wideMenu δc p z₂) / 2)
          ((wideFar δc dc p x xi q + wideMenu δc p z₂) / 2)
        linarith
  linarith

/-! ## 4. Fixed-height slice machinery (adapted from `BeyondBaseline.lean`) -/

/-- **Fixed-Height Wrap-Separation Failure Witness:**
If `HasWrapSeparationFH σ k` fails at any shell `k ≥ 2^{40}` (for `σ ∈ {10^{-4}, 10^{-7}}`),
then there exists a nonzero non-diagonal integer vector `(X, Z)` satisfying ALL hypotheses
of `subspace_implies_exceptional_bands` (`CollisionReduction.lean`) with
`δ_ST = σ / 2`, `c_lo = 0.49597`, `c_hi = 1.50801`, and `H₀ ≤ 2^(0.49597 * 2^40)`. -/
theorem fh_wrap_separation_failure_witness {σ H₀ : ℝ} {k : ℕ}
    (hσ : σ = 1 / 10 ^ 4 ∨ σ = 1 / 10 ^ 7)
    (hH₀ : H₀ ≤ (2 : ℝ) ^ ((49597 / 100000 : ℝ) * ((2 ^ 40 : ℕ) : ℝ)))
    (hk : 2 ^ 40 ≤ k)
    (hfail : ¬ HasWrapSeparationFH σ k) :
    ∃ X Z : ℤ, X ≠ 0 ∧ Z ≠ 0 ∧ X ≠ Z ∧
      H₀ ≤ max |(X / (Int.gcd X Z : ℤ) : ℝ)| |(Z / (Int.gcd X Z : ℤ) : ℝ)| ∧
      threePlaceProduct X Z <
        (((X / (Int.gcd X Z : ℤ) : ℤ) : ℝ) ^ 2 +
          ((Z / (Int.gcd X Z : ℤ) : ℤ) : ℝ) ^ 2) ^ (-(σ / 2) / 2) ∧
      |(X : ℝ)| ≤ (2 : ℝ) ^ ((150801 / 100000 : ℝ) * (k : ℝ)) ∧
      |(Z : ℝ) / (X : ℝ) - 1| ≤ (2 : ℝ) ^ (-(49597 / 100000 : ℝ) * (k : ℝ)) := by
  unfold HasWrapSeparationFH at hfail
  dsimp only at hfail
  push Not at hfail
  obtain ⟨s, hsk, h3lo, h3hi, n₁, hn₁, n₁', hn₁', n₂, hn₂, n₂', hn₂',
    hs1, hs1', hs2, hs2', hm1, hm2, hr1, hr2, hdne⟩ := hfail
  set m : ℕ := (508 * k) / 1000
  set p : ℝ := Real.log 2 / Real.log 3
  set δ : ℝ := (s : ℝ) / (p * (k : ℝ)) - 1
  set ρ : ℝ := 492 / 1000 + δ + 3 / 10 ^ 7 + σ
  set r : ℕ := Nat.ceil (ρ * (k : ℝ))
  have hk_r := cast_ge_two_pow_40 hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hp_pos : 0 < p := by have := log3_two_bounds.1; linarith
  have h3s_eq : (3 : ℝ) ^ s = (2 : ℝ) ^ ((1 + δ) * (k : ℝ)) := by
    have h1 : (1 + δ) * (k : ℝ) = (s : ℝ) / p := by
      dsimp [δ]; field_simp [hp_pos.ne', hk_pos.ne']; ring
    rw [h1]
    have hp_eq : (s : ℝ) / p = (s : ℝ) * Real.log 3 / Real.log 2 := by
      dsimp [p]; field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne',
        (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne']
    rw [hp_eq, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne',
      ← Real.log_pow, Real.exp_log (by positivity)]
  have hδ_lo : -(2 / 10 ^ 7 : ℝ) ≤ δ := by
    have hge := oddCount_ge_of_rpow_le_three_pow h3lo
    dsimp [δ, p] at hge ⊢
    rw [le_sub_iff_add_le, le_div_iff₀ (mul_pos hp_pos hk_pos)]
    linarith
  have hδ_hi : δ < 12 / 1000 := by
    have hlt := oddCount_lt_of_three_pow_lt_rpow h3hi
    dsimp [δ, p] at hlt ⊢
    rw [sub_lt_iff_lt_add, div_lt_iff₀ (mul_pos hp_pos hk_pos)]
    linarith
  have hσ_lo : (1 : ℝ) / 10 ^ 7 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_hi : σ ≤ (1 : ℝ) / 10 ^ 4 := by rcases hσ with rfl | rfl <;> norm_num
  have hm_ge : (508 / 1000 : ℝ) * (k : ℝ) - 1 ≤ (m : ℝ) := by
    have h1 : 508 * k < 1000 * (m + 1) := by dsimp [m]; omega
    have h1r : (508 : ℝ) * (k : ℝ) < 1000 * ((m : ℝ) + 1) := by exact_mod_cast h1
    linarith
  have hr_ge : ρ * (k : ℝ) ≤ (r : ℝ) := Nat.le_ceil _
  have hr_lt : (r : ℝ) < ρ * (k : ℝ) + 1 := Nat.ceil_lt_add_one (by dsimp [ρ]; nlinarith)
  have hrle : r ≤ k + m := by
    have h1 : (r : ℝ) ≤ (k : ℝ) := by dsimp [ρ] at hr_lt; nlinarith
    have h2 : r ≤ k := by exact_mod_cast h1
    omega
  have hm3 : 3 ≤ m := by dsimp [m]; omega
  set R : ℝ := ((k : ℝ) / 2) * (2 : ℝ) ^ ((1 / 10 ^ 7 : ℝ) * (k : ℝ))
  have hs07 : 10 * s ≤ 7 * k := ten_mul_le_seven_mul_of_three_pow_lt h3hi
  have hOff_all : ∀ n ∈ fixedHeightSurvivors k, oddCount k n = s →
      (affineOffset k n : ℝ) / (3 : ℝ) ^ s ≤ R := by
    intro n hn hs
    rw [← hs]
    exact fh_offset_div_le hk hn (Nat.le_add_right k _) (by rw [hs]; exact hs07)
  have hdiff_mod : ∀ a b : ℕ, T^[k] a % 2 ^ m = T^[k] b % 2 ^ m →
      ∃ ν : ℤ, (T^[k] b : ℤ) - (T^[k] a : ℤ) = ν * (2 : ℤ) ^ m := by
    intro a b hab
    have h1 : (T^[k] b : ℤ) % (2 : ℤ) ^ m = (T^[k] a : ℤ) % (2 : ℤ) ^ m := by exact_mod_cast hab.symm
    rcases int_dvd_sub_of_emod_eq h1 with ⟨ν, hν⟩
    exact ⟨ν, by rw [hν, mul_comm]⟩
  obtain ⟨ν₁, hν₁⟩ := hdiff_mod n₁ n₁' hm1
  obtain ⟨ν₂, hν₂⟩ := hdiff_mod n₂ n₂' hm2
  set d₁ : ℤ := (n₁' : ℤ) - (n₁ : ℤ)
  set d₂ : ℤ := (n₂' : ℤ) - (n₂ : ℤ)
  have hloc1_raw := shift_center_bound hs1 hs1' hν₁ (hOff_all n₁ hn₁ hs1) (hOff_all n₁' hn₁' hs1')
  have hloc2_raw := shift_center_bound hs2 hs2' hν₂ (hOff_all n₂ hn₂ hs2) (hOff_all n₂' hn₂' hs2')
  have hloc1 : |(d₁ : ℝ) - (ν₁ : ℝ) * (2 : ℝ) ^ (k + m) / (3 : ℝ) ^ s| ≤ R := by
    simpa [d₁] using hloc1_raw
  have hloc2 : |(d₂ : ℝ) - (ν₂ : ℝ) * (2 : ℝ) ^ (k + m) / (3 : ℝ) ^ s| ≤ R := by
    simpa [d₂] using hloc2_raw
  have hR_le_2k : R ≤ (2 : ℝ) ^ k := by
    have hk_pow := nat_le_two_rpow_small hk
    calc R ≤ (k : ℝ) * (2 : ℝ) ^ ((1 / 10 ^ 7 : ℝ) * (k : ℝ)) := by
          dsimp [R]; nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ ((1 / 10 ^ 7 : ℝ) * (k : ℝ)) by positivity]
      _ ≤ (2 : ℝ) ^ ((4 / 10 ^ 9 : ℝ) * (k : ℝ)) * (2 : ℝ) ^ ((1 / 10 ^ 7 : ℝ) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hk_pow (by positivity)
      _ = (2 : ℝ) ^ ((4 / 10 ^ 9 + 1 / 10 ^ 7 : ℝ) * (k : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (2 : ℝ) ^ k := Real.rpow_natCast 2 k
  have hnu_bound : ∀ (a b : ℕ) (ν : ℤ), a ∈ fixedHeightSurvivors k → b ∈ fixedHeightSurvivors k →
      |(b : ℝ) - (a : ℝ) - (ν : ℝ) * (2 : ℝ) ^ (k + m) / (3 : ℝ) ^ s| ≤ R →
      |(ν : ℝ)| ≤ 3 * (3 : ℝ) ^ s / (2 : ℝ) ^ m := by
    intro a b ν ha hb hloc
    have haI := Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1
    have hbI := Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1
    have h1 := shift_index_bound_of_shell haI.1 haI.2 hbI.1 hbI.2 hloc
    have h2 : ((2 : ℝ) ^ k + R) * (3 : ℝ) ^ s / (2 : ℝ) ^ (k + m) ≤ 3 * (3 : ℝ) ^ s / (2 : ℝ) ^ m := by
      rw [pow_add]
      have h2kpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have h2mpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rw [div_le_div_iff₀ (mul_pos h2kpos h2mpos) h2mpos]
      have hR2 : (2 : ℝ) ^ k + R ≤ 3 * (2 : ℝ) ^ k := by linarith
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hR2 (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ s)) h2mpos.le
      linarith
    exact h1.trans h2
  have hnu1 := hnu_bound n₁ n₁' ν₁ hn₁ hn₁' hloc1_raw
  have hnu2 := hnu_bound n₂ n₂' ν₂ hn₂ hn₂' hloc2_raw
  have hmod_r : ∃ a : ℤ, d₂ - d₁ = a * (2 : ℤ) ^ r := by
    have h1 : (n₂' : ℤ) % (2 : ℤ) ^ r = (n₁' : ℤ) % (2 : ℤ) ^ r := by exact_mod_cast hr2.symm
    have h2 : (n₂ : ℤ) % (2 : ℤ) ^ r = (n₁ : ℤ) % (2 : ℤ) ^ r := by exact_mod_cast hr1.symm
    have hd1 : (2 : ℤ) ^ r ∣ (n₂' : ℤ) - (n₁' : ℤ) := int_dvd_sub_of_emod_eq h1
    have hd2 : (2 : ℤ) ^ r ∣ (n₂ : ℤ) - (n₁ : ℤ) := int_dvd_sub_of_emod_eq h2
    have hsub : d₂ - d₁ = ((n₂' : ℤ) - (n₁' : ℤ)) - ((n₂ : ℤ) - (n₁ : ℤ)) := by dsimp [d₁, d₂]; ring
    rw [hsub]
    rcases dvd_sub hd1 hd2 with ⟨a, ha⟩
    exact ⟨a, by rw [ha, mul_comm]⟩
  obtain ⟨a, hmod⟩ := hmod_r
  have hsepR : 2 * R < (2 : ℝ) ^ r := by
    have hk_pow := nat_le_two_rpow_small hk
    calc 2 * R = (k : ℝ) * (2 : ℝ) ^ ((1 / 10 ^ 7 : ℝ) * (k : ℝ)) := by dsimp [R]; ring
      _ ≤ (2 : ℝ) ^ ((4 / 10 ^ 9 : ℝ) * (k : ℝ)) * (2 : ℝ) ^ ((1 / 10 ^ 7 : ℝ) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hk_pow (by positivity)
      _ = (2 : ℝ) ^ ((4 / 10 ^ 9 + 1 / 10 ^ 7 : ℝ) * (k : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      _ < (2 : ℝ) ^ (r : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by dsimp [ρ] at hr_ge; nlinarith)
      _ = (2 : ℝ) ^ r := Real.rpow_natCast 2 r
  obtain ⟨ha_ne, ht_ne, hX_ne, hZ_ne, hXZ_ne, hZX_bound, ht_bound⟩ :=
    wrap_separation_vector_bounds hrle hm3 hdne hmod hloc1 hloc2 hnu1 hnu2 hsepR
  obtain ⟨hH_ok, htp_lt, hX_hi, hZX_ratio⟩ :=
    wrap_failure_primitive_bounds hσ_lo hH₀ hk hrle rfl hm_ge hr_ge rfl
      h3s_eq h3hi ht_ne ha_ne hX_ne hXZ_ne hZX_bound ht_bound
  exact ⟨(ν₂ - ν₁) * (2 : ℤ) ^ (k + m - r), a * (3 : ℤ) ^ s,
    hX_ne, hZ_ne, hXZ_ne, hH_ok, htp_lt, hX_hi, hZX_ratio⟩

/-- Helper: exact per-slice near-pair exponent bound `≤ 13 * (k + 1)^2 * 2^(N * k + 10)`. -/
private lemma slice_near_bound_generic {k r L m sr j : ℕ} {ρ len suf d_r U xi w₁ w₀ : ℝ}
    {A : Finset ℕ}
    (hk : 2 ^ 40 ≤ k) (hrL : r + L = k)
    (hm_eq : m = (508 * k) / 1000)
    (hAshell : A ⊆ Finset.Ico (2 ^ k) (2 ^ (k + 1)))
    (hAoff : ∀ n ∈ A, (affineOffset r n : ℝ) / (3 : ℝ) ^ sr ≤
      ((k : ℝ) / 2) * (2 : ℝ) ^ ((1 / 10 ^ 7 : ℝ) * (k : ℝ)))
    (hAsr : ∀ n ∈ A, oddCount r n = sr)
    (hAj : ∀ n ∈ A, suffixOddCount r L n = j)
    (hA_direct : (A.card : ℝ) ≤ (2 : ℝ) ^ (U * (k : ℝ) + 10))
    (hxi0 : 0 < xi)
    (hw11 : (1 : ℝ) / 1024 ≤ w₁) (hw12 : w₁ ≤ 1023 / 1024)
    (hw01 : (1 : ℝ) / 1024 ≤ w₀) (hw02 : w₀ ≤ 1023 / 1024) (hwsum : w₁ + w₀ ≤ 1)
    (hlen : len = 1 - ρ)
    (hL_ge : len * (k : ℝ) - 1 ≤ (L : ℝ)) (hL_le : (L : ℝ) ≤ len * (k : ℝ))
    (hj_le : (j : ℝ) ≤ suf * (k : ℝ))
    (hLj_le : ((L - j : ℕ) : ℝ) ≤ (len - suf) * (k : ℝ))
    (hdr_eq : d_r = (sr : ℝ) / ((Real.log 2 / Real.log 3) * (k : ℝ)) - (r : ℝ) / (k : ℝ)) :
    let H : ℕ := Nat.ceil (xi * (L : ℝ))
    let N : ℝ := U + crossEntropy suf (xi * len / 2) w₁ +
      crossEntropy (len - suf) (xi * len / 2) w₀ +
      max 0 (ρ + d_r - 508 / 1000) + 1 / 10 ^ 7
    (nearCollisions A (fun n => T^[k] n % 2 ^ m) r L H : ℝ) ≤
      13 * ((k : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (N * (k : ℝ) + 10) := by
  intro H N
  have hk_r := cast_ge_two_pow_40 hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hrk : r ≤ k := by omega
  set p : ℝ := Real.log 2 / Real.log 3
  have hp_pos : 0 < p := by have := log3_two_bounds.1; linarith
  set R_r : ℝ := ((k : ℝ) / 2) * (2 : ℝ) ^ ((1 / 10 ^ 7 : ℝ) * (k : ℝ))
  set U_y : ℕ := Nat.floor (3 * (2 : ℝ) ^ ((1 + d_r) * (k : ℝ)))
  have hOff_r : ∀ n ∈ A, (affineOffset r n : ℝ) / (3 : ℝ) ^ sr ≤ R_r := hAoff
  have hUy : ∀ n ∈ A, T^[r] n ≤ U_y := by
    intro n hn
    have hnI := Finset.mem_Ico.mp (hAshell hn)
    have haff : (2 : ℝ) ^ r * (T^[r] n : ℝ) = (3 : ℝ) ^ sr * (n : ℝ) + (affineOffset r n : ℝ) := by
      have := two_pow_mul_iterate r n; rw [hAsr n hn] at this; exact_mod_cast this
    have h3sr_eq : (3 : ℝ) ^ sr / (2 : ℝ) ^ r = (2 : ℝ) ^ (d_r * (k : ℝ)) := by
      have h1 : d_r * (k : ℝ) = (sr : ℝ) / p - (r : ℝ) := by
        rw [hdr_eq]; field_simp [hp_pos.ne', hk_pos.ne']
      rw [h1, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
      congr 1
      have hp_eq : (sr : ℝ) / p = (sr : ℝ) * Real.log 3 / Real.log 2 := by
        dsimp [p]; field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne',
          (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne']
      rw [hp_eq, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne',
        ← Real.log_pow, Real.exp_log (by positivity)]
    have hTr_eq : (T^[r] n : ℝ) = (2 : ℝ) ^ (d_r * (k : ℝ)) * ((n : ℝ) + (affineOffset r n : ℝ) / (3 : ℝ) ^ sr) := by
      rw [← h3sr_eq]
      field_simp [(by positivity : (0 : ℝ) < (2 : ℝ) ^ r).ne', (by positivity : (0 : ℝ) < (3 : ℝ) ^ sr).ne']
      linarith
    have hRr_le : R_r ≤ (2 : ℝ) ^ k := by
      have hk_pow := nat_le_two_rpow_small hk
      calc R_r ≤ (k : ℝ) * (2 : ℝ) ^ ((1 / 10 ^ 7 : ℝ) * (k : ℝ)) := by
            dsimp [R_r]; nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ ((1 / 10 ^ 7 : ℝ) * (k : ℝ)) by positivity]
        _ ≤ (2 : ℝ) ^ ((4 / 10 ^ 9 : ℝ) * (k : ℝ)) * (2 : ℝ) ^ ((1 / 10 ^ 7 : ℝ) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hk_pow (by positivity)
        _ = (2 : ℝ) ^ ((4 / 10 ^ 9 + 1 / 10 ^ 7 : ℝ) * (k : ℝ)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = (2 : ℝ) ^ k := Real.rpow_natCast 2 k
    have hn_lt : (n : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
      have : (n : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast hnI.2
      rw [pow_succ] at this; linarith
    have hTr_le : (T^[r] n : ℝ) ≤ 3 * (2 : ℝ) ^ ((1 + d_r) * (k : ℝ)) := by
      rw [hTr_eq]
      have hsum : (n : ℝ) + (affineOffset r n : ℝ) / (3 : ℝ) ^ sr ≤ 3 * (2 : ℝ) ^ k := by
        linarith [hOff_r n hn]
      calc (2 : ℝ) ^ (d_r * (k : ℝ)) * ((n : ℝ) + (affineOffset r n : ℝ) / (3 : ℝ) ^ sr)
          ≤ (2 : ℝ) ^ (d_r * (k : ℝ)) * (3 * (2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 3 * ((2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (d_r * (k : ℝ))) := by rw [Real.rpow_natCast]; ring
        _ = 3 * (2 : ℝ) ^ ((1 + d_r) * (k : ℝ)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 2; ring
    exact Nat.le_floor hTr_le
  have h1 := card_nearCollisions_slice_le (m := m) (H := H) hrL (by positivity : 0 ≤ R_r) hAsr hAj hUy hOff_r
  have hbin_sum := slice_near_binom_sum (by omega : L ≤ k) rfl hxi0 hw11 hw12 hw01 hw02 hwsum
    hL_le hj_le hLj_le
  have hInt_le : ((U_y / 2 ^ (L + m) + 1 : ℕ) : ℝ) ≤
      13 * (2 : ℝ) ^ (max 0 (ρ + d_r - 508 / 1000) * (k : ℝ)) := by
    have hdiv_le : ((U_y / 2 ^ (L + m) : ℕ) : ℝ) ≤ (U_y : ℝ) / (2 : ℝ) ^ (L + m) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self U_y (2 ^ (L + m))
    have hUy_le : (U_y : ℝ) ≤ 3 * (2 : ℝ) ^ ((1 + d_r) * (k : ℝ)) := Nat.floor_le (by positivity)
    have hLm_ge : (1 - ρ + 508 / 1000) * (k : ℝ) - 2 ≤ ((L + m : ℕ) : ℝ) := by
      have hm_ge : (508 / 1000 : ℝ) * (k : ℝ) - 1 ≤ (m : ℝ) := by
        have h1' : 508 * k < 1000 * (m + 1) := by omega
        have h1r : (508 : ℝ) * (k : ℝ) < 1000 * ((m : ℝ) + 1) := by exact_mod_cast h1'
        linarith
      push_cast; rw [hlen] at hL_ge; linarith
    have h2Lm : (2 : ℝ) ^ ((1 - ρ + 508 / 1000) * (k : ℝ) - 2) ≤ (2 : ℝ) ^ (L + m) := by
      rw [← Real.rpow_natCast (2 : ℝ) (L + m)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hLm_ge
    have hq_le : (U_y : ℝ) / (2 : ℝ) ^ (L + m) ≤ 12 * (2 : ℝ) ^ (max 0 (ρ + d_r - 508 / 1000) * (k : ℝ)) := by
      calc (U_y : ℝ) / (2 : ℝ) ^ (L + m)
          ≤ (3 * (2 : ℝ) ^ ((1 + d_r) * (k : ℝ))) / (2 : ℝ) ^ ((1 - ρ + 508 / 1000) * (k : ℝ) - 2) :=
            div_le_div₀ (by positivity) hUy_le (by positivity) h2Lm
        _ = 3 * (2 : ℝ) ^ ((1 + d_r) * (k : ℝ) - ((1 - ρ + 508 / 1000) * (k : ℝ) - 2)) := by
            rw [mul_div_assoc, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        _ = 12 * (2 : ℝ) ^ ((ρ + d_r - 508 / 1000) * (k : ℝ)) := by
            have : (1 + d_r) * (k : ℝ) - ((1 - ρ + 508 / 1000) * (k : ℝ) - 2) =
                2 + (ρ + d_r - 508 / 1000) * (k : ℝ) := by ring
            rw [this, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num; ring
        _ ≤ 12 * (2 : ℝ) ^ (max 0 (ρ + d_r - 508 / 1000) * (k : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (mul_le_mul_of_nonneg_right (le_max_right _ _) hk_pos.le)
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (max 0 (ρ + d_r - 508 / 1000) * (k : ℝ)) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg (le_max_left _ _) hk_pos.le)
    push_cast; linarith
  have hRr1_le : R_r + 1 ≤ ((k : ℝ) + 1) * (2 : ℝ) ^ ((1 / 10 ^ 7 : ℝ) * (k : ℝ)) := by
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 / 10 ^ 7 : ℝ) * (k : ℝ)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hhalf : ((k : ℝ) / 2) * (2 : ℝ) ^ ((1 / 10 ^ 7 : ℝ) * (k : ℝ)) ≤
        (k : ℝ) * (2 : ℝ) ^ ((1 / 10 ^ 7 : ℝ) * (k : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [hk_pos]) (by positivity)
    dsimp [R_r]; linarith [hge1, hhalf]
  have hcomb := mul_le_mul (mul_le_mul (mul_le_mul hA_direct hbin_sum
    (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity))
    hInt_le (by positivity) (by positivity)) hRr1_le (by positivity) (by positivity)
  refine (h1.trans hcomb).trans (le_of_eq ?_)
  have hexp :
      (2 : ℝ) ^ (U * (k : ℝ) + 10) *
        (2 : ℝ) ^ ((crossEntropy suf (xi * len / 2) w₁ +
          crossEntropy (len - suf) (xi * len / 2) w₀) * (k : ℝ)) *
        (2 : ℝ) ^ (max 0 (ρ + d_r - 508 / 1000) * (k : ℝ)) *
        (2 : ℝ) ^ ((1 / 10 ^ 7 : ℝ) * (k : ℝ)) =
      (2 : ℝ) ^ (N * (k : ℝ) + 10) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; dsimp [N]; ring
  calc (2 : ℝ) ^ (U * (k : ℝ) + 10) *
          (((k : ℝ) + 1) * (2 : ℝ) ^ ((crossEntropy suf (xi * len / 2) w₁ +
            crossEntropy (len - suf) (xi * len / 2) w₀) * (k : ℝ))) *
          (13 * (2 : ℝ) ^ (max 0 (ρ + d_r - 508 / 1000) * (k : ℝ))) *
          (((k : ℝ) + 1) * (2 : ℝ) ^ ((1 / 10 ^ 7 : ℝ) * (k : ℝ)))
      = 13 * ((k : ℝ) + 1) ^ 2 *
          ((2 : ℝ) ^ (U * (k : ℝ) + 10) *
            (2 : ℝ) ^ ((crossEntropy suf (xi * len / 2) w₁ +
              crossEntropy (len - suf) (xi * len / 2) w₀) * (k : ℝ)) *
            (2 : ℝ) ^ (max 0 (ρ + d_r - 508 / 1000) * (k : ℝ)) *
            (2 : ℝ) ^ ((1 / 10 ^ 7 : ℝ) * (k : ℝ))) := by ring
    _ = 13 * ((k : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (N * (k : ℝ) + 10) := by rw [hexp]

/-- Helper: collision branch of `good_shell_single_slice_le` combining `slice_far_bound`,
`slice_near_bound`, and `card_sq_le_card_mul_collisions`. -/
private lemma slice_collision_branch_generic {v δ ρ len pref suf d_r U N F M₂ x xi w₁ w₀ q z₂ : ℝ}
    {k r L m s sr j : ℕ} {A : Finset ℕ}
    (hk : 2 ^ 40 ≤ k) (hrL : r + L = k) (hm_eq : m = (508 * k) / 1000)
    (hsr_le_r : sr ≤ r) (hjL : j ≤ L)
    (hAshell : A ⊆ Finset.Ico (2 ^ k) (2 ^ (k + 1)))
    (hAoff : ∀ n ∈ A, (affineOffset r n : ℝ) / (3 : ℝ) ^ sr ≤
      ((k : ℝ) / 2) * (2 : ℝ) ^ ((1 / 10 ^ 7 : ℝ) * (k : ℝ)))
    (hAmenu : ∀ n ∈ A, (2 : ℝ) ^ (((k + m : ℕ) : ℝ) - (1 / 10 ^ 7 : ℝ) * (k : ℝ) - 2) ≤
      (3 : ℝ) ^ oddCount (k + m) n)
    (hAsep : ∀ n₁ ∈ A, ∀ n₁' ∈ A, ∀ n₂ ∈ A, ∀ n₂' ∈ A,
      T^[k] n₁ % 2 ^ m = T^[k] n₁' % 2 ^ m → T^[k] n₂ % 2 ^ m = T^[k] n₂' % 2 ^ m →
      n₁ % 2 ^ r = n₂ % 2 ^ r → n₁' % 2 ^ r = n₂' % 2 ^ r →
      (n₁' : ℤ) - (n₁ : ℤ) = (n₂' : ℤ) - (n₂ : ℤ))
    (hAs : ∀ n ∈ A, oddCount k n = s)
    (hAsr : ∀ n ∈ A, oddCount r n = sr)
    (hAj : ∀ n ∈ A, suffixOddCount r L n = j)
    (hA_direct : (A.card : ℝ) ≤ (2 : ℝ) ^ (U * (k : ℝ) + 10))
    (hx1 : (1 : ℝ) / 1024 ≤ x) (hx2 : x ≤ 1023 / 1024)
    (hxi0 : 0 < xi) (hxi1 : xi < 1)
    (hw11 : (1 : ℝ) / 1024 ≤ w₁) (hw12 : w₁ ≤ 1023 / 1024)
    (hw01 : (1 : ℝ) / 1024 ≤ w₀) (hw02 : w₀ ≤ 1023 / 1024) (hwsum : w₁ + w₀ ≤ 1)
    (hq1 : (1 : ℝ) / 1024 ≤ q) (hq2 : q ≤ 1023 / 1024)
    (hz21 : (1 : ℝ) / 2 ≤ z₂) (hz22 : z₂ ≤ 1023 / 1024)
    (hδ_eq : δ = (s : ℝ) / ((Real.log 2 / Real.log 3) * (k : ℝ)) - 1)
    (hlen : len = 1 - ρ)
    (hL_ge : len * (k : ℝ) - 1 ≤ (L : ℝ)) (hL_le : (L : ℝ) ≤ len * (k : ℝ))
    (hj_le : (j : ℝ) ≤ suf * (k : ℝ))
    (hLj_le : ((L - j : ℕ) : ℝ) ≤ (len - suf) * (k : ℝ))
    (hdr_eq : d_r = (sr : ℝ) / ((Real.log 2 / Real.log 3) * (k : ℝ)) - (r : ℝ) / (k : ℝ))
    (hce_pref : crossEntropy (r : ℝ) (sr : ℝ) x ≤ crossEntropy ρ pref x * (k : ℝ) + 10)
    (hce_suf : crossEntropy (L : ℝ) (j : ℝ) q ≤ crossEntropy len suf q * (k : ℝ))
    (hN_eq : N = U + crossEntropy suf (xi * len / 2) w₁ +
      crossEntropy (len - suf) (xi * len / 2) w₀ +
      max 0 (ρ + d_r - 508 / 1000) + 1 / 10 ^ 7)
    (hF_eq : F = 2 * crossEntropy ρ pref x + xi * len +
      crossEntropy (len - xi * len) (suf - xi * len / 2) q)
    (hM2_eq : M₂ = crossEntropy (508 / 1000)
      ((Real.log 2 / Real.log 3) * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000))) z₂)
    (hNM_lt : (N + M₂) / 2 < v) (hFM_lt : (F + M₂) / 2 < v) :
    (A.card : ℝ) ≤ (2 : ℝ) ^ (30 : ℝ) * ((k : ℝ) + 1) * (2 : ℝ) ^ (v * (k : ℝ)) := by
  classical
  set p : ℝ := Real.log 2 / Real.log 3
  have hk_r := cast_ge_two_pow_40 hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hp_lo := log3_two_bounds.1
  have hp_hi := log3_two_bounds.2
  have hp_pos : 0 < p := by linarith
  set s'_real : ℝ := p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)) * (k : ℝ)
  set Z_s : Finset ℕ := (Finset.range (2 ^ m)).filter (fun y => s'_real - 1 ≤ (oddCount m y : ℝ))
  have hA_to_Zs : ∀ n ∈ A, T^[k] n % 2 ^ m ∈ Z_s := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2)), ?_⟩
    rw [oddCount_mod]
    have hadd := oddCount_add k m n
    have hge0 := oddCount_ge_of_rpow_le_three_pow (hAmenu n hn)
    rw [hadd, hAs n hn] at hge0
    have hge : p * (((k + m : ℕ) : ℝ) - (1 / 10 ^ 7 : ℝ) * (k : ℝ) - 2) ≤
        ((s + oddCount m (T^[k] n) : ℕ) : ℝ) := hge0
    push_cast at hge
    have hs_ex : (s : ℝ) = p * (1 + δ) * (k : ℝ) := by
      rw [hδ_eq]; field_simp [hp_pos.ne', hk_pos.ne']; ring
    have hm_ge : (508 / 1000 : ℝ) * (k : ℝ) - 1 ≤ (m : ℝ) := by
      have h1 : 508 * k < 1000 * (m + 1) := by omega
      have h1r : (508 : ℝ) * (k : ℝ) < 1000 * ((m : ℝ) + 1) := by exact_mod_cast h1
      linarith
    have hpk0 : (63 / 100 : ℝ) * 1099511627776 ≤ p * (k : ℝ) :=
      mul_le_mul (by linarith) hk_r (by norm_num) hp_pos.le
    have hpm : p * ((508 / 1000 : ℝ) * (k : ℝ) - 1) ≤ p * (m : ℝ) :=
      mul_le_mul_of_nonneg_left hm_ge hp_pos.le
    dsimp [s'_real]
    linarith [hge, hpm, hpk0, hp_hi, hs_ex]
  have hZs_card : (Z_s.card : ℝ) ≤ (2 : ℝ) ^ (M₂ * (k : ℝ) + 10) := by
    have h1 := card_residue_menu_le (m := m) (s₀ := s'_real - 1) hz21 (by linarith)
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hm_le : (m : ℝ) ≤ (508 / 1000 : ℝ) * (k : ℝ) := by
      have h1' : 1000 * m ≤ 508 * k := by omega
      have h1r : (1000 : ℝ) * (m : ℝ) ≤ 508 * (k : ℝ) := by exact_mod_cast h1'
      linarith
    have hlog_z2 := neg_logb2_le_ten (by linarith) hz22
    have hnl_nonneg : 0 ≤ -Real.logb 2 (1 - z₂) := by
      have := Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) (by linarith : (0 : ℝ) ≤ 1 - z₂) (by linarith : 1 - z₂ ≤ 1); linarith
    have hnl_z2_nonneg : 0 ≤ -Real.logb 2 z₂ := by
      have := Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) (by linarith : (0 : ℝ) ≤ z₂) (by linarith : z₂ ≤ 1); linarith
    have hdm := mul_le_mul_of_nonneg_right hm_le hnl_nonneg
    rw [show M₂ * (k : ℝ) = crossEntropy ((508 / 1000 : ℝ) * (k : ℝ)) s'_real z₂ by
      rw [hM2_eq]; dsimp [s'_real, p]; unfold crossEntropy; ring]
    unfold crossEntropy
    linarith [hdm, hlog_z2.1, hlog_z2.2, hnl_z2_nonneg]
  have hAsub_Ico : A ⊆ Finset.Ico (2 ^ k) (2 ^ (k + 1)) := hAshell
  set H : ℕ := Nat.ceil (xi * (L : ℝ))
  have hFar_le : (farCollisions A (fun n => T^[k] n % 2 ^ m) r L H : ℝ) ≤ (2 : ℝ) ^ (F * (k : ℝ) + 30) := by
    rw [hF_eq]
    exact slice_far_bound hrL hsr_le_r hjL hAsub_Ico hAsr hAj hAsep hx1 hx2 hxi0 hxi1 hq1 hq2
      hL_ge hce_pref hce_suf
  have hNear_le : (nearCollisions A (fun n => T^[k] n % 2 ^ m) r L H : ℝ) ≤
      13 * ((k : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (N * (k : ℝ) + 10) := by
    rw [hN_eq]
    exact slice_near_bound_generic hk hrL hm_eq hAshell hAoff hAsr hAj hA_direct hxi0 hw11 hw12 hw01 hw02 hwsum
      hlen hL_ge hL_le hj_le hLj_le hdr_eq
  have hCS : (A.card : ℝ) ^ 2 ≤ (Z_s.card : ℝ) *
      ((nearCollisions A (fun n => T^[k] n % 2 ^ m) r L H : ℝ) +
       (farCollisions A (fun n => T^[k] n % 2 ^ m) r L H : ℝ)) := by
    have hnat := card_sq_le_card_mul_collisions A Z_s (fun n => T^[k] n % 2 ^ m) hA_to_Zs
    rw [collisionCount_eq_near_add_far A _ r L H] at hnat
    exact_mod_cast hnat
  have hNF_le :
      (nearCollisions A (fun n => T^[k] n % 2 ^ m) r L H : ℝ) +
        (farCollisions A (fun n => T^[k] n % 2 ^ m) r L H : ℝ) ≤
      (2 : ℝ) ^ (31 : ℝ) * ((k : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (max N F * (k : ℝ)) := by
    have h1 : (2 : ℝ) ^ (N * (k : ℝ) + 10) ≤ (2 : ℝ) ^ (10 : ℝ) * (2 : ℝ) ^ (max N F * (k : ℝ)) := by
      rw [add_comm, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right (le_max_left _ _) hk_pos.le))
        (by positivity)
    have h2 : (2 : ℝ) ^ (F * (k : ℝ) + 30) ≤ (2 : ℝ) ^ (30 : ℝ) * (2 : ℝ) ^ (max N F * (k : ℝ)) := by
      rw [add_comm, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right (le_max_right _ _) hk_pos.le))
        (by positivity)
    have h13 : 13 * (2 : ℝ) ^ (10 : ℝ) + (2 : ℝ) ^ (30 : ℝ) ≤ (2 : ℝ) ^ (31 : ℝ) := by norm_num
    have hk1sq : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [hk_pos])
    have hNF1 : (nearCollisions A (fun n => T^[k] n % 2 ^ m) r L H : ℝ) ≤
        (13 * (2 : ℝ) ^ (10 : ℝ)) * (((k : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (max N F * (k : ℝ))) := by
      calc _ ≤ 13 * ((k : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ (10 : ℝ) * (2 : ℝ) ^ (max N F * (k : ℝ))) :=
            hNear_le.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
        _ = (13 * (2 : ℝ) ^ (10 : ℝ)) * (((k : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (max N F * (k : ℝ))) := by ring
    have hNF2 : (farCollisions A (fun n => T^[k] n % 2 ^ m) r L H : ℝ) ≤
        (2 : ℝ) ^ (30 : ℝ) * (((k : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (max N F * (k : ℝ))) := by
      calc _ ≤ (2 : ℝ) ^ (30 : ℝ) * (2 : ℝ) ^ (max N F * (k : ℝ)) := hFar_le.trans h2
        _ ≤ (2 : ℝ) ^ (30 : ℝ) * (((k : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (max N F * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hk1sq) (by positivity)
    have hsum := add_le_add hNF1 hNF2
    have hfac : (13 * (2 : ℝ) ^ (10 : ℝ) + (2 : ℝ) ^ (30 : ℝ)) * (((k : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (max N F * (k : ℝ))) ≤
        (2 : ℝ) ^ (31 : ℝ) * (((k : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (max N F * (k : ℝ))) :=
      mul_le_mul_of_nonneg_right h13 (by positivity)
    linarith [hsum, hfac]
  have hAsq_le : (A.card : ℝ) ^ 2 ≤
      ((2 : ℝ) ^ (30 : ℝ) * ((k : ℝ) + 1) * (2 : ℝ) ^ (v * (k : ℝ))) ^ 2 := by
    have hmul := mul_le_mul hZs_card hNF_le (by positivity) (by positivity)
    have hmax_lt : max N F + M₂ < 2 * v := by
      rcases max_choice N F with h | h <;> rw [h] <;> linarith only [hNM_lt, hFM_lt]
    have hrpow_le : (2 : ℝ) ^ (M₂ * (k : ℝ) + 10) * (2 : ℝ) ^ (max N F * (k : ℝ)) ≤
        (2 : ℝ) ^ (10 : ℝ) * ((2 : ℝ) ^ (v * (k : ℝ))) ^ 2 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_natCast ((2 : ℝ) ^ (v * (k : ℝ))) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      have hmk := mul_lt_mul_of_pos_right hmax_lt hk_pos
      linarith only [hmk]
    have h2_41 : (2 : ℝ) ^ (10 : ℝ) * (2 : ℝ) ^ (31 : ℝ) ≤ ((2 : ℝ) ^ (30 : ℝ)) ^ 2 := by norm_num
    calc (A.card : ℝ) ^ 2
        ≤ (2 : ℝ) ^ (M₂ * (k : ℝ) + 10) *
            ((2 : ℝ) ^ (31 : ℝ) * ((k : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (max N F * (k : ℝ))) := hCS.trans hmul
      _ = (2 : ℝ) ^ (31 : ℝ) * ((k : ℝ) + 1) ^ 2 *
            ((2 : ℝ) ^ (M₂ * (k : ℝ) + 10) * (2 : ℝ) ^ (max N F * (k : ℝ))) := by ring
      _ ≤ (2 : ℝ) ^ (31 : ℝ) * ((k : ℝ) + 1) ^ 2 *
            ((2 : ℝ) ^ (10 : ℝ) * ((2 : ℝ) ^ (v * (k : ℝ))) ^ 2) :=
          mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      _ = ((2 : ℝ) ^ (10 : ℝ) * (2 : ℝ) ^ (31 : ℝ)) * (((k : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ (v * (k : ℝ))) ^ 2) := by ring
      _ ≤ ((2 : ℝ) ^ (30 : ℝ)) ^ 2 * (((k : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ (v * (k : ℝ))) ^ 2) :=
          mul_le_mul_of_nonneg_right h2_41 (by positivity)
      _ = ((2 : ℝ) ^ (30 : ℝ) * ((k : ℝ) + 1) * (2 : ℝ) ^ (v * (k : ℝ))) ^ 2 := by ring
  have hA_nn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hRHS_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (30 : ℝ) * ((k : ℝ) + 1) * (2 : ℝ) ^ (v * (k : ℝ)) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith [hk_pos]))
      (Real.rpow_nonneg (by norm_num) _)
  nlinarith only [hAsq_le, hA_nn, hRHS_nn]

/-- Helper: per-slice cardinality bound `|Slice s sr| ≤ 2^30 * (k + 1) * 2^(v * k)` under
wrap separation and the uniform slice-exponent certificate. -/
private lemma fh_single_slice_le {σ v : ℝ} {k s sr : ℕ}
    (hσ : 0 ≤ σ ∧ σ ≤ 1 / 10 ^ 4)
    (hk : 2 ^ 40 ≤ k)
    (hsep : HasWrapSeparationFH σ k)
    (hcert : ∀ δ d_r : ℝ,
      -(2 / 10 ^ 7 : ℝ) ≤ δ ∧ δ ≤ 12 / 1000 →
      -(2 / 10 ^ 7 : ℝ) ≤ d_r ∧ d_r ≤ 1 →
      let p := Real.log 2 / Real.log 3
      let rho := 492 / 1000 + δ + 3 / 10 ^ 7 + σ
      let len := 1 - rho
      let pref := p * (rho + d_r)
      let suf := p * (1 + δ) - pref
      ∃ x y xi w₁ w₀ q z₂ : ℝ,
        (1 : ℝ) / 1024 ≤ x ∧ x ≤ 1023 / 1024 ∧
        (1 : ℝ) / 1024 ≤ y ∧ y ≤ 1023 / 1024 ∧
        0 < xi ∧ xi < 1 ∧
        (1 : ℝ) / 1024 ≤ w₁ ∧ w₁ ≤ 1023 / 1024 ∧
        (1 : ℝ) / 1024 ≤ w₀ ∧ w₀ ≤ 1023 / 1024 ∧ w₁ + w₀ ≤ 1 ∧
        (1 : ℝ) / 1024 ≤ q ∧ q ≤ 1023 / 1024 ∧
        (1 : ℝ) / 2 ≤ z₂ ∧ z₂ ≤ 1023 / 1024 ∧
        let U := crossEntropy rho pref x + crossEntropy len suf y
        let N := U + crossEntropy suf (xi * len / 2) w₁ +
          crossEntropy (len - suf) (xi * len / 2) w₀ +
          max 0 (rho + d_r - 508 / 1000) + 1 / 10 ^ 7
        let F := 2 * crossEntropy rho pref x + xi * len +
          crossEntropy (len - xi * len) (suf - xi * len / 2) q
        let M₂ := crossEntropy (508 / 1000) (p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000))) z₂
        min U (max ((N + M₂) / 2) ((F + M₂) / 2)) < v) :
    let p : ℝ := Real.log 2 / Real.log 3
    let r : ℕ := Nat.ceil ((492 / 1000 + ((s : ℝ) / (p * (k : ℝ)) - 1) + 3 / 10 ^ 7 + σ) * (k : ℝ))
    let Mid := (fixedHeightSurvivors k).filter
      (fun n => (3 : ℝ) ^ oddCount k n < (2 : ℝ) ^ ((1012 / 1000 : ℝ) * (k : ℝ)))
    let A := Mid.filter (fun n => oddCount k n = s ∧ oddCount r n = sr)
    (A.card : ℝ) ≤ (2 : ℝ) ^ (30 : ℝ) * ((k : ℝ) + 1) * (2 : ℝ) ^ (v * (k : ℝ)) := by
  classical
  intro p r Mid A
  set m : ℕ := (508 * k) / 1000
  have hk_r := cast_ge_two_pow_40 hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hp_lo := log3_two_bounds.1
  have hp_hi := log3_two_bounds.2
  have hp_pos : 0 < p := by linarith
  have h1p_pos : 0 < 1 - p := by linarith
  by_cases hemp : A.Nonempty
  · obtain ⟨n₀, hn₀⟩ := hemp
    have hn₀' := Finset.mem_filter.mp hn₀
    have hn₀M := Finset.mem_filter.mp hn₀'.1
    have hn₀S := hn₀M.1
    have hs_eq : oddCount k n₀ = s := hn₀'.2.1
    have hsr_eq : oddCount r n₀ = sr := hn₀'.2.2
    have hsk : s ≤ k := by rw [← hs_eq]; exact oddCount_le k n₀
    have h3lo : (2 : ℝ) ^ ((1 - (2 : ℝ) / 10 ^ 7) * (k : ℝ)) ≤ (3 : ℝ) ^ s := by
      rw [← hs_eq]; exact fh_three_pow_lower_k hk hn₀S
    have h3hi : (3 : ℝ) ^ s < (2 : ℝ) ^ ((1012 / 1000 : ℝ) * (k : ℝ)) := by
      rw [← hs_eq]; exact hn₀M.2
    set δ : ℝ := (s : ℝ) / (p * (k : ℝ)) - 1
    set ρ : ℝ := 492 / 1000 + δ + 3 / 10 ^ 7 + σ
    set len : ℝ := 1 - ρ
    set L : ℕ := k - r
    set j : ℕ := s - sr
    have hδ_lo : -(2 / 10 ^ 7 : ℝ) ≤ δ := by
      have hge := oddCount_ge_of_rpow_le_three_pow h3lo
      dsimp [δ, p] at hge ⊢; rw [le_sub_iff_add_le, le_div_iff₀ (mul_pos hp_pos hk_pos)]; linarith
    have hδ_hi : δ ≤ 12 / 1000 := by
      have hlt := oddCount_lt_of_three_pow_lt_rpow h3hi
      dsimp [δ, p] at hlt ⊢; rw [sub_le_iff_le_add, div_le_iff₀ (mul_pos hp_pos hk_pos)]; linarith
    have hr_eq : r = Nat.ceil (ρ * (k : ℝ)) := rfl
    have hr_ge : ρ * (k : ℝ) ≤ (r : ℝ) := by rw [hr_eq]; exact Nat.le_ceil _
    have hr_lt : (r : ℝ) < ρ * (k : ℝ) + 1 := by
      rw [hr_eq]; exact Nat.ceil_lt_add_one (by dsimp [ρ]; nlinarith)
    have hrk : r ≤ k := by
      have : (r : ℝ) ≤ (k : ℝ) := by dsimp [ρ] at hr_lt; nlinarith
      exact_mod_cast this
    have hrL : r + L = k := Nat.add_sub_of_le hrk
    have hsr_le_r : sr ≤ r := by rw [← hsr_eq]; exact oddCount_le r n₀
    have hsr_le_s : sr ≤ s := by rw [← hsr_eq, ← hs_eq]; exact oddCount_mono hrk n₀
    have hjL : j ≤ L := by
      have hadd := oddCount_add r L n₀; rw [hrL, hs_eq, hsr_eq] at hadd
      have hle := oddCount_le L (T^[r] n₀); omega
    set d_r : ℝ := (sr : ℝ) / (p * (k : ℝ)) - (r : ℝ) / (k : ℝ)
    have hdr_lo : -(2 / 10 ^ 7 : ℝ) ≤ d_r := by
      have h3sr : (2 : ℝ) ^ ((r : ℝ) - (1 / 10 ^ 7 : ℝ) * (k : ℝ) - 2) ≤ (3 : ℝ) ^ sr := by
        rw [← hsr_eq]; exact fh_three_pow_lower hk hn₀S r (hrk.trans (Nat.le_add_right k _))
      have hge : p * ((r : ℝ) - (1 / 10 ^ 7 : ℝ) * (k : ℝ) - 2) ≤ (sr : ℝ) :=
        oddCount_ge_of_rpow_le_three_pow h3sr
      have h1 : d_r = ((sr : ℝ) - p * (r : ℝ)) / (p * (k : ℝ)) := by
        dsimp [d_r]; field_simp [hp_pos.ne', hk_pos.ne']
      have hpk2 : 2 * p ≤ (1 / 10 ^ 7 : ℝ) * (p * (k : ℝ)) := by
        have h2k : (2 : ℝ) ≤ (1 / 10 ^ 7 : ℝ) * (k : ℝ) := by linarith
        have := mul_le_mul_of_nonneg_left h2k hp_pos.le
        linarith
      have h2 : -(2 / 10 ^ 7 : ℝ) * (p * (k : ℝ)) ≤ (sr : ℝ) - p * (r : ℝ) := by
        linarith
      rw [h1, le_div_iff₀ (mul_pos hp_pos hk_pos)]; linarith
    have hdr_hi : d_r ≤ 1 := by
      have h1 : (sr : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsr_le_r
      have h2 : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
      have h3 : d_r = ((sr : ℝ) - p * (r : ℝ)) / (p * (k : ℝ)) := by
        dsimp [d_r]; field_simp [hp_pos.ne', hk_pos.ne']
      rw [h3, div_le_one (mul_pos hp_pos hk_pos)]; nlinarith
    obtain ⟨x, y, xi, w₁, w₀, q, z₂, hx1, hx2, hy1, hy2, hxi0, hxi1,
      hw11, hw12, hw01, hw02, hwsum, hq1, hq2, hz21, hz22, hmin_lt⟩ :=
      hcert δ d_r ⟨hδ_lo, hδ_hi⟩ ⟨hdr_lo, hdr_hi⟩
    set pref : ℝ := p * (ρ + d_r)
    set suf : ℝ := p * (1 + δ) - pref
    set U : ℝ := crossEntropy ρ pref x + crossEntropy len suf y
    set N : ℝ := U + crossEntropy suf (xi * len / 2) w₁ +
      crossEntropy (len - suf) (xi * len / 2) w₀ +
      max 0 (ρ + d_r - 508 / 1000) + 1 / 10 ^ 7
    set F : ℝ := 2 * crossEntropy ρ pref x + xi * len +
      crossEntropy (len - xi * len) (suf - xi * len / 2) q
    set M₂ : ℝ := crossEntropy (508 / 1000) (p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000))) z₂
    set u : ℝ := (r : ℝ) - ρ * (k : ℝ)
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : u < 1 := by dsimp [u]; linarith
    have hsr_exact : (sr : ℝ) = pref * (k : ℝ) + p * u := by
      dsimp [pref, d_r, u]; field_simp [hp_pos.ne', hk_pos.ne']; ring
    have hL_exact : (L : ℝ) = len * (k : ℝ) - u := by
      have hcast : (L : ℝ) = (k : ℝ) - (r : ℝ) := Nat.cast_sub hrk
      dsimp [len, u]; rw [hcast]; ring
    have hj_exact : (j : ℝ) = suf * (k : ℝ) - p * u := by
      have hcast : (j : ℝ) = (s : ℝ) - (sr : ℝ) := Nat.cast_sub hsr_le_s
      have hs_ex : (s : ℝ) = p * (1 + δ) * (k : ℝ) := by
        dsimp [δ]; field_simp [hp_pos.ne', hk_pos.ne']; ring
      rw [hcast, hs_ex, hsr_exact]; dsimp [suf]; ring
    have hce_scale : ∀ (a' j' z' : ℝ), crossEntropy (a' * (k : ℝ)) (j' * (k : ℝ)) z' =
        crossEntropy a' j' z' * (k : ℝ) := fun a' j' z' => by unfold crossEntropy; ring
    have hce_pref_le : ∀ (z' : ℝ), (1 : ℝ) / 1024 ≤ z' → z' ≤ 1023 / 1024 →
        crossEntropy (r : ℝ) (sr : ℝ) z' ≤ crossEntropy ρ pref z' * (k : ℝ) + 10 := by
      intro z' hz1' hz2'
      have hlog := neg_logb2_le_ten hz1' hz2'
      rw [show (r : ℝ) = ρ * (k : ℝ) + u by dsimp [u]; ring, hsr_exact, ← hce_scale]
      unfold crossEntropy
      have hdiff : (pref * (k : ℝ) + p * u) * -Real.logb 2 z' +
          (ρ * (k : ℝ) + u - (pref * (k : ℝ) + p * u)) * -Real.logb 2 (1 - z') -
          (pref * (k : ℝ) * -Real.logb 2 z' + (ρ * (k : ℝ) - pref * (k : ℝ)) * -Real.logb 2 (1 - z')) =
          u * (p * (-Real.logb 2 z') + (1 - p) * (-Real.logb 2 (1 - z'))) := by ring
      have h1a := mul_le_mul_of_nonneg_left hlog.1 hp_pos.le
      have h1b := mul_le_mul_of_nonneg_left hlog.2 h1p_pos.le
      have h1 : p * (-Real.logb 2 z') + (1 - p) * (-Real.logb 2 (1 - z')) ≤ 10 := by linarith [h1a, h1b]
      have h2 : u * (p * (-Real.logb 2 z') + (1 - p) * (-Real.logb 2 (1 - z'))) ≤ u * 10 :=
        mul_le_mul_of_nonneg_left h1 hu0
      linarith [hdiff, h2, hu1]
    have hce_suf_le : ∀ (z' : ℝ), (1 : ℝ) / 1024 ≤ z' → z' ≤ 1023 / 1024 →
        crossEntropy (L : ℝ) (j : ℝ) z' ≤ crossEntropy len suf z' * (k : ℝ) := by
      intro z' hz1' hz2'
      have hnl1 : 0 ≤ -Real.logb 2 z' := by
        have := Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) (by linarith : (0 : ℝ) ≤ z') (by linarith : z' ≤ 1); linarith
      have hnl2 : 0 ≤ -Real.logb 2 (1 - z') := by
        have := Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) (by linarith : (0 : ℝ) ≤ 1 - z') (by linarith : 1 - z' ≤ 1); linarith
      rw [hL_exact, hj_exact, ← hce_scale]
      unfold crossEntropy
      have hdiff : (suf * (k : ℝ) - p * u) * -Real.logb 2 z' +
          (len * (k : ℝ) - u - (suf * (k : ℝ) - p * u)) * -Real.logb 2 (1 - z') -
          (suf * (k : ℝ) * -Real.logb 2 z' + (len * (k : ℝ) - suf * (k : ℝ)) * -Real.logb 2 (1 - z')) =
          -(u * (p * (-Real.logb 2 z') + (1 - p) * (-Real.logb 2 (1 - z')))) := by ring
      have hnn : 0 ≤ u * (p * (-Real.logb 2 z') + (1 - p) * (-Real.logb 2 (1 - z'))) :=
        mul_nonneg hu0 (add_nonneg (mul_nonneg hp_pos.le hnl1) (mul_nonneg h1p_pos.le hnl2))
      linarith [hdiff, hnn]
    have hA_direct : (A.card : ℝ) ≤ (2 : ℝ) ^ (U * (k : ℝ) + 10) := by
      have hAsub_ps : A ⊆ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n => oddCount r n = sr ∧ suffixOddCount r (k - r) n = j) := by
        intro n hn
        have hn' := Finset.mem_filter.mp hn
        have hnS := (Finset.mem_filter.mp hn'.1).1
        refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hnS).1, hn'.2.2, ?_⟩
        have hadd := oddCount_add r (k - r) n
        rw [Nat.add_sub_of_le hrk, hn'.2.1, hn'.2.2] at hadd
        unfold suffixOddCount; omega
      have h1 := le_trans (Nat.cast_le.mpr (Finset.card_le_card hAsub_ps))
        (card_shell_prefix_suffix_slice_le_rpow (x := x) (y := y) hrk hsr_le_r hjL
          (by linarith) (by linarith) (by linarith) (by linarith))
      refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      have hx := hce_pref_le x hx1 hx2
      have hy := hce_suf_le y hy1 hy2
      dsimp [U, L] at hx hy ⊢; linarith
    rcases min_lt_iff.mp hmin_lt with hU_lt | hColl_lt
    · calc (A.card : ℝ) ≤ (2 : ℝ) ^ (U * (k : ℝ) + 10) := hA_direct
        _ = (2 : ℝ) ^ (10 : ℝ) * (2 : ℝ) ^ (U * (k : ℝ)) := by
            rw [add_comm, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        _ ≤ (2 : ℝ) ^ (30 : ℝ) * ((k : ℝ) + 1) * (2 : ℝ) ^ (v * (k : ℝ)) := by
            have h1 : (2 : ℝ) ^ (10 : ℝ) ≤ (2 : ℝ) ^ (30 : ℝ) * ((k : ℝ) + 1) := by
              have h10_30 : (2 : ℝ) ^ (10 : ℝ) ≤ (2 : ℝ) ^ (30 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              exact h10_30.trans (le_mul_of_one_le_right (by positivity) (by linarith [hk_pos]))
            have h2 : (2 : ℝ) ^ (U * (k : ℝ)) ≤ (2 : ℝ) ^ (v * (k : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hU_lt.le hk_pos.le)
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
    · have hNM_lt : (N + M₂) / 2 < v := (max_lt_iff.mp hColl_lt).1
      have hFM_lt : (F + M₂) / 2 < v := (max_lt_iff.mp hColl_lt).2
      have hAsub_S : A ⊆ fixedHeightSurvivors k := fun n hn => (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
      have hAs : ∀ n ∈ A, oddCount k n = s := fun n hn => (Finset.mem_filter.mp hn).2.1
      have hAsr : ∀ n ∈ A, oddCount r n = sr := fun n hn => (Finset.mem_filter.mp hn).2.2
      have hAj : ∀ n ∈ A, suffixOddCount r L n = j := by
        intro n hn; have hn' := Finset.mem_filter.mp hn
        have hadd := oddCount_add r L n; rw [hrL, hn'.2.1, hn'.2.2] at hadd; unfold suffixOddCount; omega
      have hj_le_sk : (j : ℝ) ≤ suf * (k : ℝ) := by
        have hpu : 0 ≤ p * u := mul_nonneg hp_pos.le hu0
        linarith only [hj_exact, hpu]
      have hLj_le_sk : ((L - j : ℕ) : ℝ) ≤ (len - suf) * (k : ℝ) := by
        have hsub : ((L - j : ℕ) : ℝ) = (L : ℝ) - (j : ℝ) := Nat.cast_sub hjL
        have h1pu : 0 ≤ (1 - p) * u := mul_nonneg h1p_pos.le hu0
        linarith only [hsub, hL_exact, hj_exact, h1pu]
      have hAshell_A : A ⊆ Finset.Ico (2 ^ k) (2 ^ (k + 1)) := fun n hn =>
        (Finset.mem_filter.mp (hAsub_S hn)).1
      have hρ_le : ρ ≤ 505 / 1000 := by dsimp [ρ]; linarith [hδ_hi, hσ.2]
      have hr07 : 10 * r ≤ 7 * k := by
        have hρk : ρ * (k : ℝ) ≤ (505 / 1000) * (k : ℝ) :=
          mul_le_mul_of_nonneg_right hρ_le hk_pos.le
        have h10 : ((10 * r : ℕ) : ℝ) ≤ ((7 * k : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast h10
      have hAoff_A : ∀ n ∈ A, (affineOffset r n : ℝ) / (3 : ℝ) ^ sr ≤
          ((k : ℝ) / 2) * (2 : ℝ) ^ ((1 / 10 ^ 7 : ℝ) * (k : ℝ)) := by
        intro n hn
        rw [← hAsr n hn]
        exact fh_offset_div_le hk (hAsub_S hn) (hrk.trans (Nat.le_add_right k _))
          (by have := oddCount_le r n; omega)
      have hAmenu_A : ∀ n ∈ A, (2 : ℝ) ^ (((k + m : ℕ) : ℝ) - (1 / 10 ^ 7 : ℝ) * (k : ℝ) - 2) ≤
          (3 : ℝ) ^ oddCount (k + m) n :=
        fun n hn => fh_three_pow_lower hk (hAsub_S hn) (k + m) le_rfl
      have hAsep_A : ∀ n₁ ∈ A, ∀ n₁' ∈ A, ∀ n₂ ∈ A, ∀ n₂' ∈ A,
          T^[k] n₁ % 2 ^ m = T^[k] n₁' % 2 ^ m → T^[k] n₂ % 2 ^ m = T^[k] n₂' % 2 ^ m →
          n₁ % 2 ^ r = n₂ % 2 ^ r → n₁' % 2 ^ r = n₂' % 2 ^ r →
          (n₁' : ℤ) - (n₁ : ℤ) = (n₂' : ℤ) - (n₂ : ℤ) := by
        intro n₁ hn₁ n₁' hn₁' n₂ hn₂ n₂' hn₂' hm1 hm2 hr1 hr2
        exact hsep s hsk h3lo h3hi n₁ (hAsub_S hn₁) n₁' (hAsub_S hn₁') n₂ (hAsub_S hn₂)
          n₂' (hAsub_S hn₂') (hAs n₁ hn₁) (hAs n₁' hn₁') (hAs n₂ hn₂) (hAs n₂' hn₂')
          hm1 hm2 hr1 hr2
      exact slice_collision_branch_generic hk hrL rfl hsr_le_r hjL hAshell_A hAoff_A
        hAmenu_A hAsep_A
        hAs hAsr hAj hA_direct hx1 hx2 hxi0 hxi1 hw11 hw12 hw01 hw02 hwsum hq1 hq2 hz21 hz22
        rfl rfl (by linarith only [hL_exact, hu1]) (by linarith only [hL_exact, hu0])
        hj_le_sk hLj_le_sk
        rfl (hce_pref_le x hx1 hx2) (hce_suf_le q hq1 hq2) rfl rfl rfl hNM_lt hFM_lt
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, Nat.cast_zero]
    positivity

/-- **Fixed-Height Good-Shell Slice-to-Shell Assembly Theorem:**
On any shell `k ≥ 2^{40}` satisfying `HasWrapSeparationFH σ k`, any uniform slice-exponent bound
`< v` (with tilts in `[1/1024, 1023/1024]` and `v + 4 / 10^9 ≤ a`) yields the constant-`1`
shell bound `((fixedHeightSurvivors k).card : ℝ) ≤ 2^(a * k)` (and hence
`(shellNeverDrops k : ℝ) ≤ 2^(a * k)`). -/
theorem fixedHeight_good_shell_le {σ v a : ℝ} {k : ℕ}
    (hσ : 0 ≤ σ ∧ σ ≤ 1 / 10 ^ 4)
    (hv_ge : 943928 / 10 ^ 6 ≤ v)
    (hva : v + 4 / 10 ^ 9 ≤ a)
    (hk : 2 ^ 40 ≤ k)
    (hsep : HasWrapSeparationFH σ k)
    (hcert : ∀ δ d_r : ℝ,
      -(2 / 10 ^ 7 : ℝ) ≤ δ ∧ δ ≤ 12 / 1000 →
      -(2 / 10 ^ 7 : ℝ) ≤ d_r ∧ d_r ≤ 1 →
      let p := Real.log 2 / Real.log 3
      let rho := 492 / 1000 + δ + 3 / 10 ^ 7 + σ
      let len := 1 - rho
      let pref := p * (rho + d_r)
      let suf := p * (1 + δ) - pref
      ∃ x y xi w₁ w₀ q z₂ : ℝ,
        (1 : ℝ) / 1024 ≤ x ∧ x ≤ 1023 / 1024 ∧
        (1 : ℝ) / 1024 ≤ y ∧ y ≤ 1023 / 1024 ∧
        0 < xi ∧ xi < 1 ∧
        (1 : ℝ) / 1024 ≤ w₁ ∧ w₁ ≤ 1023 / 1024 ∧
        (1 : ℝ) / 1024 ≤ w₀ ∧ w₀ ≤ 1023 / 1024 ∧ w₁ + w₀ ≤ 1 ∧
        (1 : ℝ) / 1024 ≤ q ∧ q ≤ 1023 / 1024 ∧
        (1 : ℝ) / 2 ≤ z₂ ∧ z₂ ≤ 1023 / 1024 ∧
        let U := crossEntropy rho pref x + crossEntropy len suf y
        let N := U + crossEntropy suf (xi * len / 2) w₁ +
          crossEntropy (len - suf) (xi * len / 2) w₀ +
          max 0 (rho + d_r - 508 / 1000) + 1 / 10 ^ 7
        let F := 2 * crossEntropy rho pref x + xi * len +
          crossEntropy (len - xi * len) (suf - xi * len / 2) q
        let M₂ := crossEntropy (508 / 1000) (p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000))) z₂
        min U (max ((N + M₂) / 2) ((F + M₂) / 2)) < v) :
    ((fixedHeightSurvivors k).card : ℝ) ≤ (2 : ℝ) ^ (a * (k : ℝ)) := by
  classical
  set p : ℝ := Real.log 2 / Real.log 3
  have hk_r := cast_ge_two_pow_40 hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hp_pos : 0 < p := by have := log3_two_bounds.1; linarith
  set Tail := (fixedHeightSurvivors k).filter
    (fun n => (2 : ℝ) ^ ((1012 / 1000 : ℝ) * (k : ℝ)) ≤ (3 : ℝ) ^ oddCount k n)
  set Mid := (fixedHeightSurvivors k).filter
    (fun n => (3 : ℝ) ^ oddCount k n < (2 : ℝ) ^ ((1012 / 1000 : ℝ) * (k : ℝ)))
  have hsplit_card : (fixedHeightSurvivors k).card = Tail.card + Mid.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext n; simp only [Tail, Mid, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hn; by_cases h : (2 : ℝ) ^ ((1012 / 1000 : ℝ) * (k : ℝ)) ≤ (3 : ℝ) ^ oddCount k n
        · exact Or.inl ⟨hn, h⟩
        · exact Or.inr ⟨hn, lt_of_not_ge h⟩
      · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
    · rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Tail, Mid, Finset.mem_filter] at h1 h2; linarith
  have hTail : (Tail.card : ℝ) ≤ (2 : ℝ) ^ (v * (k : ℝ)) :=
    (fh_high_product_tail_card_le k).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hv_ge hk_pos.le))
  let rOf (s : ℕ) : ℕ :=
    Nat.ceil ((492 / 1000 + ((s : ℝ) / (p * (k : ℝ)) - 1) + 3 / 10 ^ 7 + σ) * (k : ℝ))
  let Slice (s sr : ℕ) : Finset ℕ :=
    Mid.filter (fun n => oddCount k n = s ∧ oddCount (rOf s) n = sr)
  have hMid_cov : Mid ⊆ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).biUnion (fun ps => Slice ps.1 ps.2) := by
    intro n hn
    have hsk : oddCount k n ≤ k := oddCount_le k n
    have hnM := Finset.mem_filter.mp hn
    have h3lo := fh_three_pow_lower_k hk hnM.1
    have hδ_hi : ((oddCount k n : ℝ) / (p * (k : ℝ)) - 1) < 12 / 1000 := by
      have hlt := oddCount_lt_of_three_pow_lt_rpow hnM.2
      rw [sub_lt_iff_lt_add, div_lt_iff₀ (mul_pos hp_pos hk_pos)]; dsimp [p] at hlt ⊢; linarith
    have hrk : rOf (oddCount k n) ≤ k := by
      have : (rOf (oddCount k n) : ℝ) ≤ (k : ℝ) := by
        dsimp [rOf]
        have hδ_lo : -(2 / 10 ^ 7 : ℝ) ≤ (oddCount k n : ℝ) / (p * (k : ℝ)) - 1 := by
          have hge := oddCount_ge_of_rpow_le_three_pow h3lo
          rw [le_sub_iff_add_le, le_div_iff₀ (mul_pos hp_pos hk_pos)]; dsimp [p] at hge ⊢; linarith
        have hnn : 0 ≤ (492 / 1000 + ((oddCount k n : ℝ) / (p * (k : ℝ)) - 1) + 3 / 10 ^ 7 + σ) * (k : ℝ) := by
          nlinarith
        have hlt := Nat.ceil_lt_add_one hnn
        nlinarith
      exact_mod_cast this
    have hsrk : oddCount (rOf (oddCount k n)) n ≤ k := (oddCount_le _ n).trans hrk
    refine Finset.mem_biUnion.mpr ⟨(oddCount k n, oddCount (rOf (oddCount k n)) n),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hsk),
        Finset.mem_range.mpr (Nat.lt_succ_of_le hsrk)⟩,
      Finset.mem_filter.mpr ⟨hn, rfl, rfl⟩⟩
  have hSlice_bound : ∀ ps ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1),
      ((Slice ps.1 ps.2).card : ℝ) ≤ (2 : ℝ) ^ (30 : ℝ) * ((k : ℝ) + 1) * (2 : ℝ) ^ (v * (k : ℝ)) :=
    fun ps _ => fh_single_slice_le hσ hk hsep hcert
  have hMid_le : (Mid.card : ℝ) ≤
      (2 : ℝ) ^ (30 : ℝ) * ((k : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (v * (k : ℝ)) := by
    have hnat : Mid.card ≤ ∑ ps ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1), (Slice ps.1 ps.2).card :=
      (Finset.card_le_card hMid_cov).trans Finset.card_biUnion_le
    calc (Mid.card : ℝ)
        ≤ ∑ ps ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1), ((Slice ps.1 ps.2).card : ℝ) := by
          exact_mod_cast hnat
      _ ≤ ∑ _ps ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1),
            ((2 : ℝ) ^ (30 : ℝ) * ((k : ℝ) + 1) * (2 : ℝ) ^ (v * (k : ℝ))) :=
          Finset.sum_le_sum hSlice_bound
      _ = (((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).card : ℕ) : ℝ) *
            ((2 : ℝ) ^ (30 : ℝ) * ((k : ℝ) + 1) * (2 : ℝ) ^ (v * (k : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 : ℝ) ^ (30 : ℝ) * ((k : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (v * (k : ℝ)) := by
          rw [Finset.card_product, Finset.card_range]; push_cast; ring
  have hTotal : ((fixedHeightSurvivors k).card : ℝ) ≤
      (2 : ℝ) ^ (65 : ℝ) * ((k : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (v * (k : ℝ)) := by
    have hcast : ((fixedHeightSurvivors k).card : ℝ) = (Tail.card : ℝ) + (Mid.card : ℝ) := by
      exact_mod_cast hsplit_card
    have h1_le : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith [hk_pos])
    have h2_le : (1 : ℝ) + (2 : ℝ) ^ (30 : ℝ) ≤ (2 : ℝ) ^ (65 : ℝ) := by norm_num
    nlinarith [hcast, hTail, hMid_le, h1_le, h2_le, show (0 : ℝ) ≤ (2 : ℝ) ^ (v * (k : ℝ)) by positivity]
  have hAbsorb : (2 : ℝ) ^ (65 : ℝ) * ((k : ℝ) + 1) ^ 3 ≤ (2 : ℝ) ^ ((4 / 10 ^ 9 : ℝ) * (k : ℝ)) := by
    have hpa := prefactor_absorption_ge_two_pow_40 hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hlhs_eq : (2 : ℝ) ^ (65 : ℝ) * ((k : ℝ) + 1) ^ 3 =
        (2 : ℝ) ^ (65 + 3 * Real.logb 2 ((k : ℝ) + 1)) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_comm 3,
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hk1_pos,
        show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    rw [hlhs_eq]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hpa.le
  calc ((fixedHeightSurvivors k).card : ℝ)
      ≤ (2 : ℝ) ^ (65 : ℝ) * ((k : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (v * (k : ℝ)) := hTotal
    _ ≤ (2 : ℝ) ^ ((4 / 10 ^ 9 : ℝ) * (k : ℝ)) * (2 : ℝ) ^ (v * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hAbsorb (by positivity)
    _ = (2 : ℝ) ^ ((v + 4 / 10 ^ 9) * (k : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    _ ≤ (2 : ℝ) ^ (a * (k : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hva hk_pos.le)

/-! ## 5. Good shells, the band covering, and the Stage-1 master theorem -/

/-- **Stage-1 good-shell bound:** on any shell `k ≥ 2^40` with `HasWrapSeparationFH 10^{-4} k`,
`#𝒩_k ≤ #fixedHeightSurvivors k ≤ 2^(0.9484 k)`. -/
theorem stage1_good_shell_le {k : ℕ} (hk : 2 ^ 40 ≤ k)
    (hsep : HasWrapSeparationFH (1 / 10 ^ 4) k) :
    ((stage1Survivors k).card : ℝ) ≤ (2 : ℝ) ^ ((9484 / 10000 : ℝ) * (k : ℝ)) := by
  have hS := fixedHeight_good_shell_le (σ := 1 / 10 ^ 4) (v := 9459 / 10000)
    (a := 9484 / 10000) ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) hk hsep
    (fun δ d_r hδ hd_r => by
      obtain ⟨x, y, xi, w₁, w₀, q, z₂, hx1, hx2, hy1, hy2, hxi1, hxi2,
        hw11, hw12, hw01, hw02, hwsum, hq1, hq2, hz21, hz22, hlt⟩ :=
        wide_slack_widened_bound δ d_r hδ hd_r
      refine ⟨x, y, xi, w₁, w₀, q, z₂,
        by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, hwsum, by linarith, by linarith,
        hz21, by linarith, ?_⟩
      have hrho_eq : (492 / 1000 : ℝ) + δ + 3 / 10 ^ 7 + 1 / 10 ^ 4 = wideRho δ := by
        unfold wideRho; ring
      unfold wideDirect wideNear wideFar wideMenu wideLen widePref wideSuf at hlt
      rw [← hrho_eq] at hlt
      exact hlt)
  exact (Nat.cast_le.mpr (Finset.card_le_card (stage1Survivors_subset k))).trans hS

/-- Stage-1 `ShellSeparationCovering` (`a = 0.9484`, all-shell `b = 0.94995558`,
bands `[K_i, 3.041 K_i]`, `K = 2^40`) from the three-place Subspace interface. -/
theorem collatz_stage1_covering {H₀ : ℝ} {R : ℕ}
    (hH₀ : H₀ ≤ (2 : ℝ) ^ ((49597 / 100000 : ℝ) * ((2 ^ 40 : ℕ) : ℝ)))
    (hsub : ThreePlaceSubspaceHypothesis (1 / 20000) H₀ R) :
    ∃ cov : ShellSeparationCovering,
      cov.a = 9484 / 10000 ∧ cov.b = 94995558 / 10 ^ 8 ∧ cov.ρ_band = 3041 / 1000 ∧
      cov.K = 2 ^ 40 ∧ cov.R = R ∧
      ∀ k : ℕ, 2 ^ 40 ≤ k →
        (∀ i : Fin cov.R,
          ¬ (cov.leftEnds i ≤ k ∧ (k : ℝ) ≤ cov.ρ_band * (cov.leftEnds i : ℝ))) →
        ((stage1Survivors k).card : ℝ) ≤ (2 : ℝ) ^ ((9484 / 10000 : ℝ) * (k : ℝ)) := by
  have hbands := subspace_implies_exceptional_bands
    (c_lo := 49597 / 100000) (c_hi := 150801 / 100000) (k_star := 2 ^ 40)
    (by norm_num) hsub (fun k => ¬ HasWrapSeparationFH (1 / 10 ^ 4) k)
    (fun k hk hfail => by
      have h := fh_wrap_separation_failure_witness (Or.inl rfl) hH₀ hk hfail
      have heq : ((1 : ℝ) / 10 ^ 4) / 2 = 1 / 20000 := by norm_num
      rwa [heq] at h)
  obtain ⟨K_left, hK_ge, hK_cov⟩ := hbands
  have hratio_lt : (150801 / 100000 : ℝ) / (49597 / 100000 : ℝ) ≤ 3041 / 1000 := by norm_num
  have h24 : 24 ≤ 2 ^ 40 := by norm_num
  have hstage : ∀ k : ℕ, 2 ^ 40 ≤ k →
      (∀ i : Fin R, ¬ (K_left i ≤ k ∧ (k : ℝ) ≤ (3041 / 1000 : ℝ) * (K_left i : ℝ))) →
      ((stage1Survivors k).card : ℝ) ≤ (2 : ℝ) ^ ((9484 / 10000 : ℝ) * (k : ℝ)) := by
    intro k hk hnotbad
    have hsep : HasWrapSeparationFH (1 / 10 ^ 4) k := by
      by_contra hfail
      obtain ⟨i, hi1, hi2⟩ := hK_cov k hk hfail
      exact hnotbad i
        ⟨hi1, hi2.trans (mul_le_mul_of_nonneg_right hratio_lt (Nat.cast_nonneg _))⟩
    exact stage1_good_shell_le hk hsep
  refine ⟨{
    a := 9484 / 10000
    b := 94995558 / 10 ^ 8
    ρ_band := 3041 / 1000
    K := 2 ^ 40
    R := R
    leftEnds := K_left
    ha_gt := by norm_num
    hab := by norm_num
    hb_lt := by norm_num
    hρ_nonneg := by norm_num
    hK := by norm_num
    hleft_ge := hK_ge
    hall := fun k hk => all_shell_neverDrops_le (le_trans h24 hk)
    hgood := fun k hk hnotbad =>
      (Nat.cast_le.mpr (shellNeverDrops_le_stage1Survivors k)).trans (hstage k hk hnotbad)
  }, rfl, rfl, rfl, rfl, rfl, fun k hk hnotbad => hstage k hk hnotbad⟩

/-- **Stage-1 Fixed-Height Master Theorem (Draft 3 Theorem 4):** parameterized solely by the
three-place Subspace interface `ThreePlaceSubspaceHypothesis (1 / 20000) H₀ R` with
`H₀ ≤ 2^(0.49597 * 2^40)` (the same hypothesis as `collatz_two_window_wide_0945_master`),
there are `k₀ ≥ 1` and `C > 0` with `#𝒩_k ≤ C 2^(0.9484 k)` for every `k ≥ k₀`, where
`𝒩_k = stage1Survivors k` is the fixed-height shell set of Theorem 4 (`e = 10^{-7}`,
`m₁(k) = ⌊0.515 k⌋`); consequently `N_T(X) ≤ C' X^0.9484` for every `X ≥ 1`.
Both `k₀` and `C'` are ineffective (they depend on the band left endpoints). -/
theorem collatz_stage1_fixed_height_master {H₀ : ℝ} {R : ℕ}
    (hH₀ : H₀ ≤ (2 : ℝ) ^ ((49597 / 100000 : ℝ) * ((2 ^ 40 : ℕ) : ℝ)))
    (hsub : ThreePlaceSubspaceHypothesis (1 / 20000) H₀ R) :
    (∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, k₀ ≤ k →
      ((stage1Survivors k).card : ℝ) ≤ C * (2 : ℝ) ^ ((9484 / 10000 : ℝ) * (k : ℝ))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (N_T X : ℝ) ≤ C * (X : ℝ) ^ (9484 / 10000 : ℝ)) := by
  classical
  obtain ⟨cov, ha, -, hρ, hK, -, hstage⟩ := collatz_stage1_covering hH₀ hsub
  refine ⟨?_, ?_⟩
  · set M_top : ℕ := Finset.univ.sup
      (fun i : Fin cov.R => Nat.ceil (cov.ρ_band * (cov.leftEnds i : ℝ)))
    refine ⟨max (2 ^ 40) (M_top + 1), le_trans (by norm_num) (le_max_left _ _), 1, one_pos,
      fun k hk => ?_⟩
    have hk40 : 2 ^ 40 ≤ k := le_trans (le_max_left _ _) hk
    have hkM : M_top + 1 ≤ k := le_trans (le_max_right _ _) hk
    rw [one_mul]
    refine hstage k hk40 (fun i ⟨_, hi2⟩ => ?_)
    have hM : Nat.ceil (cov.ρ_band * (cov.leftEnds i : ℝ)) ≤ M_top :=
      Finset.le_sup (f := fun i : Fin cov.R => Nat.ceil (cov.ρ_band * (cov.leftEnds i : ℝ)))
        (Finset.mem_univ i)
    have hceil := Nat.le_ceil (cov.ρ_band * (cov.leftEnds i : ℝ))
    have h2 : ((M_top + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkM
    have h3 : ((Nat.ceil (cov.ρ_band * (cov.leftEnds i : ℝ)) : ℕ) : ℝ) ≤ (M_top : ℝ) := by
      exact_mod_cast hM
    push_cast at h2
    linarith
  · have := eventual_bound_of_shell_covering cov
    rwa [ha] at this

end CollatzTwoWindow
