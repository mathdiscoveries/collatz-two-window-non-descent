module

public import CollatzTwoWindow.Stage1
public import CollatzTwoWindow.Limits

import Mathlib.Tactic

/-!
# Library Non-Vacuity Witnesses for `CollatzTwoWindow`

Witnesses that the core sets and predicates appearing in `CollatzTwoWindow`
(`NeverDrops`, `stage1Survivors`, `firstWindowSurvivors`, `twoWindowSurvivors`,
`candidateShifts`, `TwoWindowEligible`, `Stage1Eligible`) are inhabited and non-trivial.
Exposed cleanly through `Solution.lean` for Palomar Comparator verification; the
kernel-bound `Challenge`-level non-vacuity and definition test harness lives in
`CollatzTwoWindow/Sanity.lean` (importing `Solution`).
-/

@[expose] public section

namespace CollatzTwoWindow

/-- Non-vacuity: `1` has infinite stopping time (`T 1 = 2`, `T 2 = 1`). -/
theorem neverDrops_one : NeverDrops 1 := by
  intro j _
  exact iterate_T_pos (by decide : 0 < 1) j

/-- Non-vacuity: `3` has finite stopping time (`T^[4] 3 = 2 < 3`). -/
theorem not_neverDrops_three : ¬ NeverDrops 3 := by
  intro h
  have h4 := h 4 (by decide)
  have hval : T^[4] 3 = 2 := by decide
  omega

/-- Non-vacuity: `3 ∈ 𝒩_1` (`T^0(3) = 3` and `T^1(3) = 5` both lie above `2^(1 - 10^{-7})`). -/
theorem three_mem_stage1Survivors_one : 3 ∈ stage1Survivors 1 := by
  classical
  unfold stage1Survivors
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_Ico.mpr ⟨by norm_num, by norm_num⟩, fun j hj => ?_⟩
  have h2 : (2 : ℝ) ^ ((1 - (1 : ℝ) / 10 ^ 7) * ((1 : ℕ) : ℝ)) ≤ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show (1 - (1 : ℝ) / 10 ^ 7) * ((1 : ℕ) : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at h
  have hj' : j ≤ 1 := by omega
  have hT : 2 ≤ T^[j] 3 := by
    interval_cases j <;> decide
  have hT' : (2 : ℝ) ≤ (T^[j] 3 : ℝ) := by exact_mod_cast hT
  linarith

/-- Non-vacuity: `3 ∈ A_1` (`firstWindowSurvivors`): `2^0 ≤ 3^0` and `2^1 ≤ 3^(s_1(3)) = 3`. -/
theorem three_mem_firstWindowSurvivors_one : 3 ∈ firstWindowSurvivors 1 := by
  classical
  unfold firstWindowSurvivors
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_Ico.mpr ⟨by norm_num, by norm_num⟩, fun i hi => ?_⟩
  interval_cases i <;> decide

/-- Membership in `S_k` (`twoWindowSurvivors`), stated in classical context for clean
bridging across statement modules without re-synthesizing the filter's decidability instance. -/
theorem mem_twoWindowSurvivors {k n : ℕ} :
    n ∈ twoWindowSurvivors k ↔ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)) ∧
      ∀ i : ℕ, i ≤ k + (508 * k) / 1000 →
        (2 : ℝ) ^ ((1 - (1 : ℝ) / 10 ^ 7) * (i : ℝ)) ≤ (3 : ℝ) ^ oddCount i n := by
  classical
  unfold twoWindowSurvivors
  exact Finset.mem_filter

/-- Non-vacuity: `3 ∈ S_1` (`twoWindowSurvivors`): `2^0 ≤ 3^0` and `2^(1 - 10^{-7}) ≤ 2 ≤ 3 = 3^(s_1(3))`. -/
theorem three_mem_twoWindowSurvivors_one : 3 ∈ twoWindowSurvivors 1 := by
  rw [mem_twoWindowSurvivors]
  refine ⟨Finset.mem_Ico.mpr ⟨by norm_num, by norm_num⟩, fun i hi => ?_⟩
  have hi' : i ≤ 1 := by omega
  interval_cases i
  · have hodd : oddCount 0 3 = 0 := rfl
    rw [hodd, pow_zero, Nat.cast_zero, mul_zero, Real.rpow_zero]
  · have hodd : oddCount 1 3 = 1 := by decide
    rw [hodd, pow_one]
    have h2 : (2 : ℝ) ^ ((1 - (1 : ℝ) / 10 ^ 7) * ((1 : ℕ) : ℝ)) ≤ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show (1 - (1 : ℝ) / 10 ^ 7) * ((1 : ℕ) : ℝ) ≤ 1 by push_cast; norm_num)
      rwa [Real.rpow_one] at h
    linarith

/-- Non-vacuity: `0` is a candidate shift (center index `ν = 0`) at every `(k, s, m, e)`. -/
theorem zero_mem_candidateShifts (k s m : ℕ) (e : ℝ) : (0 : ℤ) ∈ candidateShifts k s m e := by
  classical
  unfold candidateShifts
  rw [Finset.mem_filter, Finset.mem_Ioo]
  have h2k : (0 : ℤ) < 2 ^ k := by positivity
  refine ⟨⟨by linarith, h2k⟩, 0, ?_, ?_⟩
  · simp only [Int.cast_zero, abs_zero]
    unfold shiftCenterBound
    positivity
  · simp only [Int.cast_zero, zero_mul, sub_zero, abs_zero]
    unfold shiftRadius
    positivity

/-- Non-vacuity: the two-window slice used by the `k₀ > 200,061` onset floor is eligible. -/
theorem twoWindowEligible_200061 : TwoWindowEligible 200061 126225 := by
  have hl := log2_three_sharp_bounds
  exact twoWindowEligible_of (by push_cast; linarith [hl.1]) (by push_cast; linarith [hl.2])

/-- Non-vacuity: the Stage-1 slice used by the `k₀ > 400,290` onset floor is eligible. -/
theorem stage1Eligible_400290 : Stage1Eligible 400290 253363 := by
  have hl := log2_three_sharp_bounds
  exact stage1Eligible_of (by push_cast; linarith [hl.1]) (by push_cast; linarith [hl.2])

end CollatzTwoWindow
