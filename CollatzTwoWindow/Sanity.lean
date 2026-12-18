module

public import Solution

import Mathlib.Tactic

/-!
# Kernel-Bound Hypothesis-Satisfiability Witnesses and Definition Sanity Tests

Imports `Solution` (exposing every `CollatzTwoWindowChallenge.*` theorem and definition with
kernel-identical types to `Challenge.lean`) and provides:

1. Exact canonical hypothesis-satisfiability witness theorems (`∃ ..., True`) for every `Challenge.lean` theorem
   having leading binders (after dropping cited `ThreePlaceSubspaceHypothesis` binders).
2. Concrete affirmative and negative definition tests for all 46 definitions in the Trusted
   Definition Surface of `Challenge.lean`.
-/

@[expose] public section

namespace CollatzTwoWindowSanity

open CollatzTwoWindowChallenge

/-! ## 1. Canonical Hypothesis-Satisfiability Witnesses (`∃ ..., True`) -/

theorem collatz_two_window_tight_094476_master_nonvacuous :
    ∃ (H₀ : ℝ) (R : ℕ) (_ : H₀ ≤ (2 : ℝ) ^ ((49597 / 100000 : ℝ) * ((2 ^ 40 : ℕ) : ℝ))), True :=
  ⟨0, 0, by positivity, trivial⟩

theorem collatz_two_window_wide_0945_master_nonvacuous :
    ∃ (H₀ : ℝ) (R : ℕ) (_ : H₀ ≤ (2 : ℝ) ^ ((49597 / 100000 : ℝ) * ((2 ^ 40 : ℕ) : ℝ))), True :=
  ⟨0, 0, by positivity, trivial⟩

theorem collatz_stage1_fixed_height_master_nonvacuous :
    ∃ (H₀ : ℝ) (R : ℕ) (_ : H₀ ≤ (2 : ℝ) ^ ((49597 / 100000 : ℝ) * ((2 ^ 40 : ℕ) : ℝ))), True :=
  ⟨0, 0, by positivity, trivial⟩

theorem all_shell_neverDrops_le_nonvacuous :
    ∃ (k : ℕ) (_ : 24 ≤ k), True :=
  ⟨24, le_rfl, trivial⟩

theorem two_pow_mul_iterate_nonvacuous :
    ∃ (k : ℕ) (n : ℕ), True :=
  ⟨0, 0, trivial⟩

theorem parityWord_bijective_shell_nonvacuous :
    ∃ (k : ℕ), True :=
  ⟨0, trivial⟩

theorem suffix_shifted_bernoulli_far_bound_nonvacuous :
    ∃ (q : ℝ) (_ : 0 < q) (_ : q < 1) (r : ℕ) (L : ℕ) (a : ℕ) (d : ℕ) (H : ℕ), True :=
  ⟨1 / 2, by norm_num, by norm_num, 0, 0, 0, 0, 0, trivial⟩

theorem neverDrops_one_nonvacuous :
    ∃ (j : ℕ) (_ : 1 ≤ j), True :=
  ⟨1, le_rfl, trivial⟩

theorem zero_mem_candidateShifts_nonvacuous :
    ∃ (k : ℕ) (s : ℕ) (m : ℕ) (e : ℝ), True :=
  ⟨0, 0, 0, 0, trivial⟩

theorem wrap_separation_failure_witness_nonvacuous :
    ∃ (σ : ℝ) (H₀ : ℝ) (k : ℕ)
      (_ : σ = 1 / 10 ^ 4 ∨ σ = 1 / 10 ^ 7)
      (_ : H₀ ≤ (2 : ℝ) ^ ((49597 / 100000 : ℝ) * ((2 ^ 40 : ℕ) : ℝ)))
      (_ : 2 ^ 40 ≤ k), True :=
  ⟨1 / 10 ^ 4, 0, 2 ^ 40, Or.inl rfl, by positivity, le_rfl, trivial⟩

/-! ## 2. Helpers -/

private lemma binEntropy_zero_eq : binEntropy 0 = 0 := by
  unfold binEntropy crossEntropy
  simp

/-! ## 3. Affirmative & Negative Definition Tests (All 46 Surface Definitions) -/

-- 1. T
theorem T_aff : T 1 = 2 := by decide
theorem T_neg : T 1 ≠ 1 := by decide

-- 2. stepParity
theorem stepParity_aff : stepParity 3 = true := by decide
theorem stepParity_neg : stepParity 2 ≠ true := by decide

-- 3. parityWord
theorem parityWord_aff : parityWord 1 3 ⟨0, by decide⟩ = true := by decide
theorem parityWord_neg : parityWord 1 2 ⟨0, by decide⟩ ≠ true := by decide

-- 4. oddCount
theorem oddCount_aff : oddCount 1 3 = 1 := by decide
theorem oddCount_neg : oddCount 1 2 ≠ 1 := by decide

-- 5. affineOffset
theorem affineOffset_aff : affineOffset 1 3 = 1 := by decide
theorem affineOffset_neg : affineOffset 1 2 ≠ 1 := by decide

-- 6. NeverDrops
theorem neverDrops_aff : NeverDrops 1 := CollatzTwoWindowChallenge.neverDrops_one
theorem neverDrops_neg : ¬ NeverDrops 3 := CollatzTwoWindowChallenge.not_neverDrops_three

-- 7. N_T
theorem N_T_aff : N_T 1 = 1 := by
  unfold N_T
  rw [Finset.card_eq_one]
  refine ⟨1, ?_⟩
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
  exact ⟨fun ⟨⟨h1, h2⟩, _⟩ => by omega,
    fun hn => by subst hn; exact ⟨⟨le_rfl, le_rfl⟩, CollatzTwoWindowChallenge.neverDrops_one⟩⟩

theorem N_T_neg : N_T 0 ≠ 1 := by
  unfold N_T
  have hemp : Finset.Icc (1 : ℕ) 0 = ∅ := by decide
  rw [hemp]; simp

-- 8. shellNeverDrops
theorem shellNeverDrops_aff : shellNeverDrops 0 = 1 := by
  unfold shellNeverDrops
  rw [Finset.card_eq_one]
  refine ⟨1, ?_⟩
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton, pow_zero, pow_one]
  exact ⟨fun ⟨⟨h1, h2⟩, _⟩ => by omega,
    fun hn => by subst hn; exact ⟨⟨by omega, by omega⟩, CollatzTwoWindowChallenge.neverDrops_one⟩⟩

theorem shellNeverDrops_neg : shellNeverDrops 0 ≠ 0 := by
  rw [shellNeverDrops_aff]; decide

-- 9. tiltedMass
theorem tiltedMass_aff : tiltedMass (1 / 2) 1 3 = 1 / 2 := by
  unfold tiltedMass
  have h : oddCount 1 3 = 1 := by decide
  rw [h]; norm_num

theorem tiltedMass_neg : tiltedMass (1 / 2) 1 3 ≠ 0 := by
  rw [tiltedMass_aff]; norm_num

-- 10. suffixTiltedMass
theorem suffixTiltedMass_aff : suffixTiltedMass (1 / 2) 0 1 3 = 1 / 2 := by
  unfold suffixTiltedMass
  simp only [Function.iterate_zero, id_eq]
  exact tiltedMass_aff

theorem suffixTiltedMass_neg : suffixTiltedMass (1 / 2) 0 1 3 ≠ 0 := by
  rw [suffixTiltedMass_aff]; norm_num

-- 11. hammingDist
theorem hammingDist_aff : hammingDist 1 2 3 = 1 := by decide
theorem hammingDist_neg : hammingDist 1 2 2 ≠ 1 := by decide

-- 12. suffixHammingDist
theorem suffixHammingDist_aff : suffixHammingDist 0 1 2 3 = 1 := by decide
theorem suffixHammingDist_neg : suffixHammingDist 0 1 2 2 ≠ 1 := by decide

-- 13. couplingLambda
theorem couplingLambda_aff : couplingLambda (1 / 2) = 1 := by
  unfold couplingLambda; norm_num

theorem couplingLambda_neg : couplingLambda (1 / 2) ≠ 0 := by
  rw [couplingLambda_aff]; norm_num

-- 14. padicAbs
theorem padicAbs_aff : padicAbs 2 0 = 0 := by
  unfold padicAbs; simp

theorem padicAbs_neg : padicAbs 2 1 ≠ 0 := by
  unfold padicAbs
  simp only [one_ne_zero, ↓reduceIte, Int.natAbs_one, padicValNat_one_right, pow_zero, inv_one]
  norm_num

-- 15. threePlaceProduct
theorem threePlaceProduct_aff : threePlaceProduct 1 1 = 0 := by
  unfold threePlaceProduct; simp

theorem threePlaceProduct_neg : threePlaceProduct (-1) 1 ≠ 0 := by
  unfold threePlaceProduct padicAbs
  have hne : (-1 : ℤ) * 1 ≠ 0 := by decide
  have habs : ((-1 : ℤ) * 1).natAbs = 1 := by decide
  simp only [hne, ↓reduceIte, habs, padicValNat_one_right, pow_zero, inv_one]
  push_cast; norm_num

-- 16. ThreePlaceSubspaceHypothesis
theorem threePlaceSubspaceHypothesis_aff (h : ThreePlaceSubspaceHypothesis 1 1 0) :
    h.slopes = Fin.elim0 := by
  funext i; exact Fin.elim0 i

theorem threePlaceSubspaceHypothesis_neg :
    ¬ Nonempty (ThreePlaceSubspaceHypothesis (-4) 0 0) := by
  rintro ⟨h⟩
  have htp : threePlaceProduct (-1) 1 = 2 := by
    unfold threePlaceProduct padicAbs
    have hne : (-1 : ℤ) * 1 ≠ 0 := by decide
    have habs : ((-1 : ℤ) * 1).natAbs = 1 := by decide
    simp only [hne, ↓reduceIte, habs, padicValNat_one_right, pow_zero, inv_one]
    push_cast; norm_num
  have hrhs : (((-1 : ℤ) : ℝ) ^ 2 + ((1 : ℤ) : ℝ) ^ 2) ^ (-((-4 : ℝ)) / 2) = 4 := by
    rw [show (((-1 : ℤ) : ℝ) ^ 2 + ((1 : ℤ) : ℝ) ^ 2) = (2 : ℝ) by push_cast; norm_num,
        show (-((-4 : ℝ)) / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hcov := h.covers (-1) 1 (by decide) (by decide) (by decide) (by decide)
    (by push_cast; norm_num) (by rw [htp, hrhs]; norm_num)
  obtain ⟨i, _⟩ := hcov
  exact Fin.elim0 i

-- 17. stage1Survivors
theorem stage1Survivors_aff : 3 ∈ stage1Survivors 1 :=
  CollatzTwoWindowChallenge.three_mem_stage1Survivors_one

theorem stage1Survivors_neg : 0 ∉ stage1Survivors 1 := by
  unfold stage1Survivors; intro h; simp only [Finset.mem_filter, Finset.mem_Ico] at h; omega

-- 18. crossEntropy
theorem crossEntropy_aff : crossEntropy 1 (1 / 2) (1 / 2) = 1 := by
  have hlog : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  unfold crossEntropy
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hlog]
  ring

theorem crossEntropy_neg : crossEntropy 1 (1 / 2) (1 / 2) ≠ 0 := by
  rw [crossEntropy_aff]; norm_num

-- 19. binEntropy
theorem binEntropy_aff : binEntropy (1 / 2) = 1 := crossEntropy_aff

theorem binEntropy_neg : binEntropy (1 / 2) ≠ 0 := by
  rw [binEntropy_aff]; norm_num

-- 20. shiftRadius
theorem shiftRadius_aff : shiftRadius 0 0 = 0 := by
  unfold shiftRadius; simp

theorem shiftRadius_neg : shiftRadius 1 0 ≠ 0 := by
  unfold shiftRadius; simp

-- 21. shiftCenterBound
theorem shiftCenterBound_aff : shiftCenterBound 0 0 = 3 / 4 := by
  unfold shiftCenterBound; norm_num

theorem shiftCenterBound_neg : shiftCenterBound 0 0 ≠ 0 := by
  rw [shiftCenterBound_aff]; norm_num

-- 22. shiftSpacing
theorem shiftSpacing_aff : shiftSpacing 0 0 0 = 1 := by
  unfold shiftSpacing; norm_num

theorem shiftSpacing_neg : shiftSpacing 0 0 0 ≠ 0 := by
  rw [shiftSpacing_aff]; norm_num

-- 23. candidateShifts
theorem candidateShifts_aff : (0 : ℤ) ∈ candidateShifts 1 0 0 0 :=
  CollatzTwoWindowChallenge.zero_mem_candidateShifts 1 0 0 0

theorem candidateShifts_neg : (2 : ℤ) ∉ candidateShifts 1 0 0 0 := by
  unfold candidateShifts; intro h; simp only [Finset.mem_filter, Finset.mem_Ioo] at h; omega

-- 24. CanInjectShifts
theorem canInjectShifts_aff : CanInjectShifts 0 0 0 0 0 := by
  unfold CanInjectShifts
  intro a ha b hb _
  rw [Finset.mem_coe] at ha hb
  unfold candidateShifts at ha hb
  simp only [Finset.mem_filter, Finset.mem_Ioo] at ha hb
  omega

theorem canInjectShifts_neg : ¬ CanInjectShifts 2 0 0 0 0 := by
  unfold CanInjectShifts
  intro hinj
  have h0 : (0 : ℤ) ∈ candidateShifts 2 0 0 0 :=
    CollatzTwoWindowChallenge.zero_mem_candidateShifts 2 0 0 0
  have h1 : (1 : ℤ) ∈ candidateShifts 2 0 0 0 := by
    unfold candidateShifts shiftCenterBound shiftSpacing shiftRadius
    simp only [Finset.mem_filter, Finset.mem_Ioo]
    exact ⟨⟨by omega, by omega⟩, 0, by norm_num, by push_cast; simp⟩
  have heq := hinj (Finset.mem_coe.mpr h0) (Finset.mem_coe.mpr h1) (by decide)
  omega

-- 25. twoWindowSplitR
theorem twoWindowSplitR_aff : twoWindowSplitR 0 0 0 = 0 := by
  unfold twoWindowSplitR; simp

theorem twoWindowSplitR_neg : twoWindowSplitR 1 1 1 ≠ 0 := by
  unfold twoWindowSplitR
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hdiv : (0 : ℝ) < (1 : ℝ) / ((Real.log 2 / Real.log 3) * (1 : ℝ)) := by positivity
  have hpos : (0 : ℝ) < (492 / 1000 + (((1 : ℕ) : ℝ) / ((Real.log 2 / Real.log 3) * ((1 : ℕ) : ℝ)) - 1) +
      3 / 10 ^ 7 + (1 : ℝ)) * ((1 : ℕ) : ℝ) := by
    push_cast; linarith
  exact ne_of_gt (Nat.ceil_pos.mpr hpos)

-- 26. TwoWindowEligible
theorem twoWindowEligible_aff : TwoWindowEligible 200061 126225 :=
  CollatzTwoWindowChallenge.twoWindowEligible_200061

theorem twoWindowEligible_neg : ¬ TwoWindowEligible 1 0 := by
  unfold TwoWindowEligible
  intro ⟨h1, _⟩
  have hgt : (1 : ℝ) < (2 : ℝ) ^ ((1 - (1 : ℝ) / 10 ^ 7) * ((1 : ℕ) : ℝ)) :=
    Real.one_lt_rpow (by norm_num) (by push_cast; norm_num)
  rw [pow_zero] at h1
  linarith

-- 27. Stage1Eligible
theorem stage1Eligible_aff : Stage1Eligible 400290 253363 :=
  CollatzTwoWindowChallenge.stage1Eligible_400290

theorem stage1Eligible_neg : ¬ Stage1Eligible 1 0 := by
  unfold Stage1Eligible
  intro ⟨h1, _⟩
  have hgt : (1 : ℝ) < (2 : ℝ) ^ ((1 - (1 : ℝ) / 10 ^ 7) * ((1 : ℕ) : ℝ)) :=
    Real.one_lt_rpow (by norm_num) (by push_cast; norm_num)
  rw [pow_zero] at h1
  linarith

-- 28. firstWindowSurvivors
theorem firstWindowSurvivors_aff : 3 ∈ firstWindowSurvivors 1 :=
  CollatzTwoWindowChallenge.three_mem_firstWindowSurvivors_one

theorem firstWindowSurvivors_neg : 0 ∉ firstWindowSurvivors 1 := by
  unfold firstWindowSurvivors; intro h; simp only [Finset.mem_filter, Finset.mem_Ico] at h; omega

-- 29. balancedSlice
theorem balancedSlice_aff : 3 ∈ balancedSlice 1 := by
  unfold balancedSlice
  rw [Finset.mem_filter]
  refine ⟨CollatzTwoWindowChallenge.three_mem_firstWindowSurvivors_one, ?_⟩
  have hodd : oddCount 1 3 = 1 := by decide
  rw [hodd]
  symm
  rw [Nat.ceil_eq_iff (by norm_num : 1 ≠ 0)]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlt : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  exact ⟨by simp; positivity, by simp; exact (div_le_one hl3).mpr hlt.le⟩

theorem balancedSlice_neg : 0 ∉ balancedSlice 1 := by
  unfold balancedSlice; intro h; exact firstWindowSurvivors_neg (Finset.mem_filter.mp h).1

-- 30. dyadicPairCount
theorem dyadicPairCount_aff : dyadicPairCount 0 = 1 := by
  unfold dyadicPairCount
  have hbal : balancedSlice 0 = {1} := by
    ext n
    unfold balancedSlice firstWindowSurvivors
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton, pow_zero,
      Nat.cast_zero, mul_zero, Nat.ceil_zero]
    constructor
    · intro ⟨⟨⟨h1, h2⟩, _⟩, _⟩; omega
    · intro hn; subst hn
      exact ⟨⟨⟨by omega, by omega⟩, fun i hi => by
        have hi0 : i = 0 := by omega
        subst hi0; decide⟩, rfl⟩
  rw [hbal, Finset.singleton_product_singleton, Finset.card_eq_one]
  refine ⟨(1, 1), ?_⟩
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq]
  exact ⟨fun h => h.1, fun ⟨ha, hb⟩ => by
    subst ha; subst hb
    refine ⟨⟨rfl, rfl⟩, ?_⟩
    rw [sub_self]
    exact AddSubgroup.zero_mem _⟩

theorem dyadicPairCount_neg : dyadicPairCount 0 ≠ 0 := by
  rw [dyadicPairCount_aff]; decide

-- 31. collisionCount
theorem collisionCount_aff : collisionCount ({1} : Finset ℕ) id = 1 := by decide
theorem collisionCount_neg : collisionCount ({1} : Finset ℕ) id ≠ 0 := by decide

-- 32. twoWindowSurvivors
theorem twoWindowSurvivors_aff : 3 ∈ twoWindowSurvivors 1 :=
  CollatzTwoWindowChallenge.three_mem_twoWindowSurvivors_one

theorem twoWindowSurvivors_neg : 0 ∉ twoWindowSurvivors 1 := by
  unfold twoWindowSurvivors; intro h; simp only [Finset.mem_filter, Finset.mem_Ico] at h; omega

-- 33. HasWrapSeparation
theorem hasWrapSeparation_aff : HasWrapSeparation 0 0 := by
  unfold HasWrapSeparation
  intro _ _ s hs _ h3hi
  have hs0 : s = 0 := by omega
  subst hs0
  simp at h3hi

theorem hasWrapSeparation_neg : ¬ HasWrapSeparation (-2) 11 := by
  unfold HasWrapSeparation
  intro hsep
  have h3lo : (2 : ℝ) ^ ((1 - (1 : ℝ) / 10 ^ 7) * ((11 : ℕ) : ℝ)) ≤ (3 : ℝ) ^ 7 := by
    have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show (1 - (1 : ℝ) / 10 ^ 7) * ((11 : ℕ) : ℝ) ≤ ((11 : ℕ) : ℝ) by push_cast; norm_num)
    rw [Real.rpow_natCast] at hle
    exact hle.trans (by norm_num)
  have h3hi : (3 : ℝ) ^ 7 < (2 : ℝ) ^ ((1012 / 1000 : ℝ) * ((11 : ℕ) : ℝ)) := by
    have hpow : ((3 : ℝ) ^ 7) ^ 8 < ((2 : ℝ) ^ ((89 : ℝ) / 8)) ^ 8 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((89 : ℝ) / 8)) 8,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show ((89 : ℝ) / 8) * ((8 : ℕ) : ℝ) = ((89 : ℕ) : ℝ) by push_cast; norm_num,
          Real.rpow_natCast]
      norm_num
    have hlt : (3 : ℝ) ^ 7 < (2 : ℝ) ^ ((89 : ℝ) / 8) :=
      (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 8 ≠ 0)).mp hpow
    exact hlt.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; norm_num))
  have hmem3751 : 3751 ∈ twoWindowSurvivors 11 := by
    unfold twoWindowSurvivors
    simp only [Finset.mem_filter]
    refine ⟨Finset.mem_Ico.mpr ⟨by norm_num, by norm_num⟩, fun i hi => ?_⟩
    have hi' : i ≤ 16 := by omega
    have hnat : 2 ^ i ≤ 3 ^ oddCount i 3751 := by interval_cases i <;> decide
    have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show (1 - (1 : ℝ) / 10 ^ 7) * (i : ℝ) ≤ (i : ℝ) by nlinarith [Nat.cast_nonneg (α := ℝ) i])
    rw [Real.rpow_natCast] at hle
    exact hle.trans (by exact_mod_cast hnat)
  have hmem3871 : 3871 ∈ twoWindowSurvivors 11 := by
    unfold twoWindowSurvivors
    simp only [Finset.mem_filter]
    refine ⟨Finset.mem_Ico.mpr ⟨by norm_num, by norm_num⟩, fun i hi => ?_⟩
    have hi' : i ≤ 16 := by omega
    have hnat : 2 ^ i ≤ 3 ^ oddCount i 3871 := by interval_cases i <;> decide
    have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show (1 - (1 : ℝ) / 10 ^ 7) * (i : ℝ) ≤ (i : ℝ) by nlinarith [Nat.cast_nonneg (α := ℝ) i])
    rw [Real.rpow_natCast] at hle
    exact hle.trans (by exact_mod_cast hnat)
  have hr0 : Nat.ceil ((492 / 1000 + (((7 : ℕ) : ℝ) / ((Real.log 2 / Real.log 3) * ((11 : ℕ) : ℝ)) - 1) +
      3 / 10 ^ 7 + (-2 : ℝ)) * ((11 : ℕ) : ℝ)) = 0 := by
    apply Nat.ceil_eq_zero.mpr
    have hp := CollatzTwoWindow.log3_two_bounds
    have hdiv : ((7 : ℕ) : ℝ) / ((Real.log 2 / Real.log 3) * ((11 : ℕ) : ℝ)) < 11 / 10 := by
      rw [div_lt_iff₀ (by push_cast; linarith [hp.1])]
      push_cast; linarith [hp.1]
    push_cast at hdiv ⊢; linarith
  have heq := hsep 7 (by decide) h3lo h3hi
    3751 hmem3751 3751 hmem3751 3751 hmem3751 3871 hmem3871
    (by decide) (by decide) (by decide) (by decide)
    rfl (by decide) (by rw [hr0]; simp)
  omega

-- 34. sliceRho
theorem sliceRho_aff : sliceRho 0 0 = 492 / 1000 + 3 / 10 ^ 7 := by
  unfold sliceRho; ring

theorem sliceRho_neg : sliceRho 0 0 ≠ 0 := by
  rw [sliceRho_aff]; norm_num

-- 35. sliceLen
theorem sliceLen_aff : sliceLen 0 0 = 1 - (492 / 1000 + 3 / 10 ^ 7) := by
  unfold sliceLen; rw [sliceRho_aff]

theorem sliceLen_neg : sliceLen 0 0 ≠ 0 := by
  rw [sliceLen_aff]; norm_num

-- 36. slicePref
theorem slicePref_aff : slicePref 0 0 0 0 = 0 := by
  unfold slicePref; ring

theorem slicePref_neg : slicePref 0 0 0 1 ≠ 0 := by
  unfold slicePref; rw [sliceRho_aff]; norm_num

-- 37. sliceSuf
theorem sliceSuf_aff : sliceSuf 0 0 0 0 = 0 := by
  unfold sliceSuf slicePref; ring

theorem sliceSuf_neg : sliceSuf 0 0 0 1 ≠ 0 := by
  unfold sliceSuf slicePref; rw [sliceRho_aff]; norm_num

-- 38. sliceDirect
theorem sliceDirect_aff : sliceDirect 0 0 0 0 (1 / 2) (1 / 2) = 1 := by
  have hlog : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  unfold sliceDirect slicePref sliceSuf sliceLen sliceRho crossEntropy
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hlog]
  ring

theorem sliceDirect_neg : sliceDirect 0 0 0 0 (1 / 2) (1 / 2) ≠ 0 := by
  rw [sliceDirect_aff]; norm_num

-- 39. sliceNear
theorem sliceNear_aff :
    sliceNear 0 0 0 0 (1 / 2) (1 / 2) 0 (1 / 2) (1 / 2) =
      1 + (1 - (492 / 1000 + 3 / 10 ^ 7)) + 1 / 10 ^ 7 := by
  have hlog : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  have hmax : max (0 : ℝ) (sliceRho 0 0 + 0 - 508 / 1000) = 0 :=
    max_eq_left (by unfold sliceRho; norm_num)
  unfold sliceNear
  rw [sliceDirect_aff, hmax]
  unfold sliceSuf slicePref sliceLen sliceRho crossEntropy
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hlog]
  ring

theorem sliceNear_neg :
    sliceNear 0 0 0 0 (1 / 2) (1 / 2) 0 (1 / 2) (1 / 2) ≠ 0 := by
  rw [sliceNear_aff]; norm_num

-- 40. sliceFar
theorem sliceFar_aff :
    sliceFar 0 0 0 0 (1 / 2) 0 (1 / 2) =
      2 * (492 / 1000 + 3 / 10 ^ 7) + (1 - (492 / 1000 + 3 / 10 ^ 7)) := by
  have hlog : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  unfold sliceFar slicePref sliceSuf sliceLen sliceRho crossEntropy
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hlog]
  ring

theorem sliceFar_neg : sliceFar 0 0 0 0 (1 / 2) 0 (1 / 2) ≠ 0 := by
  rw [sliceFar_aff]; norm_num

-- 41. sliceMenu
theorem sliceMenu_aff : sliceMenu 0 0 (1 / 2) = 508 / 1000 := by
  have hlog : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  unfold sliceMenu crossEntropy
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hlog]
  ring

theorem sliceMenu_neg : sliceMenu 0 0 (1 / 2) ≠ 0 := by
  rw [sliceMenu_aff]; norm_num

-- 42. contDirect
theorem contDirect_aff : contDirect 0 0 0 0 = 0 := by
  unfold contDirect sliceSuf slicePref
  simp [binEntropy_zero_eq]

theorem contDirect_neg : contDirect 0 0 0 (1 / 2) ≠ 0 := by
  unfold contDirect sliceSuf slicePref sliceLen sliceRho
  have h1 : (1 / 2 : ℝ) * (492 / 1000 + 0 + 3 / 10 ^ 7 + 0 + 0) /
      (492 / 1000 + 0 + 3 / 10 ^ 7 + 0) = 1 / 2 := by norm_num
  have h2 : ((1 / 2 : ℝ) * (1 + 0) - 1 / 2 * (492 / 1000 + 0 + 3 / 10 ^ 7 + 0 + 0)) /
      (1 - (492 / 1000 + 0 + 3 / 10 ^ 7 + 0)) = 1 / 2 := by norm_num
  rw [h1, h2, binEntropy_aff]
  norm_num

-- 43. contMenu
theorem contMenu_aff : contMenu 0 0 = 0 := by
  unfold contMenu
  simp [binEntropy_zero_eq]

theorem contMenu_neg : contMenu (-(1 / 10 ^ 7) * (1508 / 1000)) (1 / 2) ≠ 0 := by
  unfold contMenu
  have h1 : (1 / 2 : ℝ) *
      (508 / 1000 - -(1 / 10 ^ 7) * (1508 / 1000) - 1 / 10 ^ 7 * (1508 / 1000)) /
      (508 / 1000) = 1 / 2 := by norm_num
  rw [h1, binEntropy_aff]
  norm_num

-- 44. contNearMenu
theorem contNearMenu_aff : contNearMenu 0 0 0 0 0 = (1 / 10 ^ 7) / 2 := by
  unfold contNearMenu
  dsimp only
  have hmax : max (0 : ℝ) (sliceRho 0 0 + 0 - 508 / 1000) = 0 :=
    max_eq_left (by unfold sliceRho; norm_num)
  rw [contDirect_aff, contMenu_aff, hmax, sliceSuf_aff]
  simp [binEntropy_zero_eq]

theorem contNearMenu_neg : contNearMenu 0 0 0 0 0 ≠ 0 := by
  rw [contNearMenu_aff]; norm_num

-- 45. contFarMenu
theorem contFarMenu_aff : contFarMenu 0 0 0 0 0 = 0 := by
  unfold contFarMenu
  dsimp only
  rw [contMenu_aff, slicePref_aff, sliceSuf_aff]
  simp [binEntropy_zero_eq]

theorem contFarMenu_neg : contFarMenu 0 0 0 0 1 ≠ 0 := by
  unfold contFarMenu
  dsimp only
  rw [contMenu_aff, slicePref_aff, sliceSuf_aff, sliceLen_aff]
  simp only [zero_div, binEntropy_zero_eq, mul_zero, one_mul, sub_self, zero_mul, add_zero, zero_add]
  norm_num

-- 46. ef2013Cap
theorem ef2013Cap_aff : ef2013Cap 0 = 0 := by
  unfold ef2013Cap; simp

theorem ef2013Cap_neg : ef2013Cap 1 ≠ 0 := by
  unfold ef2013Cap
  have hC : (0 : ℝ) < (Nat.choose (32 * 1 + 10) 2 : ℝ) := by
    exact_mod_cast (show 0 < Nat.choose (32 * 1 + 10) 2 by decide)
  have hl1 : 0 < Real.log (18 * ((1 : ℕ) : ℝ)) := Real.log_pos (by push_cast; norm_num)
  have hl9 : 1 < Real.log 9 := by
    have h := CollatzTwoWindow.real_log_three_bounds.1
    have h9 : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    linarith
  have hl2 : 0 < Real.log (2 * ((1 : ℕ) : ℝ) * Real.log 9) :=
    Real.log_pos (by push_cast; linarith)
  have hpos : 0 < (4 : ℝ) * (Nat.choose (32 * 1 + 10) 2 : ℝ) * 10 ^ 9 * 2 ^ 18 *
      (2 * ((1 : ℕ) : ℝ)) ^ 3 * Real.log (18 * ((1 : ℕ) : ℝ)) *
      Real.log (2 * ((1 : ℕ) : ℝ) * Real.log 9) := by positivity
  exact ne_of_gt hpos

end CollatzTwoWindowSanity
