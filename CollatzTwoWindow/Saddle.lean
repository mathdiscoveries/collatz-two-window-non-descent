module

public import CollatzTwoWindow.TightSlackCert
public import CollatzTwoWindow.BeyondBaseline
public import CollatzTwoWindow.Limits
public import CollatzTwoWindow.TradeoffCertData

import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuous Saddle Sharpness and σ-Trade-Off (Proposition 6)

Pure-kernel formalization of Proposition 6 (`prop:saddle`) with ZERO `sorry`,
ZERO `native_decide`, and ZERO external hypotheses:

1. **High-precision `atanh` enclosures (`real_log_two_13d`, `real_log_three_13d`,
   `log3_two_11d`, `lagarias_entropy_10d`):**
   - `Real.log 2 ∈ (6931471805599 / 10^13, 6931471805600 / 10^13)`
   - `Real.log 3 ∈ (10986122886681 / 10^13, 10986122886682 / 10^13)`
   - `p = Real.log 2 / Real.log 3 ∈ (63092975357 / 10^11, 63092975358 / 10^11)`
   - `binEntropy p ∈ (9499555271 / 10^10, 9499555273 / 10^10)`
2. **Continuous two-window slice exponents and pure-algebraic global optimality:**
   - Generalized `sliceDirect`, `sliceNear`, `sliceFar`, `sliceMenu` and their
     Gibbs-optimal continuous values `contDirect`, `contNearMenu`, `contFarMenu`.
   - `sliceDirect_ge_contDirect`, `sliceNear_mono_xi`, `sliceNear_strictMono_xi`,
     `sliceFar_anti_xi`, `contNearMenu_strictMono`, `contFarMenu_anti`,
     `sliceColl_ge_min_cont`, and `exists_unique_crossing_saddle` (via
     `intermediate_value_Ioo` and Gibbs' inequality, with zero derivatives).
3. **Pure-kernel 512-grid BSP verification for `σ ∈ {10⁻³, 5·10⁻³, 10⁻²}`:**
   - Generic `checkTradeoffBSP` and `checkTradeoffBSP_sound` reusing `logTable512`.
   - `tradeoffBSP_1e3_ok` (`< 0.9452`), `tradeoffBSP_5e3_ok` (`< 0.9463`),
     `tradeoffBSP_1e2_ok` (`< 0.9476`), closing the pure-kernel BSP certification
     across all five slack levels `σ ∈ {10⁻⁷, 10⁻⁴, 10⁻³, 5·10⁻³, 10⁻²}`.
4. **Main Theorems (`prop_saddle_sharpness`, `prop_saddle_tradeoff`):**
   - `prop_saddle_sharpness` (Proposition 6(a)): proves both the exact continuous
     crossing `V_coll ∈ (944756372 / 10^9, 944756373 / 10^9)` with global optimality
     over all valid tilts at `(0.01030, 0.00806)` (`gap < 3.63 × 10⁻⁶ < 4.5 × 10⁻⁶`
     below `0.94476`, and `contDirect > 0.94475578`), and the simultaneous 2D minimax
     lower bound `min(U, V_coll) > 94475618 / 10^8` at `(0.010300, 0.008046)`.
   - `prop_saddle_tradeoff` (Proposition 6(b)): proves all five Evertse–Ferretti (2013)
     Theorem 3.1 line-count caps (`< 10^58, < 10^43, < 10^38, < 10^34, < 10^32 < 3·10^32`),
     the `> 10^10×` reduction ratio (`ef2013Cap 20000 / ef2013Cap 200 > 2·10^10 > 10^10`),
     the `4Q` height-exponent collapse (`80000 → 800`), all five 2D uniform BSP covers
     (`0.94476, 0.9449, 0.9452, 0.9463, 0.9476`), all five matching 2D minimax ridge
     peaks (`> 0.94475618, 0.944783, 0.945038, 0.946162, 0.947532`), and the exact
     single-slice bound `< 94667843 / 10^8` at `(0.00660, 0.00400)` (`σ = 10⁻²`,
     saving `> 0.003277 > 5.6 × 10^7 ×` Nashida's saving).
-/

@[expose] public section

namespace CollatzTwoWindow

/-! ## 1. High-Precision `atanh7` Logarithm Enclosures -/

/-- Exact `atanh7` strict lower bound for `Real.log (a / b)` from a `Nat` check. -/
theorem atanh7_log_gt_of_nat {a b num den : ℕ} (hb : 0 < b) (hba : b ≤ a) (hden : 0 < den)
    (hnat : num * atanh7Den (a + b) < atanh7LowerNum (a - b) (a + b) * den) :
    (num : ℝ) / (den : ℝ) < Real.log ((a : ℝ) / (b : ℝ)) := by
  have hlo := (atanh7_real_bounds hb hba).1
  have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hatanh_pos : (0 : ℝ) < (atanh7Den (a + b) : ℝ) := by
    unfold atanh7Den
    have : 0 < a + b := by omega
    positivity
  have hlt : (num : ℝ) / (den : ℝ) <
      (atanh7LowerNum (a - b) (a + b) : ℝ) / (atanh7Den (a + b) : ℝ) := by
    rw [div_lt_div_iff₀ hden_pos hatanh_pos]
    exact_mod_cast hnat
  exact lt_of_lt_of_le hlt hlo

/-- Exact `atanh7` strict upper bound for `Real.log (a / b)` from a `Nat` check. -/
theorem atanh7_log_lt_of_nat {a b num den : ℕ} (hb : 0 < b) (hba : b ≤ a) (hden : 0 < den)
    (hnat : atanh7UpperNum (a - b) (a + b) * den < num * atanh7UpperDen (a - b) (a + b)) :
    Real.log ((a : ℝ) / (b : ℝ)) < (num : ℝ) / (den : ℝ) := by
  have hhi := (atanh7_real_bounds hb hba).2
  have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hatanh_pos : (0 : ℝ) < (atanh7UpperDen (a - b) (a + b) : ℝ) := by
    unfold atanh7UpperDen
    have h1 : 0 < a + b := by omega
    have h2 : (a - b) * (a - b) < (a + b) * (a + b) := Nat.mul_lt_mul'' (by omega) (by omega)
    have h3 : 0 < (a + b) * (a + b) - (a - b) * (a - b) := Nat.sub_pos_of_lt h2
    positivity
  have hlt : (atanh7UpperNum (a - b) (a + b) : ℝ) / (atanh7UpperDen (a - b) (a + b) : ℝ) <
      (num : ℝ) / (den : ℝ) := by
    rw [div_lt_div_iff₀ hatanh_pos hden_pos]
    exact_mod_cast hnat
  exact lt_of_le_of_lt hhi hlt

/-- 13-digit pure-kernel enclosure for `Real.log 2`. -/
theorem real_log_two_13d :
    (6931471805599 : ℝ) / 10 ^ 13 < Real.log 2 ∧
    Real.log 2 < (6931471805600 : ℝ) / 10 ^ 13 := by
  have h54_lo := atanh7_log_gt_of_nat (a := 5) (b := 4)
    (num := 223143551314209) (den := 10 ^ 15) (by decide) (by decide) (by decide) (by decide +kernel)
  have h54_hi := atanh7_log_lt_of_nat (a := 5) (b := 4)
    (num := 223143551314210) (den := 10 ^ 15) (by decide) (by decide) (by decide) (by decide +kernel)
  have h128_lo := atanh7_log_gt_of_nat (a := 128) (b := 125)
    (num := 23716526617316) (den := 10 ^ 15) (by decide) (by decide) (by decide) (by decide +kernel)
  have h128_hi := atanh7_log_lt_of_nat (a := 128) (b := 125)
    (num := 23716526617317) (den := 10 ^ 15) (by decide) (by decide) (by decide) (by decide +kernel)
  have hid : Real.log 2 = 3 * Real.log ((5 : ℝ) / 4) + Real.log ((128 : ℝ) / 125) := by
    have hmul : (2 : ℝ) = ((5 : ℝ) / 4) ^ 3 * ((128 : ℝ) / 125) := by norm_num
    conv_lhs => rw [hmul]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  push_cast at h54_lo h54_hi h128_lo h128_hi
  rw [hid]
  constructor <;> linarith

/-- 13-digit pure-kernel enclosure for `Real.log 3`. -/
theorem real_log_three_13d :
    (10986122886681 : ℝ) / 10 ^ 13 < Real.log 3 ∧
    Real.log 3 < (10986122886682 : ℝ) / 10 ^ 13 := by
  have h54_lo := atanh7_log_gt_of_nat (a := 5) (b := 4)
    (num := 223143551314209) (den := 10 ^ 15) (by decide) (by decide) (by decide) (by decide +kernel)
  have h54_hi := atanh7_log_lt_of_nat (a := 5) (b := 4)
    (num := 223143551314210) (den := 10 ^ 15) (by decide) (by decide) (by decide) (by decide +kernel)
  have h128_lo := atanh7_log_gt_of_nat (a := 128) (b := 125)
    (num := 23716526617316) (den := 10 ^ 15) (by decide) (by decide) (by decide) (by decide +kernel)
  have h128_hi := atanh7_log_lt_of_nat (a := 128) (b := 125)
    (num := 23716526617317) (den := 10 ^ 15) (by decide) (by decide) (by decide) (by decide +kernel)
  have h65_lo := atanh7_log_gt_of_nat (a := 6) (b := 5)
    (num := 182321556793954) (den := 10 ^ 15) (by decide) (by decide) (by decide) (by decide +kernel)
  have h65_hi := atanh7_log_lt_of_nat (a := 6) (b := 5)
    (num := 182321556793955) (den := 10 ^ 15) (by decide) (by decide) (by decide) (by decide +kernel)
  have hid : Real.log 3 =
      4 * Real.log ((5 : ℝ) / 4) + Real.log ((128 : ℝ) / 125) + Real.log ((6 : ℝ) / 5) := by
    have hmul : (3 : ℝ) = (((5 : ℝ) / 4) ^ 4 * ((128 : ℝ) / 125)) * ((6 : ℝ) / 5) := by norm_num
    conv_lhs => rw [hmul]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  push_cast at h54_lo h54_hi h128_lo h128_hi h65_lo h65_hi
  rw [hid]
  constructor <;> linarith

/-- 11-digit pure-kernel enclosure for `log_3 2 = Real.log 2 / Real.log 3`. -/
theorem log3_two_11d :
    (63092975357 : ℝ) / 10 ^ 11 < Real.log 2 / Real.log 3 ∧
    Real.log 2 / Real.log 3 < (63092975358 : ℝ) / 10 ^ 11 := by
  have h2 := real_log_two_13d
  have h3 := real_log_three_13d
  have h3pos : 0 < Real.log 3 := by linarith
  constructor
  · rw [div_lt_div_iff₀ (by positivity) h3pos]
    nlinarith
  · rw [div_lt_div_iff₀ h3pos (by positivity)]
    nlinarith

/-- 13-digit-`ln 2` `atanh7` enclosure for `-Real.logb 2 (k / d)`. -/
theorem neg_logb2_nat_bounds_13 {k d sh : ℕ} (hk : 0 < k) (hred : k * 2 ^ sh ≤ d) :
    let a := d
    let b := k * 2 ^ sh
    (sh : ℝ) + ((atanh7LowerNum (a - b) (a + b) : ℝ) / (atanh7Den (a + b) : ℝ)) /
        ((6931471805600 : ℝ) / 10 ^ 13) ≤ -Real.logb 2 ((k : ℝ) / (d : ℝ)) ∧
    -Real.logb 2 ((k : ℝ) / (d : ℝ)) ≤
      (sh : ℝ) + ((atanh7UpperNum (a - b) (a + b) : ℝ) / (atanh7UpperDen (a - b) (a + b) : ℝ)) /
        ((6931471805599 : ℝ) / 10 ^ 13) := by
  intro a b
  have hb_pos : 0 < b := Nat.mul_pos hk (by positivity)
  have hd_pos : 0 < d := lt_of_lt_of_le hb_pos hred
  have hab_pos : (0 : ℝ) < (a : ℝ) / (b : ℝ) := by positivity
  have hab_ge1 : (1 : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
    rw [one_le_div (Nat.cast_pos.mpr hb_pos)]; exact_mod_cast hred
  have hinv : ((k : ℝ) / (d : ℝ))⁻¹ = (2 : ℝ) ^ sh * ((a : ℝ) / (b : ℝ)) := by
    dsimp [a, b]; push_cast; field_simp [(Nat.cast_pos.mpr hk).ne', (Nat.cast_pos.mpr hd_pos).ne']
  have hneg : -Real.logb 2 ((k : ℝ) / (d : ℝ)) = (sh : ℝ) + Real.log ((a : ℝ) / (b : ℝ)) / Real.log 2 := by
    unfold Real.logb
    rw [← neg_div, ← Real.log_inv, hinv, Real.log_mul (by positivity) hab_pos.ne',
      Real.log_pow, add_div]
    have hlog2ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    rw [mul_div_cancel_right₀ _ hlog2ne]
  rw [hneg]
  have hatanh := atanh7_real_bounds hb_pos hred
  have hlog2 := real_log_two_13d
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogv_nonneg : 0 ≤ Real.log ((a : ℝ) / (b : ℝ)) := Real.log_nonneg hab_ge1
  constructor
  · have h1 : ((atanh7LowerNum (a - b) (a + b) : ℝ) / (atanh7Den (a + b) : ℝ)) /
        ((6931471805600 : ℝ) / 10 ^ 13) ≤ Real.log ((a : ℝ) / (b : ℝ)) / Real.log 2 := by
      calc _ ≤ Real.log ((a : ℝ) / (b : ℝ)) / ((6931471805600 : ℝ) / 10 ^ 13) :=
            div_le_div_of_nonneg_right hatanh.1 (by norm_num)
        _ ≤ Real.log ((a : ℝ) / (b : ℝ)) / Real.log 2 :=
            div_le_div_of_nonneg_left hlogv_nonneg hlog2_pos hlog2.2.le
    linarith
  · have h2 : Real.log ((a : ℝ) / (b : ℝ)) / Real.log 2 ≤
        ((atanh7UpperNum (a - b) (a + b) : ℝ) / (atanh7UpperDen (a - b) (a + b) : ℝ)) /
        ((6931471805599 : ℝ) / 10 ^ 13) := by
      calc _ ≤ ((atanh7UpperNum (a - b) (a + b) : ℝ) / (atanh7UpperDen (a - b) (a + b) : ℝ)) /
              Real.log 2 := div_le_div_of_nonneg_right hatanh.2 hlog2_pos.le
        _ ≤ _ := div_le_div_of_nonneg_left (hlogv_nonneg.trans hatanh.2) (by norm_num) hlog2.1.le
    linarith

/-- Cleared-denominator `Nat` lower bound on `-Real.logb 2 (k / d)` using 13-digit `ln 2`. -/
theorem neg_logb2_ge_of_nat_13 {k d sh loNum scale : ℕ}
    (hk : 0 < k) (hred : k * 2 ^ sh ≤ d) (hscale : 0 < scale) (hsh : sh * scale ≤ loNum)
    (hnat : (loNum - sh * scale) * atanh7Den (d + k * 2 ^ sh) * 6931471805600 ≤
      atanh7LowerNum (d - k * 2 ^ sh) (d + k * 2 ^ sh) * (scale * 10 ^ 13)) :
    (loNum : ℝ) / (scale : ℝ) ≤ -Real.logb 2 ((k : ℝ) / (d : ℝ)) := by
  have hb := (neg_logb2_nat_bounds_13 hk hred).1
  have hsc_pos : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr hscale
  have hden_pos : (0 : ℝ) < (atanh7Den (d + k * 2 ^ sh) : ℝ) := by
    unfold atanh7Den
    have : 0 < d + k * 2 ^ sh := by have := Nat.mul_pos hk (by positivity : 0 < 2 ^ sh); omega
    positivity
  have hsub_cast : ((loNum - sh * scale : ℕ) : ℝ) = (loNum : ℝ) - (sh : ℝ) * (scale : ℝ) := by
    rw [Nat.cast_sub hsh]; push_cast; rfl
  have hnat_r : ((loNum : ℝ) - (sh : ℝ) * (scale : ℝ)) * (atanh7Den (d + k * 2 ^ sh) : ℝ) *
      6931471805600 ≤ (atanh7LowerNum (d - k * 2 ^ sh) (d + k * 2 ^ sh) : ℝ) *
      ((scale : ℝ) * 10 ^ 13) := by
    rw [← hsub_cast]; exact_mod_cast hnat
  have hdiv : (loNum : ℝ) / (scale : ℝ) - (sh : ℝ) ≤
      ((atanh7LowerNum (d - k * 2 ^ sh) (d + k * 2 ^ sh) : ℝ) / (atanh7Den (d + k * 2 ^ sh) : ℝ)) /
        ((6931471805600 : ℝ) / 10 ^ 13) := by
    have h1 : (loNum : ℝ) / (scale : ℝ) - (sh : ℝ) =
        ((loNum : ℝ) - (sh : ℝ) * (scale : ℝ)) / (scale : ℝ) := by field_simp [hsc_pos.ne']
    have h2 : ((atanh7LowerNum (d - k * 2 ^ sh) (d + k * 2 ^ sh) : ℝ) /
        (atanh7Den (d + k * 2 ^ sh) : ℝ)) / ((6931471805600 : ℝ) / 10 ^ 13) =
        ((atanh7LowerNum (d - k * 2 ^ sh) (d + k * 2 ^ sh) : ℝ) * 10 ^ 13) /
        ((atanh7Den (d + k * 2 ^ sh) : ℝ) * 6931471805600) := by field_simp [hden_pos.ne']
    rw [h1, h2, div_le_div_iff₀ hsc_pos (by positivity)]
    linarith
  linarith

/-- Cleared-denominator `Nat` upper bound on `-Real.logb 2 (k / d)` using 13-digit `ln 2`. -/
theorem neg_logb2_le_of_nat_13 {k d sh hiNum scale : ℕ}
    (hk : 0 < k) (hred : k * 2 ^ sh ≤ d) (hscale : 0 < scale) (hsh : sh * scale ≤ hiNum)
    (hnat : atanh7UpperNum (d - k * 2 ^ sh) (d + k * 2 ^ sh) * (scale * 10 ^ 13) ≤
      (hiNum - sh * scale) * atanh7UpperDen (d - k * 2 ^ sh) (d + k * 2 ^ sh) * 6931471805599) :
    -Real.logb 2 ((k : ℝ) / (d : ℝ)) ≤ (hiNum : ℝ) / (scale : ℝ) := by
  have hb := (neg_logb2_nat_bounds_13 hk hred).2
  have hsc_pos : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr hscale
  have hb_pos : 0 < k * 2 ^ sh := Nat.mul_pos hk (by positivity)
  have hden_pos : (0 : ℝ) < (atanh7UpperDen (d - k * 2 ^ sh) (d + k * 2 ^ sh) : ℝ) := by
    unfold atanh7UpperDen
    have h1 : 0 < d + k * 2 ^ sh := by omega
    have h2 : (d - k * 2 ^ sh) * (d - k * 2 ^ sh) < (d + k * 2 ^ sh) * (d + k * 2 ^ sh) :=
      Nat.mul_lt_mul'' (by omega) (by omega)
    have h3 : 0 < (d + k * 2 ^ sh) * (d + k * 2 ^ sh) - (d - k * 2 ^ sh) * (d - k * 2 ^ sh) :=
      Nat.sub_pos_of_lt h2
    positivity
  have hsub_cast : ((hiNum - sh * scale : ℕ) : ℝ) = (hiNum : ℝ) - (sh : ℝ) * (scale : ℝ) := by
    rw [Nat.cast_sub hsh]; push_cast; rfl
  have hnat_r : (atanh7UpperNum (d - k * 2 ^ sh) (d + k * 2 ^ sh) : ℝ) * ((scale : ℝ) * 10 ^ 13) ≤
      ((hiNum : ℝ) - (sh : ℝ) * (scale : ℝ)) *
        (atanh7UpperDen (d - k * 2 ^ sh) (d + k * 2 ^ sh) : ℝ) * 6931471805599 := by
    rw [← hsub_cast]; exact_mod_cast hnat
  have hdiv : ((atanh7UpperNum (d - k * 2 ^ sh) (d + k * 2 ^ sh) : ℝ) /
        (atanh7UpperDen (d - k * 2 ^ sh) (d + k * 2 ^ sh) : ℝ)) / ((6931471805599 : ℝ) / 10 ^ 13) ≤
      (hiNum : ℝ) / (scale : ℝ) - (sh : ℝ) := by
    have h1 : (hiNum : ℝ) / (scale : ℝ) - (sh : ℝ) =
        ((hiNum : ℝ) - (sh : ℝ) * (scale : ℝ)) / (scale : ℝ) := by field_simp [hsc_pos.ne']
    have h2 : ((atanh7UpperNum (d - k * 2 ^ sh) (d + k * 2 ^ sh) : ℝ) /
        (atanh7UpperDen (d - k * 2 ^ sh) (d + k * 2 ^ sh) : ℝ)) / ((6931471805599 : ℝ) / 10 ^ 13) =
        ((atanh7UpperNum (d - k * 2 ^ sh) (d + k * 2 ^ sh) : ℝ) * 10 ^ 13) /
        ((atanh7UpperDen (d - k * 2 ^ sh) (d + k * 2 ^ sh) : ℝ) * 6931471805599) := by
      field_simp [hden_pos.ne']
    rw [h1, h2, div_le_div_iff₀ (by positivity) hsc_pos]
    linarith
  linarith

/-- Reusable lower bound on `binEntropy z` from rational enclosure `k_lo / D ≤ z ≤ k_hi / D`. -/
private lemma binEntropy_ge_of_nat_cert {z : ℝ} {k_lo k_hi D lo1 lo2 scale : ℕ}
    (hk_lo : 0 < k_lo) (hkh : k_hi < D)
    (hz_lo : (k_lo : ℝ) / (D : ℝ) ≤ z) (hz_hi : z ≤ (k_hi : ℝ) / (D : ℝ))
    (h1 : (lo1 : ℝ) / (scale : ℝ) ≤ -Real.logb 2 ((k_hi : ℝ) / (D : ℝ)))
    (h2 : (lo2 : ℝ) / (scale : ℝ) ≤ -Real.logb 2 (((D - k_lo : ℕ) : ℝ) / (D : ℝ))) :
    ((k_lo : ℝ) / (D : ℝ)) * ((lo1 : ℝ) / (scale : ℝ)) +
      (((D - k_hi : ℕ) : ℝ) / (D : ℝ)) * ((lo2 : ℝ) / (scale : ℝ)) ≤ binEntropy z := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz_pos : 0 < z := lt_of_lt_of_le (by positivity) hz_lo
  have h1z_lo : ((D - k_hi : ℕ) : ℝ) / (D : ℝ) ≤ 1 - z := by
    rw [Nat.cast_sub hkh.le, sub_div, div_self hD_pos.ne']; linarith
  have h1z_hi : 1 - z ≤ ((D - k_lo : ℕ) : ℝ) / (D : ℝ) := by
    have hklo_le : k_lo ≤ D := by
      have : (k_lo : ℝ) / (D : ℝ) ≤ (k_hi : ℝ) / (D : ℝ) := hz_lo.trans hz_hi
      have : (k_lo : ℝ) ≤ (k_hi : ℝ) := (div_le_div_iff_of_pos_right hD_pos).mp this
      have : k_lo ≤ k_hi := by exact_mod_cast this
      omega
    rw [Nat.cast_sub hklo_le, sub_div, div_self hD_pos.ne']; linarith
  have h1z_pos : 0 < 1 - z := lt_of_lt_of_le (div_pos (by exact_mod_cast Nat.sub_pos_of_lt hkh) hD_pos) h1z_lo
  have hlog1 : (lo1 : ℝ) / (scale : ℝ) ≤ -Real.logb 2 z := by
    have hm : Real.logb 2 z ≤ Real.logb 2 ((k_hi : ℝ) / (D : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) hz_pos hz_hi
    linarith
  have hlog2 : (lo2 : ℝ) / (scale : ℝ) ≤ -Real.logb 2 (1 - z) := by
    have hm : Real.logb 2 (1 - z) ≤ Real.logb 2 (((D - k_lo : ℕ) : ℝ) / (D : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) h1z_pos h1z_hi
    linarith
  unfold binEntropy crossEntropy
  have hm1 := mul_le_mul hz_lo hlog1 (by positivity) hz_pos.le
  have hm2 := mul_le_mul h1z_lo hlog2 (by positivity) h1z_pos.le
  linarith

/-- Reusable upper bound on `binEntropy z` from rational enclosure `k_lo / D ≤ z ≤ k_hi / D`. -/
private lemma binEntropy_le_of_nat_cert {z : ℝ} {k_lo k_hi D hi1 hi2 scale : ℕ}
    (hk_lo : 0 < k_lo) (hkh : k_hi < D)
    (hz_lo : (k_lo : ℝ) / (D : ℝ) ≤ z) (hz_hi : z ≤ (k_hi : ℝ) / (D : ℝ))
    (h1 : -Real.logb 2 ((k_lo : ℝ) / (D : ℝ)) ≤ (hi1 : ℝ) / (scale : ℝ))
    (h2 : -Real.logb 2 (((D - k_hi : ℕ) : ℝ) / (D : ℝ)) ≤ (hi2 : ℝ) / (scale : ℝ)) :
    binEntropy z ≤ ((k_hi : ℝ) / (D : ℝ)) * ((hi1 : ℝ) / (scale : ℝ)) +
      (((D - k_lo : ℕ) : ℝ) / (D : ℝ)) * ((hi2 : ℝ) / (scale : ℝ)) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hklo_le : k_lo ≤ D := by
    have : (k_lo : ℝ) ≤ (k_hi : ℝ) := (div_le_div_iff_of_pos_right hD_pos).mp (hz_lo.trans hz_hi)
    have : k_lo ≤ k_hi := by exact_mod_cast this
    omega
  have hz_pos : 0 < z := lt_of_lt_of_le (by positivity) hz_lo
  have h1z_lo : ((D - k_hi : ℕ) : ℝ) / (D : ℝ) ≤ 1 - z := by
    rw [Nat.cast_sub hkh.le, sub_div, div_self hD_pos.ne']; linarith
  have h1z_hi : 1 - z ≤ ((D - k_lo : ℕ) : ℝ) / (D : ℝ) := by
    rw [Nat.cast_sub hklo_le, sub_div, div_self hD_pos.ne']; linarith
  have h1z_pos : 0 < 1 - z := lt_of_lt_of_le (div_pos (by exact_mod_cast Nat.sub_pos_of_lt hkh) hD_pos) h1z_lo
  have hz_lt1 : z < 1 := by linarith
  have hlog1 : -Real.logb 2 z ≤ (hi1 : ℝ) / (scale : ℝ) := by
    have hm : Real.logb 2 ((k_lo : ℝ) / (D : ℝ)) ≤ Real.logb 2 z :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hz_lo
    linarith
  have hlog2 : -Real.logb 2 (1 - z) ≤ (hi2 : ℝ) / (scale : ℝ) := by
    have hm : Real.logb 2 (((D - k_hi : ℕ) : ℝ) / (D : ℝ)) ≤ Real.logb 2 (1 - z) :=
      Real.logb_le_logb_of_le (by norm_num)
        (div_pos (by exact_mod_cast Nat.sub_pos_of_lt hkh) hD_pos) h1z_lo
    linarith
  have hnl1_nn : 0 ≤ -Real.logb 2 z :=
    neg_nonneg.mpr (Real.logb_nonpos (by norm_num) hz_pos.le hz_lt1.le)
  have hnl2_nn : 0 ≤ -Real.logb 2 (1 - z) :=
    neg_nonneg.mpr (Real.logb_nonpos (by norm_num) h1z_pos.le (by linarith))
  unfold binEntropy crossEntropy
  have hm1 := mul_le_mul hz_hi hlog1 hnl1_nn (by positivity)
  have hm2 := mul_le_mul h1z_hi hlog2 hnl2_nn (by positivity)
  linarith

/-- 10-digit pure-kernel enclosure for Lagarias's binary entropy `H₂(log₃ 2)`. -/
theorem lagarias_entropy_10d :
    (9499555271 : ℝ) / 10 ^ 10 < binEntropy (Real.log 2 / Real.log 3) ∧
    binEntropy (Real.log 2 / Real.log 3) < (9499555273 : ℝ) / 10 ^ 10 := by
  have hp := log3_two_11d
  have hlo1 := neg_logb2_ge_of_nat_13 (k := 63092975358) (d := 10 ^ 11) (sh := 0)
    (loNum := 66444870739) (scale := 10 ^ 11)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hhi1 := neg_logb2_le_of_nat_13 (k := 63092975357) (d := 10 ^ 11) (sh := 0)
    (hiNum := 66444870746) (scale := 10 ^ 11)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hlo2 := neg_logb2_ge_of_nat_13 (k := 10 ^ 11 - 63092975357) (d := 10 ^ 11) (sh := 1)
    (loNum := 143803265927) (scale := 10 ^ 11)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hhi2 := neg_logb2_le_of_nat_13 (k := 10 ^ 11 - 63092975358) (d := 10 ^ 11) (sh := 1)
    (hiNum := 143803265932) (scale := 10 ^ 11)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hge := binEntropy_ge_of_nat_cert (z := Real.log 2 / Real.log 3)
    (k_lo := 63092975357) (k_hi := 63092975358) (D := 10 ^ 11)
    (lo1 := 66444870739) (lo2 := 143803265927) (scale := 10 ^ 11)
    (by decide) (by decide) (by push_cast; linarith [hp.1]) (by push_cast; linarith [hp.2]) hlo1 hlo2
  have hle := binEntropy_le_of_nat_cert (z := Real.log 2 / Real.log 3)
    (k_lo := 63092975357) (k_hi := 63092975358) (D := 10 ^ 11)
    (hi1 := 66444870746) (hi2 := 143803265932) (scale := 10 ^ 11)
    (by decide) (by decide) (by push_cast; linarith [hp.1]) (by push_cast; linarith [hp.2]) hhi1 hhi2
  norm_num at hge hle
  constructor <;> linarith

/-! ## 2. Generalized Two-Window Slice Exponents and Pure-Algebraic Global Optimality -/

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

/-- Scaled Gibbs' inequality: `a * H₂(j / a) ≤ B(a, j; z)` for `0 < j < a` and `z ∈ (0, 1)`. -/
theorem scaled_binEntropy_le_crossEntropy {a j z : ℝ} (ha : 0 < a) (hj0 : 0 < j) (hja : j < a)
    (hz0 : 0 < z) (hz1 : z < 1) :
    a * binEntropy (j / a) ≤ crossEntropy a j z := by
  have hp0 : 0 < j / a := div_pos hj0 ha
  have hp1 : j / a < 1 := (div_lt_one ha).mpr hja
  have hgibbs := binEntropy_le_crossEntropy hp0 hp1 hz0 hz1
  have hmul := mul_le_mul_of_nonneg_left hgibbs ha.le
  have heq : a * crossEntropy 1 (j / a) z = crossEntropy a j z := by
    unfold crossEntropy
    have h1 : a * (j / a) = j := mul_div_cancel₀ j ha.ne'
    have h2 : a * (1 - j / a) = a - j := by rw [mul_sub, mul_one, h1]
    calc a * (j / a * -Real.logb 2 z + (1 - j / a) * -Real.logb 2 (1 - z))
        = (a * (j / a)) * -Real.logb 2 z + (a * (1 - j / a)) * -Real.logb 2 (1 - z) := by ring
      _ = j * -Real.logb 2 z + (a - j) * -Real.logb 2 (1 - z) := by rw [h1, h2]
  rwa [heq] at hmul

/-- Equality case of scaled Gibbs' inequality at the natural tilt `z = j / a`. -/
theorem crossEntropy_nat_tilt {a j : ℝ} (ha : 0 < a) :
    crossEntropy a j (j / a) = a * binEntropy (j / a) := by
  unfold binEntropy crossEntropy
  have h1 : a * (j / a) = j := mul_div_cancel₀ j ha.ne'
  have h2 : a * (1 - j / a) = a - j := by rw [mul_sub, mul_one, h1]
  calc j * -Real.logb 2 (j / a) + (a - j) * -Real.logb 2 (1 - j / a)
      = (a * (j / a)) * -Real.logb 2 (j / a) + (a * (1 - j / a)) * -Real.logb 2 (1 - j / a) := by
        rw [h1, h2]
    _ = a * (j / a * -Real.logb 2 (j / a) + (1 - j / a) * -Real.logb 2 (1 - j / a)) := by ring

/-- Exact monotonicity of `sliceNear` in `ξ` whenever `w₁, w₀ > 0` and `w₁ + w₀ ≤ 1`. -/
theorem sliceNear_mono_xi {σ δ d_r p x y w₁ w₀ ξ₁ ξ₂ : ℝ}
    (hl : 0 < sliceLen σ δ)
    (hw1 : 0 < w₁) (hw1' : w₁ < 1) (hw0 : 0 < w₀) (hw0' : w₀ < 1) (hsum : w₁ + w₀ ≤ 1)
    (hξ : ξ₁ ≤ ξ₂) :
    sliceNear σ δ d_r p x y ξ₁ w₁ w₀ ≤ sliceNear σ δ d_r p x y ξ₂ w₁ w₀ := by
  have h1w1 : 0 < 1 - w₁ := sub_pos.mpr hw1'
  have h1w0 : 0 < 1 - w₀ := sub_pos.mpr hw0'
  have hratio : 1 ≤ ((1 - w₁) * (1 - w₀)) / (w₁ * w₀) := by
    rw [one_le_div (mul_pos hw1 hw0)]
    nlinarith
  have hlog_nn : 0 ≤ Real.logb 2 (((1 - w₁) * (1 - w₀)) / (w₁ * w₀)) :=
    Real.logb_nonneg (by norm_num) hratio
  have hlog_split : Real.logb 2 (((1 - w₁) * (1 - w₀)) / (w₁ * w₀)) =
      Real.logb 2 (1 - w₁) + Real.logb 2 (1 - w₀) - Real.logb 2 w₁ - Real.logb 2 w₀ := by
    rw [Real.logb_div (mul_ne_zero h1w1.ne' h1w0.ne') (mul_ne_zero hw1.ne' hw0.ne'),
      Real.logb_mul h1w1.ne' h1w0.ne', Real.logb_mul hw1.ne' hw0.ne']
    ring
  have hdiff : sliceNear σ δ d_r p x y ξ₂ w₁ w₀ - sliceNear σ δ d_r p x y ξ₁ w₁ w₀ =
      ((ξ₂ - ξ₁) * sliceLen σ δ / 2) *
        Real.logb 2 (((1 - w₁) * (1 - w₀)) / (w₁ * w₀)) := by
    rw [hlog_split]
    unfold sliceNear crossEntropy
    ring
  have hnn : 0 ≤ ((ξ₂ - ξ₁) * sliceLen σ δ / 2) *
      Real.logb 2 (((1 - w₁) * (1 - w₀)) / (w₁ * w₀)) := by
    exact mul_nonneg (by nlinarith) hlog_nn
  linarith

/-- Strict monotonicity of `sliceNear` in `ξ` whenever `w₁, w₀ > 0` and `w₁ + w₀ < 1`. -/
theorem sliceNear_strictMono_xi {σ δ d_r p x y w₁ w₀ ξ₁ ξ₂ : ℝ}
    (hl : 0 < sliceLen σ δ)
    (hw1 : 0 < w₁) (hw1' : w₁ < 1) (hw0 : 0 < w₀) (hw0' : w₀ < 1) (hsum : w₁ + w₀ < 1)
    (hξ : ξ₁ < ξ₂) :
    sliceNear σ δ d_r p x y ξ₁ w₁ w₀ < sliceNear σ δ d_r p x y ξ₂ w₁ w₀ := by
  have h1w1 : 0 < 1 - w₁ := sub_pos.mpr hw1'
  have h1w0 : 0 < 1 - w₀ := sub_pos.mpr hw0'
  have hratio : 1 < ((1 - w₁) * (1 - w₀)) / (w₁ * w₀) := by
    rw [one_lt_div (mul_pos hw1 hw0)]
    nlinarith
  have hlog_pos : 0 < Real.logb 2 (((1 - w₁) * (1 - w₀)) / (w₁ * w₀)) :=
    Real.logb_pos (by norm_num) hratio
  have hlog_split : Real.logb 2 (((1 - w₁) * (1 - w₀)) / (w₁ * w₀)) =
      Real.logb 2 (1 - w₁) + Real.logb 2 (1 - w₀) - Real.logb 2 w₁ - Real.logb 2 w₀ := by
    rw [Real.logb_div (mul_ne_zero h1w1.ne' h1w0.ne') (mul_ne_zero hw1.ne' hw0.ne'),
      Real.logb_mul h1w1.ne' h1w0.ne', Real.logb_mul hw1.ne' hw0.ne']
    ring
  have hdiff : sliceNear σ δ d_r p x y ξ₂ w₁ w₀ - sliceNear σ δ d_r p x y ξ₁ w₁ w₀ =
      ((ξ₂ - ξ₁) * sliceLen σ δ / 2) *
        Real.logb 2 (((1 - w₁) * (1 - w₀)) / (w₁ * w₀)) := by
    rw [hlog_split]
    unfold sliceNear crossEntropy
    ring
  have hpos : 0 < ((ξ₂ - ξ₁) * sliceLen σ δ / 2) *
      Real.logb 2 (((1 - w₁) * (1 - w₀)) / (w₁ * w₀)) :=
    mul_pos (by nlinarith) hlog_pos
  linarith

/-- Exact antitonicity of `sliceFar` in `ξ` for EVERY `q ∈ (0, 1)`. -/
theorem sliceFar_anti_xi {σ δ d_r p x q ξ₁ ξ₂ : ℝ}
    (hl : 0 < sliceLen σ δ) (hq0 : 0 < q) (hq1 : q < 1) (hξ : ξ₁ ≤ ξ₂) :
    sliceFar σ δ d_r p x ξ₂ q ≤ sliceFar σ δ d_r p x ξ₁ q := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h4q_le : 4 * q * (1 - q) ≤ 1 := by nlinarith [sq_nonneg (2 * q - 1)]
  have h4q_pos : 0 < 4 * q * (1 - q) := by positivity
  have hlog_np : Real.logb 2 (4 * q * (1 - q)) ≤ 0 :=
    Real.logb_nonpos (by norm_num) h4q_pos.le h4q_le
  have hlog_split : Real.logb 2 (4 * q * (1 - q)) =
      2 + Real.logb 2 q + Real.logb 2 (1 - q) := by
    have h4 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [Real.logb_mul (by positivity) h1q.ne', Real.logb_mul (by norm_num) hq0.ne', h4]
  have hdiff : sliceFar σ δ d_r p x ξ₂ q - sliceFar σ δ d_r p x ξ₁ q =
      ((ξ₂ - ξ₁) * sliceLen σ δ / 2) * Real.logb 2 (4 * q * (1 - q)) := by
    rw [hlog_split]
    unfold sliceFar crossEntropy
    ring
  have hnp : ((ξ₂ - ξ₁) * sliceLen σ δ / 2) * Real.logb 2 (4 * q * (1 - q)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by nlinarith) hlog_np
  linarith

/-- Gibbs optimality of `contDirect`: `contDirect ≤ sliceDirect` for all `x, y ∈ (0, 1)`. -/
theorem sliceDirect_ge_contDirect {σ δ d_r p x y : ℝ}
    (hrho : 0 < sliceRho σ δ) (hlen : 0 < sliceLen σ δ)
    (hA0 : 0 < slicePref σ δ d_r p) (hA1 : slicePref σ δ d_r p < sliceRho σ δ)
    (hJ0 : 0 < sliceSuf σ δ d_r p) (hJ1 : sliceSuf σ δ d_r p < sliceLen σ δ)
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    contDirect σ δ d_r p ≤ sliceDirect σ δ d_r p x y := by
  unfold contDirect sliceDirect
  exact add_le_add
    (scaled_binEntropy_le_crossEntropy hrho hA0 hA1 hx0 hx1)
    (scaled_binEntropy_le_crossEntropy hlen hJ0 hJ1 hy0 hy1)

/-- Gibbs optimality of `contMenu`: `contMenu ≤ sliceMenu` for all `z₂ ∈ (0, 1)`. -/
theorem sliceMenu_ge_contMenu {δ p z₂ : ℝ}
    (hM0 : 0 < p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)))
    (hM1 : p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)) < 508 / 1000)
    (hz0 : 0 < z₂) (hz1 : z₂ < 1) :
    contMenu δ p ≤ sliceMenu δ p z₂ :=
  scaled_binEntropy_le_crossEntropy (by norm_num) hM0 hM1 hz0 hz1

/-- Gibbs optimality of `contNearMenu` at fixed `ξ ∈ (0, 2y(1-y))`. -/
theorem sliceNear_add_menu_ge_contNearMenu {σ δ d_r p x y ξ w₁ w₀ z₂ : ℝ}
    (hrho : 0 < sliceRho σ δ) (hlen : 0 < sliceLen σ δ)
    (hA0 : 0 < slicePref σ δ d_r p) (hA1 : slicePref σ δ d_r p < sliceRho σ δ)
    (hJ0 : 0 < sliceSuf σ δ d_r p) (hJ1 : sliceSuf σ δ d_r p < sliceLen σ δ)
    (hM0 : 0 < p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)))
    (hM1 : p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)) < 508 / 1000)
    (hξ0 : 0 < ξ)
    (hξ1 : ξ < 2 * (sliceSuf σ δ d_r p / sliceLen σ δ) * (1 - sliceSuf σ δ d_r p / sliceLen σ δ))
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1)
    (hw10 : 0 < w₁) (hw11 : w₁ < 1) (hw00 : 0 < w₀) (hw01 : w₀ < 1)
    (hz0 : 0 < z₂) (hz1 : z₂ < 1) :
    contNearMenu σ δ d_r p ξ ≤ (sliceNear σ δ d_r p x y ξ w₁ w₀ + sliceMenu δ p z₂) / 2 := by
  set J := sliceSuf σ δ d_r p
  set L := sliceLen σ δ
  set y0 := J / L
  have hy0_pos : 0 < y0 := div_pos hJ0 hlen
  have hy0_lt1 : y0 < 1 := (div_lt_one hlen).mpr hJ1
  have hhalf_pos : 0 < ξ * L / 2 := by positivity
  have hhalf_lt_J : ξ * L / 2 < J := by
    have h1 : ξ < 2 * y0 := by nlinarith
    have h2 : ξ * L / 2 < y0 * L := by nlinarith
    rwa [show y0 * L = J from div_mul_cancel₀ J hlen.ne'] at h2
  have hhalf_lt_LJ : ξ * L / 2 < L - J := by
    have h1 : ξ < 2 * (1 - y0) := by nlinarith
    have h2 : ξ * L / 2 < (1 - y0) * L := by nlinarith
    have h3 : (1 - y0) * L = L - J := by
      dsimp [y0]; rw [sub_mul, one_mul, div_mul_cancel₀ J hlen.ne']
    rwa [h3] at h2
  have harg1 : (ξ * L / 2) / J = ξ / (2 * y0) := by
    dsimp [y0]; field_simp [hlen.ne', hJ0.ne']
  have harg2 : (ξ * L / 2) / (L - J) = ξ / (2 * (1 - y0)) := by
    dsimp [y0]
    have hLJ : L - J ≠ 0 := (sub_pos.mpr hJ1).ne'
    have h1y : 1 - J / L ≠ 0 := (sub_pos.mpr hy0_lt1).ne'
    field_simp [hlen.ne', hLJ, h1y]
  have hdir := sliceDirect_ge_contDirect hrho hlen hA0 hA1 hJ0 hJ1 hx0 hx1 hy0 hy1
  have hw1_ge := scaled_binEntropy_le_crossEntropy hJ0 hhalf_pos hhalf_lt_J hw10 hw11
  have hw0_ge := scaled_binEntropy_le_crossEntropy (sub_pos.mpr hJ1) hhalf_pos hhalf_lt_LJ hw00 hw01
  have hm_ge := sliceMenu_ge_contMenu hM0 hM1 hz0 hz1
  rw [harg1] at hw1_ge
  rw [harg2] at hw0_ge
  unfold contNearMenu sliceNear
  dsimp only
  linarith

/-- Gibbs optimality of `contFarMenu` at fixed `ξ ∈ (0, 2y(1-y))`. -/
theorem sliceFar_add_menu_ge_contFarMenu {σ δ d_r p x ξ q z₂ : ℝ}
    (hrho : 0 < sliceRho σ δ) (hlen : 0 < sliceLen σ δ)
    (hA0 : 0 < slicePref σ δ d_r p) (hA1 : slicePref σ δ d_r p < sliceRho σ δ)
    (hJ0 : 0 < sliceSuf σ δ d_r p) (hJ1 : sliceSuf σ δ d_r p < sliceLen σ δ)
    (hM0 : 0 < p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)))
    (hM1 : p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)) < 508 / 1000)
    (hξ0 : 0 < ξ)
    (hξ1 : ξ < 2 * (sliceSuf σ δ d_r p / sliceLen σ δ) * (1 - sliceSuf σ δ d_r p / sliceLen σ δ))
    (hx0 : 0 < x) (hx1 : x < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hz0 : 0 < z₂) (hz1 : z₂ < 1) :
    contFarMenu σ δ d_r p ξ ≤ (sliceFar σ δ d_r p x ξ q + sliceMenu δ p z₂) / 2 := by
  set J := sliceSuf σ δ d_r p
  set L := sliceLen σ δ
  set y0 := J / L
  have hy0_pos : 0 < y0 := div_pos hJ0 hlen
  have hy0_lt1 : y0 < 1 := (div_lt_one hlen).mpr hJ1
  have hξ_lt1 : ξ < 1 := by nlinarith [sq_nonneg (y0 - 1 / 2)]
  have h1ξ_pos : 0 < 1 - ξ := sub_pos.mpr hξ_lt1
  have hlen' : 0 < L - ξ * L := by nlinarith
  have hJ'_pos : 0 < J - ξ * L / 2 := by
    have h1 : ξ / 2 < y0 := by nlinarith
    have h2 : ξ * L / 2 < y0 * L := by nlinarith
    rw [show y0 * L = J from div_mul_cancel₀ J hlen.ne'] at h2
    linarith
  have hJ'_lt : J - ξ * L / 2 < L - ξ * L := by
    have h1 : ξ / 2 < 1 - y0 := by nlinarith
    have h2 : ξ * L / 2 < (1 - y0) * L := by nlinarith
    have h3 : (1 - y0) * L = L - J := by
      dsimp [y0]; rw [sub_mul, one_mul, div_mul_cancel₀ J hlen.ne']
    linarith
  have harg : (J - ξ * L / 2) / (L - ξ * L) = (y0 - ξ / 2) / (1 - ξ) := by
    dsimp [y0]; field_simp [hlen.ne', hlen'.ne', h1ξ_pos.ne']
  have hpref := scaled_binEntropy_le_crossEntropy hrho hA0 hA1 hx0 hx1
  have hq_ge := scaled_binEntropy_le_crossEntropy hlen' hJ'_pos hJ'_lt hq0 hq1
  have hm_ge := sliceMenu_ge_contMenu hM0 hM1 hz0 hz1
  rw [harg] at hq_ge
  have hfac : L - ξ * L = (1 - ξ) * L := by ring
  rw [hfac] at hq_ge
  unfold contFarMenu sliceFar
  dsimp only
  rw [hfac]
  linarith

/-- Attainment of `contNearMenu` and `contFarMenu` at the exact natural tilts for `ξ ∈ (0, 2y(1-y))`. -/
theorem cont_attained_at_natural_tilts {σ δ d_r p ξ : ℝ}
    (hrho : 0 < sliceRho σ δ) (hlen : 0 < sliceLen σ δ)
    (hA0 : 0 < slicePref σ δ d_r p) (hA1 : slicePref σ δ d_r p < sliceRho σ δ)
    (hJ0 : 0 < sliceSuf σ δ d_r p) (hJ1 : sliceSuf σ δ d_r p < sliceLen σ δ)
    (hM0 : 0 < p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)))
    (hM1 : p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)) < 508 / 1000)
    (hξ0 : 0 < ξ)
    (hξ1 : ξ < 2 * (sliceSuf σ δ d_r p / sliceLen σ δ) * (1 - sliceSuf σ δ d_r p / sliceLen σ δ)) :
    let x := slicePref σ δ d_r p / sliceRho σ δ
    let y := sliceSuf σ δ d_r p / sliceLen σ δ
    let w₁ := ξ / (2 * y)
    let w₀ := ξ / (2 * (1 - y))
    let q := (y - ξ / 2) / (1 - ξ)
    let z₂ := p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)) / (508 / 1000)
    0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ 0 < ξ ∧ ξ < 1 ∧
    0 < w₁ ∧ w₁ < 1 ∧ 0 < w₀ ∧ w₀ < 1 ∧ w₁ + w₀ < 1 ∧
    0 < q ∧ q < 1 ∧ 0 < z₂ ∧ z₂ < 1 ∧
    sliceDirect σ δ d_r p x y = contDirect σ δ d_r p ∧
    (sliceNear σ δ d_r p x y ξ w₁ w₀ + sliceMenu δ p z₂) / 2 = contNearMenu σ δ d_r p ξ ∧
    (sliceFar σ δ d_r p x ξ q + sliceMenu δ p z₂) / 2 = contFarMenu σ δ d_r p ξ := by
  intro x y w₁ w₀ q z₂
  set J := sliceSuf σ δ d_r p
  set L := sliceLen σ δ
  have hx0 : 0 < x := div_pos hA0 hrho
  have hx1 : x < 1 := (div_lt_one hrho).mpr hA1
  have hy0 : 0 < y := div_pos hJ0 hlen
  have hy1 : y < 1 := (div_lt_one hlen).mpr hJ1
  have h1y : 0 < 1 - y := sub_pos.mpr hy1
  have hξ_lt1 : ξ < 1 := by nlinarith [sq_nonneg (y - 1 / 2)]
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ_lt1
  have hw10 : 0 < w₁ := div_pos hξ0 (by linarith)
  have hw00 : 0 < w₀ := div_pos hξ0 (by linarith)
  have hwsum : w₁ + w₀ < 1 := by
    dsimp [w₁, w₀]
    have hsum_eq : ξ / (2 * y) + ξ / (2 * (1 - y)) = ξ / (2 * y * (1 - y)) := by
      field_simp [hy0.ne', h1y.ne']; ring
    rw [hsum_eq, div_lt_one (by positivity)]
    exact hξ1
  have hw11 : w₁ < 1 := by linarith
  have hw01 : w₀ < 1 := by linarith
  have hq0 : 0 < q := div_pos (by nlinarith) h1ξ
  have hq1 : q < 1 := (div_lt_one h1ξ).mpr (by nlinarith)
  have hz0 : 0 < z₂ := div_pos hM0 (by norm_num)
  have hz1 : z₂ < 1 := (div_lt_one (by norm_num)).mpr hM1
  have hdir : sliceDirect σ δ d_r p x y = contDirect σ δ d_r p := by
    unfold sliceDirect contDirect
    rw [crossEntropy_nat_tilt hrho, crossEntropy_nat_tilt hlen]
  have hmenu : sliceMenu δ p z₂ = contMenu δ p := by
    unfold sliceMenu contMenu
    exact crossEntropy_nat_tilt (by norm_num)
  have hnear : (sliceNear σ δ d_r p x y ξ w₁ w₀ + sliceMenu δ p z₂) / 2 =
      contNearMenu σ δ d_r p ξ := by
    unfold sliceNear contNearMenu
    dsimp only
    rw [hdir, hmenu]
    have hLne : sliceLen σ δ ≠ 0 := hlen.ne'
    have hJne : sliceSuf σ δ d_r p ≠ 0 := hJ0.ne'
    have hLJne : sliceLen σ δ - sliceSuf σ δ d_r p ≠ 0 := (sub_pos.mpr hJ1).ne'
    have h1yne : 1 - sliceSuf σ δ d_r p / sliceLen σ δ ≠ 0 := h1y.ne'
    have hw1_eq : w₁ = (ξ * L / 2) / J := by
      dsimp [w₁, y, J, L]; field_simp [hLne, hJne]
    have hw0_eq : w₀ = (ξ * L / 2) / (L - J) := by
      dsimp [w₀, y, J, L]; field_simp [hLne, hLJne, h1yne]
    have hc1 : crossEntropy J (ξ * L / 2) w₁ = J * binEntropy (ξ / (2 * y)) := by
      conv_lhs => rw [hw1_eq]
      rw [crossEntropy_nat_tilt hJ0, ← hw1_eq]
    have hc2 : crossEntropy (L - J) (ξ * L / 2) w₀ = (L - J) * binEntropy (ξ / (2 * (1 - y))) := by
      conv_lhs => rw [hw0_eq]
      rw [crossEntropy_nat_tilt (sub_pos.mpr hJ1), ← hw0_eq]
    rw [hc1, hc2]
  have hfar : (sliceFar σ δ d_r p x ξ q + sliceMenu δ p z₂) / 2 = contFarMenu σ δ d_r p ξ := by
    unfold sliceFar contFarMenu
    dsimp only
    rw [hmenu, crossEntropy_nat_tilt hrho]
    have hLne : sliceLen σ δ ≠ 0 := hlen.ne'
    have hLξne : sliceLen σ δ - ξ * sliceLen σ δ ≠ 0 := by
      have : L - ξ * L ≠ 0 := by nlinarith
      exact this
    have hq_eq : q = (J - ξ * L / 2) / (L - ξ * L) := by
      dsimp [q, y, J, L]; field_simp [hLne, h1ξ.ne', hLξne]
    have hc : crossEntropy (L - ξ * L) (J - ξ * L / 2) q =
        (1 - ξ) * L * binEntropy ((y - ξ / 2) / (1 - ξ)) := by
      conv_lhs => rw [hq_eq]
      rw [crossEntropy_nat_tilt (by nlinarith), ← hq_eq]
      dsimp [q]; ring
    rw [hc]
  exact ⟨hx0, hx1, hy0, hy1, hξ0, hξ_lt1, hw10, hw11, hw00, hw01, hwsum, hq0, hq1, hz0, hz1,
    hdir, hnear, hfar⟩

/-- Global minimax lower bound at ANY anchor `ξ₀ ∈ (0, 2y(1-y))`: for ALL valid trial tilts
`(x, y, ξ, w₁, w₀, q, z₂)`, `min(contNearMenu ξ₀, contFarMenu ξ₀) ≤ max((N+M)/2, (F+M)/2)`. -/
theorem sliceColl_ge_min_cont {σ δ d_r p ξ₀ x y ξ w₁ w₀ q z₂ : ℝ}
    (hrho : 0 < sliceRho σ δ) (hlen : 0 < sliceLen σ δ)
    (hA0 : 0 < slicePref σ δ d_r p) (hA1 : slicePref σ δ d_r p < sliceRho σ δ)
    (hJ0 : 0 < sliceSuf σ δ d_r p) (hJ1 : sliceSuf σ δ d_r p < sliceLen σ δ)
    (hM0 : 0 < p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)))
    (hM1 : p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)) < 508 / 1000)
    (hξ0 : 0 < ξ₀)
    (hξ1 : ξ₀ < 2 * (sliceSuf σ δ d_r p / sliceLen σ δ) * (1 - sliceSuf σ δ d_r p / sliceLen σ δ))
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1)
    (hw10 : 0 < w₁) (hw11 : w₁ < 1) (hw00 : 0 < w₀) (hw01 : w₀ < 1) (hwsum : w₁ + w₀ ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hz0 : 0 < z₂) (hz1 : z₂ < 1) :
    min (contNearMenu σ δ d_r p ξ₀) (contFarMenu σ δ d_r p ξ₀) ≤
      max ((sliceNear σ δ d_r p x y ξ w₁ w₀ + sliceMenu δ p z₂) / 2)
          ((sliceFar σ δ d_r p x ξ q + sliceMenu δ p z₂) / 2) := by
  rcases le_total ξ₀ ξ with hle | hge
  · have h1 := sliceNear_add_menu_ge_contNearMenu hrho hlen hA0 hA1 hJ0 hJ1 hM0 hM1
      hξ0 hξ1 hx0 hx1 hy0 hy1 hw10 hw11 hw00 hw01 hz0 hz1
    have h2 := sliceNear_mono_xi (σ := σ) (δ := δ) (d_r := d_r) (p := p) (x := x) (y := y)
      hlen hw10 hw11 hw00 hw01 hwsum hle
    exact (min_le_left _ _).trans ((h1.trans (by linarith)).trans (le_max_left _ _))
  · have h1 := sliceFar_add_menu_ge_contFarMenu hrho hlen hA0 hA1 hJ0 hJ1 hM0 hM1
      hξ0 hξ1 hx0 hx1 hq0 hq1 hz0 hz1
    have h2 := sliceFar_anti_xi (σ := σ) (δ := δ) (d_r := d_r) (p := p) (x := x)
      hlen hq0 hq1 hge
    exact (min_le_right _ _).trans ((h1.trans (by linarith)).trans (le_max_right _ _))

/-- `contNearMenu` is strictly increasing on `(0, 2y(1-y))`. -/
theorem contNearMenu_strictMono {σ δ d_r p ξ₁ ξ₂ : ℝ}
    (hrho : 0 < sliceRho σ δ) (hlen : 0 < sliceLen σ δ)
    (hA0 : 0 < slicePref σ δ d_r p) (hA1 : slicePref σ δ d_r p < sliceRho σ δ)
    (hJ0 : 0 < sliceSuf σ δ d_r p) (hJ1 : sliceSuf σ δ d_r p < sliceLen σ δ)
    (hM0 : 0 < p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)))
    (hM1 : p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)) < 508 / 1000)
    (hξ10 : 0 < ξ₁) (hξ12 : ξ₁ < ξ₂)
    (hξ21 : ξ₂ < 2 * (sliceSuf σ δ d_r p / sliceLen σ δ) * (1 - sliceSuf σ δ d_r p / sliceLen σ δ)) :
    contNearMenu σ δ d_r p ξ₁ < contNearMenu σ δ d_r p ξ₂ := by
  have hat := cont_attained_at_natural_tilts hrho hlen hA0 hA1 hJ0 hJ1 hM0 hM1
    (hξ10.trans hξ12) hξ21
  obtain ⟨hx0, hx1, hy0, hy1, _, _, hw10, hw11, hw00, hw01, hwsum, _, _, hz0, hz1, _, hnear2, _⟩ := hat
  have hge := sliceNear_add_menu_ge_contNearMenu hrho hlen hA0 hA1 hJ0 hJ1 hM0 hM1
    hξ10 (hξ12.trans hξ21) hx0 hx1 hy0 hy1 hw10 hw11 hw00 hw01 hz0 hz1
  have hlt := sliceNear_strictMono_xi (σ := σ) (δ := δ) (d_r := d_r) (p := p)
    (x := slicePref σ δ d_r p / sliceRho σ δ) (y := sliceSuf σ δ d_r p / sliceLen σ δ)
    hlen hw10 hw11 hw00 hw01 hwsum hξ12
  linarith

/-- `contFarMenu` is antitone on `(0, 2y(1-y))`. -/
theorem contFarMenu_anti {σ δ d_r p ξ₁ ξ₂ : ℝ}
    (hrho : 0 < sliceRho σ δ) (hlen : 0 < sliceLen σ δ)
    (hA0 : 0 < slicePref σ δ d_r p) (hA1 : slicePref σ δ d_r p < sliceRho σ δ)
    (hJ0 : 0 < sliceSuf σ δ d_r p) (hJ1 : sliceSuf σ δ d_r p < sliceLen σ δ)
    (hM0 : 0 < p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)))
    (hM1 : p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)) < 508 / 1000)
    (hξ10 : 0 < ξ₁) (hξ12 : ξ₁ ≤ ξ₂)
    (hξ21 : ξ₂ < 2 * (sliceSuf σ δ d_r p / sliceLen σ δ) * (1 - sliceSuf σ δ d_r p / sliceLen σ δ)) :
    contFarMenu σ δ d_r p ξ₂ ≤ contFarMenu σ δ d_r p ξ₁ := by
  have hat := cont_attained_at_natural_tilts hrho hlen hA0 hA1 hJ0 hJ1 hM0 hM1
    hξ10 (hξ12.trans_lt hξ21)
  obtain ⟨hx0, hx1, _, _, _, _, _, _, _, _, _, hq0, hq1, hz0, hz1, _, _, hfar1⟩ := hat
  have hge := sliceFar_add_menu_ge_contFarMenu hrho hlen hA0 hA1 hJ0 hJ1 hM0 hM1
    (hξ10.trans_le hξ12) hξ21 hx0 hx1 hq0 hq1 hz0 hz1
  have hle := sliceFar_anti_xi (σ := σ) (δ := δ) (d_r := d_r) (p := p)
    (x := slicePref σ δ d_r p / sliceRho σ δ) hlen hq0 hq1 hξ12
  linarith

private lemma continuousOn_binEntropy_Ioo : ContinuousOn binEntropy (Set.Ioo 0 1) := by
  intro t ⟨ht0, ht1⟩
  have h1 : ContinuousAt (fun z : ℝ => z * -(Real.log z / Real.log 2)) t :=
    continuousAt_id.mul ((Real.continuousAt_log ht0.ne').div_const _).neg
  have h2 : ContinuousAt (fun z : ℝ => (1 - z) * -(Real.log (1 - z) / Real.log 2)) t :=
    (continuousAt_const.sub continuousAt_id).mul
      (((Real.continuousAt_log (sub_pos.mpr ht1).ne').comp
        (continuousAt_const.sub continuousAt_id)).div_const _).neg
  exact (h1.add h2).continuousWithinAt

/-- Existence and uniqueness of the continuous saddle crossing `ξ_* ∈ (ξ_lo, ξ_hi)` where
`contNearMenu = contFarMenu`, enclosed by `[contFarMenu ξ_hi, contFarMenu ξ_lo]` and globally
optimal over ALL valid trial tilts. -/
theorem exists_unique_crossing_saddle {σ δ d_r p ξ_lo ξ_hi : ℝ}
    (hrho : 0 < sliceRho σ δ) (hlen : 0 < sliceLen σ δ)
    (hA0 : 0 < slicePref σ δ d_r p) (hA1 : slicePref σ δ d_r p < sliceRho σ δ)
    (hJ0 : 0 < sliceSuf σ δ d_r p) (hJ1 : sliceSuf σ δ d_r p < sliceLen σ δ)
    (hM0 : 0 < p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)))
    (hM1 : p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)) < 508 / 1000)
    (hlo0 : 0 < ξ_lo) (hlohi : ξ_lo < ξ_hi)
    (hhi1 : ξ_hi < 2 * (sliceSuf σ δ d_r p / sliceLen σ δ) * (1 - sliceSuf σ δ d_r p / sliceLen σ δ))
    (hcross_lo : contNearMenu σ δ d_r p ξ_lo < contFarMenu σ δ d_r p ξ_lo)
    (hcross_hi : contFarMenu σ δ d_r p ξ_hi < contNearMenu σ δ d_r p ξ_hi) :
    ∃ ξ_s : ℝ,
      ξ_lo < ξ_s ∧ ξ_s < ξ_hi ∧
      contNearMenu σ δ d_r p ξ_s = contFarMenu σ δ d_r p ξ_s ∧
      (∀ ξ' : ℝ, 0 < ξ' →
        ξ' < 2 * (sliceSuf σ δ d_r p / sliceLen σ δ) * (1 - sliceSuf σ δ d_r p / sliceLen σ δ) →
        contNearMenu σ δ d_r p ξ' = contFarMenu σ δ d_r p ξ' → ξ' = ξ_s) ∧
      contFarMenu σ δ d_r p ξ_hi ≤ contNearMenu σ δ d_r p ξ_s ∧
      contNearMenu σ δ d_r p ξ_s ≤ contFarMenu σ δ d_r p ξ_lo ∧
      (∀ x y ξ w₁ w₀ q z₂ : ℝ,
        0 < x → x < 1 → 0 < y → y < 1 →
        0 < w₁ → w₁ < 1 → 0 < w₀ → w₀ < 1 → w₁ + w₀ ≤ 1 →
        0 < q → q < 1 → 0 < z₂ → z₂ < 1 →
        contNearMenu σ δ d_r p ξ_s ≤
          max ((sliceNear σ δ d_r p x y ξ w₁ w₀ + sliceMenu δ p z₂) / 2)
              ((sliceFar σ δ d_r p x ξ q + sliceMenu δ p z₂) / 2)) := by
  set y := sliceSuf σ δ d_r p / sliceLen σ δ
  have hy0 : 0 < y := div_pos hJ0 hlen
  have hy1 : y < 1 := (div_lt_one hlen).mpr hJ1
  have h1y : 0 < 1 - y := sub_pos.mpr hy1
  set f : ℝ → ℝ := fun ξ => contNearMenu σ δ d_r p ξ - contFarMenu σ δ d_r p ξ
  have hf_cont : ContinuousOn f (Set.Icc ξ_lo ξ_hi) := by
    have hdom : ∀ ξ ∈ Set.Icc ξ_lo ξ_hi,
        0 < ξ ∧ ξ < 2 * y * (1 - y) ∧ ξ < 1 := fun ξ ⟨h1, h2⟩ => by
      have h3 : ξ < 2 * y * (1 - y) := lt_of_le_of_lt h2 hhi1
      exact ⟨lt_of_lt_of_le hlo0 h1, h3, by nlinarith [sq_nonneg (y - 1 / 2)]⟩
    have hc_w1 : ContinuousOn (fun ξ => binEntropy (ξ / (2 * y))) (Set.Icc ξ_lo ξ_hi) :=
      continuousOn_binEntropy_Ioo.comp (continuousOn_id.div_const _) fun ξ hξ => by
        obtain ⟨h1, h2, _⟩ := hdom ξ hξ
        exact ⟨div_pos h1 (by linarith), (div_lt_one (by linarith)).mpr (by nlinarith)⟩
    have hc_w0 : ContinuousOn (fun ξ => binEntropy (ξ / (2 * (1 - y)))) (Set.Icc ξ_lo ξ_hi) :=
      continuousOn_binEntropy_Ioo.comp (continuousOn_id.div_const _) fun ξ hξ => by
        obtain ⟨h1, h2, _⟩ := hdom ξ hξ
        exact ⟨div_pos h1 (by linarith), (div_lt_one (by linarith)).mpr (by nlinarith)⟩
    have hc_q : ContinuousOn (fun ξ => binEntropy ((y - ξ / 2) / (1 - ξ))) (Set.Icc ξ_lo ξ_hi) :=
      continuousOn_binEntropy_Ioo.comp
        ((continuousOn_const.sub (continuousOn_id.div_const _)).div
          (continuousOn_const.sub continuousOn_id) fun ξ hξ => by
            obtain ⟨_, _, h3⟩ := hdom ξ hξ; linarith)
        fun ξ hξ => by
          obtain ⟨h1, h2, h3⟩ := hdom ξ hξ
          exact ⟨div_pos (by nlinarith) (by linarith), (div_lt_one (by linarith)).mpr (by nlinarith)⟩
    have hc_near : ContinuousOn (fun ξ => contNearMenu σ δ d_r p ξ) (Set.Icc ξ_lo ξ_hi) := by
      unfold contNearMenu
      exact (((((continuousOn_const.add (continuousOn_const.mul hc_w1)).add
        (continuousOn_const.mul hc_w0)).add continuousOn_const).add continuousOn_const).add
        continuousOn_const).div_const _
    have hc_far : ContinuousOn (fun ξ => contFarMenu σ δ d_r p ξ) (Set.Icc ξ_lo ξ_hi) := by
      unfold contFarMenu
      exact (((continuousOn_const.add (continuousOn_id.mul continuousOn_const)).add
        (((continuousOn_const.sub continuousOn_id).mul continuousOn_const).mul hc_q)).add
        continuousOn_const).div_const _
    exact hc_near.sub hc_far
  have hmem : (0 : ℝ) ∈ Set.Ioo (f ξ_lo) (f ξ_hi) := ⟨by dsimp [f]; linarith, by dsimp [f]; linarith⟩
  obtain ⟨ξ_s, ⟨hlo_s, hs_hi⟩, hfs⟩ := intermediate_value_Ioo hlohi.le hf_cont hmem
  have heq : contNearMenu σ δ d_r p ξ_s = contFarMenu σ δ d_r p ξ_s := by dsimp [f] at hfs; linarith
  refine ⟨ξ_s, hlo_s, hs_hi, heq, ?_, ?_, ?_, ?_⟩
  · intro ξ' hξ'0 hξ'1 heq'
    rcases lt_trichotomy ξ' ξ_s with hlt | rfl | hgt
    · have h1 := contNearMenu_strictMono hrho hlen hA0 hA1 hJ0 hJ1 hM0 hM1 hξ'0 hlt (hs_hi.trans hhi1)
      have h2 := contFarMenu_anti hrho hlen hA0 hA1 hJ0 hJ1 hM0 hM1 hξ'0 hlt.le (hs_hi.trans hhi1)
      linarith
    · rfl
    · have h1 := contNearMenu_strictMono hrho hlen hA0 hA1 hJ0 hJ1 hM0 hM1 (hlo0.trans hlo_s) hgt hξ'1
      have h2 := contFarMenu_anti hrho hlen hA0 hA1 hJ0 hJ1 hM0 hM1 (hlo0.trans hlo_s) hgt.le hξ'1
      linarith
  · rw [heq]
    exact contFarMenu_anti hrho hlen hA0 hA1 hJ0 hJ1 hM0 hM1 (hlo0.trans hlo_s) hs_hi.le hhi1
  · rw [heq]
    exact contFarMenu_anti hrho hlen hA0 hA1 hJ0 hJ1 hM0 hM1 hlo0 hlo_s.le (hs_hi.trans hhi1)
  · intro x y' ξ w₁ w₀ q z₂ hx0 hx1 hy0' hy1' hw10 hw11 hw00 hw01 hwsum hq0 hq1 hz0 hz1
    have hmin := sliceColl_ge_min_cont (ξ := ξ) hrho hlen hA0 hA1 hJ0 hJ1 hM0 hM1
      (hlo0.trans hlo_s) (hs_hi.trans hhi1) hx0 hx1 hy0' hy1' hw10 hw11 hw00 hw01 hwsum hq0 hq1 hz0 hz1
    rw [heq, min_self] at hmin
    rwa [heq]

/-! ## 3. Pure-Kernel 512-Grid BSP Verification for `σ ∈ {10⁻³, 5·10⁻³, 10⁻²}` -/

private lemma crossEntropy_le_crossEnv' (a j : ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < 512) :
    crossEntropy a j ((k : ℝ) / 512) ≤ crossEnv a j k := by
  have hk := logTable512_sound hk1 hk2
  have hkc := logTable512_sound (k := 512 - k) (by omega) (by omega)
  have hcomp : 1 - (k : ℝ) / 512 = ((512 - k : ℕ) : ℝ) / 512 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h1 : j * (-Real.logb 2 ((k : ℝ) / 512)) ≤ costEnv j k := by
    unfold costEnv
    by_cases hj : 0 ≤ j
    · exact le_trans (mul_le_mul_of_nonneg_left hk.2 hj) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_left hk.1 (le_of_not_ge hj)) (le_max_left _ _)
  have h2 : (a - j) * (-Real.logb 2 (1 - (k : ℝ) / 512)) ≤ costEnv (a - j) (512 - k) := by
    rw [hcomp]
    unfold costEnv
    by_cases hj : 0 ≤ a - j
    · exact le_trans (mul_le_mul_of_nonneg_left hkc.2 hj) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_left hkc.1 (le_of_not_ge hj)) (le_max_left _ _)
  unfold crossEntropy crossEnv
  linarith

private lemma isConvexR_const' (c : ℝ) : IsConvexR (fun _ => c) := fun _ _ _ _ _ => by linarith
private lemma isConvexR_affine' (m c : ℝ) : IsConvexR (fun x => m * x + c) := fun _ _ _ _ _ => by linarith
private lemma isConvexR_add' {φ ψ : ℝ → ℝ} (h1 : IsConvexR φ) (h2 : IsConvexR ψ) :
    IsConvexR (fun x => φ x + ψ x) := fun a b t ht0 ht1 => by linarith [h1 a b t ht0 ht1, h2 a b t ht0 ht1]
private lemma isConvexR_const_mul' {c : ℝ} (hc : 0 ≤ c) {φ : ℝ → ℝ} (h : IsConvexR φ) :
    IsConvexR (fun x => c * φ x) := fun a b t ht0 ht1 => by
  have := mul_le_mul_of_nonneg_left (h a b t ht0 ht1) hc; linarith
private lemma isConvexR_max' {φ ψ : ℝ → ℝ} (h1 : IsConvexR φ) (h2 : IsConvexR ψ) :
    IsConvexR (fun x => max (φ x) (ψ x)) := by
  intro a b t ht0 ht1
  apply max_le
  · have := mul_le_mul_of_nonneg_left (le_max_left (φ a) (ψ a)) (by linarith : 0 ≤ 1 - t)
    have := mul_le_mul_of_nonneg_left (le_max_left (φ b) (ψ b)) ht0
    linarith [h1 a b t ht0 ht1]
  · have := mul_le_mul_of_nonneg_left (le_max_right (φ a) (ψ a)) (by linarith : 0 ≤ 1 - t)
    have := mul_le_mul_of_nonneg_left (le_max_right (φ b) (ψ b)) ht0
    linarith [h2 a b t ht0 ht1]
private lemma isConvexR_congr' {φ ψ : ℝ → ℝ} (h : IsConvexR φ) (heq : ∀ x, φ x = ψ x) :
    IsConvexR ψ := fun a b t ht0 ht1 => by rw [← heq, ← heq, ← heq]; exact h a b t ht0 ht1
private lemma isConvexR_costEnv_affine' (m c : ℝ) (k : ℕ) :
    IsConvexR (fun x => costEnv (m * x + c) k) := by
  unfold costEnv
  apply isConvexR_max'
  · exact isConvexR_congr' (isConvexR_affine' (m * ((logLo k : ℝ) / 10 ^ 6)) (c * ((logLo k : ℝ) / 10 ^ 6)))
      (fun _ => by ring)
  · exact isConvexR_congr' (isConvexR_affine' (m * ((logHi k : ℝ) / 10 ^ 6)) (c * ((logHi k : ℝ) / 10 ^ 6)))
      (fun _ => by ring)
private lemma isConvexR_crossEnv_affine' (m₁ c₁ m₂ c₂ : ℝ) (k : ℕ) :
    IsConvexR (fun x => crossEnv (m₁ * x + c₁) (m₂ * x + c₂) k) := by
  unfold crossEnv
  apply isConvexR_add' (isConvexR_costEnv_affine' m₂ c₂ k)
  exact isConvexR_congr' (isConvexR_costEnv_affine' (m₁ - m₂) (c₁ - c₂) (512 - k))
    (fun _ => by congr 1; ring)

noncomputable def tradeoffDirectEnv (σ δ d_r p : ℝ) (xk yk : ℕ) : ℝ :=
  crossEnv (sliceRho σ δ) (slicePref σ δ d_r p) xk +
  crossEnv (sliceLen σ δ) (sliceSuf σ δ d_r p) yk

noncomputable def tradeoffNearMenuEnv (σ δ d_r p : ℝ) (xk yk xik w1k w0k z2k : ℕ) : ℝ :=
  tradeoffDirectEnv σ δ d_r p xk yk +
  crossEnv (sliceSuf σ δ d_r p) ((xik : ℝ) / 512 * sliceLen σ δ / 2) w1k +
  crossEnv (sliceLen σ δ - sliceSuf σ δ d_r p) ((xik : ℝ) / 512 * sliceLen σ δ / 2) w0k +
  max 0 (sliceRho σ δ + d_r - 508 / 1000) + 1 / 10 ^ 7 +
  crossEnv (508 / 1000) (p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000))) z2k

noncomputable def tradeoffFarMenuEnv (σ δ d_r p : ℝ) (xk xik qk z2k : ℕ) : ℝ :=
  2 * crossEnv (sliceRho σ δ) (slicePref σ δ d_r p) xk +
  (xik : ℝ) / 512 * sliceLen σ δ +
  crossEnv (sliceLen σ δ - (xik : ℝ) / 512 * sliceLen σ δ)
    (sliceSuf σ δ d_r p - (xik : ℝ) / 512 * sliceLen σ δ / 2) qk +
  crossEnv (508 / 1000) (p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000))) z2k

private lemma tradeoffDirectEnv_convex_d (σ e p : ℝ) (xk yk : ℕ) :
    IsConvexR (fun d => tradeoffDirectEnv σ d e p xk yk) := by
  unfold tradeoffDirectEnv
  apply isConvexR_add'
  · refine isConvexR_congr'
      (isConvexR_crossEnv_affine' 1 (492 / 1000 + 3 / 10 ^ 7 + σ)
        p (p * (492 / 1000 + 3 / 10 ^ 7 + σ + e)) xk) (fun _ => ?_)
    unfold slicePref sliceRho; congr 1 <;> ring
  · refine isConvexR_congr'
      (isConvexR_crossEnv_affine' (-1) (1 - (492 / 1000 + 3 / 10 ^ 7 + σ))
        0 (p * (1 - (492 / 1000 + 3 / 10 ^ 7 + σ + e))) yk) (fun _ => ?_)
    unfold sliceLen sliceSuf slicePref sliceRho; congr 1 <;> ring

private lemma tradeoffDirectEnv_convex_e (σ d p : ℝ) (xk yk : ℕ) :
    IsConvexR (fun e => tradeoffDirectEnv σ d e p xk yk) := by
  unfold tradeoffDirectEnv
  apply isConvexR_add'
  · refine isConvexR_congr'
      (isConvexR_crossEnv_affine' 0 (sliceRho σ d) p (p * sliceRho σ d) xk) (fun _ => ?_)
    unfold slicePref; congr 1 <;> ring
  · refine isConvexR_congr'
      (isConvexR_crossEnv_affine' 0 (sliceLen σ d) (-p) (p * (1 + d) - p * sliceRho σ d) yk) (fun _ => ?_)
    unfold sliceSuf slicePref; congr 1 <;> ring

private lemma tradeoffDirectEnv_convex_p (σ d e : ℝ) (xk yk : ℕ) :
    IsConvexR (fun p => tradeoffDirectEnv σ d e p xk yk) := by
  unfold tradeoffDirectEnv
  apply isConvexR_add'
  · refine isConvexR_congr'
      (isConvexR_crossEnv_affine' 0 (sliceRho σ d) (sliceRho σ d + e) 0 xk) (fun _ => ?_)
    unfold slicePref; congr 1 <;> ring
  · refine isConvexR_congr'
      (isConvexR_crossEnv_affine' 0 (sliceLen σ d) (1 + d - (sliceRho σ d + e)) 0 yk) (fun _ => ?_)
    unfold sliceSuf slicePref; congr 1 <;> ring

private lemma tradeoffNearMenuEnv_convex_d (σ e p : ℝ) (xk yk xik w1k w0k z2k : ℕ) :
    IsConvexR (fun d => tradeoffNearMenuEnv σ d e p xk yk xik w1k w0k z2k) := by
  unfold tradeoffNearMenuEnv
  apply isConvexR_add'
  · apply isConvexR_add'
    · apply isConvexR_add'
      · apply isConvexR_add'
        · apply isConvexR_add'
          · exact tradeoffDirectEnv_convex_d σ e p xk yk
          · refine isConvexR_congr'
              (isConvexR_crossEnv_affine' 0 (p * (1 - (492 / 1000 + 3 / 10 ^ 7 + σ + e)))
                (-((xik : ℝ) / 512 / 2))
                ((xik : ℝ) / 512 * (1 - (492 / 1000 + 3 / 10 ^ 7 + σ)) / 2) w1k) (fun _ => ?_)
            unfold sliceSuf slicePref sliceLen sliceRho; congr 1 <;> ring
        · refine isConvexR_congr'
            (isConvexR_crossEnv_affine' (-1)
              (1 - (492 / 1000 + 3 / 10 ^ 7 + σ) -
                p * (1 - (492 / 1000 + 3 / 10 ^ 7 + σ + e)))
              (-((xik : ℝ) / 512 / 2))
              ((xik : ℝ) / 512 * (1 - (492 / 1000 + 3 / 10 ^ 7 + σ)) / 2) w0k) (fun _ => ?_)
          unfold sliceLen sliceSuf slicePref sliceRho; congr 1 <;> ring
      · apply isConvexR_max' (isConvexR_const' 0)
        refine isConvexR_congr'
          (isConvexR_affine' 1 (492 / 1000 + 3 / 10 ^ 7 + σ + e - 508 / 1000))
          (fun _ => by unfold sliceRho; ring)
    · exact isConvexR_const' (1 / 10 ^ 7)
  · refine isConvexR_congr'
      (isConvexR_crossEnv_affine' 0 (508 / 1000)
        (-p) (p * (508 / 1000 - (1 / 10 ^ 7) * (1508 / 1000))) z2k) (fun _ => ?_)
    congr 1 <;> ring

private lemma tradeoffNearMenuEnv_convex_e (σ d p : ℝ) (xk yk xik w1k w0k z2k : ℕ) :
    IsConvexR (fun e => tradeoffNearMenuEnv σ d e p xk yk xik w1k w0k z2k) := by
  unfold tradeoffNearMenuEnv
  apply isConvexR_add'
  · apply isConvexR_add'
    · apply isConvexR_add'
      · apply isConvexR_add'
        · apply isConvexR_add'
          · exact tradeoffDirectEnv_convex_e σ d p xk yk
          · refine isConvexR_congr'
              (isConvexR_crossEnv_affine' (-p) (p * (1 + d) - p * sliceRho σ d)
                0 ((xik : ℝ) / 512 * sliceLen σ d / 2) w1k) (fun _ => ?_)
            unfold sliceSuf slicePref; congr 1 <;> ring
        · refine isConvexR_congr'
            (isConvexR_crossEnv_affine' p (sliceLen σ d - (p * (1 + d) - p * sliceRho σ d))
              0 ((xik : ℝ) / 512 * sliceLen σ d / 2) w0k) (fun _ => ?_)
          unfold sliceSuf slicePref; congr 1 <;> ring
      · apply isConvexR_max' (isConvexR_const' 0)
        refine isConvexR_congr' (isConvexR_affine' 1 (sliceRho σ d - 508 / 1000)) (fun _ => by ring)
    · exact isConvexR_const' (1 / 10 ^ 7)
  · exact isConvexR_const' _

private lemma tradeoffNearMenuEnv_convex_p (σ d e : ℝ) (xk yk xik w1k w0k z2k : ℕ) :
    IsConvexR (fun p => tradeoffNearMenuEnv σ d e p xk yk xik w1k w0k z2k) := by
  unfold tradeoffNearMenuEnv
  apply isConvexR_add'
  · apply isConvexR_add'
    · apply isConvexR_add'
      · apply isConvexR_add'
        · apply isConvexR_add'
          · exact tradeoffDirectEnv_convex_p σ d e xk yk
          · refine isConvexR_congr'
              (isConvexR_crossEnv_affine' (1 + d - (sliceRho σ d + e)) 0
                0 ((xik : ℝ) / 512 * sliceLen σ d / 2) w1k) (fun _ => ?_)
            unfold sliceSuf slicePref; congr 1 <;> ring
        · refine isConvexR_congr'
            (isConvexR_crossEnv_affine' (-(1 + d - (sliceRho σ d + e))) (sliceLen σ d)
              0 ((xik : ℝ) / 512 * sliceLen σ d / 2) w0k) (fun _ => ?_)
          unfold sliceSuf slicePref; congr 1 <;> ring
      · exact isConvexR_const' _
    · exact isConvexR_const' (1 / 10 ^ 7)
  · refine isConvexR_congr'
      (isConvexR_crossEnv_affine' 0 (508 / 1000)
        (508 / 1000 - d - (1 / 10 ^ 7) * (1508 / 1000)) 0 z2k) (fun _ => ?_)
    congr 1 <;> ring

private lemma tradeoffFarMenuEnv_convex_d (σ e p : ℝ) (xk xik qk z2k : ℕ) :
    IsConvexR (fun d => tradeoffFarMenuEnv σ d e p xk xik qk z2k) := by
  unfold tradeoffFarMenuEnv
  apply isConvexR_add'
  · apply isConvexR_add'
    · apply isConvexR_add'
      · apply isConvexR_const_mul' (by norm_num)
        refine isConvexR_congr'
          (isConvexR_crossEnv_affine' 1 (492 / 1000 + 3 / 10 ^ 7 + σ)
            p (p * (492 / 1000 + 3 / 10 ^ 7 + σ + e)) xk) (fun _ => ?_)
        unfold slicePref sliceRho; congr 1 <;> ring
      · refine isConvexR_congr'
          (isConvexR_affine' (-((xik : ℝ) / 512))
            ((xik : ℝ) / 512 * (1 - (492 / 1000 + 3 / 10 ^ 7 + σ))))
          (fun _ => by unfold sliceLen sliceRho; ring)
    · refine isConvexR_congr'
        (isConvexR_crossEnv_affine' (-(1 - (xik : ℝ) / 512))
          ((1 - (xik : ℝ) / 512) * (1 - (492 / 1000 + 3 / 10 ^ 7 + σ)))
          ((xik : ℝ) / 512 / 2)
          (p * (1 - (492 / 1000 + 3 / 10 ^ 7 + σ + e)) -
            (xik : ℝ) / 512 * (1 - (492 / 1000 + 3 / 10 ^ 7 + σ)) / 2) qk) (fun _ => ?_)
      unfold sliceSuf slicePref sliceLen sliceRho; congr 1 <;> ring
  · refine isConvexR_congr'
      (isConvexR_crossEnv_affine' 0 (508 / 1000)
        (-p) (p * (508 / 1000 - (1 / 10 ^ 7) * (1508 / 1000))) z2k) (fun _ => ?_)
    congr 1 <;> ring

private lemma tradeoffFarMenuEnv_convex_e (σ d p : ℝ) (xk xik qk z2k : ℕ) :
    IsConvexR (fun e => tradeoffFarMenuEnv σ d e p xk xik qk z2k) := by
  unfold tradeoffFarMenuEnv
  apply isConvexR_add'
  · apply isConvexR_add'
    · apply isConvexR_add'
      · apply isConvexR_const_mul' (by norm_num)
        refine isConvexR_congr'
          (isConvexR_crossEnv_affine' 0 (sliceRho σ d) p (p * sliceRho σ d) xk) (fun _ => ?_)
        unfold slicePref; congr 1 <;> ring
      · exact isConvexR_const' _
    · refine isConvexR_congr'
        (isConvexR_crossEnv_affine' 0 (sliceLen σ d - (xik : ℝ) / 512 * sliceLen σ d)
          (-p) (p * (1 + d) - p * sliceRho σ d - (xik : ℝ) / 512 * sliceLen σ d / 2) qk) (fun _ => ?_)
      unfold sliceSuf slicePref; congr 1 <;> ring
  · exact isConvexR_const' _

private lemma tradeoffFarMenuEnv_convex_p (σ d e : ℝ) (xk xik qk z2k : ℕ) :
    IsConvexR (fun p => tradeoffFarMenuEnv σ d e p xk xik qk z2k) := by
  unfold tradeoffFarMenuEnv
  apply isConvexR_add'
  · apply isConvexR_add'
    · apply isConvexR_add'
      · apply isConvexR_const_mul' (by norm_num)
        refine isConvexR_congr'
          (isConvexR_crossEnv_affine' 0 (sliceRho σ d) (sliceRho σ d + e) 0 xk) (fun _ => ?_)
        unfold slicePref; congr 1 <;> ring
      · exact isConvexR_const' _
    · refine isConvexR_congr'
        (isConvexR_crossEnv_affine' 0 (sliceLen σ d - (xik : ℝ) / 512 * sliceLen σ d)
          (1 + d - (sliceRho σ d + e)) (-((xik : ℝ) / 512 * sliceLen σ d / 2)) qk) (fun _ => ?_)
      unfold sliceSuf slicePref; congr 1 <;> ring
  · refine isConvexR_congr'
      (isConvexR_crossEnv_affine' 0 (508 / 1000)
        (508 / 1000 - d - (1 / 10 ^ 7) * (1508 / 1000)) 0 z2k) (fun _ => ?_)
    congr 1 <;> ring

/-- Pure-`Int` corner checker parameterized by `σ = sigmaMilli / 1000` and target `targetNum / 10000`. -/
def checkTradeoffCornerInt (sigmaMilli targetNum : ℕ) (dI eI pI : ℤ)
    (useColl : Bool) (xk yk xik w1k w0k qk z2k : ℕ) : Bool :=
  let rhoBase : ℤ := 4920003000 + (sigmaMilli : ℤ) * 10 ^ 7
  let rhoI : ℤ := rhoBase * 2 ^ 14 + dI
  let lenI : ℤ := dCoord - rhoI
  let rhoS : ℤ := 1024 * 10 ^ 8 * rhoI
  let lenS : ℤ := 1024 * 10 ^ 8 * lenI
  let prefS : ℤ := 1024 * pI * (rhoI + eI)
  let sufS : ℤ := 1024 * pI * (dCoord + dI) - prefS
  let firstInt : ℤ := crossInt rhoS prefS xk
  let directInt : ℤ := firstInt + crossInt lenS sufS yk
  if !useColl then
    decide (10000 * directInt < (targetNum : ℤ) * dTot)
  else
    let halfDistS : ℤ := (xik : ℤ) * 10 ^ 8 * lenI
    let distS : ℤ := 2 * halfDistS
    let betaS : ℤ := 1024 * 10 ^ 8 * (5080000000 * 2 ^ 14)
    let menuOnesS : ℤ := 1024 * pI * (5080000000 * 2 ^ 14 - dI - 1508 * 2 ^ 14)
    let recovInt : ℤ :=
      max 0 (rhoI + eI - 5080000000 * 2 ^ 14) * (1024 * 10 ^ 8 * 10 ^ 6) +
      (10 ^ 3 * 2 ^ 14) * (1024 * 10 ^ 8 * 10 ^ 6)
    let nearInt : ℤ :=
      directInt + crossInt sufS halfDistS w1k + crossInt (lenS - sufS) halfDistS w0k + recovInt
    let farInt : ℤ :=
      2 * firstInt + distS * 10 ^ 6 + crossInt (lenS - distS) (sufS - halfDistS) qk
    let menuInt : ℤ := crossInt betaS menuOnesS z2k
    decide (10000 * (nearInt + menuInt) < 2 * (targetNum : ℤ) * dTot ∧
      10000 * (farInt + menuInt) < 2 * (targetNum : ℤ) * dTot)

def checkTradeoffLeafInt (sigmaMilli targetNum : ℕ) (d0 d1 e0 e1 : ℤ)
    (useColl : Bool) (xk yk xik w1k w0k qk z2k : ℕ) : Bool :=
  decide (1 ≤ xk ∧ xk < 512 ∧ 1 ≤ yk ∧ yk < 512 ∧ 1 ≤ xik ∧ xik < 512 ∧
    1 ≤ w1k ∧ w1k < 512 ∧ 1 ≤ w0k ∧ w0k < 512 ∧ w1k + w0k ≤ 512 ∧
    1 ≤ qk ∧ qk < 512 ∧ 256 ≤ z2k ∧ z2k < 512) &&
  checkTradeoffCornerInt sigmaMilli targetNum d0 e0 63092975 useColl xk yk xik w1k w0k qk z2k &&
  checkTradeoffCornerInt sigmaMilli targetNum d0 e0 63092976 useColl xk yk xik w1k w0k qk z2k &&
  checkTradeoffCornerInt sigmaMilli targetNum d0 e1 63092975 useColl xk yk xik w1k w0k qk z2k &&
  checkTradeoffCornerInt sigmaMilli targetNum d0 e1 63092976 useColl xk yk xik w1k w0k qk z2k &&
  checkTradeoffCornerInt sigmaMilli targetNum d1 e0 63092975 useColl xk yk xik w1k w0k qk z2k &&
  checkTradeoffCornerInt sigmaMilli targetNum d1 e0 63092976 useColl xk yk xik w1k w0k qk z2k &&
  checkTradeoffCornerInt sigmaMilli targetNum d1 e1 63092975 useColl xk yk xik w1k w0k qk z2k &&
  checkTradeoffCornerInt sigmaMilli targetNum d1 e1 63092976 useColl xk yk xik w1k w0k qk z2k

def checkTradeoffBSP (sigmaMilli targetNum : ℕ) (d0 d1 e0 e1 : ℤ) : BSPTree → Bool
  | .leaf useColl xk yk xik w1k w0k qk z2k =>
      checkTradeoffLeafInt sigmaMilli targetNum d0 d1 e0 e1 useColl xk yk xik w1k w0k qk z2k
  | .splitD l r =>
      let mid := (d0 + d1) / 2
      decide (2 * mid = d0 + d1) &&
      checkTradeoffBSP sigmaMilli targetNum d0 mid e0 e1 l &&
      checkTradeoffBSP sigmaMilli targetNum mid d1 e0 e1 r
  | .splitE l r =>
      let mid := (e0 + e1) / 2
      decide (2 * mid = e0 + e1) &&
      checkTradeoffBSP sigmaMilli targetNum d0 d1 e0 mid l &&
      checkTradeoffBSP sigmaMilli targetNum d0 d1 mid e1 r

/-- Pure-kernel verification of the 94-leaf `σ = 10⁻³` (`< 0.9452`) BSP cover. -/
theorem tradeoffBSP_1e3_ok :
    checkTradeoffBSP 1 9452 (-10 ^ 3 * 2 ^ 14) (12 * 10 ^ 7 * 2 ^ 14)
      (-10 ^ 3 * 2 ^ 14) (10 ^ 10 * 2 ^ 14) tradeoffBSP_1e3 = true := by
  decide +kernel

/-- Pure-kernel verification of the 102-leaf `σ = 5·10⁻³` (`< 0.9463`) BSP cover. -/
theorem tradeoffBSP_5e3_ok :
    checkTradeoffBSP 5 9463 (-10 ^ 3 * 2 ^ 14) (12 * 10 ^ 7 * 2 ^ 14)
      (-10 ^ 3 * 2 ^ 14) (10 ^ 10 * 2 ^ 14) tradeoffBSP_5e3 = true := by
  decide +kernel

/-- Pure-kernel verification of the 154-leaf `σ = 10⁻²` (`< 0.9476`) BSP cover. -/
theorem tradeoffBSP_1e2_ok :
    checkTradeoffBSP 10 9476 (-10 ^ 3 * 2 ^ 14) (12 * 10 ^ 7 * 2 ^ 14)
      (-10 ^ 3 * 2 ^ 14) (10 ^ 10 * 2 ^ 14) tradeoffBSP_1e2 = true := by
  decide +kernel

private lemma max_div_pos' {a b c : ℝ} (hc : 0 < c) : max a b / c = max (a / c) (b / c) := by
  by_cases h : a ≤ b
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc.le)]
  · have h' : b ≤ a := le_of_not_ge h
    rw [max_eq_left h', max_eq_left (div_le_div_of_nonneg_right h' hc.le)]

private lemma costInt_cast' (cS : ℤ) (k : ℕ) :
    (costInt cS k : ℝ) / (dTot : ℝ) = costEnv ((cS : ℝ) / ((dCoord : ℝ) * 10 ^ 8 * 1024)) k := by
  unfold costInt costEnv
  have hd_pos : (0 : ℝ) < (dTot : ℝ) := by unfold dTot dCoord; positivity
  have hcast : ((max (cS * (logLo k : ℤ)) (cS * (logHi k : ℤ)) : ℤ) : ℝ) =
      max ((cS : ℝ) * (logLo k : ℝ)) ((cS : ℝ) * (logHi k : ℝ)) := by push_cast; rfl
  rw [hcast, max_div_pos' hd_pos]
  unfold dTot
  push_cast
  congr 1 <;> ring

private lemma crossInt_cast' (lenS onesS : ℤ) (k : ℕ) :
    (crossInt lenS onesS k : ℝ) / (dTot : ℝ) =
      crossEnv ((lenS : ℝ) / ((dCoord : ℝ) * 10 ^ 8 * 1024))
        ((onesS : ℝ) / ((dCoord : ℝ) * 10 ^ 8 * 1024)) k := by
  unfold crossInt crossEnv
  push_cast
  rw [add_div, costInt_cast', costInt_cast']
  congr 2; push_cast; ring

private lemma checkTradeoffCornerInt_sound (sigmaMilli targetNum : ℕ) (dI eI pI : ℤ)
    (useColl : Bool) (xk yk xik w1k w0k qk z2k : ℕ)
    (hok : checkTradeoffCornerInt sigmaMilli targetNum dI eI pI useColl xk yk xik w1k w0k qk z2k = true) :
    let σ : ℝ := (sigmaMilli : ℝ) / 1000
    let d : ℝ := (dI : ℝ) / (dCoord : ℝ)
    let e : ℝ := (eI : ℝ) / (dCoord : ℝ)
    let p : ℝ := (pI : ℝ) / 10 ^ 8
    (useColl = false → tradeoffDirectEnv σ d e p xk yk < (targetNum : ℝ) / 10000) ∧
    (useColl = true →
      tradeoffNearMenuEnv σ d e p xk yk xik w1k w0k z2k < 2 * ((targetNum : ℝ) / 10000) ∧
      tradeoffFarMenuEnv σ d e p xk xik qk z2k < 2 * ((targetNum : ℝ) / 10000)) := by
  intro σ d e p
  have hdTot_pos : (0 : ℝ) < (dTot : ℝ) := by unfold dTot dCoord; positivity
  set rhoBase : ℤ := 4920003000 + (sigmaMilli : ℤ) * 10 ^ 7
  set rhoI : ℤ := rhoBase * 2 ^ 14 + dI
  set lenI : ℤ := dCoord - rhoI
  set rhoS : ℤ := 1024 * 10 ^ 8 * rhoI
  set lenS : ℤ := 1024 * 10 ^ 8 * lenI
  set prefS : ℤ := 1024 * pI * (rhoI + eI)
  set sufS : ℤ := 1024 * pI * (dCoord + dI) - prefS
  have hrho : (rhoS : ℝ) / ((dCoord : ℝ) * 10 ^ 8 * 1024) = sliceRho σ d := by
    dsimp [rhoS, rhoI, rhoBase, σ, d]; unfold sliceRho dCoord; push_cast; ring
  have hlen : (lenS : ℝ) / ((dCoord : ℝ) * 10 ^ 8 * 1024) = sliceLen σ d := by
    dsimp [lenS, lenI, rhoI, rhoBase, σ, d]; unfold sliceLen sliceRho dCoord; push_cast; ring
  have hpref : (prefS : ℝ) / ((dCoord : ℝ) * 10 ^ 8 * 1024) = slicePref σ d e p := by
    dsimp [prefS, rhoI, rhoBase, σ, d, e, p]; unfold slicePref sliceRho dCoord; push_cast; ring
  have hsuf : (sufS : ℝ) / ((dCoord : ℝ) * 10 ^ 8 * 1024) = sliceSuf σ d e p := by
    dsimp [sufS, prefS, rhoI, rhoBase, σ, d, e, p]; unfold sliceSuf slicePref sliceRho dCoord; push_cast; ring
  have hdir_eq : ((crossInt rhoS prefS xk + crossInt lenS sufS yk : ℤ) : ℝ) / (dTot : ℝ) =
      tradeoffDirectEnv σ d e p xk yk := by
    push_cast; rw [add_div, crossInt_cast', crossInt_cast', hrho, hlen, hpref, hsuf]; rfl
  cases useColl
  · constructor
    · intro _
      unfold checkTradeoffCornerInt at hok
      simp only [Bool.not_false, ↓reduceIte, decide_eq_true_eq] at hok
      have hlt : ((10000 * (crossInt rhoS prefS xk + crossInt lenS sufS yk) : ℤ) : ℝ) <
          (((targetNum : ℤ) * dTot : ℤ) : ℝ) := by exact_mod_cast hok
      push_cast at hlt
      rw [← hdir_eq, div_lt_iff₀ hdTot_pos]
      push_cast
      linarith only [hlt]
    · intro h; cases h
  · constructor
    · intro h; cases h
    · intro _
      unfold checkTradeoffCornerInt at hok
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hok
      set halfDistS : ℤ := (xik : ℤ) * 10 ^ 8 * lenI
      set distS : ℤ := 2 * halfDistS
      set betaS : ℤ := 1024 * 10 ^ 8 * (5080000000 * 2 ^ 14)
      set menuOnesS : ℤ := 1024 * pI * (5080000000 * 2 ^ 14 - dI - 1508 * 2 ^ 14)
      set recovInt : ℤ :=
        max 0 (rhoI + eI - 5080000000 * 2 ^ 14) * (1024 * 10 ^ 8 * 10 ^ 6) +
        (10 ^ 3 * 2 ^ 14) * (1024 * 10 ^ 8 * 10 ^ 6)
      have hhalf : (halfDistS : ℝ) / ((dCoord : ℝ) * 10 ^ 8 * 1024) =
          (xik : ℝ) / 512 * sliceLen σ d / 2 := by
        dsimp [halfDistS, lenI, rhoI, rhoBase, σ, d]; unfold sliceLen sliceRho dCoord; push_cast; ring
      have hdist : (distS : ℝ) / ((dCoord : ℝ) * 10 ^ 8 * 1024) =
          (xik : ℝ) / 512 * sliceLen σ d := by
        dsimp [distS, halfDistS, lenI, rhoI, rhoBase, σ, d]; unfold sliceLen sliceRho dCoord; push_cast; ring
      have hbeta : (betaS : ℝ) / ((dCoord : ℝ) * 10 ^ 8 * 1024) = 508 / 1000 := by
        dsimp [betaS]; unfold dCoord; push_cast; ring
      have hmenuOnes : (menuOnesS : ℝ) / ((dCoord : ℝ) * 10 ^ 8 * 1024) =
          p * (508 / 1000 - d - (1 / 10 ^ 7) * (1508 / 1000)) := by
        dsimp [menuOnesS, d, p]; unfold dCoord; push_cast; ring
      have hrecov : (recovInt : ℝ) / (dTot : ℝ) =
          max 0 (sliceRho σ d + e - 508 / 1000) + 1 / 10 ^ 7 := by
        have htot : (dTot : ℝ) = (dCoord : ℝ) * (1024 * 10 ^ 8 * 10 ^ 6) := by
          unfold dTot; push_cast; ring
        have hrec_cast : (recovInt : ℝ) =
            max (0 : ℝ) ((rhoI : ℝ) + (eI : ℝ) - 5080000000 * 2 ^ 14) * (1024 * 10 ^ 8 * 10 ^ 6) +
              (10 ^ 3 * 2 ^ 14 : ℝ) * (1024 * 10 ^ 8 * 10 ^ 6) := by
          dsimp [recovInt]; push_cast; ring_nf
        have hdC_pos : (0 : ℝ) < (dCoord : ℝ) := by unfold dCoord; positivity
        have hfac : (1024 * 10 ^ 8 * 10 ^ 6 : ℝ) ≠ 0 := by norm_num
        rw [hrec_cast, htot, add_div]
        have ht1 : max (0 : ℝ) ((rhoI : ℝ) + (eI : ℝ) - 5080000000 * 2 ^ 14) *
              (1024 * 10 ^ 8 * 10 ^ 6) / ((dCoord : ℝ) * (1024 * 10 ^ 8 * 10 ^ 6)) =
            max (0 : ℝ) ((rhoI : ℝ) + (eI : ℝ) - 5080000000 * 2 ^ 14) / (dCoord : ℝ) := by
          field_simp [hdC_pos.ne', hfac]
        have ht2 : (10 ^ 3 * 2 ^ 14 : ℝ) * (1024 * 10 ^ 8 * 10 ^ 6) /
              ((dCoord : ℝ) * (1024 * 10 ^ 8 * 10 ^ 6)) = 1 / 10 ^ 7 := by
          unfold dCoord; push_cast; ring
        rw [ht1, ht2, max_div_pos' hdC_pos, zero_div]
        congr 2
        dsimp [rhoI, rhoBase, σ, d, e]; unfold sliceRho dCoord; push_cast; ring
      set nearTotal : ℤ :=
        crossInt rhoS prefS xk + crossInt lenS sufS yk +
        crossInt sufS halfDistS w1k + crossInt (lenS - sufS) halfDistS w0k + recovInt +
        crossInt betaS menuOnesS z2k
      have hnear_eq : (nearTotal : ℝ) / (dTot : ℝ) =
          tradeoffNearMenuEnv σ d e p xk yk xik w1k w0k z2k := by
        dsimp [nearTotal]
        unfold tradeoffNearMenuEnv tradeoffDirectEnv
        push_cast
        simp only [add_div, crossInt_cast', hrecov, hrho, hlen, hpref, hsuf, hhalf, hbeta, hmenuOnes]
        have hsub : ((lenS - sufS : ℤ) : ℝ) / ((dCoord : ℝ) * 10 ^ 8 * 1024) =
            sliceLen σ d - sliceSuf σ d e p := by
          rw [Int.cast_sub, sub_div, hlen, hsuf]
        rw [hsub]; ring
      set farTotal : ℤ :=
        2 * crossInt rhoS prefS xk + distS * 10 ^ 6 +
        crossInt (lenS - distS) (sufS - halfDistS) qk +
        crossInt betaS menuOnesS z2k
      have hfar_eq : (farTotal : ℝ) / (dTot : ℝ) =
          tradeoffFarMenuEnv σ d e p xk xik qk z2k := by
        dsimp [farTotal]
        unfold tradeoffFarMenuEnv
        push_cast
        simp only [add_div, crossInt_cast', hbeta, hmenuOnes]
        have hsub1 : ((lenS - distS : ℤ) : ℝ) / ((dCoord : ℝ) * 10 ^ 8 * 1024) =
            sliceLen σ d - (xik : ℝ) / 512 * sliceLen σ d := by
          rw [Int.cast_sub, sub_div, hlen, hdist]
        have hsub2 : ((sufS - halfDistS : ℤ) : ℝ) / ((dCoord : ℝ) * 10 ^ 8 * 1024) =
            sliceSuf σ d e p - (xik : ℝ) / 512 * sliceLen σ d / 2 := by
          rw [Int.cast_sub, sub_div, hsuf, hhalf]
        have htwo : 2 * (crossInt rhoS prefS xk : ℝ) / (dTot : ℝ) =
            2 * crossEnv (sliceRho σ d) (slicePref σ d e p) xk := by
          rw [mul_div_assoc, crossInt_cast', hrho, hpref]
        have hdist_term : (distS : ℝ) * 1000000 / (dTot : ℝ) =
            (xik : ℝ) / 512 * sliceLen σ d := by
          rw [← hdist]; unfold dTot; push_cast; ring
        rw [htwo, hsub1, hsub2, hdist_term]
      constructor
      · have h1 : (10000 : ℝ) * (nearTotal : ℝ) < (2 * (targetNum : ℝ)) * (dTot : ℝ) := by
          have h1' : ((10000 * nearTotal : ℤ) : ℝ) < ((2 * (targetNum : ℤ) * dTot : ℤ) : ℝ) := by
            exact_mod_cast hok.1
          push_cast at h1'; linarith only [h1']
        rw [← hnear_eq, div_lt_iff₀ hdTot_pos]
        linarith only [h1]
      · have h2 : (10000 : ℝ) * (farTotal : ℝ) < (2 * (targetNum : ℝ)) * (dTot : ℝ) := by
          have h2' : ((10000 * farTotal : ℤ) : ℝ) < ((2 * (targetNum : ℤ) * dTot : ℤ) : ℝ) := by
            exact_mod_cast hok.2
          push_cast at h2'; linarith only [h2']
        rw [← hfar_eq, div_lt_iff₀ hdTot_pos]
        linarith only [h2]

private lemma checkTradeoffBSP_sound (sigmaMilli targetNum : ℕ) (tree : BSPTree) :
    ∀ d0 d1 e0 e1 : ℤ, checkTradeoffBSP sigmaMilli targetNum d0 d1 e0 e1 tree = true →
    ∀ δ d_r p : ℝ,
      (d0 : ℝ) / (dCoord : ℝ) ≤ δ ∧ δ ≤ (d1 : ℝ) / (dCoord : ℝ) →
      (e0 : ℝ) / (dCoord : ℝ) ≤ d_r ∧ d_r ≤ (e1 : ℝ) / (dCoord : ℝ) →
      (63092975 : ℝ) / 10 ^ 8 ≤ p ∧ p ≤ (63092976 : ℝ) / 10 ^ 8 →
      let σ : ℝ := (sigmaMilli : ℝ) / 1000
      ∃ x y xi w₁ w₀ q z₂ : ℝ,
        0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ 0 < xi ∧ xi < 1 ∧
        0 < w₁ ∧ w₁ < 1 ∧ 0 < w₀ ∧ w₀ < 1 ∧ w₁ + w₀ ≤ 1 ∧
        0 < q ∧ q < 1 ∧ (1 : ℝ) / 2 ≤ z₂ ∧ z₂ < 1 ∧
        min (sliceDirect σ δ d_r p x y)
          (max ((sliceNear σ δ d_r p x y xi w₁ w₀ + sliceMenu δ p z₂) / 2)
               ((sliceFar σ δ d_r p x xi q + sliceMenu δ p z₂) / 2)) < (targetNum : ℝ) / 10000 := by
  induction tree with
  | leaf useColl xk yk xik w1k w0k qk z2k =>
      intro d0 d1 e0 e1 hok δ d_r p hd he hp σ
      unfold checkTradeoffBSP checkTradeoffLeafInt at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨htilts, hc000⟩, hc001⟩, hc010⟩, hc011⟩, hc100⟩, hc101⟩, hc110⟩, hc111⟩ := hok
      obtain ⟨hx1, hx2, hy1, hy2, hxi1, hxi2, hw11, hw12, hw01, hw02, hwsum, hq1, hq2, hz21, hz22⟩ :=
        htilts
      refine ⟨(xk : ℝ) / 512, (yk : ℝ) / 512, (xik : ℝ) / 512,
        (w1k : ℝ) / 512, (w0k : ℝ) / 512, (qk : ℝ) / 512, (z2k : ℝ) / 512,
        by positivity, by rw [div_lt_one (by norm_num)]; exact_mod_cast hx2,
        by positivity, by rw [div_lt_one (by norm_num)]; exact_mod_cast hy2,
        by positivity, by rw [div_lt_one (by norm_num)]; exact_mod_cast hxi2,
        by positivity, by rw [div_lt_one (by norm_num)]; exact_mod_cast hw12,
        by positivity, by rw [div_lt_one (by norm_num)]; exact_mod_cast hw02,
        by rw [← add_div, div_le_one (by norm_num)]; exact_mod_cast hwsum,
        by positivity, by rw [div_lt_one (by norm_num)]; exact_mod_cast hq2,
        by rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; exact_mod_cast (by omega : 512 ≤ z2k * 2),
        by rw [div_lt_one (by norm_num)]; exact_mod_cast hz22, ?_⟩
      have h000 := checkTradeoffCornerInt_sound sigmaMilli targetNum d0 e0 63092975 useColl xk yk xik w1k w0k qk z2k hc000
      have h001 := checkTradeoffCornerInt_sound sigmaMilli targetNum d0 e0 63092976 useColl xk yk xik w1k w0k qk z2k hc001
      have h010 := checkTradeoffCornerInt_sound sigmaMilli targetNum d0 e1 63092975 useColl xk yk xik w1k w0k qk z2k hc010
      have h011 := checkTradeoffCornerInt_sound sigmaMilli targetNum d0 e1 63092976 useColl xk yk xik w1k w0k qk z2k hc011
      have h100 := checkTradeoffCornerInt_sound sigmaMilli targetNum d1 e0 63092975 useColl xk yk xik w1k w0k qk z2k hc100
      have h101 := checkTradeoffCornerInt_sound sigmaMilli targetNum d1 e0 63092976 useColl xk yk xik w1k w0k qk z2k hc101
      have h110 := checkTradeoffCornerInt_sound sigmaMilli targetNum d1 e1 63092975 useColl xk yk xik w1k w0k qk z2k hc110
      have h111 := checkTradeoffCornerInt_sound sigmaMilli targetNum d1 e1 63092976 useColl xk yk xik w1k w0k qk z2k hc111
      cases useColl
      · apply lt_of_le_of_lt (min_le_left _ _)
        have hdir_le : sliceDirect σ δ d_r p ((xk : ℝ) / 512) ((yk : ℝ) / 512) ≤
            tradeoffDirectEnv σ δ d_r p xk yk := by
          unfold sliceDirect tradeoffDirectEnv
          exact add_le_add (crossEntropy_le_crossEnv' _ _ hx1 hx2)
            (crossEntropy_le_crossEnv' _ _ hy1 hy2)
        have henv : tradeoffDirectEnv σ δ d_r p xk yk < (targetNum : ℝ) / 10000 :=
          coordConvex_lt_of_corners
            (fun e' p' => tradeoffDirectEnv_convex_d σ e' p' xk yk)
            (fun d' p' => tradeoffDirectEnv_convex_e σ d' p' xk yk)
            (fun d' e' => tradeoffDirectEnv_convex_p σ d' e' xk yk)
            hd he hp
            (h000.1 rfl) (h001.1 rfl) (h010.1 rfl) (h011.1 rfl)
            (h100.1 rfl) (h101.1 rfl) (h110.1 rfl) (h111.1 rfl)
        exact lt_of_le_of_lt hdir_le henv
      · apply lt_of_le_of_lt (min_le_right _ _)
        have hnear_le : sliceNear σ δ d_r p ((xk : ℝ) / 512) ((yk : ℝ) / 512) ((xik : ℝ) / 512)
            ((w1k : ℝ) / 512) ((w0k : ℝ) / 512) + sliceMenu δ p ((z2k : ℝ) / 512) ≤
            tradeoffNearMenuEnv σ δ d_r p xk yk xik w1k w0k z2k := by
          unfold sliceNear sliceDirect sliceMenu tradeoffNearMenuEnv tradeoffDirectEnv
          have h1 := crossEntropy_le_crossEnv' (sliceRho σ δ) (slicePref σ δ d_r p) hx1 hx2
          have h2 := crossEntropy_le_crossEnv' (sliceLen σ δ) (sliceSuf σ δ d_r p) hy1 hy2
          have h3 := crossEntropy_le_crossEnv' (sliceSuf σ δ d_r p) ((xik : ℝ) / 512 * sliceLen σ δ / 2) hw11 hw12
          have h4 := crossEntropy_le_crossEnv' (sliceLen σ δ - sliceSuf σ δ d_r p)
            ((xik : ℝ) / 512 * sliceLen σ δ / 2) hw01 hw02
          have h5 := crossEntropy_le_crossEnv' (508 / 1000)
            (p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000))) (by omega : 1 ≤ z2k) hz22
          linarith
        have hfar_le : sliceFar σ δ d_r p ((xk : ℝ) / 512) ((xik : ℝ) / 512) ((qk : ℝ) / 512) +
            sliceMenu δ p ((z2k : ℝ) / 512) ≤ tradeoffFarMenuEnv σ δ d_r p xk xik qk z2k := by
          unfold sliceFar sliceMenu tradeoffFarMenuEnv
          have h1 := crossEntropy_le_crossEnv' (sliceRho σ δ) (slicePref σ δ d_r p) hx1 hx2
          have h2 := crossEntropy_le_crossEnv' (sliceLen σ δ - (xik : ℝ) / 512 * sliceLen σ δ)
            (sliceSuf σ δ d_r p - (xik : ℝ) / 512 * sliceLen σ δ / 2) hq1 hq2
          have h3 := crossEntropy_le_crossEnv' (508 / 1000)
            (p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000))) (by omega : 1 ≤ z2k) hz22
          linarith
        have hnear_lt : tradeoffNearMenuEnv σ δ d_r p xk yk xik w1k w0k z2k < 2 * ((targetNum : ℝ) / 10000) :=
          coordConvex_lt_of_corners
            (fun e' p' => tradeoffNearMenuEnv_convex_d σ e' p' xk yk xik w1k w0k z2k)
            (fun d' p' => tradeoffNearMenuEnv_convex_e σ d' p' xk yk xik w1k w0k z2k)
            (fun d' e' => tradeoffNearMenuEnv_convex_p σ d' e' xk yk xik w1k w0k z2k)
            hd he hp
            (h000.2 rfl).1 (h001.2 rfl).1 (h010.2 rfl).1 (h011.2 rfl).1
            (h100.2 rfl).1 (h101.2 rfl).1 (h110.2 rfl).1 (h111.2 rfl).1
        have hfar_lt : tradeoffFarMenuEnv σ δ d_r p xk xik qk z2k < 2 * ((targetNum : ℝ) / 10000) :=
          coordConvex_lt_of_corners
            (fun e' p' => tradeoffFarMenuEnv_convex_d σ e' p' xk xik qk z2k)
            (fun d' p' => tradeoffFarMenuEnv_convex_e σ d' p' xk xik qk z2k)
            (fun d' e' => tradeoffFarMenuEnv_convex_p σ d' e' xk xik qk z2k)
            hd he hp
            (h000.2 rfl).2 (h001.2 rfl).2 (h010.2 rfl).2 (h011.2 rfl).2
            (h100.2 rfl).2 (h101.2 rfl).2 (h110.2 rfl).2 (h111.2 rfl).2
        apply max_lt <;> linarith
  | splitD l r ihl ihr =>
      intro d0 d1 e0 e1 hok δ d_r p hd he hp
      unfold checkTradeoffBSP at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨_, hl⟩, hr⟩ := hok
      set mid := (d0 + d1) / 2
      by_cases hle : δ ≤ (mid : ℝ) / (dCoord : ℝ)
      · exact ihl d0 mid e0 e1 hl δ d_r p ⟨hd.1, hle⟩ he hp
      · exact ihr mid d1 e0 e1 hr δ d_r p ⟨le_of_not_ge hle, hd.2⟩ he hp
  | splitE l r ihl ihr =>
      intro d0 d1 e0 e1 hok δ d_r p hd he hp
      unfold checkTradeoffBSP at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨_, hl⟩, hr⟩ := hok
      set mid := (e0 + e1) / 2
      by_cases hle : d_r ≤ (mid : ℝ) / (dCoord : ℝ)
      · exact ihl d0 d1 e0 mid hl δ d_r p hd ⟨he.1, hle⟩ hp
      · exact ihr d0 d1 mid e1 hr δ d_r p hd ⟨le_of_not_ge hle, he.2⟩ hp

private lemma tradeoff_uniform_of_bsp (sigmaMilli targetNum : ℕ) (tree : BSPTree)
    (hok : checkTradeoffBSP sigmaMilli targetNum (-10 ^ 3 * 2 ^ 14) (12 * 10 ^ 7 * 2 ^ 14)
      (-10 ^ 3 * 2 ^ 14) (10 ^ 10 * 2 ^ 14) tree = true)
    (δ d_r : ℝ)
    (hδ : -(1 / 10 ^ 7 : ℝ) ≤ δ ∧ δ ≤ 12 / 1000)
    (hd_r : -(1 / 10 ^ 7 : ℝ) ≤ d_r ∧ d_r ≤ 1) :
    let σ : ℝ := (sigmaMilli : ℝ) / 1000
    let p := Real.log 2 / Real.log 3
    ∃ x y xi w₁ w₀ q z₂ : ℝ,
      0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ 0 < xi ∧ xi < 1 ∧
      0 < w₁ ∧ w₁ < 1 ∧ 0 < w₀ ∧ w₀ < 1 ∧ w₁ + w₀ ≤ 1 ∧
      0 < q ∧ q < 1 ∧ (1 : ℝ) / 2 ≤ z₂ ∧ z₂ < 1 ∧
      min (sliceDirect σ δ d_r p x y)
        (max ((sliceNear σ δ d_r p x y xi w₁ w₀ + sliceMenu δ p z₂) / 2)
             ((sliceFar σ δ d_r p x xi q + sliceMenu δ p z₂) / 2)) < (targetNum : ℝ) / 10000 := by
  intro σ p
  have hp := log3_two_bounds
  have hd_cast : ((-10 ^ 3 * 2 ^ 14 : ℤ) : ℝ) / (dCoord : ℝ) ≤ δ ∧
      δ ≤ ((12 * 10 ^ 7 * 2 ^ 14 : ℤ) : ℝ) / (dCoord : ℝ) := by
    unfold dCoord; push_cast; constructor <;> linarith
  have he_cast : ((-10 ^ 3 * 2 ^ 14 : ℤ) : ℝ) / (dCoord : ℝ) ≤ d_r ∧
      d_r ≤ ((10 ^ 10 * 2 ^ 14 : ℤ) : ℝ) / (dCoord : ℝ) := by
    unfold dCoord; push_cast; constructor <;> linarith
  exact checkTradeoffBSP_sound sigmaMilli targetNum tree
    (-10 ^ 3 * 2 ^ 14) (12 * 10 ^ 7 * 2 ^ 14)
    (-10 ^ 3 * 2 ^ 14) (10 ^ 10 * 2 ^ 14)
    hok δ d_r p hd_cast he_cast ⟨hp.1.le, hp.2.le⟩

/-- Pure-kernel uniform 2D BSP bound at `σ = 10⁻³` (`< 0.9452`). -/
theorem tradeoff_1e3_uniform_bound (δ d_r : ℝ)
    (hδ : -(1 / 10 ^ 7 : ℝ) ≤ δ ∧ δ ≤ 12 / 1000)
    (hd_r : -(1 / 10 ^ 7 : ℝ) ≤ d_r ∧ d_r ≤ 1) :
    let p := Real.log 2 / Real.log 3
    ∃ x y xi w₁ w₀ q z₂ : ℝ,
      0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ 0 < xi ∧ xi < 1 ∧
      0 < w₁ ∧ w₁ < 1 ∧ 0 < w₀ ∧ w₀ < 1 ∧ w₁ + w₀ ≤ 1 ∧
      0 < q ∧ q < 1 ∧ (1 : ℝ) / 2 ≤ z₂ ∧ z₂ < 1 ∧
      min (sliceDirect (1 / 10 ^ 3) δ d_r p x y)
        (max ((sliceNear (1 / 10 ^ 3) δ d_r p x y xi w₁ w₀ + sliceMenu δ p z₂) / 2)
             ((sliceFar (1 / 10 ^ 3) δ d_r p x xi q + sliceMenu δ p z₂) / 2)) < 9452 / 10000 := by
  have h := tradeoff_uniform_of_bsp 1 9452 tradeoffBSP_1e3 tradeoffBSP_1e3_ok δ d_r hδ hd_r
  dsimp only at h ⊢
  rw [show ((1 : ℕ) : ℝ) / 1000 = (1 : ℝ) / 10 ^ 3 by norm_num,
      show ((9452 : ℕ) : ℝ) / 10000 = (9452 : ℝ) / 10000 by norm_num] at h
  exact h

/-- Pure-kernel uniform 2D BSP bound at `σ = 5·10⁻³` (`< 0.9463`). -/
theorem tradeoff_5e3_uniform_bound (δ d_r : ℝ)
    (hδ : -(1 / 10 ^ 7 : ℝ) ≤ δ ∧ δ ≤ 12 / 1000)
    (hd_r : -(1 / 10 ^ 7 : ℝ) ≤ d_r ∧ d_r ≤ 1) :
    let p := Real.log 2 / Real.log 3
    ∃ x y xi w₁ w₀ q z₂ : ℝ,
      0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ 0 < xi ∧ xi < 1 ∧
      0 < w₁ ∧ w₁ < 1 ∧ 0 < w₀ ∧ w₀ < 1 ∧ w₁ + w₀ ≤ 1 ∧
      0 < q ∧ q < 1 ∧ (1 : ℝ) / 2 ≤ z₂ ∧ z₂ < 1 ∧
      min (sliceDirect (5 / 10 ^ 3) δ d_r p x y)
        (max ((sliceNear (5 / 10 ^ 3) δ d_r p x y xi w₁ w₀ + sliceMenu δ p z₂) / 2)
             ((sliceFar (5 / 10 ^ 3) δ d_r p x xi q + sliceMenu δ p z₂) / 2)) < 9463 / 10000 := by
  have h := tradeoff_uniform_of_bsp 5 9463 tradeoffBSP_5e3 tradeoffBSP_5e3_ok δ d_r hδ hd_r
  dsimp only at h ⊢
  rw [show ((5 : ℕ) : ℝ) / 1000 = (5 : ℝ) / 10 ^ 3 by norm_num,
      show ((9463 : ℕ) : ℝ) / 10000 = (9463 : ℝ) / 10000 by norm_num] at h
  exact h

/-- Pure-kernel uniform 2D BSP bound at `σ = 10⁻²` (`< 0.9476`). -/
theorem tradeoff_1e2_uniform_bound (δ d_r : ℝ)
    (hδ : -(1 / 10 ^ 7 : ℝ) ≤ δ ∧ δ ≤ 12 / 1000)
    (hd_r : -(1 / 10 ^ 7 : ℝ) ≤ d_r ∧ d_r ≤ 1) :
    let p := Real.log 2 / Real.log 3
    ∃ x y xi w₁ w₀ q z₂ : ℝ,
      0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ 0 < xi ∧ xi < 1 ∧
      0 < w₁ ∧ w₁ < 1 ∧ 0 < w₀ ∧ w₀ < 1 ∧ w₁ + w₀ ≤ 1 ∧
      0 < q ∧ q < 1 ∧ (1 : ℝ) / 2 ≤ z₂ ∧ z₂ < 1 ∧
      min (sliceDirect (1 / 10 ^ 2) δ d_r p x y)
        (max ((sliceNear (1 / 10 ^ 2) δ d_r p x y xi w₁ w₀ + sliceMenu δ p z₂) / 2)
             ((sliceFar (1 / 10 ^ 2) δ d_r p x xi q + sliceMenu δ p z₂) / 2)) < 9476 / 10000 := by
  have h := tradeoff_uniform_of_bsp 10 9476 tradeoffBSP_1e2 tradeoffBSP_1e2_ok δ d_r hδ hd_r
  dsimp only at h ⊢
  rw [show ((10 : ℕ) : ℝ) / 1000 = (1 : ℝ) / 10 ^ 2 by norm_num,
      show ((9476 : ℕ) : ℝ) / 10000 = (9476 : ℝ) / 10000 by norm_num] at h
  exact h

/-! ## 4. Evertse–Ferretti (2013) Trade-Off Caps and Ratio -/

private lemma ef2013Cap_lt_of_log_bounds (Q l1 l2 : ℕ) (B : ℝ)
    (hQ : 1 ≤ Q)
    (hl1 : (18 * (Q : ℝ)) < ((27 : ℝ) / 10) ^ l1)
    (hl2 : (6 * (Q : ℝ)) < ((27 : ℝ) / 10) ^ l2)
    (hnat : ((4 * Nat.choose (32 * Q + 10) 2 * 10 ^ 9 * 2 ^ 18 * (2 * Q) ^ 3 * l1 * l2 : ℕ) : ℝ) < B) :
    ef2013Cap Q < B := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hlog9 : Real.log 9 < 3 := real_log_lt_of_base_27_10 (by norm_num) (by norm_num)
  have hlog9_gt1 : 1 < Real.log 9 := by
    have h9 : Real.exp 1 < 9 := by linarith [Real.exp_one_lt_d9]
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h9
  have hlog1 : Real.log (18 * (Q : ℝ)) < (l1 : ℝ) :=
    real_log_lt_of_base_27_10 (by positivity) hl1
  have hlog2 : Real.log (2 * (Q : ℝ) * Real.log 9) < (l2 : ℝ) := by
    have harg : 2 * (Q : ℝ) * Real.log 9 < 6 * (Q : ℝ) := by nlinarith
    exact (Real.log_lt_log (by positivity) harg).trans (real_log_lt_of_base_27_10 (by positivity) hl2)
  have hlog1_pos : 0 < Real.log (18 * (Q : ℝ)) := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log (2 * (Q : ℝ) * Real.log 9) := Real.log_pos (by nlinarith)
  have hprod : Real.log (18 * (Q : ℝ)) * Real.log (2 * (Q : ℝ) * Real.log 9) < (l1 : ℝ) * (l2 : ℝ) :=
    mul_lt_mul'' hlog1 hlog2 hlog1_pos.le hlog2_pos.le
  have hC_pos : 0 < Nat.choose (32 * Q + 10) 2 := by
    rw [Nat.choose_two_right]
    have h1 : 2 ≤ 32 * Q + 10 := by omega
    have h2 : 1 ≤ 32 * Q + 10 - 1 := by omega
    exact Nat.div_pos (by nlinarith) (by decide)
  have hcoeff_pos : (0 : ℝ) < ((4 * Nat.choose (32 * Q + 10) 2 * 10 ^ 9 * 2 ^ 18 * (2 * Q) ^ 3 : ℕ) : ℝ) := by
    have : 0 < 4 * Nat.choose (32 * Q + 10) 2 * 10 ^ 9 * 2 ^ 18 * (2 * Q) ^ 3 := by positivity
    exact_mod_cast this
  have hcast : ef2013Cap Q =
      ((4 * Nat.choose (32 * Q + 10) 2 * 10 ^ 9 * 2 ^ 18 * (2 * Q) ^ 3 : ℕ) : ℝ) *
        (Real.log (18 * (Q : ℝ)) * Real.log (2 * (Q : ℝ) * Real.log 9)) := by
    unfold ef2013Cap; push_cast; ring
  have hnat' : ((4 * Nat.choose (32 * Q + 10) 2 * 10 ^ 9 * 2 ^ 18 * (2 * Q) ^ 3 : ℕ) : ℝ) *
      ((l1 : ℝ) * (l2 : ℝ)) < B := by
    have hmul : ((4 * Nat.choose (32 * Q + 10) 2 * 10 ^ 9 * 2 ^ 18 * (2 * Q) ^ 3 * l1 * l2 : ℕ) : ℝ) =
        ((4 * Nat.choose (32 * Q + 10) 2 * 10 ^ 9 * 2 ^ 18 * (2 * Q) ^ 3 : ℕ) : ℝ) * ((l1 : ℝ) * (l2 : ℝ)) := by
      push_cast; ring
    rwa [← hmul]
  rw [hcast]
  exact lt_trans (mul_lt_mul_of_pos_left hprod hcoeff_pos) hnat'

/-- All five Evertse–Ferretti (2013, Thm 3.1) exceptional-line caps and the `> 10^{10}×` ratio. -/
theorem ef2013Cap_tradeoff_bounds :
    ef2013Cap 20000000 < (10 : ℝ) ^ 58 ∧
    ef2013Cap 20000 < (10 : ℝ) ^ 43 ∧
    ef2013Cap 2000 < (10 : ℝ) ^ 38 ∧
    ef2013Cap 400 < (10 : ℝ) ^ 34 ∧
    ef2013Cap 200 < (10 : ℝ) ^ 32 ∧
    ef2013Cap 200 < 3 * (10 : ℝ) ^ 32 ∧
    (10 : ℝ) ^ 10 < ef2013Cap 20000 / ef2013Cap 200 := by
  have h58 : ef2013Cap 20000000 < (10 : ℝ) ^ 58 := evertse_ferretti_line_count_tight.2.2.2.2.2
  have h43 : ef2013Cap 20000 < (10 : ℝ) ^ 43 := evertse_ferretti_line_count_wide.2.2.2.2.2
  have h38 : ef2013Cap 2000 < (10 : ℝ) ^ 38 :=
    ef2013Cap_lt_of_log_bounds 2000 11 10 ((10 : ℝ) ^ 38) (by decide) (by norm_num) (by norm_num)
      (by rw [Nat.choose_two_right]; norm_num)
  have h34 : ef2013Cap 400 < (10 : ℝ) ^ 34 :=
    ef2013Cap_lt_of_log_bounds 400 9 8 ((10 : ℝ) ^ 34) (by decide) (by norm_num) (by norm_num)
      (by rw [Nat.choose_two_right]; norm_num)
  have hlog2 := real_log_two_13d
  have hlog3 := real_log_three_13d
  have hlog2_lo : (693 / 1000 : ℝ) < Real.log 2 := by
    have := hlog2.1; norm_num at this; linarith
  have hlog2_hi : Real.log 2 < (7 / 10 : ℝ) := by
    have := hlog2.2; norm_num at this; linarith
  have hlog3_lo : (1098 / 1000 : ℝ) < Real.log 3 := by
    have := hlog3.1; norm_num at this; linarith
  have hlog3_hi : Real.log 3 < (11 / 10 : ℝ) := by
    have := hlog3.2; norm_num at this; linarith
  have hlog9_eq : Real.log (9 : ℝ) = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
  -- Upper bound on ef2013Cap 200 using 18*200 < 2^12 and 2*200*ln 9 < 2^10
  have h200_pos : 0 < ef2013Cap 200 := by
    unfold ef2013Cap
    have hC : 0 < Nat.choose (32 * 200 + 10) 2 := by rw [Nat.choose_two_right]; decide
    have hCr : (0 : ℝ) < (Nat.choose (32 * 200 + 10) 2 : ℝ) := Nat.cast_pos.mpr hC
    have hl1 : 0 < Real.log (18 * ((200 : ℕ) : ℝ)) := Real.log_pos (by norm_num)
    have hl2 : 0 < Real.log (2 * ((200 : ℕ) : ℝ) * Real.log 9) :=
      Real.log_pos (by push_cast; rw [hlog9_eq]; linarith)
    positivity
  have h200_hi : ef2013Cap 200 < (82 : ℝ) * (10 : ℝ) ^ 30 := by
    have hl1 : Real.log (18 * (200 : ℝ)) < 12 * (7 / 10 : ℝ) := by
      have h1 : Real.log (18 * (200 : ℝ)) < Real.log ((2 : ℝ) ^ 12) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at h1; norm_num at h1; linarith
    have hl2 : Real.log (2 * (200 : ℝ) * Real.log 9) < 10 * (7 / 10 : ℝ) := by
      have harg : 2 * (200 : ℝ) * Real.log 9 < (2 : ℝ) ^ 10 := by rw [hlog9_eq]; linarith
      have h1 : Real.log (2 * (200 : ℝ) * Real.log 9) < Real.log ((2 : ℝ) ^ 10) :=
        Real.log_lt_log (by rw [hlog9_eq]; linarith) harg
      rw [Real.log_pow] at h1; norm_num at h1; linarith
    have hl1_pos : 0 < Real.log (18 * (200 : ℝ)) := Real.log_pos (by norm_num)
    have hl2_pos : 0 < Real.log (2 * (200 : ℝ) * Real.log 9) :=
      Real.log_pos (by rw [hlog9_eq]; linarith)
    have hprod := mul_lt_mul'' hl1 hl2 hl1_pos.le hl2_pos.le
    unfold ef2013Cap
    rw [Nat.choose_two_right]
    have hC_val : (32 * 200 + 10) * (32 * 200 + 10 - 1) / 2 = 20540845 := by decide
    rw [hC_val]
    have hcoeff : (0 : ℝ) < (4 : ℝ) * (20540845 : ℝ) * 10 ^ 9 * 2 ^ 18 * (2 * (200 : ℝ)) ^ 3 := by positivity
    have hmul : (4 : ℝ) * (20540845 : ℝ) * 10 ^ 9 * 2 ^ 18 * (2 * (200 : ℝ)) ^ 3 *
        (Real.log (18 * (200 : ℝ)) * Real.log (2 * (200 : ℝ) * Real.log 9)) <
        (4 : ℝ) * (20540845 : ℝ) * 10 ^ 9 * 2 ^ 18 * (2 * (200 : ℝ)) ^ 3 *
        (12 * (7 / 10 : ℝ) * (10 * (7 / 10 : ℝ))) :=
      mul_lt_mul_of_pos_left hprod hcoeff
    have hnum : (4 : ℝ) * (20540845 : ℝ) * 10 ^ 9 * 2 ^ 18 * (2 * (200 : ℝ)) ^ 3 *
        (12 * (7 / 10 : ℝ) * (10 * (7 / 10 : ℝ))) < (82 : ℝ) * (10 : ℝ) ^ 30 := by norm_num
    have hcast : (4 : ℝ) * ((20540845 : ℕ) : ℝ) * 10 ^ 9 * 2 ^ 18 * (2 * ((200 : ℕ) : ℝ)) ^ 3 *
        Real.log (18 * ((200 : ℕ) : ℝ)) * Real.log (2 * ((200 : ℕ) : ℝ) * Real.log 9) =
        (4 : ℝ) * (20540845 : ℝ) * 10 ^ 9 * 2 ^ 18 * (2 * (200 : ℝ)) ^ 3 *
        (Real.log (18 * (200 : ℝ)) * Real.log (2 * (200 : ℝ) * Real.log 9)) := by
      push_cast; ring
    rw [hcast]
    exact hmul.trans hnum
  -- Lower bound on ef2013Cap 20000 using 2^18 < 18*20000 and 2^16 < 2*20000*ln 9
  have h20k_lo : (18 : ℝ) * (10 : ℝ) ^ 41 < ef2013Cap 20000 := by
    have hl1 : (12 : ℝ) < Real.log (18 * (20000 : ℝ)) := by
      have h1 : Real.log ((2 : ℝ) ^ 18) < Real.log (18 * (20000 : ℝ)) :=
        Real.log_lt_log (by positivity) (by norm_num)
      rw [Real.log_pow] at h1; push_cast at h1; linarith
    have hl2 : (11 : ℝ) < Real.log (2 * (20000 : ℝ) * Real.log 9) := by
      have harg : (2 : ℝ) ^ 16 < 2 * (20000 : ℝ) * Real.log 9 := by rw [hlog9_eq]; linarith
      have h1 : Real.log ((2 : ℝ) ^ 16) < Real.log (2 * (20000 : ℝ) * Real.log 9) :=
        Real.log_lt_log (by positivity) harg
      rw [Real.log_pow] at h1; push_cast at h1; linarith
    have hprod : (12 : ℝ) * 11 <
        Real.log (18 * (20000 : ℝ)) * Real.log (2 * (20000 : ℝ) * Real.log 9) :=
      mul_lt_mul'' hl1 hl2 (by norm_num) (by norm_num)
    unfold ef2013Cap
    rw [Nat.choose_two_right]
    have hC_val : (32 * 20000 + 10) * (32 * 20000 + 10 - 1) / 2 = 204806080045 := by decide
    rw [hC_val]
    have hcoeff : (0 : ℝ) < (4 : ℝ) * (204806080045 : ℝ) * 10 ^ 9 * 2 ^ 18 * (2 * (20000 : ℝ)) ^ 3 := by positivity
    have hmul := mul_lt_mul_of_pos_left hprod hcoeff
    have hnum : (18 : ℝ) * (10 : ℝ) ^ 41 <
        (4 : ℝ) * (204806080045 : ℝ) * 10 ^ 9 * 2 ^ 18 * (2 * (20000 : ℝ)) ^ 3 * (12 * 11) := by norm_num
    have hcast : (4 : ℝ) * ((204806080045 : ℕ) : ℝ) * 10 ^ 9 * 2 ^ 18 * (2 * ((20000 : ℕ) : ℝ)) ^ 3 *
        Real.log (18 * ((20000 : ℕ) : ℝ)) * Real.log (2 * ((20000 : ℕ) : ℝ) * Real.log 9) =
        (4 : ℝ) * (204806080045 : ℝ) * 10 ^ 9 * 2 ^ 18 * (2 * (20000 : ℝ)) ^ 3 *
        (Real.log (18 * (20000 : ℝ)) * Real.log (2 * (20000 : ℝ) * Real.log 9)) := by
      push_cast; ring
    rw [hcast]
    exact hnum.trans hmul
  have hratio : (10 : ℝ) ^ 10 < ef2013Cap 20000 / ef2013Cap 200 := by
    rw [lt_div_iff₀ h200_pos]
    have h1 : (10 : ℝ) ^ 10 * ef2013Cap 200 < (10 : ℝ) ^ 10 * ((82 : ℝ) * (10 : ℝ) ^ 30) :=
      mul_lt_mul_of_pos_left h200_hi (by positivity)
    linarith
  exact ⟨h58, h43, h38, h34, by linarith, by linarith, hratio⟩

/-! ## 5. Saddle Point Certificates and Proposition 6(a)–(b) -/

/-- Generic lower-bound certificate for `contDirect`, `contNearMenu`, `contFarMenu` at any
slice `(σ, δ, d_r)` and anchor `ξ`. -/
private lemma saddle_point_lower_cert
    {σ δ d_r ξ U_tgt NM_tgt FM_tgt : ℝ} {D scale : ℕ}
    {kx_lo kx_hi lx1 lx2 : ℕ}
    {ky_lo ky_hi ly1 ly2 : ℕ}
    {kw1_lo kw1_hi lw11 lw12 : ℕ}
    {kw0_lo kw0_hi lw01 lw02 : ℕ}
    {kq_lo kq_hi lq1 lq2 : ℕ}
    {kz_lo kz_hi lz1 lz2 : ℕ}
    (hrho : 0 < sliceRho σ δ) (hlen : 0 < sliceLen σ δ)
    (hξ_lt1 : ξ < 1)
    (hx_lo : 0 < kx_lo) (hx_hi : kx_hi < D)
    (hy_lo : 0 < ky_lo) (hy_hi : ky_hi < D)
    (hw1_lo : 0 < kw1_lo) (hw1_hi : kw1_hi < D)
    (hw0_lo : 0 < kw0_lo) (hw0_hi : kw0_hi < D)
    (hq_lo : 0 < kq_lo) (hq_hi : kq_hi < D)
    (hz_lo : 0 < kz_lo) (hz_hi : kz_hi < D)
    (hx_iv : (kx_lo : ℝ) / D ≤ slicePref σ δ d_r (Real.log 2 / Real.log 3) / sliceRho σ δ ∧
      slicePref σ δ d_r (Real.log 2 / Real.log 3) / sliceRho σ δ ≤ (kx_hi : ℝ) / D)
    (hy_iv : (ky_lo : ℝ) / D ≤ sliceSuf σ δ d_r (Real.log 2 / Real.log 3) / sliceLen σ δ ∧
      sliceSuf σ δ d_r (Real.log 2 / Real.log 3) / sliceLen σ δ ≤ (ky_hi : ℝ) / D)
    (hw1_iv : (kw1_lo : ℝ) / D ≤ ξ / (2 * (sliceSuf σ δ d_r (Real.log 2 / Real.log 3) / sliceLen σ δ)) ∧
      ξ / (2 * (sliceSuf σ δ d_r (Real.log 2 / Real.log 3) / sliceLen σ δ)) ≤ (kw1_hi : ℝ) / D)
    (hw0_iv : (kw0_lo : ℝ) / D ≤ ξ / (2 * (1 - sliceSuf σ δ d_r (Real.log 2 / Real.log 3) / sliceLen σ δ)) ∧
      ξ / (2 * (1 - sliceSuf σ δ d_r (Real.log 2 / Real.log 3) / sliceLen σ δ)) ≤ (kw0_hi : ℝ) / D)
    (hq_iv : (kq_lo : ℝ) / D ≤ (sliceSuf σ δ d_r (Real.log 2 / Real.log 3) / sliceLen σ δ - ξ / 2) / (1 - ξ) ∧
      (sliceSuf σ δ d_r (Real.log 2 / Real.log 3) / sliceLen σ δ - ξ / 2) / (1 - ξ) ≤ (kq_hi : ℝ) / D)
    (hz_iv : (kz_lo : ℝ) / D ≤
        (Real.log 2 / Real.log 3) * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)) / (508 / 1000) ∧
      (Real.log 2 / Real.log 3) * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)) / (508 / 1000) ≤ (kz_hi : ℝ) / D)
    (hlx1 : (lx1 : ℝ) / scale ≤ -Real.logb 2 ((kx_hi : ℝ) / D))
    (hlx2 : (lx2 : ℝ) / scale ≤ -Real.logb 2 (((D - kx_lo : ℕ) : ℝ) / D))
    (hly1 : (ly1 : ℝ) / scale ≤ -Real.logb 2 ((ky_hi : ℝ) / D))
    (hly2 : (ly2 : ℝ) / scale ≤ -Real.logb 2 (((D - ky_lo : ℕ) : ℝ) / D))
    (hlw11 : (lw11 : ℝ) / scale ≤ -Real.logb 2 ((kw1_hi : ℝ) / D))
    (hlw12 : (lw12 : ℝ) / scale ≤ -Real.logb 2 (((D - kw1_lo : ℕ) : ℝ) / D))
    (hlw01 : (lw01 : ℝ) / scale ≤ -Real.logb 2 ((kw0_hi : ℝ) / D))
    (hlw02 : (lw02 : ℝ) / scale ≤ -Real.logb 2 (((D - kw0_lo : ℕ) : ℝ) / D))
    (hlq1 : (lq1 : ℝ) / scale ≤ -Real.logb 2 ((kq_hi : ℝ) / D))
    (hlq2 : (lq2 : ℝ) / scale ≤ -Real.logb 2 (((D - kq_lo : ℕ) : ℝ) / D))
    (hlz1 : (lz1 : ℝ) / scale ≤ -Real.logb 2 ((kz_hi : ℝ) / D))
    (hlz2 : (lz2 : ℝ) / scale ≤ -Real.logb 2 (((D - kz_lo : ℕ) : ℝ) / D))
    (hU_num :
      let Hx := ((kx_lo : ℝ) / D) * ((lx1 : ℝ) / scale) + (((D - kx_hi : ℕ) : ℝ) / D) * ((lx2 : ℝ) / scale)
      let Hy := ((ky_lo : ℝ) / D) * ((ly1 : ℝ) / scale) + (((D - ky_hi : ℕ) : ℝ) / D) * ((ly2 : ℝ) / scale)
      U_tgt < sliceRho σ δ * Hx + sliceLen σ δ * Hy)
    (hNM_num :
      let Hx := ((kx_lo : ℝ) / D) * ((lx1 : ℝ) / scale) + (((D - kx_hi : ℕ) : ℝ) / D) * ((lx2 : ℝ) / scale)
      let Hy := ((ky_lo : ℝ) / D) * ((ly1 : ℝ) / scale) + (((D - ky_hi : ℕ) : ℝ) / D) * ((ly2 : ℝ) / scale)
      let Hw1 := ((kw1_lo : ℝ) / D) * ((lw11 : ℝ) / scale) + (((D - kw1_hi : ℕ) : ℝ) / D) * ((lw12 : ℝ) / scale)
      let Hw0 := ((kw0_lo : ℝ) / D) * ((lw01 : ℝ) / scale) + (((D - kw0_hi : ℕ) : ℝ) / D) * ((lw02 : ℝ) / scale)
      let Hz := ((kz_lo : ℝ) / D) * ((lz1 : ℝ) / scale) + (((D - kz_hi : ℕ) : ℝ) / D) * ((lz2 : ℝ) / scale)
      NM_tgt < (sliceRho σ δ * Hx + sliceLen σ δ * Hy +
        ((ky_lo : ℝ) / D * sliceLen σ δ) * Hw1 +
        ((1 - (ky_hi : ℝ) / D) * sliceLen σ δ) * Hw0 +
        max 0 (sliceRho σ δ + d_r - 508 / 1000) + 1 / 10 ^ 7 +
        (508 / 1000) * Hz) / 2)
    (hFM_num :
      let Hx := ((kx_lo : ℝ) / D) * ((lx1 : ℝ) / scale) + (((D - kx_hi : ℕ) : ℝ) / D) * ((lx2 : ℝ) / scale)
      let Hq := ((kq_lo : ℝ) / D) * ((lq1 : ℝ) / scale) + (((D - kq_hi : ℕ) : ℝ) / D) * ((lq2 : ℝ) / scale)
      let Hz := ((kz_lo : ℝ) / D) * ((lz1 : ℝ) / scale) + (((D - kz_hi : ℕ) : ℝ) / D) * ((lz2 : ℝ) / scale)
      FM_tgt < (2 * (sliceRho σ δ * Hx) + ξ * sliceLen σ δ +
        (1 - ξ) * sliceLen σ δ * Hq + (508 / 1000) * Hz) / 2) :
    let p := Real.log 2 / Real.log 3
    U_tgt < contDirect σ δ d_r p ∧
    NM_tgt < contNearMenu σ δ d_r p ξ ∧
    FM_tgt < contFarMenu σ δ d_r p ξ := by
  intro p
  have hHx := binEntropy_ge_of_nat_cert hx_lo hx_hi hx_iv.1 hx_iv.2 hlx1 hlx2
  have hHy := binEntropy_ge_of_nat_cert hy_lo hy_hi hy_iv.1 hy_iv.2 hly1 hly2
  have hHw1 := binEntropy_ge_of_nat_cert hw1_lo hw1_hi hw1_iv.1 hw1_iv.2 hlw11 hlw12
  have hHw0 := binEntropy_ge_of_nat_cert hw0_lo hw0_hi hw0_iv.1 hw0_iv.2 hlw01 hlw02
  have hHq := binEntropy_ge_of_nat_cert hq_lo hq_hi hq_iv.1 hq_iv.2 hlq1 hlq2
  have hHz := binEntropy_ge_of_nat_cert hz_lo hz_hi hz_iv.1 hz_iv.2 hlz1 hlz2
  have hSuf_ge : (ky_lo : ℝ) / D * sliceLen σ δ ≤ sliceSuf σ δ d_r p := by
    have := mul_le_mul_of_nonneg_right hy_iv.1 hlen.le
    rwa [div_mul_cancel₀ _ hlen.ne'] at this
  have hComp_ge : (1 - (ky_hi : ℝ) / D) * sliceLen σ δ ≤ sliceLen σ δ - sliceSuf σ δ d_r p := by
    have := mul_le_mul_of_nonneg_right hy_iv.2 hlen.le
    rw [div_mul_cancel₀ _ hlen.ne'] at this
    linarith
  have hHw1_nn : 0 ≤ ((kw1_lo : ℝ) / D) * ((lw11 : ℝ) / scale) +
      (((D - kw1_hi : ℕ) : ℝ) / D) * ((lw12 : ℝ) / scale) := by positivity
  have hHw0_nn : 0 ≤ ((kw0_lo : ℝ) / D) * ((lw01 : ℝ) / scale) +
      (((D - kw0_hi : ℕ) : ℝ) / D) * ((lw02 : ℝ) / scale) := by positivity
  have hSuf_nn : 0 ≤ sliceSuf σ δ d_r p := le_trans (by positivity) hSuf_ge
  have hComp_nn : 0 ≤ sliceLen σ δ - sliceSuf σ δ d_r p := by
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle1 : (ky_hi : ℝ) / D ≤ 1 := (div_le_one hD_pos).mpr (by exact_mod_cast hy_hi.le)
    exact le_trans (mul_nonneg (by linarith) hlen.le) hComp_ge
  have hterm1 : ((ky_lo : ℝ) / D * sliceLen σ δ) *
      (((kw1_lo : ℝ) / D) * ((lw11 : ℝ) / scale) + (((D - kw1_hi : ℕ) : ℝ) / D) * ((lw12 : ℝ) / scale)) ≤
      sliceSuf σ δ d_r p * binEntropy (ξ / (2 * (sliceSuf σ δ d_r p / sliceLen σ δ))) :=
    mul_le_mul hSuf_ge hHw1 hHw1_nn hSuf_nn
  have hterm2 : ((1 - (ky_hi : ℝ) / D) * sliceLen σ δ) *
      (((kw0_lo : ℝ) / D) * ((lw01 : ℝ) / scale) + (((D - kw0_hi : ℕ) : ℝ) / D) * ((lw02 : ℝ) / scale)) ≤
      (sliceLen σ δ - sliceSuf σ δ d_r p) * binEntropy (ξ / (2 * (1 - sliceSuf σ δ d_r p / sliceLen σ δ))) :=
    mul_le_mul hComp_ge hHw0 hHw0_nn hComp_nn
  have h1ξ : 0 ≤ (1 - ξ) * sliceLen σ δ := mul_nonneg (by linarith) hlen.le
  refine ⟨?_, ?_, ?_⟩
  · unfold contDirect
    have h1 := mul_le_mul_of_nonneg_left hHx hrho.le
    have h2 := mul_le_mul_of_nonneg_left hHy hlen.le
    linarith
  · unfold contNearMenu contDirect contMenu
    have h1 := mul_le_mul_of_nonneg_left hHx hrho.le
    have h2 := mul_le_mul_of_nonneg_left hHy hlen.le
    have h3 := mul_le_mul_of_nonneg_left hHz (by norm_num : (0 : ℝ) ≤ 508 / 1000)
    dsimp only at hU_num hNM_num ⊢
    linarith
  · unfold contFarMenu contMenu
    have h1 := mul_le_mul_of_nonneg_left hHx hrho.le
    have h2 := mul_le_mul_of_nonneg_left hHq h1ξ
    have h3 := mul_le_mul_of_nonneg_left hHz (by norm_num : (0 : ℝ) ≤ 508 / 1000)
    dsimp only at hFM_num ⊢
    linarith

/-- Helper to lift a single `(σ, δ, d_r, ξ)` lower certificate into a global bound over ALL
valid trial tilts `(x, y, ξ', w₁, w₀, q, z₂)`. -/
private lemma global_min_gt_of_cont_bounds {σ δ d_r ξ T : ℝ}
    (hrho : 0 < sliceRho σ δ) (hlen : 0 < sliceLen σ δ)
    (hA0 : 0 < slicePref σ δ d_r (Real.log 2 / Real.log 3))
    (hA1 : slicePref σ δ d_r (Real.log 2 / Real.log 3) < sliceRho σ δ)
    (hJ0 : 0 < sliceSuf σ δ d_r (Real.log 2 / Real.log 3))
    (hJ1 : sliceSuf σ δ d_r (Real.log 2 / Real.log 3) < sliceLen σ δ)
    (hM0 : 0 < (Real.log 2 / Real.log 3) * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)))
    (hM1 : (Real.log 2 / Real.log 3) * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)) < 508 / 1000)
    (hξ0 : 0 < ξ)
    (hξ1 : ξ < 2 * (sliceSuf σ δ d_r (Real.log 2 / Real.log 3) / sliceLen σ δ) *
        (1 - sliceSuf σ δ d_r (Real.log 2 / Real.log 3) / sliceLen σ δ))
    (hU : T < contDirect σ δ d_r (Real.log 2 / Real.log 3))
    (hNM : T < contNearMenu σ δ d_r (Real.log 2 / Real.log 3) ξ)
    (hFM : T < contFarMenu σ δ d_r (Real.log 2 / Real.log 3) ξ) :
    let p := Real.log 2 / Real.log 3
    ∀ x y xi w₁ w₀ q z₂ : ℝ,
      0 < x → x < 1 → 0 < y → y < 1 →
      0 < w₁ → w₁ < 1 → 0 < w₀ → w₀ < 1 → w₁ + w₀ ≤ 1 →
      0 < q → q < 1 → 0 < z₂ → z₂ < 1 →
      T < min (sliceDirect σ δ d_r p x y)
        (max ((sliceNear σ δ d_r p x y xi w₁ w₀ + sliceMenu δ p z₂) / 2)
             ((sliceFar σ δ d_r p x xi q + sliceMenu δ p z₂) / 2)) := by
  intro p x y xi w₁ w₀ q z₂ hx0 hx1 hy0 hy1 hw10 hw11 hw00 hw01 hwsum hq0 hq1 hz0 hz1
  apply lt_min
  · exact lt_of_lt_of_le hU (sliceDirect_ge_contDirect hrho hlen hA0 hA1 hJ0 hJ1 hx0 hx1 hy0 hy1)
  · have hmin := sliceColl_ge_min_cont (ξ := xi) hrho hlen hA0 hA1 hJ0 hJ1 hM0 hM1 hξ0 hξ1
      hx0 hx1 hy0 hy1 hw10 hw11 hw00 hw01 hwsum hq0 hq1 hz0 hz1
    exact lt_of_lt_of_le (lt_min hNM hFM) hmin

/-- Shared `(x, y, z₂)` entropy enclosures at `(0.01030, 0.00806)`, `σ = 10⁻⁷`. -/
private lemma saddle_a1_base_certs :
    let σ : ℝ := 1 / 10 ^ 7
    let δ : ℝ := 103 / 10000
    let d_r : ℝ := 806 / 100000
    let p := Real.log 2 / Real.log 3
    (94180500911 / 10 ^ 11 : ℝ) < binEntropy (slicePref σ δ d_r p / sliceRho σ δ) ∧
    binEntropy (slicePref σ δ d_r p / sliceRho σ δ) < 94180500924 / 10 ^ 11 ∧
    (94773382901 / 10 ^ 11 : ℝ) < binEntropy (sliceSuf σ δ d_r p / sliceLen σ δ) ∧
    binEntropy (sliceSuf σ δ d_r p / sliceLen σ δ) < 94773382926 / 10 ^ 11 ∧
    (95934711639 / 10 ^ 11 : ℝ) <
      binEntropy (p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)) / (508 / 1000)) ∧
    binEntropy (p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)) / (508 / 1000)) <
      95934711655 / 10 ^ 11 := by
  intro σ δ d_r p
  have hp := log3_two_11d
  have hrho : sliceRho σ δ = 5023004 / 10 ^ 7 := by unfold sliceRho; dsimp [σ, δ]; norm_num
  have hlen : sliceLen σ δ = 4976996 / 10 ^ 7 := by unfold sliceLen; rw [hrho]; norm_num
  have hA_eq : slicePref σ δ d_r p = p * (5103604 / 10 ^ 7) := by
    unfold slicePref; rw [hrho]; dsimp [d_r]; ring
  have hJ_eq : sliceSuf σ δ d_r p = p * (4999396 / 10 ^ 7) := by
    unfold sliceSuf; rw [hA_eq]; dsimp [δ]; ring
  have hx_iv : (64105376265 : ℝ) / 10 ^ 11 ≤ slicePref σ δ d_r p / sliceRho σ δ ∧
      slicePref σ δ d_r p / sliceRho σ δ ≤ (64105376267 : ℝ) / 10 ^ 11 := by
    rw [hA_eq, hrho]; constructor <;> linarith [hp.1, hp.2]
  have hy_iv : (63376938342 : ℝ) / 10 ^ 11 ≤ sliceSuf σ δ d_r p / sliceLen σ δ ∧
      sliceSuf σ δ d_r p / sliceLen σ δ ≤ (63376938346 : ℝ) / 10 ^ 11 := by
    rw [hJ_eq, hlen]; constructor <;> linarith [hp.1, hp.2]
  have hz_iv : (61813709292 : ℝ) / 10 ^ 11 ≤
      p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)) / (508 / 1000) ∧
      p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)) / (508 / 1000) ≤ (61813709294 : ℝ) / 10 ^ 11 := by
    dsimp [δ]; constructor <;> linarith [hp.1, hp.2]
  have hHx_lo := binEntropy_ge_of_nat_cert (z := slicePref σ δ d_r p / sliceRho σ δ)
    (k_lo := 64105376265) (k_hi := 64105376267) (D := 10 ^ 11)
    (lo1 := 64148273975) (lo2 := 147816032024) (scale := 10 ^ 11)
    (by decide) (by decide) (by push_cast; linarith [hx_iv.1]) (by push_cast; linarith [hx_iv.2])
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
  have hHx_hi := binEntropy_le_of_nat_cert (z := slicePref σ δ d_r p / sliceRho σ δ)
    (k_lo := 64105376265) (k_hi := 64105376267) (D := 10 ^ 11)
    (hi1 := 64148273983) (hi2 := 147816032033) (scale := 10 ^ 11)
    (by decide) (by decide) (by push_cast; linarith [hx_iv.1]) (by push_cast; linarith [hx_iv.2])
    (neg_logb2_le_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_le_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
  have hHy_lo := binEntropy_ge_of_nat_cert (z := sliceSuf σ δ d_r p / sliceLen σ δ)
    (k_lo := 63376938342) (k_hi := 63376938346) (D := 10 ^ 11)
    (lo1 := 65797012808) (lo2 := 144917569058) (scale := 10 ^ 11)
    (by decide) (by decide) (by push_cast; linarith [hy_iv.1]) (by push_cast; linarith [hy_iv.2])
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
  have hHy_hi := binEntropy_le_of_nat_cert (z := sliceSuf σ δ d_r p / sliceLen σ δ)
    (k_lo := 63376938342) (k_hi := 63376938346) (D := 10 ^ 11)
    (hi1 := 65797012822) (hi2 := 144917569075) (scale := 10 ^ 11)
    (by decide) (by decide) (by push_cast; linarith [hy_iv.1]) (by push_cast; linarith [hy_iv.2])
    (neg_logb2_le_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_le_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
  have hHz_lo := binEntropy_ge_of_nat_cert
    (z := p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)) / (508 / 1000))
    (k_lo := 61813709292) (k_hi := 61813709294) (D := 10 ^ 11)
    (lo1 := 69400125446) (lo2 := 138887330682) (scale := 10 ^ 11)
    (by decide) (by decide) (by push_cast; linarith [hz_iv.1]) (by push_cast; linarith [hz_iv.2])
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
  have hHz_hi := binEntropy_le_of_nat_cert
    (z := p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)) / (508 / 1000))
    (k_lo := 61813709292) (k_hi := 61813709294) (D := 10 ^ 11)
    (hi1 := 69400125459) (hi2 := 138887330690) (scale := 10 ^ 11)
    (by decide) (by decide) (by push_cast; linarith [hz_iv.1]) (by push_cast; linarith [hz_iv.2])
    (neg_logb2_le_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_le_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
  exact ⟨lt_of_lt_of_le (by norm_num) hHx_lo, lt_of_le_of_lt hHx_hi (by norm_num),
         lt_of_lt_of_le (by norm_num) hHy_lo, lt_of_le_of_lt hHy_hi (by norm_num),
         lt_of_lt_of_le (by norm_num) hHz_lo, lt_of_le_of_lt hHz_hi (by norm_num)⟩

/-- Lower-anchor `ξ_lo = 363770265 / 10^9` entropy enclosures at `(0.01030, 0.00806)`. -/
private lemma saddle_a1_lo_certs :
    let σ : ℝ := 1 / 10 ^ 7
    let δ : ℝ := 103 / 10000
    let d_r : ℝ := 806 / 100000
    let p := Real.log 2 / Real.log 3
    let ξ_lo : ℝ := 363770265 / 10 ^ 9
    0 ≤ binEntropy (ξ_lo / (2 * (sliceSuf σ δ d_r p / sliceLen σ δ))) ∧
    binEntropy (ξ_lo / (2 * (sliceSuf σ δ d_r p / sliceLen σ δ))) < 86480051370 / 10 ^ 11 ∧
    0 ≤ binEntropy (ξ_lo / (2 * (1 - sliceSuf σ δ d_r p / sliceLen σ δ))) ∧
    binEntropy (ξ_lo / (2 * (1 - sliceSuf σ δ d_r p / sliceLen σ δ))) < 99996744409 / 10 ^ 11 ∧
    (86839385326 / 10 ^ 11 : ℝ) < binEntropy ((sliceSuf σ δ d_r p / sliceLen σ δ - ξ_lo / 2) / (1 - ξ_lo)) ∧
    binEntropy ((sliceSuf σ δ d_r p / sliceLen σ δ - ξ_lo / 2) / (1 - ξ_lo)) < 86839385373 / 10 ^ 11 := by
  intro σ δ d_r p ξ_lo
  have hp := log3_two_11d
  have hrho : sliceRho σ δ = 5023004 / 10 ^ 7 := by unfold sliceRho; dsimp [σ, δ]; norm_num
  have hlen : sliceLen σ δ = 4976996 / 10 ^ 7 := by unfold sliceLen; rw [hrho]; norm_num
  have hA_eq : slicePref σ δ d_r p = p * (5103604 / 10 ^ 7) := by
    unfold slicePref; rw [hrho]; dsimp [d_r]; ring
  have hJ_eq : sliceSuf σ δ d_r p = p * (4999396 / 10 ^ 7) := by
    unfold sliceSuf; rw [hA_eq]; dsimp [δ]; ring
  have hw1_lo_iv : (28698945901 : ℝ) / 10 ^ 11 ≤ ξ_lo / (2 * (sliceSuf σ δ d_r p / sliceLen σ δ)) ∧
      ξ_lo / (2 * (sliceSuf σ δ d_r p / sliceLen σ δ)) ≤ (28698945904 : ℝ) / 10 ^ 11 := by
    rw [hJ_eq, hlen]
    have hpos : (0 : ℝ) < 2 * (p * (4999396 / 10 ^ 7) / (4976996 / 10 ^ 7)) := by linarith [hp.1]
    constructor
    · rw [div_le_div_iff₀ (by positivity) hpos]; dsimp [ξ_lo]; linarith [hp.2]
    · rw [div_le_div_iff₀ hpos (by positivity)]; dsimp [ξ_lo]; linarith [hp.1]
  have hw0_lo_iv : (49664098048 : ℝ) / 10 ^ 11 ≤ ξ_lo / (2 * (1 - sliceSuf σ δ d_r p / sliceLen σ δ)) ∧
      ξ_lo / (2 * (1 - sliceSuf σ δ d_r p / sliceLen σ δ)) ≤ (49664098053 : ℝ) / 10 ^ 11 := by
    rw [hJ_eq, hlen]
    have hpos : (0 : ℝ) < 2 * (1 - p * (4999396 / 10 ^ 7) / (4976996 / 10 ^ 7)) := by linarith [hp.2]
    constructor
    · rw [div_le_div_iff₀ (by positivity) hpos]; dsimp [ξ_lo]; linarith [hp.1]
    · rw [div_le_div_iff₀ hpos (by positivity)]; dsimp [ξ_lo]; linarith [hp.2]
  have hq_lo_iv : (71025327183 : ℝ) / 10 ^ 11 ≤ (sliceSuf σ δ d_r p / sliceLen σ δ - ξ_lo / 2) / (1 - ξ_lo) ∧
      (sliceSuf σ δ d_r p / sliceLen σ δ - ξ_lo / 2) / (1 - ξ_lo) ≤ (71025327189 : ℝ) / 10 ^ 11 := by
    rw [hJ_eq, hlen]
    constructor
    · dsimp [ξ_lo]; rw [le_div_iff₀ (by norm_num)]; linarith [hp.1]
    · dsimp [ξ_lo]; rw [div_le_iff₀ (by norm_num)]; linarith [hp.2]
  have hHw1_lo_hi := binEntropy_le_of_nat_cert
    (z := ξ_lo / (2 * (sliceSuf σ δ d_r p / sliceLen σ δ)))
    (k_lo := 28698945901) (k_hi := 28698945904) (D := 10 ^ 11)
    (hi1 := 180093034655) (hi2 := 48800468964) (scale := 10 ^ 11)
    (by decide) (by decide) (by push_cast; linarith [hw1_lo_iv.1]) (by push_cast; linarith [hw1_lo_iv.2])
    (neg_logb2_le_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_le_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
  have hHw0_lo_hi := binEntropy_le_of_nat_cert
    (z := ξ_lo / (2 * (1 - sliceSuf σ δ d_r p / sliceLen σ δ)))
    (k_lo := 49664098048) (k_hi := 49664098053) (D := 10 ^ 11)
    (hi1 := 100972478405) (hi2 := 99034032954) (scale := 10 ^ 11)
    (by decide) (by decide) (by push_cast; linarith [hw0_lo_iv.1]) (by push_cast; linarith [hw0_lo_iv.2])
    (neg_logb2_le_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_le_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
  have hHq_lo_lo := binEntropy_ge_of_nat_cert
    (z := (sliceSuf σ δ d_r p / sliceLen σ δ - ξ_lo / 2) / (1 - ξ_lo))
    (k_lo := 71025327183) (k_hi := 71025327189) (D := 10 ^ 11)
    (lo1 := 49359452246) (lo2 := 178713572403) (scale := 10 ^ 11)
    (by decide) (by decide) (by push_cast; linarith [hq_lo_iv.1]) (by push_cast; linarith [hq_lo_iv.2])
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
  have hHq_lo_hi := binEntropy_le_of_nat_cert
    (z := (sliceSuf σ δ d_r p / sliceLen σ δ - ξ_lo / 2) / (1 - ξ_lo))
    (k_lo := 71025327183) (k_hi := 71025327189) (D := 10 ^ 11)
    (hi1 := 49359452259) (hi2 := 178713572483) (scale := 10 ^ 11)
    (by decide) (by decide) (by push_cast; linarith [hq_lo_iv.1]) (by push_cast; linarith [hq_lo_iv.2])
    (neg_logb2_le_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_le_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
  have hHw1_nn : 0 ≤ binEntropy (ξ_lo / (2 * (sliceSuf σ δ d_r p / sliceLen σ δ))) := by
    have h1 : 0 < ξ_lo / (2 * (sliceSuf σ δ d_r p / sliceLen σ δ)) := by linarith [hw1_lo_iv.1]
    have h2 : ξ_lo / (2 * (sliceSuf σ δ d_r p / sliceLen σ δ)) < 1 := by linarith [hw1_lo_iv.2]
    unfold binEntropy crossEntropy
    have hl1 : Real.logb 2 (ξ_lo / (2 * (sliceSuf σ δ d_r p / sliceLen σ δ))) ≤ 0 :=
      Real.logb_nonpos (by norm_num) h1.le h2.le
    have hl2 : Real.logb 2 (1 - ξ_lo / (2 * (sliceSuf σ δ d_r p / sliceLen σ δ))) ≤ 0 :=
      Real.logb_nonpos (by norm_num) (by linarith) (by linarith)
    nlinarith
  have hHw0_nn : 0 ≤ binEntropy (ξ_lo / (2 * (1 - sliceSuf σ δ d_r p / sliceLen σ δ))) := by
    have h1 : 0 < ξ_lo / (2 * (1 - sliceSuf σ δ d_r p / sliceLen σ δ)) := by linarith [hw0_lo_iv.1]
    have h2 : ξ_lo / (2 * (1 - sliceSuf σ δ d_r p / sliceLen σ δ)) < 1 := by linarith [hw0_lo_iv.2]
    unfold binEntropy crossEntropy
    have hl1 : Real.logb 2 (ξ_lo / (2 * (1 - sliceSuf σ δ d_r p / sliceLen σ δ))) ≤ 0 :=
      Real.logb_nonpos (by norm_num) h1.le h2.le
    have hl2 : Real.logb 2 (1 - ξ_lo / (2 * (1 - sliceSuf σ δ d_r p / sliceLen σ δ))) ≤ 0 :=
      Real.logb_nonpos (by norm_num) (by linarith) (by linarith)
    nlinarith
  exact ⟨hHw1_nn, lt_of_le_of_lt hHw1_lo_hi (by norm_num),
         hHw0_nn, lt_of_le_of_lt hHw0_lo_hi (by norm_num),
         lt_of_lt_of_le (by norm_num) hHq_lo_lo, lt_of_le_of_lt hHq_lo_hi (by norm_num)⟩

/-- Upper-anchor `ξ_hi = 363770272 / 10^9` entropy enclosures at `(0.01030, 0.00806)`. -/
private lemma saddle_a1_hi_certs :
    let σ : ℝ := 1 / 10 ^ 7
    let δ : ℝ := 103 / 10000
    let d_r : ℝ := 806 / 100000
    let p := Real.log 2 / Real.log 3
    let ξ_hi : ℝ := 363770272 / 10 ^ 9
    (86480052062 / 10 ^ 11 : ℝ) < binEntropy (ξ_hi / (2 * (sliceSuf σ δ d_r p / sliceLen σ δ))) ∧
    (99996743739 / 10 ^ 11 : ℝ) < binEntropy (ξ_hi / (2 * (1 - sliceSuf σ δ d_r p / sliceLen σ δ))) ∧
    (86839385025 / 10 ^ 11 : ℝ) < binEntropy ((sliceSuf σ δ d_r p / sliceLen σ δ - ξ_hi / 2) / (1 - ξ_hi)) ∧
    binEntropy ((sliceSuf σ δ d_r p / sliceLen σ δ - ξ_hi / 2) / (1 - ξ_hi)) < 86839385073 / 10 ^ 11 := by
  intro σ δ d_r p ξ_hi
  have hp := log3_two_11d
  have hrho : sliceRho σ δ = 5023004 / 10 ^ 7 := by unfold sliceRho; dsimp [σ, δ]; norm_num
  have hlen : sliceLen σ δ = 4976996 / 10 ^ 7 := by unfold sliceLen; rw [hrho]; norm_num
  have hA_eq : slicePref σ δ d_r p = p * (5103604 / 10 ^ 7) := by
    unfold slicePref; rw [hrho]; dsimp [d_r]; ring
  have hJ_eq : sliceSuf σ δ d_r p = p * (4999396 / 10 ^ 7) := by
    unfold sliceSuf; rw [hA_eq]; dsimp [δ]; ring
  have hw1_hi_iv : (28698946454 : ℝ) / 10 ^ 11 ≤ ξ_hi / (2 * (sliceSuf σ δ d_r p / sliceLen σ δ)) ∧
      ξ_hi / (2 * (sliceSuf σ δ d_r p / sliceLen σ δ)) ≤ (28698946456 : ℝ) / 10 ^ 11 := by
    rw [hJ_eq, hlen]
    have hpos : (0 : ℝ) < 2 * (p * (4999396 / 10 ^ 7) / (4976996 / 10 ^ 7)) := by linarith [hp.1]
    constructor
    · rw [div_le_div_iff₀ (by positivity) hpos]; dsimp [ξ_hi]; linarith [hp.2]
    · rw [div_le_div_iff₀ hpos (by positivity)]; dsimp [ξ_hi]; linarith [hp.1]
  have hw0_hi_iv : (49664099004 : ℝ) / 10 ^ 11 ≤ ξ_hi / (2 * (1 - sliceSuf σ δ d_r p / sliceLen σ δ)) ∧
      ξ_hi / (2 * (1 - sliceSuf σ δ d_r p / sliceLen σ δ)) ≤ (49664099009 : ℝ) / 10 ^ 11 := by
    rw [hJ_eq, hlen]
    have hpos : (0 : ℝ) < 2 * (1 - p * (4999396 / 10 ^ 7) / (4976996 / 10 ^ 7)) := by linarith [hp.2]
    constructor
    · rw [div_le_div_iff₀ (by positivity) hpos]; dsimp [ξ_hi]; linarith [hp.1]
    · rw [div_le_div_iff₀ hpos (by positivity)]; dsimp [ξ_hi]; linarith [hp.2]
  have hq_hi_iv : (71025327415 : ℝ) / 10 ^ 11 ≤ (sliceSuf σ δ d_r p / sliceLen σ δ - ξ_hi / 2) / (1 - ξ_hi) ∧
      (sliceSuf σ δ d_r p / sliceLen σ δ - ξ_hi / 2) / (1 - ξ_hi) ≤ (71025327421 : ℝ) / 10 ^ 11 := by
    rw [hJ_eq, hlen]
    constructor
    · dsimp [ξ_hi]; rw [le_div_iff₀ (by norm_num)]; linarith [hp.1]
    · dsimp [ξ_hi]; rw [div_le_iff₀ (by norm_num)]; linarith [hp.2]
  have hHw1_hi_lo := binEntropy_ge_of_nat_cert
    (z := ξ_hi / (2 * (sliceSuf σ δ d_r p / sliceLen σ δ)))
    (k_lo := 28698946454) (k_hi := 28698946456) (D := 10 ^ 11)
    (lo1 := 180093031800) (lo2 := 48800470076) (scale := 10 ^ 11)
    (by decide) (by decide) (by push_cast; linarith [hw1_hi_iv.1]) (by push_cast; linarith [hw1_hi_iv.2])
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
  have hHw0_hi_lo := binEntropy_ge_of_nat_cert
    (z := ξ_hi / (2 * (1 - sliceSuf σ δ d_r p / sliceLen σ δ)))
    (k_lo := 49664099004) (k_hi := 49664099009) (D := 10 ^ 11)
    (lo1 := 100972475612) (lo2 := 99034034363) (scale := 10 ^ 11)
    (by decide) (by decide) (by push_cast; linarith [hw0_hi_iv.1]) (by push_cast; linarith [hw0_hi_iv.2])
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
  have hHq_hi_lo := binEntropy_ge_of_nat_cert
    (z := (sliceSuf σ δ d_r p / sliceLen σ δ - ξ_hi / 2) / (1 - ξ_hi))
    (k_lo := 71025327415) (k_hi := 71025327421) (D := 10 ^ 11)
    (lo1 := 49359451774) (lo2 := 178713573558) (scale := 10 ^ 11)
    (by decide) (by decide) (by push_cast; linarith [hq_hi_iv.1]) (by push_cast; linarith [hq_hi_iv.2])
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
  have hHq_hi_hi := binEntropy_le_of_nat_cert
    (z := (sliceSuf σ δ d_r p / sliceLen σ δ - ξ_hi / 2) / (1 - ξ_hi))
    (k_lo := 71025327415) (k_hi := 71025327421) (D := 10 ^ 11)
    (hi1 := 49359451788) (hi2 := 178713573639) (scale := 10 ^ 11)
    (by decide) (by decide) (by push_cast; linarith [hq_hi_iv.1]) (by push_cast; linarith [hq_hi_iv.2])
    (neg_logb2_le_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_le_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
  exact ⟨lt_of_lt_of_le (by norm_num) hHw1_hi_lo, lt_of_lt_of_le (by norm_num) hHw0_hi_lo,
         lt_of_lt_of_le (by norm_num) hHq_hi_lo, lt_of_le_of_lt hHq_hi_hi (by norm_num)⟩

/-- Certificate at Draft 3's critical ridge `(0.01030, 0.00806)`, `σ = 10⁻⁷`:
proves the exact crossing bracket `944756372 / 10^9 < V_coll < 944756373 / 10^9` and
`94475578 / 10^8 < contDirect`. -/
private lemma saddle_a1_cert :
    let σ : ℝ := 1 / 10 ^ 7
    let δ : ℝ := 103 / 10000
    let d_r : ℝ := 806 / 100000
    let p := Real.log 2 / Real.log 3
    let ξ_lo : ℝ := 363770265 / 10 ^ 9
    let ξ_hi : ℝ := 363770272 / 10 ^ 9
    (94475578 / 10 ^ 8 : ℝ) < contDirect σ δ d_r p ∧
    contNearMenu σ δ d_r p ξ_lo < contFarMenu σ δ d_r p ξ_lo ∧
    contFarMenu σ δ d_r p ξ_lo < 944756373 / 10 ^ 9 ∧
    (944756372 / 10 ^ 9 : ℝ) < contFarMenu σ δ d_r p ξ_hi ∧
    contFarMenu σ δ d_r p ξ_hi < contNearMenu σ δ d_r p ξ_hi := by
  intro σ δ d_r p ξ_lo ξ_hi
  have hp := log3_two_11d
  have hrho : sliceRho σ δ = 5023004 / 10 ^ 7 := by unfold sliceRho; dsimp [σ, δ]; norm_num
  have hlen : sliceLen σ δ = 4976996 / 10 ^ 7 := by unfold sliceLen; rw [hrho]; norm_num
  have hA_eq : slicePref σ δ d_r p = p * (5103604 / 10 ^ 7) := by
    unfold slicePref; rw [hrho]; dsimp [d_r]; ring
  have hJ_eq : sliceSuf σ δ d_r p = p * (4999396 / 10 ^ 7) := by
    unfold sliceSuf; rw [hA_eq]; dsimp [δ]; ring
  obtain ⟨hHx_lo, hHx_hi, hHy_lo, hHy_hi, hHz_lo, hHz_hi⟩ := saddle_a1_base_certs
  obtain ⟨hHw1_nn, hHw1_lo_hi, hHw0_nn, hHw0_lo_hi, hHq_lo_lo, hHq_lo_hi⟩ := saddle_a1_lo_certs
  obtain ⟨hHw1_hi_lo, hHw0_hi_lo, hHq_hi_lo, hHq_hi_hi⟩ := saddle_a1_hi_certs
  set Hx := binEntropy (slicePref σ δ d_r p / sliceRho σ δ) with hHx_def
  set Hy := binEntropy (sliceSuf σ δ d_r p / sliceLen σ δ) with hHy_def
  set Hz := binEntropy (p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)) / (508 / 1000)) with hHz_def
  set Hw1_lo := binEntropy (ξ_lo / (2 * (sliceSuf σ δ d_r p / sliceLen σ δ))) with hHw1_lo_def
  set Hw0_lo := binEntropy (ξ_lo / (2 * (1 - sliceSuf σ δ d_r p / sliceLen σ δ))) with hHw0_lo_def
  set Hq_lo := binEntropy ((sliceSuf σ δ d_r p / sliceLen σ δ - ξ_lo / 2) / (1 - ξ_lo)) with hHq_lo_def
  set Hw1_hi := binEntropy (ξ_hi / (2 * (sliceSuf σ δ d_r p / sliceLen σ δ))) with hHw1_hi_def
  set Hw0_hi := binEntropy (ξ_hi / (2 * (1 - sliceSuf σ δ d_r p / sliceLen σ δ))) with hHw0_hi_def
  set Hq_hi := binEntropy ((sliceSuf σ δ d_r p / sliceLen σ δ - ξ_hi / 2) / (1 - ξ_hi)) with hHq_hi_def
  change (94180500911 / 10 ^ 11 : ℝ) < Hx at hHx_lo
  change Hx < 94180500924 / 10 ^ 11 at hHx_hi
  change (94773382901 / 10 ^ 11 : ℝ) < Hy at hHy_lo
  change Hy < 94773382926 / 10 ^ 11 at hHy_hi
  change (95934711639 / 10 ^ 11 : ℝ) < Hz at hHz_lo
  change Hz < 95934711655 / 10 ^ 11 at hHz_hi
  change 0 ≤ Hw1_lo at hHw1_nn
  change Hw1_lo < 86480051370 / 10 ^ 11 at hHw1_lo_hi
  change 0 ≤ Hw0_lo at hHw0_nn
  change Hw0_lo < 99996744409 / 10 ^ 11 at hHw0_lo_hi
  change (86839385326 / 10 ^ 11 : ℝ) < Hq_lo at hHq_lo_lo
  change Hq_lo < 86839385373 / 10 ^ 11 at hHq_lo_hi
  change (86480052062 / 10 ^ 11 : ℝ) < Hw1_hi at hHw1_hi_lo
  change (99996743739 / 10 ^ 11 : ℝ) < Hw0_hi at hHw0_hi_lo
  change (86839385025 / 10 ^ 11 : ℝ) < Hq_hi at hHq_hi_lo
  change Hq_hi < 86839385073 / 10 ^ 11 at hHq_hi_hi
  have hrec : max (0 : ℝ) (sliceRho σ δ + d_r - 508 / 1000) = 23604 / 10 ^ 7 := by
    rw [hrho]; dsimp [d_r]; norm_num
  have hJ_tight :
      (315426768627 / 10 ^ 12 : ℝ) < sliceSuf σ δ d_r p ∧
      sliceSuf σ δ d_r p < 315426768633 / 10 ^ 12 := by
    rw [hJ_eq]; constructor <;> linarith only [hp.1, hp.2]
  have hU_eq : contDirect σ δ d_r p = sliceRho σ δ * Hx + sliceLen σ δ * Hy := rfl
  have hNM_lo_eq : contNearMenu σ δ d_r p ξ_lo =
      (contDirect σ δ d_r p + sliceSuf σ δ d_r p * Hw1_lo +
        (sliceLen σ δ - sliceSuf σ δ d_r p) * Hw0_lo +
        max 0 (sliceRho σ δ + d_r - 508 / 1000) + 1 / 10 ^ 7 + (508 / 1000) * Hz) / 2 := rfl
  have hFM_lo_eq : contFarMenu σ δ d_r p ξ_lo =
      (2 * (sliceRho σ δ * Hx) + ξ_lo * sliceLen σ δ +
        (1 - ξ_lo) * sliceLen σ δ * Hq_lo + (508 / 1000) * Hz) / 2 := rfl
  have hFM_hi_eq : contFarMenu σ δ d_r p ξ_hi =
      (2 * (sliceRho σ δ * Hx) + ξ_hi * sliceLen σ δ +
        (1 - ξ_hi) * sliceLen σ δ * Hq_hi + (508 / 1000) * Hz) / 2 := rfl
  have hNM_hi_eq : contNearMenu σ δ d_r p ξ_hi =
      (contDirect σ δ d_r p + sliceSuf σ δ d_r p * Hw1_hi +
        (sliceLen σ δ - sliceSuf σ δ d_r p) * Hw0_hi +
        max 0 (sliceRho σ δ + d_r - 508 / 1000) + 1 / 10 ^ 7 + (508 / 1000) * Hz) / 2 := rfl
  have hξ_lo : ξ_lo = 363770265 / 10 ^ 9 := rfl
  have hξ_hi : ξ_hi = 363770272 / 10 ^ 9 := rfl
  have hU_gt : (94475578 / 10 ^ 8 : ℝ) < contDirect σ δ d_r p := by
    rw [hU_eq, hrho, hlen]; linarith only [hHx_lo, hHy_lo]
  have hU_le : contDirect σ δ d_r p < 9447557806 / 10 ^ 10 := by
    rw [hU_eq, hrho, hlen]; linarith only [hHx_hi, hHy_hi]
  have hNM_lo_lt : contNearMenu σ δ d_r p ξ_lo < 9447563724 / 10 ^ 10 := by
    rw [hNM_lo_eq, hrec]
    have h1 := mul_le_mul hJ_tight.2.le hHw1_lo_hi.le hHw1_nn (by norm_num)
    have h2 := mul_le_mul (show sliceLen σ δ - sliceSuf σ δ d_r p ≤
      4976996 / 10 ^ 7 - 315426768627 / 10 ^ 12 by rw [hlen]; exact sub_le_sub_left hJ_tight.1.le _)
      hHw0_lo_hi.le hHw0_nn (by norm_num)
    linarith only [hU_le, h1, h2, hHz_hi]
  have hFM_lo_gt : (9447563726 / 10 ^ 10 : ℝ) < contFarMenu σ δ d_r p ξ_lo := by
    rw [hFM_lo_eq, hrho, hlen, hξ_lo]; linarith only [hHx_lo, hHq_lo_lo, hHz_lo]
  have hFM_lo_lt : contFarMenu σ δ d_r p ξ_lo < 944756373 / 10 ^ 9 := by
    rw [hFM_lo_eq, hrho, hlen, hξ_lo]; linarith only [hHx_hi, hHq_lo_hi, hHz_hi]
  have hFM_hi_gt : (944756372 / 10 ^ 9 : ℝ) < contFarMenu σ δ d_r p ξ_hi := by
    rw [hFM_hi_eq, hrho, hlen, hξ_hi]; linarith only [hHx_lo, hHq_hi_lo, hHz_lo]
  have hFM_hi_lt : contFarMenu σ δ d_r p ξ_hi < 9447563726 / 10 ^ 10 := by
    rw [hFM_hi_eq, hrho, hlen, hξ_hi]; linarith only [hHx_hi, hHq_hi_hi, hHz_hi]
  have hNM_hi_gt : (9447563726 / 10 ^ 10 : ℝ) < contNearMenu σ δ d_r p ξ_hi := by
    rw [hNM_hi_eq, hrec]
    have h1 := mul_le_mul hJ_tight.1.le hHw1_hi_lo.le (by norm_num)
      (le_trans (by norm_num) hJ_tight.1.le)
    have h2 := mul_le_mul (show 4976996 / 10 ^ 7 - 315426768633 / 10 ^ 12 ≤
      sliceLen σ δ - sliceSuf σ δ d_r p by rw [hlen]; exact sub_le_sub_left hJ_tight.2.le _)
      hHw0_hi_lo.le (by norm_num) (sub_nonneg.mpr (hJ_tight.2.le.trans (by rw [hlen]; norm_num)))
    have hU_lo : (9447557804 / 10 ^ 10 : ℝ) < contDirect σ δ d_r p := by
      rw [hU_eq, hrho, hlen]; linarith only [hHx_lo, hHy_lo]
    linarith only [hU_lo, h1, h2, hHz_lo]
  exact ⟨hU_gt, hNM_lo_lt.trans (lt_trans (by norm_num) hFM_lo_gt), hFM_lo_lt, hFM_hi_gt,
    hFM_hi_lt.trans hNM_hi_gt⟩

/-- Certificate at Draft 2's balanced minimax ridge `(0.010300, 0.008046)`, `σ = 10⁻⁷`:
simultaneous `U, NM, FM > 94475618 / 10^8`. -/
private lemma saddle_a2_lower :
    let σ : ℝ := 1 / 10 ^ 7
    let δ : ℝ := 10300 / 10 ^ 6
    let d_r : ℝ := 8046 / 10 ^ 6
    let p := Real.log 2 / Real.log 3
    ∀ x y xi w₁ w₀ q z₂ : ℝ,
      0 < x → x < 1 → 0 < y → y < 1 →
      0 < w₁ → w₁ < 1 → 0 < w₀ → w₀ < 1 → w₁ + w₀ ≤ 1 →
      0 < q → q < 1 → 0 < z₂ → z₂ < 1 →
      (94475618 / 10 ^ 8 : ℝ) < min (sliceDirect σ δ d_r p x y)
        (max ((sliceNear σ δ d_r p x y xi w₁ w₀ + sliceMenu δ p z₂) / 2)
             ((sliceFar σ δ d_r p x xi q + sliceMenu δ p z₂) / 2)) := by
  intro σ δ d_r p
  have hp := log3_two_11d
  have hrho : sliceRho σ δ = 5023004 / 10 ^ 7 := by unfold sliceRho; dsimp [σ, δ]; norm_num
  have hlen : sliceLen σ δ = 4976996 / 10 ^ 7 := by unfold sliceLen; rw [hrho]; norm_num
  have hA_eq : slicePref σ δ d_r p = p * (5103464 / 10 ^ 7) := by
    unfold slicePref; rw [hrho]; dsimp [d_r]; ring
  have hJ_eq : sliceSuf σ δ d_r p = p * (4999536 / 10 ^ 7) := by
    unfold sliceSuf; rw [hA_eq]; dsimp [δ]; ring
  have hx_iv : (64103617752 : ℝ) / 10 ^ 11 ≤ slicePref σ δ d_r p / sliceRho σ δ ∧
      slicePref σ δ d_r p / sliceRho σ δ ≤ (64103617754 : ℝ) / 10 ^ 11 := by
    rw [hA_eq, hrho]; constructor <;> linarith [hp.1, hp.2]
  have hy_iv : (63378713111 : ℝ) / 10 ^ 11 ≤ sliceSuf σ δ d_r p / sliceLen σ δ ∧
      sliceSuf σ δ d_r p / sliceLen σ δ ≤ (63378713115 : ℝ) / 10 ^ 11 := by
    rw [hJ_eq, hlen]; constructor <;> linarith [hp.1, hp.2]
  have hz_iv : (61813709292 : ℝ) / 10 ^ 11 ≤
      p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)) / (508 / 1000) ∧
      p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)) / (508 / 1000) ≤ (61813709294 : ℝ) / 10 ^ 11 := by
    dsimp [δ]; constructor <;> linarith [hp.1, hp.2]
  set ξ : ℝ := 3638236 / 10 ^ 7
  have hw1_iv : (28702349899 : ℝ) / 10 ^ 11 ≤ ξ / (2 * (sliceSuf σ δ d_r p / sliceLen σ δ)) ∧
      ξ / (2 * (sliceSuf σ δ d_r p / sliceLen σ δ)) ≤ (28702349902 : ℝ) / 10 ^ 11 := by
    rw [hJ_eq, hlen]
    have hpos : (0 : ℝ) < 2 * (p * (4999536 / 10 ^ 7) / (4976996 / 10 ^ 7)) := by linarith [hp.1]
    constructor
    · rw [div_le_div_iff₀ (by positivity) hpos]; dsimp [ξ]; linarith [hp.2]
    · rw [div_le_div_iff₀ hpos (by positivity)]; dsimp [ξ]; linarith [hp.1]
  have hw0_iv : (49673786874 : ℝ) / 10 ^ 11 ≤ ξ / (2 * (1 - sliceSuf σ δ d_r p / sliceLen σ δ)) ∧
      ξ / (2 * (1 - sliceSuf σ δ d_r p / sliceLen σ δ)) ≤ (49673786880 : ℝ) / 10 ^ 11 := by
    rw [hJ_eq, hlen]
    have hpos : (0 : ℝ) < 2 * (1 - p * (4999536 / 10 ^ 7) / (4976996 / 10 ^ 7)) := by linarith [hp.2]
    constructor
    · rw [div_le_div_iff₀ (by positivity) hpos]; dsimp [ξ]; linarith [hp.1]
    · rw [div_le_div_iff₀ hpos (by positivity)]; dsimp [ξ]; linarith [hp.2]
  have hq_iv : (71029879623 : ℝ) / 10 ^ 11 ≤ (sliceSuf σ δ d_r p / sliceLen σ δ - ξ / 2) / (1 - ξ) ∧
      (sliceSuf σ δ d_r p / sliceLen σ δ - ξ / 2) / (1 - ξ) ≤ (71029879629 : ℝ) / 10 ^ 11 := by
    rw [hJ_eq, hlen]
    constructor
    · dsimp [ξ]; rw [le_div_iff₀ (by norm_num)]; linarith [hp.1]
    · dsimp [ξ]; rw [div_le_iff₀ (by norm_num)]; linarith [hp.2]
  have hcert := saddle_point_lower_cert
    (σ := σ) (δ := δ) (d_r := d_r) (ξ := ξ)
    (U_tgt := 94475618 / 10 ^ 8) (NM_tgt := 94475618 / 10 ^ 8) (FM_tgt := 94475618 / 10 ^ 8)
    (D := 10 ^ 11) (scale := 10 ^ 11)
    (kx_lo := 64103617752) (kx_hi := 64103617754) (lx1 := 64152231573) (lx2 := 147808964292)
    (ky_lo := 63378713111) (ky_hi := 63378713115) (ly1 := 65792972830) (ly2 := 144924560588)
    (kw1_lo := 28702349899) (kw1_hi := 28702349902) (lw11 := 180075923703) (lw12 := 48807356721)
    (kw0_lo := 49673786874) (kw0_hi := 49673786880) (lw01 := 100944336009) (lw02 := 99061803777)
    (kq_lo := 71029879623) (kq_hi := 71029879629) (lq1 := 49350205443) (lq2 := 178736241506)
    (kz_lo := 61813709292) (kz_hi := 61813709294) (lz1 := 69400125446) (lz2 := 138887330682)
    (by rw [hrho]; norm_num) (by rw [hlen]; norm_num) (by dsimp [ξ]; norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨by push_cast; linarith [hx_iv.1], by push_cast; linarith [hx_iv.2]⟩ ⟨by push_cast; linarith [hy_iv.1], by push_cast; linarith [hy_iv.2]⟩
    ⟨by push_cast; linarith [hw1_iv.1], by push_cast; linarith [hw1_iv.2]⟩ ⟨by push_cast; linarith [hw0_iv.1], by push_cast; linarith [hw0_iv.2]⟩
    ⟨by push_cast; linarith [hq_iv.1], by push_cast; linarith [hq_iv.2]⟩ ⟨by push_cast; linarith [hz_iv.1], by push_cast; linarith [hz_iv.2]⟩
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hrho, hlen]; dsimp only; norm_num)
    (by rw [hrho, hlen]; dsimp only; norm_num)
    (by rw [hrho, hlen]; dsimp only; norm_num)
  exact global_min_gt_of_cont_bounds
    (by rw [hrho]; norm_num) (by rw [hlen]; norm_num)
    (by rw [hA_eq]; linarith [hp.1]) (by rw [hA_eq, hrho]; linarith [hp.2])
    (by rw [hJ_eq]; linarith [hp.1]) (by rw [hJ_eq, hlen]; linarith [hp.2])
    (by dsimp [δ]; linarith [hp.1]) (by dsimp [δ]; linarith [hp.2])
    (by dsimp [ξ]; norm_num)
    (by dsimp [ξ]; nlinarith only [hy_iv.1, hy_iv.2])
    hcert.1 hcert.2.1 hcert.2.2

/-- **Proposition 6(a) (`prop:saddle`(a)), Continuous Saddle Sharpness of `0.94476`, unconditional:**
1. At Draft 3's critical ridge `(δ, d_r) = (0.01030, 0.00806)` and `σ = 10⁻⁷`, there exists a
   unique crossing `ξ_* ∈ (0, 2 y (1 - y))` where `contNearMenu = contFarMenu`, enclosed strictly
   in `(944756372 / 10^9, 944756373 / 10^9)` (within `3.63 × 10⁻⁶ < 4.5 × 10⁻⁶` of `0.94476`)
   and globally optimal over all valid collision tilt tuples; moreover `contDirect > 94475578 / 10^8`
   (gap `< 4.22 × 10⁻⁶ < 4.5 × 10⁻⁶` below `0.94476`).
2. At the balanced minimax ridge `(δ, d_r) = (0.010300, 0.008046)` and `σ = 10⁻⁷`, for EVERY
   valid tilt tuple `(x, y, ξ, w₁, w₀, q, z₂)`, the full two-window slice exponent
   `min(U, max((N + M₂)/2, (F + M₂)/2))` strictly exceeds `94475618 / 10^8` (within
   `3.82 × 10⁻⁶ < 4.5 × 10⁻⁶` of the Lean-certified uniform bound `0.94476`). -/
theorem prop_saddle_sharpness :
    let p := Real.log 2 / Real.log 3
    let σ : ℝ := 1 / 10 ^ 7
    -- Part 1: Draft 3 critical ridge (0.01030, 0.00806)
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
                  sliceMenu (10300 / 10 ^ 6) p z₂) / 2))) := by
  intro p σ
  refine ⟨?_, saddle_a2_lower⟩
  intro δ d_r
  have hp := log3_two_11d
  have hrho : sliceRho σ δ = 5023004 / 10 ^ 7 := by unfold sliceRho; dsimp [σ, δ]; norm_num
  have hlen : sliceLen σ δ = 4976996 / 10 ^ 7 := by unfold sliceLen; rw [hrho]; norm_num
  have hA_eq : slicePref σ δ d_r p = p * (5103604 / 10 ^ 7) := by
    unfold slicePref; rw [hrho]; dsimp [d_r]; ring
  have hJ_eq : sliceSuf σ δ d_r p = p * (4999396 / 10 ^ 7) := by
    unfold sliceSuf; rw [hA_eq]; dsimp [δ]; ring
  have hy_iv : (63376938342 : ℝ) / 10 ^ 11 ≤ sliceSuf σ δ d_r p / sliceLen σ δ ∧
      sliceSuf σ δ d_r p / sliceLen σ δ ≤ (63376938346 : ℝ) / 10 ^ 11 := by
    rw [hJ_eq, hlen]; constructor <;> linarith [hp.1, hp.2]
  have ha1 := saddle_a1_cert
  obtain ⟨ξ_s, hlo, hhi, heq, huniq, hge, hle, hopt⟩ :=
    exists_unique_crossing_saddle
      (σ := σ) (δ := δ) (d_r := d_r) (p := p)
      (ξ_lo := 363770265 / 10 ^ 9) (ξ_hi := 363770272 / 10 ^ 9)
      (by rw [hrho]; norm_num) (by rw [hlen]; norm_num)
      (by rw [hA_eq]; linarith [hp.1]) (by rw [hA_eq, hrho]; linarith [hp.2])
      (by rw [hJ_eq]; linarith [hp.1]) (by rw [hJ_eq, hlen]; linarith [hp.2])
      (by dsimp [δ]; linarith [hp.1]) (by dsimp [δ]; linarith [hp.2])
      (by norm_num) (by norm_num) (by nlinarith [hy_iv.1, hy_iv.2])
      ha1.2.1 ha1.2.2.2.2
  refine ⟨ξ_s, by linarith, by nlinarith [hy_iv.1, hy_iv.2], heq, huniq,
    by linarith [ha1.2.2.2.1], by linarith [ha1.2.2.1], by linarith [ha1.2.2.2.1],
    ha1.1, hopt⟩

-- Four 2D minimax ridge peak lower bounds for σ ∈ {10⁻⁴, 10⁻³, 5·10⁻³, 10⁻²}

private lemma saddle_pk_1e4_lower :
    let σ : ℝ := 1 / 10 ^ 4
    let δ : ℝ := 10219 / 10 ^ 6
    let d_r : ℝ := 8483 / 10 ^ 6
    let p := Real.log 2 / Real.log 3
    ∀ x y xi w₁ w₀ q z₂ : ℝ,
      0 < x → x < 1 → 0 < y → y < 1 →
      0 < w₁ → w₁ < 1 → 0 < w₀ → w₀ < 1 → w₁ + w₀ ≤ 1 →
      0 < q → q < 1 → 0 < z₂ → z₂ < 1 →
      (944783 / 10 ^ 6 : ℝ) < min (sliceDirect σ δ d_r p x y)
        (max ((sliceNear σ δ d_r p x y xi w₁ w₀ + sliceMenu δ p z₂) / 2)
             ((sliceFar σ δ d_r p x xi q + sliceMenu δ p z₂) / 2)) := by
  intro σ δ d_r p
  have hp := log3_two_11d
  have hrho : sliceRho σ δ = 5023193 / 10 ^ 7 := by unfold sliceRho; dsimp [σ, δ]; norm_num
  have hlen : sliceLen σ δ = 4976807 / 10 ^ 7 := by unfold sliceLen; rw [hrho]; norm_num
  have hA_eq : slicePref σ δ d_r p = p * (5108023 / 10 ^ 7) := by
    unfold slicePref; rw [hrho]; dsimp [d_r]; ring
  have hJ_eq : sliceSuf σ δ d_r p = p * (4994167 / 10 ^ 7) := by
    unfold sliceSuf; rw [hA_eq]; dsimp [δ]; ring
  have hx_iv : (6415846838 : ℝ) / 10 ^ 10 ≤ slicePref σ δ d_r p / sliceRho σ δ ∧
      slicePref σ δ d_r p / sliceRho σ δ ≤ (6415846839 : ℝ) / 10 ^ 10 := by
    rw [hA_eq, hrho]; constructor <;> linarith [hp.1, hp.2]
  have hy_iv : (6331305502 : ℝ) / 10 ^ 10 ≤ sliceSuf σ δ d_r p / sliceLen σ δ ∧
      sliceSuf σ δ d_r p / sliceLen σ δ ≤ (6331305504 : ℝ) / 10 ^ 10 := by
    rw [hJ_eq, hlen]; constructor <;> linarith [hp.1, hp.2]
  have hz_iv : (6182376939 : ℝ) / 10 ^ 10 ≤
      p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)) / (508 / 1000) ∧
      p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)) / (508 / 1000) ≤ (6182376940 : ℝ) / 10 ^ 10 := by
    dsimp [δ]; constructor <;> linarith [hp.1, hp.2]
  set ξ : ℝ := 36221065 / 10 ^ 8
  have hw1_iv : (2860473640 : ℝ) / 10 ^ 10 ≤ ξ / (2 * (sliceSuf σ δ d_r p / sliceLen σ δ)) ∧
      ξ / (2 * (sliceSuf σ δ d_r p / sliceLen σ δ)) ≤ (2860473641 : ℝ) / 10 ^ 10 := by
    rw [hJ_eq, hlen]
    have hpos : (0 : ℝ) < 2 * (p * (4994167 / 10 ^ 7) / (4976807 / 10 ^ 7)) := by linarith [hp.1]
    constructor
    · rw [div_le_div_iff₀ (by positivity) hpos]; dsimp [ξ]; linarith [hp.2]
    · rw [div_le_div_iff₀ hpos (by positivity)]; dsimp [ξ]; linarith [hp.1]
  have hw0_iv : (4936506027 : ℝ) / 10 ^ 10 ≤ ξ / (2 * (1 - sliceSuf σ δ d_r p / sliceLen σ δ)) ∧
      ξ / (2 * (1 - sliceSuf σ δ d_r p / sliceLen σ δ)) ≤ (4936506029 : ℝ) / 10 ^ 10 := by
    rw [hJ_eq, hlen]
    have hpos : (0 : ℝ) < 2 * (1 - p * (4994167 / 10 ^ 7) / (4976807 / 10 ^ 7)) := by linarith [hp.2]
    constructor
    · rw [div_le_div_iff₀ (by positivity) hpos]; dsimp [ξ]; linarith [hp.1]
    · rw [div_le_div_iff₀ hpos (by positivity)]; dsimp [ξ]; linarith [hp.2]
  have hq_iv : (7087374934 : ℝ) / 10 ^ 10 ≤ (sliceSuf σ δ d_r p / sliceLen σ δ - ξ / 2) / (1 - ξ) ∧
      (sliceSuf σ δ d_r p / sliceLen σ δ - ξ / 2) / (1 - ξ) ≤ (7087374936 : ℝ) / 10 ^ 10 := by
    rw [hJ_eq, hlen]
    constructor
    · dsimp [ξ]; rw [le_div_iff₀ (by norm_num)]; linarith [hp.1]
    · dsimp [ξ]; rw [div_le_iff₀ (by norm_num)]; linarith [hp.2]
  have hcert := saddle_point_lower_cert
    (σ := σ) (δ := δ) (d_r := d_r) (ξ := ξ)
    (U_tgt := 944783 / 10 ^ 6) (NM_tgt := 944783 / 10 ^ 6) (FM_tgt := 944783 / 10 ^ 6)
    (D := 10 ^ 10) (scale := 10 ^ 10)
    (kx_lo := 6415846838) (kx_hi := 6415846839) (lx1 := 6402883931) (lx2 := 14802958053)
    (ky_lo := 6331305502) (ky_hi := 6331305504) (ly1 := 6594250833) (ly2 := 14466613223)
    (kw1_lo := 2860473640) (kw1_hi := 2860473641) (lw11 := 18056740440) (lw12 := 4860997266)
    (kw0_lo := 4936506027) (kw0_hi := 4936506029) (lw01 := 10184378057) (lw02 := 9817948490)
    (kq_lo := 7087374934) (kq_hi := 7087374936) (lq1 := 4966767224) (lq2 := 17796080950)
    (kz_lo := 6182376939) (kz_hi := 6182376940) (lz1 := 6937664767) (lz2 := 13892534318)
    (by rw [hrho]; norm_num) (by rw [hlen]; norm_num) (by dsimp [ξ]; norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨by push_cast; linarith [hx_iv.1], by push_cast; linarith [hx_iv.2]⟩ ⟨by push_cast; linarith [hy_iv.1], by push_cast; linarith [hy_iv.2]⟩
    ⟨by push_cast; linarith [hw1_iv.1], by push_cast; linarith [hw1_iv.2]⟩ ⟨by push_cast; linarith [hw0_iv.1], by push_cast; linarith [hw0_iv.2]⟩
    ⟨by push_cast; linarith [hq_iv.1], by push_cast; linarith [hq_iv.2]⟩ ⟨by push_cast; linarith [hz_iv.1], by push_cast; linarith [hz_iv.2]⟩
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hrho, hlen]; dsimp only; norm_num)
    (by rw [hrho, hlen]; dsimp only; norm_num)
    (by rw [hrho, hlen]; dsimp only; norm_num)
  exact global_min_gt_of_cont_bounds
    (by rw [hrho]; norm_num) (by rw [hlen]; norm_num)
    (by rw [hA_eq]; linarith [hp.1]) (by rw [hA_eq, hrho]; linarith [hp.2])
    (by rw [hJ_eq]; linarith [hp.1]) (by rw [hJ_eq, hlen]; linarith [hp.2])
    (by dsimp [δ]; linarith [hp.1]) (by dsimp [δ]; linarith [hp.2])
    (by dsimp [ξ]; norm_num) (by dsimp [ξ]; nlinarith only [hy_iv.1, hy_iv.2])
    hcert.1 hcert.2.1 hcert.2.2

private lemma saddle_pk_1e3_lower :
    let σ : ℝ := 1 / 10 ^ 3
    let δ : ℝ := 9711 / 10 ^ 6
    let d_r : ℝ := 8377 / 10 ^ 6
    let p := Real.log 2 / Real.log 3
    ∀ x y xi w₁ w₀ q z₂ : ℝ,
      0 < x → x < 1 → 0 < y → y < 1 →
      0 < w₁ → w₁ < 1 → 0 < w₀ → w₀ < 1 → w₁ + w₀ ≤ 1 →
      0 < q → q < 1 → 0 < z₂ → z₂ < 1 →
      (945038 / 10 ^ 6 : ℝ) < min (sliceDirect σ δ d_r p x y)
        (max ((sliceNear σ δ d_r p x y xi w₁ w₀ + sliceMenu δ p z₂) / 2)
             ((sliceFar σ δ d_r p x xi q + sliceMenu δ p z₂) / 2)) := by
  intro σ δ d_r p
  have hp := log3_two_11d
  have hrho : sliceRho σ δ = 5027113 / 10 ^ 7 := by unfold sliceRho; dsimp [σ, δ]; norm_num
  have hlen : sliceLen σ δ = 4972887 / 10 ^ 7 := by unfold sliceLen; rw [hrho]; norm_num
  have hA_eq : slicePref σ δ d_r p = p * (5110883 / 10 ^ 7) := by
    unfold slicePref; rw [hrho]; dsimp [d_r]; ring
  have hJ_eq : sliceSuf σ δ d_r p = p * (4986227 / 10 ^ 7) := by
    unfold sliceSuf; rw [hA_eq]; dsimp [δ]; ring
  have hx_iv : (64144333 : ℝ) / 10 ^ 8 ≤ slicePref σ δ d_r p / sliceRho σ δ ∧
      slicePref σ δ d_r p / sliceRho σ δ ≤ (64144334 : ℝ) / 10 ^ 8 := by
    rw [hA_eq, hrho]; constructor <;> linarith [hp.1, hp.2]
  have hy_iv : (63262225 : ℝ) / 10 ^ 8 ≤ sliceSuf σ δ d_r p / sliceLen σ δ ∧
      sliceSuf σ δ d_r p / sliceLen σ δ ≤ (63262226 : ℝ) / 10 ^ 8 := by
    rw [hJ_eq, hlen]; constructor <;> linarith [hp.1, hp.2]
  have hz_iv : (61886862 : ℝ) / 10 ^ 8 ≤
      p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)) / (508 / 1000) ∧
      p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)) / (508 / 1000) ≤ (61886863 : ℝ) / 10 ^ 8 := by
    dsimp [δ]; constructor <;> linarith [hp.1, hp.2]
  set ξ : ℝ := 363480 / 10 ^ 6
  have hw1_iv : (28728044 : ℝ) / 10 ^ 8 ≤ ξ / (2 * (sliceSuf σ δ d_r p / sliceLen σ δ)) ∧
      ξ / (2 * (sliceSuf σ δ d_r p / sliceLen σ δ)) ≤ (28728045 : ℝ) / 10 ^ 8 := by
    rw [hJ_eq, hlen]
    have hpos : (0 : ℝ) < 2 * (p * (4986227 / 10 ^ 7) / (4972887 / 10 ^ 7)) := by linarith [hp.1]
    constructor
    · rw [div_le_div_iff₀ (by positivity) hpos]; dsimp [ξ]; linarith [hp.2]
    · rw [div_le_div_iff₀ hpos (by positivity)]; dsimp [ξ]; linarith [hp.1]
  have hw0_iv : (49469517 : ℝ) / 10 ^ 8 ≤ ξ / (2 * (1 - sliceSuf σ δ d_r p / sliceLen σ δ)) ∧
      ξ / (2 * (1 - sliceSuf σ δ d_r p / sliceLen σ δ)) ≤ (49469518 : ℝ) / 10 ^ 8 := by
    rw [hJ_eq, hlen]
    have hpos : (0 : ℝ) < 2 * (1 - p * (4986227 / 10 ^ 7) / (4972887 / 10 ^ 7)) := by linarith [hp.2]
    constructor
    · rw [div_le_div_iff₀ (by positivity) hpos]; dsimp [ξ]; linarith [hp.1]
    · rw [div_le_div_iff₀ hpos (by positivity)]; dsimp [ξ]; linarith [hp.2]
  have hq_iv : (70835519 : ℝ) / 10 ^ 8 ≤ (sliceSuf σ δ d_r p / sliceLen σ δ - ξ / 2) / (1 - ξ) ∧
      (sliceSuf σ δ d_r p / sliceLen σ δ - ξ / 2) / (1 - ξ) ≤ (70835521 : ℝ) / 10 ^ 8 := by
    rw [hJ_eq, hlen]
    constructor
    · dsimp [ξ]; rw [le_div_iff₀ (by norm_num)]; linarith [hp.1]
    · dsimp [ξ]; rw [div_le_iff₀ (by norm_num)]; linarith [hp.2]
  have hcert := saddle_point_lower_cert
    (σ := σ) (δ := δ) (d_r := d_r) (ξ := ξ)
    (U_tgt := 945038 / 10 ^ 6) (NM_tgt := 945038 / 10 ^ 6) (FM_tgt := 945038 / 10 ^ 6)
    (D := 10 ^ 8) (scale := 10 ^ 8)
    (kx_lo := 64144333) (kx_hi := 64144334) (lx1 := 64060626) (lx2 := 147972693)
    (ky_lo := 63262225) (ky_hi := 63262226) (ly1 := 66058377) (ly2 := 144466384)
    (kw1_lo := 28728044) (kw1_hi := 28728045) (lw11 := 179946827) (lw12 := 48859357)
    (kw0_lo := 49469517) (kw0_hi := 49469518) (lw01 := 101538825) (lw02 := 98477411)
    (kq_lo := 70835519) (kq_hi := 70835521) (lq1 := 49745510) (lq2 := 177771569)
    (kz_lo := 61886862) (kz_hi := 61886863) (lz1 := 69229490) (lz2 := 139163969)
    (by rw [hrho]; norm_num) (by rw [hlen]; norm_num) (by dsimp [ξ]; norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨by push_cast; linarith [hx_iv.1], by push_cast; linarith [hx_iv.2]⟩ ⟨by push_cast; linarith [hy_iv.1], by push_cast; linarith [hy_iv.2]⟩
    ⟨by push_cast; linarith [hw1_iv.1], by push_cast; linarith [hw1_iv.2]⟩ ⟨by push_cast; linarith [hw0_iv.1], by push_cast; linarith [hw0_iv.2]⟩
    ⟨by push_cast; linarith [hq_iv.1], by push_cast; linarith [hq_iv.2]⟩ ⟨by push_cast; linarith [hz_iv.1], by push_cast; linarith [hz_iv.2]⟩
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hrho, hlen]; dsimp only; norm_num)
    (by rw [hrho, hlen]; dsimp only; norm_num)
    (by rw [hrho, hlen]; dsimp only; norm_num)
  exact global_min_gt_of_cont_bounds
    (by rw [hrho]; norm_num) (by rw [hlen]; norm_num)
    (by rw [hA_eq]; linarith [hp.1]) (by rw [hA_eq, hrho]; linarith [hp.2])
    (by rw [hJ_eq]; linarith [hp.1]) (by rw [hJ_eq, hlen]; linarith [hp.2])
    (by dsimp [δ]; linarith [hp.1]) (by dsimp [δ]; linarith [hp.2])
    (by dsimp [ξ]; norm_num) (by dsimp [ξ]; nlinarith only [hy_iv.1, hy_iv.2])
    hcert.1 hcert.2.1 hcert.2.2

private lemma saddle_pk_5e3_lower :
    let σ : ℝ := 5 / 10 ^ 3
    let δ : ℝ := 7491 / 10 ^ 6
    let d_r : ℝ := 7466 / 10 ^ 6
    let p := Real.log 2 / Real.log 3
    ∀ x y xi w₁ w₀ q z₂ : ℝ,
      0 < x → x < 1 → 0 < y → y < 1 →
      0 < w₁ → w₁ < 1 → 0 < w₀ → w₀ < 1 → w₁ + w₀ ≤ 1 →
      0 < q → q < 1 → 0 < z₂ → z₂ < 1 →
      (946162 / 10 ^ 6 : ℝ) < min (sliceDirect σ δ d_r p x y)
        (max ((sliceNear σ δ d_r p x y xi w₁ w₀ + sliceMenu δ p z₂) / 2)
             ((sliceFar σ δ d_r p x xi q + sliceMenu δ p z₂) / 2)) := by
  intro σ δ d_r p
  have hp := log3_two_11d
  have hrho : sliceRho σ δ = 5044913 / 10 ^ 7 := by unfold sliceRho; dsimp [σ, δ]; norm_num
  have hlen : sliceLen σ δ = 4955087 / 10 ^ 7 := by unfold sliceLen; rw [hrho]; norm_num
  have hA_eq : slicePref σ δ d_r p = p * (5119573 / 10 ^ 7) := by
    unfold slicePref; rw [hrho]; dsimp [d_r]; ring
  have hJ_eq : sliceSuf σ δ d_r p = p * (4955337 / 10 ^ 7) := by
    unfold sliceSuf; rw [hA_eq]; dsimp [δ]; ring
  have hx_iv : (64026692 : ℝ) / 10 ^ 8 ≤ slicePref σ δ d_r p / sliceRho σ δ ∧
      slicePref σ δ d_r p / sliceRho σ δ ≤ (64026693 : ℝ) / 10 ^ 8 := by
    rw [hA_eq, hrho]; constructor <;> linarith [hp.1, hp.2]
  have hy_iv : (63096158 : ℝ) / 10 ^ 8 ≤ sliceSuf σ δ d_r p / sliceLen σ δ ∧
      sliceSuf σ δ d_r p / sliceLen σ δ ≤ (63096159 : ℝ) / 10 ^ 8 := by
    rw [hJ_eq, hlen]; constructor <;> linarith [hp.1, hp.2]
  have hz_iv : (62162583 : ℝ) / 10 ^ 8 ≤
      p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)) / (508 / 1000) ∧
      p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)) / (508 / 1000) ≤ (62162584 : ℝ) / 10 ^ 8 := by
    dsimp [δ]; constructor <;> linarith [hp.1, hp.2]
  set ξ : ℝ := 371162 / 10 ^ 6
  have hw1_iv : (29412408 : ℝ) / 10 ^ 8 ≤ ξ / (2 * (sliceSuf σ δ d_r p / sliceLen σ δ)) ∧
      ξ / (2 * (sliceSuf σ δ d_r p / sliceLen σ δ)) ≤ (29412409 : ℝ) / 10 ^ 8 := by
    rw [hJ_eq, hlen]
    have hpos : (0 : ℝ) < 2 * (p * (4955337 / 10 ^ 7) / (4955087 / 10 ^ 7)) := by linarith [hp.1]
    constructor
    · rw [div_le_div_iff₀ (by positivity) hpos]; dsimp [ξ]; linarith [hp.2]
    · rw [div_le_div_iff₀ hpos (by positivity)]; dsimp [ξ]; linarith [hp.1]
  have hw0_iv : (50287718 : ℝ) / 10 ^ 8 ≤ ξ / (2 * (1 - sliceSuf σ δ d_r p / sliceLen σ δ)) ∧
      ξ / (2 * (1 - sliceSuf σ δ d_r p / sliceLen σ δ)) ≤ (50287719 : ℝ) / 10 ^ 8 := by
    rw [hJ_eq, hlen]
    have hpos : (0 : ℝ) < 2 * (1 - p * (4955337 / 10 ^ 7) / (4955087 / 10 ^ 7)) := by linarith [hp.2]
    constructor
    · rw [div_le_div_iff₀ (by positivity) hpos]; dsimp [ξ]; linarith [hp.1]
    · rw [div_le_div_iff₀ hpos (by positivity)]; dsimp [ξ]; linarith [hp.2]
  have hq_iv : (70825965 : ℝ) / 10 ^ 8 ≤ (sliceSuf σ δ d_r p / sliceLen σ δ - ξ / 2) / (1 - ξ) ∧
      (sliceSuf σ δ d_r p / sliceLen σ δ - ξ / 2) / (1 - ξ) ≤ (70825966 : ℝ) / 10 ^ 8 := by
    rw [hJ_eq, hlen]
    constructor
    · dsimp [ξ]; rw [le_div_iff₀ (by norm_num)]; linarith [hp.1]
    · dsimp [ξ]; rw [div_le_iff₀ (by norm_num)]; linarith [hp.2]
  have hcert := saddle_point_lower_cert
    (σ := σ) (δ := δ) (d_r := d_r) (ξ := ξ)
    (U_tgt := 946162 / 10 ^ 6) (NM_tgt := 946162 / 10 ^ 6) (FM_tgt := 946162 / 10 ^ 6)
    (D := 10 ^ 8) (scale := 10 ^ 8)
    (kx_lo := 64026692) (kx_hi := 64026693) (lx1 := 64325459) (lx2 := 147500126)
    (ky_lo := 63096158) (ky_hi := 63096159) (ly1 := 66437591) (ly2 := 143815707)
    (kw1_lo := 29412408) (kw1_hi := 29412409) (lw11 := 176550314) (lw12 := 50251348)
    (kw0_lo := 50287718) (kw0_hi := 50287719) (lw01 := 99172196) (lw02 := 100832576)
    (kq_lo := 70825965) (kq_hi := 70825966) (lq1 := 49764972) (lq2 := 177724315)
    (kz_lo := 62162583) (kz_hi := 62162584) (lz1 := 68588161) (lz2 := 140211448)
    (by rw [hrho]; norm_num) (by rw [hlen]; norm_num) (by dsimp [ξ]; norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨by push_cast; linarith [hx_iv.1], by push_cast; linarith [hx_iv.2]⟩ ⟨by push_cast; linarith [hy_iv.1], by push_cast; linarith [hy_iv.2]⟩
    ⟨by push_cast; linarith [hw1_iv.1], by push_cast; linarith [hw1_iv.2]⟩ ⟨by push_cast; linarith [hw0_iv.1], by push_cast; linarith [hw0_iv.2]⟩
    ⟨by push_cast; linarith [hq_iv.1], by push_cast; linarith [hq_iv.2]⟩ ⟨by push_cast; linarith [hz_iv.1], by push_cast; linarith [hz_iv.2]⟩
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hrho, hlen]; dsimp only; norm_num)
    (by rw [hrho, hlen]; dsimp only; norm_num)
    (by rw [hrho, hlen]; dsimp only; norm_num)
  exact global_min_gt_of_cont_bounds
    (by rw [hrho]; norm_num) (by rw [hlen]; norm_num)
    (by rw [hA_eq]; linarith [hp.1]) (by rw [hA_eq, hrho]; linarith [hp.2])
    (by rw [hJ_eq]; linarith [hp.1]) (by rw [hJ_eq, hlen]; linarith [hp.2])
    (by dsimp [δ]; linarith [hp.1]) (by dsimp [δ]; linarith [hp.2])
    (by dsimp [ξ]; norm_num) (by dsimp [ξ]; nlinarith only [hy_iv.1, hy_iv.2])
    hcert.1 hcert.2.1 hcert.2.2

private lemma saddle_pk_1e2_lower :
    let σ : ℝ := 1 / 10 ^ 2
    let δ : ℝ := 4701 / 10 ^ 6
    let d_r : ℝ := 6898 / 10 ^ 6
    let p := Real.log 2 / Real.log 3
    ∀ x y xi w₁ w₀ q z₂ : ℝ,
      0 < x → x < 1 → 0 < y → y < 1 →
      0 < w₁ → w₁ < 1 → 0 < w₀ → w₀ < 1 → w₁ + w₀ ≤ 1 →
      0 < q → q < 1 → 0 < z₂ → z₂ < 1 →
      (947532 / 10 ^ 6 : ℝ) < min (sliceDirect σ δ d_r p x y)
        (max ((sliceNear σ δ d_r p x y xi w₁ w₀ + sliceMenu δ p z₂) / 2)
             ((sliceFar σ δ d_r p x xi q + sliceMenu δ p z₂) / 2)) := by
  intro σ δ d_r p
  have hp := log3_two_11d
  have hrho : sliceRho σ δ = 5067013 / 10 ^ 7 := by unfold sliceRho; dsimp [σ, δ]; norm_num
  have hlen : sliceLen σ δ = 4932987 / 10 ^ 7 := by unfold sliceLen; rw [hrho]; norm_num
  have hA_eq : slicePref σ δ d_r p = p * (5135993 / 10 ^ 7) := by
    unfold slicePref; rw [hrho]; dsimp [d_r]; ring
  have hJ_eq : sliceSuf σ δ d_r p = p * (4911017 / 10 ^ 7) := by
    unfold sliceSuf; rw [hA_eq]; dsimp [δ]; ring
  have hx_iv : (63951894 : ℝ) / 10 ^ 8 ≤ slicePref σ δ d_r p / sliceRho σ δ ∧
      slicePref σ δ d_r p / sliceRho σ δ ≤ (63951895 : ℝ) / 10 ^ 8 := by
    rw [hA_eq, hrho]; constructor <;> linarith [hp.1, hp.2]
  have hy_iv : (62811978 : ℝ) / 10 ^ 8 ≤ sliceSuf σ δ d_r p / sliceLen σ δ ∧
      sliceSuf σ δ d_r p / sliceLen σ δ ≤ (62811979 : ℝ) / 10 ^ 8 := by
    rw [hJ_eq, hlen]; constructor <;> linarith [hp.1, hp.2]
  have hz_iv : (62509098 : ℝ) / 10 ^ 8 ≤
      p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)) / (508 / 1000) ∧
      p * (508 / 1000 - δ - (1 / 10 ^ 7) * (1508 / 1000)) / (508 / 1000) ≤ (62509099 : ℝ) / 10 ^ 8 := by
    dsimp [δ]; constructor <;> linarith [hp.1, hp.2]
  set ξ : ℝ := 379030 / 10 ^ 6
  have hw1_iv : (30171792 : ℝ) / 10 ^ 8 ≤ ξ / (2 * (sliceSuf σ δ d_r p / sliceLen σ δ)) ∧
      ξ / (2 * (sliceSuf σ δ d_r p / sliceLen σ δ)) ≤ (30171793 : ℝ) / 10 ^ 8 := by
    rw [hJ_eq, hlen]
    have hpos : (0 : ℝ) < 2 * (p * (4911017 / 10 ^ 7) / (4932987 / 10 ^ 7)) := by linarith [hp.1]
    constructor
    · rw [div_le_div_iff₀ (by positivity) hpos]; dsimp [ξ]; linarith [hp.2]
    · rw [div_le_div_iff₀ hpos (by positivity)]; dsimp [ξ]; linarith [hp.1]
  have hw0_iv : (50961302 : ℝ) / 10 ^ 8 ≤ ξ / (2 * (1 - sliceSuf σ δ d_r p / sliceLen σ δ)) ∧
      ξ / (2 * (1 - sliceSuf σ δ d_r p / sliceLen σ δ)) ≤ (50961303 : ℝ) / 10 ^ 8 := by
    rw [hJ_eq, hlen]
    have hpos : (0 : ℝ) < 2 * (1 - p * (4911017 / 10 ^ 7) / (4932987 / 10 ^ 7)) := by linarith [hp.2]
    constructor
    · rw [div_le_div_iff₀ (by positivity) hpos]; dsimp [ξ]; linarith [hp.1]
    · rw [div_le_div_iff₀ hpos (by positivity)]; dsimp [ξ]; linarith [hp.2]
  have hq_iv : (70632202 : ℝ) / 10 ^ 8 ≤ (sliceSuf σ δ d_r p / sliceLen σ δ - ξ / 2) / (1 - ξ) ∧
      (sliceSuf σ δ d_r p / sliceLen σ δ - ξ / 2) / (1 - ξ) ≤ (70632203 : ℝ) / 10 ^ 8 := by
    rw [hJ_eq, hlen]
    constructor
    · dsimp [ξ]; rw [le_div_iff₀ (by norm_num)]; linarith [hp.1]
    · dsimp [ξ]; rw [div_le_iff₀ (by norm_num)]; linarith [hp.2]
  have hcert := saddle_point_lower_cert
    (σ := σ) (δ := δ) (d_r := d_r) (ξ := ξ)
    (U_tgt := 947532 / 10 ^ 6) (NM_tgt := 947532 / 10 ^ 6) (FM_tgt := 947532 / 10 ^ 6)
    (D := 10 ^ 8) (scale := 10 ^ 8)
    (kx_lo := 63951894) (kx_hi := 63951895) (lx1 := 64494098) (lx2 := 147200463)
    (ky_lo := 62811978) (ky_hi := 62811979) (ly1 := 67088837) (ly2 := 142709008)
    (kw1_lo := 30171792) (kw1_hi := 30171793) (lw11 := 172872766) (lw12 := 51811814)
    (kw0_lo := 50961302) (kw0_hi := 50961303) (lw01 := 97252591) (lw02 := 102800741)
    (kq_lo := 70632202) (kq_hi := 70632203) (lq1 := 50160200) (lq2 := 176769299)
    (kz_lo := 62509098) (kz_hi := 62509099) (lz1 := 67786188) (lz2 := 141538755)
    (by rw [hrho]; norm_num) (by rw [hlen]; norm_num) (by dsimp [ξ]; norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨by push_cast; linarith [hx_iv.1], by push_cast; linarith [hx_iv.2]⟩ ⟨by push_cast; linarith [hy_iv.1], by push_cast; linarith [hy_iv.2]⟩
    ⟨by push_cast; linarith [hw1_iv.1], by push_cast; linarith [hw1_iv.2]⟩ ⟨by push_cast; linarith [hw0_iv.1], by push_cast; linarith [hw0_iv.2]⟩
    ⟨by push_cast; linarith [hq_iv.1], by push_cast; linarith [hq_iv.2]⟩ ⟨by push_cast; linarith [hz_iv.1], by push_cast; linarith [hz_iv.2]⟩
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (neg_logb2_ge_of_nat_13 (sh := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hrho, hlen]; dsimp only; norm_num)
    (by rw [hrho, hlen]; dsimp only; norm_num)
    (by rw [hrho, hlen]; dsimp only; norm_num)
  exact global_min_gt_of_cont_bounds
    (by rw [hrho]; norm_num) (by rw [hlen]; norm_num)
    (by rw [hA_eq]; linarith [hp.1]) (by rw [hA_eq, hrho]; linarith [hp.2])
    (by rw [hJ_eq]; linarith [hp.1]) (by rw [hJ_eq, hlen]; linarith [hp.2])
    (by dsimp [δ]; linarith [hp.1]) (by dsimp [δ]; linarith [hp.2])
    (by dsimp [ξ]; norm_num) (by dsimp [ξ]; nlinarith only [hy_iv.1, hy_iv.2])
    hcert.1 hcert.2.1 hcert.2.2

/-- Table 2 single-slice direct upper bound at `(δ, d_r) = (0.00660, 0.00400)` and `σ = 10⁻²`:
`sliceDirect < 94667843 / 10^8` (`H₂(log₃ 2) - sliceDirect > 0.003277 > 5.6 × 10^7 × 5.84 × 10⁻¹¹`). -/
private lemma table2_single_slice_1e2_bound :
    let σ : ℝ := 1 / 10 ^ 2
    let δ : ℝ := 66 / 10000
    let d_r : ℝ := 400 / 100000
    let p := Real.log 2 / Real.log 3
    ∃ x y : ℝ, 0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧
      sliceDirect σ δ d_r p x y < 94667843 / 10 ^ 8 ∧
      (3277 / 10 ^ 6 : ℝ) < binEntropy p - sliceDirect σ δ d_r p x y ∧
      (56000000 : ℝ) * (584 / 10 ^ 13 : ℝ) < binEntropy p - sliceDirect σ δ d_r p x y := by
  intro σ δ d_r p
  have hp := log3_two_11d
  have hH := lagarias_entropy_10d
  refine ⟨6358918 / 10 ^ 7, 6342680 / 10 ^ 7, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hx1 := neg_logb2_le_of_nat_13 (k := 6358918) (d := 10 ^ 7) (sh := 0)
    (hiNum := 653146790) (scale := 10 ^ 9)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hx2 := neg_logb2_le_of_nat_13 (k := 10 ^ 7 - 6358918) (d := 10 ^ 7) (sh := 1)
    (hiNum := 1457560864) (scale := 10 ^ 9)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hy1 := neg_logb2_le_of_nat_13 (k := 6342680) (d := 10 ^ 7) (sh := 0)
    (hiNum := 656835538) (scale := 10 ^ 9)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hy2 := neg_logb2_le_of_nat_13 (k := 10 ^ 7 - 6342680) (d := 10 ^ 7) (sh := 1)
    (hiNum := 1451141233) (scale := 10 ^ 9)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hx1' : -Real.logb 2 (6358918 / 10 ^ 7 : ℝ) ≤ 653146790 / 10 ^ 9 := by
    rw [show (6358918 / 10 ^ 7 : ℝ) = ((6358918 : ℕ) : ℝ) / ((10 ^ 7 : ℕ) : ℝ) by norm_num]
    exact le_trans hx1 (by norm_num)
  have hx2' : -Real.logb 2 (1 - (6358918 / 10 ^ 7 : ℝ)) ≤ 1457560864 / 10 ^ 9 := by
    rw [show (1 - (6358918 / 10 ^ 7 : ℝ)) = (((10 ^ 7 - 6358918 : ℕ) : ℝ) / ((10 ^ 7 : ℕ) : ℝ)) by norm_num]
    exact le_trans hx2 (by norm_num)
  have hy1' : -Real.logb 2 (6342680 / 10 ^ 7 : ℝ) ≤ 656835538 / 10 ^ 9 := by
    rw [show (6342680 / 10 ^ 7 : ℝ) = ((6342680 : ℕ) : ℝ) / ((10 ^ 7 : ℕ) : ℝ) by norm_num]
    exact le_trans hy1 (by norm_num)
  have hy2' : -Real.logb 2 (1 - (6342680 / 10 ^ 7 : ℝ)) ≤ 1451141233 / 10 ^ 9 := by
    rw [show (1 - (6342680 / 10 ^ 7 : ℝ)) = (((10 ^ 7 - 6342680 : ℕ) : ℝ) / ((10 ^ 7 : ℕ) : ℝ)) by norm_num]
    exact le_trans hy2 (by norm_num)
  have hrho : sliceRho σ δ = 5086003 / 10 ^ 7 := by unfold sliceRho; dsimp [σ, δ]; norm_num
  have hlen : sliceLen σ δ = 4913997 / 10 ^ 7 := by unfold sliceLen; rw [hrho]; norm_num
  have hA_eq : slicePref σ δ d_r p = p * (5126003 / 10 ^ 7) := by
    unfold slicePref; rw [hrho]; dsimp [d_r]; ring
  have hJ_eq : sliceSuf σ δ d_r p = p * (4939997 / 10 ^ 7) := by
    unfold sliceSuf; rw [hA_eq]; dsimp [δ]; ring
  have hnlx1_nn : 0 ≤ -Real.logb 2 (6358918 / 10 ^ 7 : ℝ) :=
    neg_nonneg.mpr (Real.logb_nonpos (by norm_num) (by norm_num) (by norm_num))
  have hnlx2_nn : 0 ≤ -Real.logb 2 (1 - (6358918 / 10 ^ 7 : ℝ)) :=
    neg_nonneg.mpr (Real.logb_nonpos (by norm_num) (by norm_num) (by norm_num))
  have hnly1_nn : 0 ≤ -Real.logb 2 (6342680 / 10 ^ 7 : ℝ) :=
    neg_nonneg.mpr (Real.logb_nonpos (by norm_num) (by norm_num) (by norm_num))
  have hnly2_nn : 0 ≤ -Real.logb 2 (1 - (6342680 / 10 ^ 7 : ℝ)) :=
    neg_nonneg.mpr (Real.logb_nonpos (by norm_num) (by norm_num) (by norm_num))
  have hA_le : slicePref σ δ d_r p ≤ (63092975358 / 10 ^ 11 : ℝ) * (5126003 / 10 ^ 7) := by
    rw [hA_eq]; linarith [hp.2]
  have hA_comp_le : sliceRho σ δ - slicePref σ δ d_r p ≤
      5086003 / 10 ^ 7 - (63092975357 / 10 ^ 11 : ℝ) * (5126003 / 10 ^ 7) := by
    rw [hrho, hA_eq]; linarith [hp.1]
  have hJ_le : sliceSuf σ δ d_r p ≤ (63092975358 / 10 ^ 11 : ℝ) * (4939997 / 10 ^ 7) := by
    rw [hJ_eq]; linarith [hp.2]
  have hJ_comp_le : sliceLen σ δ - sliceSuf σ δ d_r p ≤
      4913997 / 10 ^ 7 - (63092975357 / 10 ^ 11 : ℝ) * (4939997 / 10 ^ 7) := by
    rw [hlen, hJ_eq]; linarith [hp.1]
  have h1 := (mul_le_mul hA_le hx1' hnlx1_nn (by norm_num)).trans
    (by norm_num : _ ≤ (211237327 / 10 ^ 9 : ℝ))
  have h2 := (mul_le_mul hA_comp_le hx2' hnlx2_nn (by norm_num)).trans
    (by norm_num : _ ≤ (269919166 / 10 ^ 9 : ℝ))
  have h3 := (mul_le_mul hJ_le hy1' hnly1_nn (by norm_num)).trans
    (by norm_num : _ ≤ (204721916 / 10 ^ 9 : ℝ))
  have h4 := (mul_le_mul hJ_comp_le hy2' hnly2_nn (by norm_num)).trans
    (by norm_num : _ ≤ (260799961 / 10 ^ 9 : ℝ))
  have hdir_lt : sliceDirect σ δ d_r p (6358918 / 10 ^ 7) (6342680 / 10 ^ 7) < 94667843 / 10 ^ 8 := by
    unfold sliceDirect crossEntropy; linarith only [h1, h2, h3, h4]
  exact ⟨hdir_lt, by linarith only [hH.1, hdir_lt], by linarith only [hH.1, hdir_lt]⟩

-- Bridges from TightSlackCert and WideSlackCert to generalized sliceDirect/sliceNear/sliceFar/sliceMenu

private lemma tight_eq_slice (δ d_r p x y xi w₁ w₀ q z₂ : ℝ) :
    tightDirect δ d_r p x y = sliceDirect (1 / 10 ^ 7) δ d_r p x y ∧
    tightNear δ d_r p x y xi w₁ w₀ = sliceNear (1 / 10 ^ 7) δ d_r p x y xi w₁ w₀ ∧
    tightFar δ d_r p x xi q = sliceFar (1 / 10 ^ 7) δ d_r p x xi q ∧
    tightMenu δ p z₂ = sliceMenu δ p z₂ := by
  have hrho : tightRho δ = sliceRho (1 / 10 ^ 7) δ := by unfold tightRho sliceRho; ring
  have hlen : tightLen δ = sliceLen (1 / 10 ^ 7) δ := by unfold tightLen sliceLen; rw [hrho]
  have hpref : tightPref δ d_r p = slicePref (1 / 10 ^ 7) δ d_r p := by
    unfold tightPref slicePref; rw [hrho]
  have hsuf : tightSuf δ d_r p = sliceSuf (1 / 10 ^ 7) δ d_r p := by
    unfold tightSuf sliceSuf; rw [hpref]
  refine ⟨?_, ?_, ?_, rfl⟩
  · unfold tightDirect sliceDirect; rw [hrho, hlen, hpref, hsuf]
  · unfold tightNear sliceNear tightDirect sliceDirect; rw [hrho, hlen, hpref, hsuf]
  · unfold tightFar sliceFar; rw [hrho, hlen, hpref, hsuf]

private lemma wide_eq_slice (δ d_r p x y xi w₁ w₀ q z₂ : ℝ) :
    wideDirect δ d_r p x y = sliceDirect (1 / 10 ^ 4) δ d_r p x y ∧
    wideNear δ d_r p x y xi w₁ w₀ = sliceNear (1 / 10 ^ 4) δ d_r p x y xi w₁ w₀ ∧
    wideFar δ d_r p x xi q = sliceFar (1 / 10 ^ 4) δ d_r p x xi q ∧
    wideMenu δ p z₂ = sliceMenu δ p z₂ := by
  have hrho : wideRho δ = sliceRho (1 / 10 ^ 4) δ := by unfold wideRho sliceRho; ring
  have hlen : wideLen δ = sliceLen (1 / 10 ^ 4) δ := by unfold wideLen sliceLen; rw [hrho]
  have hpref : widePref δ d_r p = slicePref (1 / 10 ^ 4) δ d_r p := by
    unfold widePref slicePref; rw [hrho]
  have hsuf : wideSuf δ d_r p = sliceSuf (1 / 10 ^ 4) δ d_r p := by
    unfold wideSuf sliceSuf; rw [hpref]
  refine ⟨?_, ?_, ?_, rfl⟩
  · unfold wideDirect sliceDirect; rw [hrho, hlen, hpref, hsuf]
  · unfold wideNear sliceNear wideDirect sliceDirect; rw [hrho, hlen, hpref, hsuf]
  · unfold wideFar sliceFar; rw [hrho, hlen, hpref, hsuf]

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
   (`> 0.94475618, > 0.944783, > 0.945038, > 0.946162, > 0.947532`), proving every uniform
   target is tight (in particular, the true 2D minimax at `σ = 10⁻²` exceeds `0.947532`).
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
        binEntropy p - sliceDirect (1 / 10 ^ 2) (66 / 10000) (400 / 100000) p x y) := by
  intro p
  have hef := ef2013Cap_tradeoff_bounds
  have hH := lagarias_entropy_10d
  refine ⟨⟨hef.1, hef.2.1, hef.2.2.1, hef.2.2.2.1, hef.2.2.2.2.1, hef.2.2.2.2.2.1, hef.2.2.2.2.2.2,
    by decide, by decide⟩, ?_, ⟨by linarith [hH.1], by linarith [hH.1]⟩, ?_, table2_single_slice_1e2_bound⟩
  · intro δ d_r hδ hd_r
    refine ⟨?_, ?_, tradeoff_1e3_uniform_bound δ d_r hδ hd_r,
      tradeoff_5e3_uniform_bound δ d_r hδ hd_r, tradeoff_1e2_uniform_bound δ d_r hδ hd_r⟩
    · obtain ⟨x, y, xi, w₁, w₀, q, z₂, hx1, hx2, hy1, hy2, hxi1, hxi2, hw11, hw12, hw01, hw02,
        hwsum, hq1, hq2, hz1, hz2, hlt⟩ := tight_slack_005524_uniform_bound δ d_r hδ hd_r
      have heq := tight_eq_slice δ d_r p x y xi w₁ w₀ q z₂
      refine ⟨x, y, xi, w₁, w₀, q, z₂, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, hwsum,
        by linarith, by linarith, hz1, by linarith, ?_⟩
      rw [← heq.1, ← heq.2.1, ← heq.2.2.1, ← heq.2.2.2]
      exact lt_trans hlt (by norm_num)
    · obtain ⟨x, y, xi, w₁, w₀, q, z₂, hx1, hx2, hy1, hy2, hxi1, hxi2, hw11, hw12, hw01, hw02,
        hwsum, hq1, hq2, hz1, hz2, hlt⟩ := wide_slack_0055_uniform_bound δ d_r hδ hd_r
      have heq := wide_eq_slice δ d_r p x y xi w₁ w₀ q z₂
      refine ⟨x, y, xi, w₁, w₀, q, z₂, hx1, hx2, hy1, hy2, hxi1, hxi2, hw11, hw12, hw01, hw02,
        hwsum, hq1, hq2, hz1, hz2, ?_⟩
      rw [← heq.1, ← heq.2.1, ← heq.2.2.1, ← heq.2.2.2]
      exact hlt
  · intro x y xi w₁ w₀ q z₂ hx0 hx1 hy0 hy1 hw10 hw11 hw00 hw01 hwsum hq0 hq1 hz0 hz1
    exact ⟨saddle_a2_lower x y xi w₁ w₀ q z₂ hx0 hx1 hy0 hy1 hw10 hw11 hw00 hw01 hwsum hq0 hq1 hz0 hz1,
      saddle_pk_1e4_lower x y xi w₁ w₀ q z₂ hx0 hx1 hy0 hy1 hw10 hw11 hw00 hw01 hwsum hq0 hq1 hz0 hz1,
      saddle_pk_1e3_lower x y xi w₁ w₀ q z₂ hx0 hx1 hy0 hy1 hw10 hw11 hw00 hw01 hwsum hq0 hq1 hz0 hz1,
      saddle_pk_5e3_lower x y xi w₁ w₀ q z₂ hx0 hx1 hy0 hy1 hw10 hw11 hw00 hw01 hwsum hq0 hq1 hz0 hz1,
      saddle_pk_1e2_lower x y xi w₁ w₀ q z₂ hx0 hx1 hy0 hy1 hw10 hw11 hw00 hw01 hwsum hq0 hq1 hz0 hz1⟩

end CollatzTwoWindow
