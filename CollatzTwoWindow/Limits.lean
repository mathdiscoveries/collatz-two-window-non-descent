module

public import CollatzTwoWindow.BeyondBaseline

import Mathlib.Tactic

/-!
# Pigeonhole Onset Floors and Structural Obstructions (Draft 3 Proposition 5)

Formalizes all three parts of Draft 3 Proposition 5 (`prop:limits`) with no external hypotheses.

* **(a) Candidate-shift pigeonhole floors.** `candidateShifts k s m e` is the set of integers
  `d ∈ (-2^k, 2^k)` lying within `R = k 2^(e k)` of a center `ν 2^(k+m) / 3^s` with
  `|ν| ≤ (3/4) 3^s / 2^m`; `CanInjectShifts k s m r e` says reduction modulo `2^r` is injective
  on it. Disjoint-interval counting (`candidateShifts_card_ge`) and finite-residue pigeonhole
  give `¬ CanInjectShifts` at the four witnesses of Proposition 5(a), hence the onset floors
  `k₀ > 200,061` (wide), `k₀ > 400,290` (Stage 1, `ρ₁ = 0.4882501`),
  `k₀ > 92,000,000` (tight) and `k₀ > 290,000,000` (Stage 1, `ρ₁ = 0.4882002`). The reverse
  count (`candidateShifts_card_le`) gives the cutoff: at `k = 300,000,000` on the tight split,
  `#candidates / 2^r < 2^(-56)` for every eligible slice.
* **(b) Dyadic subgroup obstruction and shift-1 coalescence.** Two starts differ by an element
  of `G = 2^h ℤ / 2^k ℤ` iff their first `h` parities agree (`dyadic_subgroup_iff_parityWord`),
  and at `h = ⌊H k⌋` the balanced slice `A_{k,⌈p k⌉}` has exact `G_k`-pair exponent
  `E = H H₂(p_*) + 2θ H₂(q_*) ∈ (0.998695, 0.998698)`, `E > 1 - θ²`, with `(p_*, q_*)` the
  maximizing saddle on `H u + θ v = p`: `P_k ≤ 2 (k + 1) 2^(E k)` for all `k`,
  `c 2^(E k) ≤ (k + 1)^6 P_k` for `k ≥ 1000`, and `log₂ P_k / k → E`
  (`dyadic_pair_exponent`); the tilted shift-1 autocorrelation satisfies
  `G_k(1) ≥ u (1 + u)^(k-3)` (`shift_one_autocorrelation_rpow`).
* **(c) Cauchy–Schwarz self-collision floor.** The cycle lemma (rotation past the minimum of the
  prefix surplus walk) gives `#A_k ≥ C(k, ⌈p k⌉) / k` for the first-window survivor set `A_k`
  (`choose_div_le_card_firstWindowSurvivors`); with the binomial mode bound and Gibbs'
  inequality this yields `√(|R_menu| C) ≥ √|A| ≥ 2^((H/2) k - log₂(k+1) - 1)` for every `k ≥ 10`
  (`cauchy_schwarz_floor_half_entropy`), with `H/2 ∈ (0.4749775, 0.474978)`.
-/

@[expose] public section

namespace CollatzTwoWindow

/-! ## 0. A sharp enclosure of `log₂ 3` -/

/-- `log₂ 3 = 3/2 + log(9/8) / (2 log 2)`, enclosed to about `10^{-10}`. -/
theorem log2_three_sharp_bounds :
    (3 / 2 : ℝ) + (117783035656 / 10 ^ 12) / (2 * (693147181 / 10 ^ 9)) <
        Real.log 3 / Real.log 2 ∧
      Real.log 3 / Real.log 2 <
        (3 / 2 : ℝ) + (117783035657 / 10 ^ 12) / (2 * (693147180 / 10 ^ 9)) := by
  have hx_lo := atanh5_log_gt_of_nat (a := 9) (b := 8) (num := 117783035656) (den := 10 ^ 12)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have hx_hi := atanh5_log_lt_of_nat (a := 9) (b := 8) (num := 117783035657) (den := 10 ^ 12)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have h2 := real_log_two_bounds
  have hdecomp : Real.log ((9 : ℝ) / 8) = 2 * Real.log 3 - 3 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    have h9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    rw [h9, h8]
  have hx_lo' : (117783035656 : ℝ) / 10 ^ 12 < 2 * Real.log 3 - 3 * Real.log 2 := by
    rw [← hdecomp]; have := hx_lo; push_cast at this; linarith
  have hx_hi' : 2 * Real.log 3 - 3 * Real.log 2 < (117783035657 : ℝ) / 10 ^ 12 := by
    rw [← hdecomp]; have := hx_hi; push_cast at this; linarith
  have h2pos : 0 < Real.log 2 := by linarith [h2.1]
  constructor
  · rw [lt_div_iff₀ h2pos]
    have hc : (117783035656 / 10 ^ 12 : ℝ) / (2 * (693147181 / 10 ^ 9)) * Real.log 2 ≤
        (117783035656 / 10 ^ 12 : ℝ) / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith [h2.2]
    nlinarith [hc]
  · rw [div_lt_iff₀ h2pos]
    have hc : (117783035657 / 10 ^ 12 : ℝ) / 2 ≤
        (117783035657 / 10 ^ 12 : ℝ) / (2 * (693147180 / 10 ^ 9)) * Real.log 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith [h2.1]
    nlinarith [hc]

/-- `3^s = 2^(s log₂ 3)`. -/
theorem three_pow_eq_two_rpow (s : ℕ) :
    (3 : ℝ) ^ s = (2 : ℝ) ^ ((s : ℝ) * (Real.log 3 / Real.log 2)) := by
  rw [Real.log_div_log, mul_comm (s : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), Real.rpow_natCast]

/-! ## 1. Candidate shifts and wrap injectivity (Proposition 5(a)) -/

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
noncomputable def candidateShifts (k s m : ℕ) (e : ℝ) : Finset ℤ := by
  classical
  exact (Finset.Ioo (-(2 : ℤ) ^ k) ((2 : ℤ) ^ k)).filter (fun d =>
    ∃ ν : ℤ, |(ν : ℝ)| ≤ shiftCenterBound s m ∧
      |(d : ℝ) - (ν : ℝ) * shiftSpacing k s m| ≤ shiftRadius k e)

/-- Candidate shifts inject modulo `2^r`. -/
def CanInjectShifts (k s m r : ℕ) (e : ℝ) : Prop :=
  Set.InjOn (fun d : ℤ => d % (2 : ℤ) ^ r) (candidateShifts k s m e : Set ℤ)

/-- More than `2^r` candidates force a wrap collision modulo `2^r`. -/
theorem not_canInjectShifts_of_card_lt {k s m r : ℕ} {e : ℝ}
    (hcard : 2 ^ r < (candidateShifts k s m e).card) : ¬ CanInjectShifts k s m r e := by
  intro hinj
  obtain ⟨d₁, hd₁, d₂, hd₂, hne, heq⟩ := pigeonhole_mod_two_pow hcard
  exact hne (hinj (Finset.mem_coe.mpr hd₁) (Finset.mem_coe.mpr hd₂) heq)

/-- **Disjoint-interval count:** if the windows are disjoint (`2R < spacing`) and lie inside
`(-2^k, 2^k)`, there are at least `(2 ⌊T_ctr⌋ + 1) ⌊2R⌋` candidate shifts. -/
theorem candidateShifts_card_ge {k s m : ℕ} {e : ℝ}
    (hR0 : 0 ≤ shiftRadius k e)
    (hQ : 2 * shiftRadius k e < shiftSpacing k s m)
    (hin : (3 / 4) * (2 : ℝ) ^ k + shiftRadius k e < (2 : ℝ) ^ k) :
    (2 * ⌊shiftCenterBound s m⌋₊ + 1) * ⌊2 * shiftRadius k e⌋₊ ≤
      (candidateShifts k s m e).card := by
  classical
  set R := shiftRadius k e with hR_def
  set Q := shiftSpacing k s m with hQ_def
  set Tc := shiftCenterBound s m with hT_def
  set N := ⌊Tc⌋₊ with hN_def
  set L := ⌊2 * R⌋₊ with hL_def
  have hT0 : 0 ≤ Tc := by rw [hT_def]; unfold shiftCenterBound; positivity
  have hQpos : 0 < Q := by rw [hQ_def]; unfold shiftSpacing; positivity
  have hTQ : Tc * Q = (3 / 4) * (2 : ℝ) ^ k := by
    rw [hT_def, hQ_def]; unfold shiftCenterBound shiftSpacing
    rw [pow_add, div_mul_div_comm, div_eq_iff (by positivity)]
    ring
  have hL : (L : ℝ) ≤ 2 * R := Nat.floor_le (by linarith)
  have hN : (N : ℝ) ≤ Tc := Nat.floor_le hT0
  set D : Finset (ℤ × ℕ) := (Finset.Icc (-(N : ℤ)) N) ×ˢ (Finset.range L) with hD
  have hDcard : D.card = (2 * N + 1) * L := by
    rw [hD, Finset.card_product, Int.card_Icc, Finset.card_range]
    congr 1
    have : (N : ℤ) + 1 - -(N : ℤ) = ((2 * N + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  let φ : ℤ × ℕ → ℤ := fun p => ⌈(p.1 : ℝ) * Q - R⌉ + (p.2 : ℤ)
  have hφ_lo : ∀ p : ℤ × ℕ, (p.1 : ℝ) * Q - R ≤ ((φ p : ℤ) : ℝ) := by
    intro p
    have h1 := Int.le_ceil ((p.1 : ℝ) * Q - R)
    have h2 : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
    simp only [φ]; push_cast; linarith
  have hφ_hi : ∀ p ∈ D, ((φ p : ℤ) : ℝ) ≤ (p.1 : ℝ) * Q + R := by
    intro p hp
    have hi : p.2 < L := Finset.mem_range.mp (Finset.mem_product.mp hp).2
    have hi_r : (p.2 : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hi
    have h1 := Int.ceil_lt_add_one ((p.1 : ℝ) * Q - R)
    simp only [φ]; push_cast; linarith
  have hmaps : ∀ p ∈ D, φ p ∈ candidateShifts k s m e := by
    intro p hp
    have hν := Finset.mem_Icc.mp (Finset.mem_product.mp hp).1
    have hνabs : |(p.1 : ℝ)| ≤ Tc := by
      rw [abs_le]
      have h1 : ((-(N : ℤ) : ℤ) : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hν.1
      have h2 : (p.1 : ℝ) ≤ ((N : ℤ) : ℝ) := by exact_mod_cast hν.2
      push_cast at h1 h2
      constructor <;> linarith
    have hνQ : |(p.1 : ℝ) * Q| ≤ (3 / 4) * (2 : ℝ) ^ k := by
      rw [abs_mul, abs_of_pos hQpos, ← hTQ]
      exact mul_le_mul_of_nonneg_right hνabs hQpos.le
    have hlo := hφ_lo p
    have hhi := hφ_hi p hp
    have hνQ' := abs_le.mp hνQ
    unfold candidateShifts
    rw [Finset.mem_filter, Finset.mem_Ioo, ← hT_def, ← hQ_def, ← hR_def]
    refine ⟨⟨?_, ?_⟩, p.1, hνabs, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · have : ((-(2 : ℤ) ^ k : ℤ) : ℝ) < ((φ p : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have : ((φ p : ℤ) : ℝ) < (((2 : ℤ) ^ k : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  have hkey : ∀ a ∈ D, ∀ b ∈ D, a.1 < b.1 → φ a < φ b := by
    intro a ha b hb hab
    have hab' : (a.1 : ℝ) + 1 ≤ (b.1 : ℝ) := by exact_mod_cast hab
    have h1 := hφ_hi a ha
    have h2 := hφ_lo b
    have h3 : (a.1 : ℝ) * Q + Q ≤ (b.1 : ℝ) * Q := by nlinarith
    have : ((φ a : ℤ) : ℝ) < ((φ b : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  have hinj : Set.InjOn φ (D : Set (ℤ × ℕ)) := by
    intro a ha b hb hab
    rw [Finset.mem_coe] at ha hb
    rcases lt_trichotomy a.1 b.1 with h | h | h
    · exact absurd hab (hkey a ha b hb h).ne
    · have h2 : (a.2 : ℤ) = (b.2 : ℤ) := by
        have h' := hab
        simp only [φ, h] at h'
        omega
      exact Prod.ext h (by exact_mod_cast h2)
    · exact absurd hab.symm (hkey b hb a ha h).ne
  rw [← hDcard]
  exact Finset.card_le_card_of_injOn φ (by intro p hp; exact hmaps p hp) hinj

/-- **Reverse count:** there are at most `(2 T_ctr + 1)(2R + 1)` candidate shifts. -/
theorem candidateShifts_card_le {k s m : ℕ} {e : ℝ} (hR0 : 0 ≤ shiftRadius k e) :
    ((candidateShifts k s m e).card : ℝ) ≤
      (2 * shiftCenterBound s m + 1) * (2 * shiftRadius k e + 1) := by
  classical
  set R := shiftRadius k e with hR_def
  set Q := shiftSpacing k s m with hQ_def
  set Tc := shiftCenterBound s m with hT_def
  have hT0 : 0 ≤ Tc := by rw [hT_def]; unfold shiftCenterBound; positivity
  set M : ℤ := ⌊Tc⌋ with hM_def
  have hM0 : 0 ≤ M := Int.floor_nonneg.mpr hT0
  have hMT : (M : ℝ) ≤ Tc := Int.floor_le Tc
  let I : ℤ → Finset ℤ := fun ν => Finset.Icc ⌈(ν : ℝ) * Q - R⌉ ⌊(ν : ℝ) * Q + R⌋
  have hsub : candidateShifts k s m e ⊆ (Finset.Icc (-M) M).biUnion I := by
    intro d hd
    unfold candidateShifts at hd
    rw [Finset.mem_filter, ← hT_def, ← hQ_def, ← hR_def] at hd
    obtain ⟨ν, hν, hdν⟩ := hd.2
    rw [Finset.mem_biUnion]
    have hν' := abs_le.mp hν
    have hdν' := abs_le.mp hdν
    refine ⟨ν, Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
    · have : -ν ≤ M := Int.le_floor.mpr (by push_cast; linarith)
      linarith
    · exact Int.le_floor.mpr (by linarith)
    · exact Int.ceil_le.mpr (by linarith)
    · exact Int.le_floor.mpr (by linarith)
  have hIcard : ∀ ν : ℤ, ((I ν).card : ℝ) ≤ 2 * R + 1 := by
    intro ν
    simp only [I]
    rw [Int.card_Icc]
    rcases le_or_gt 0 (⌊(ν : ℝ) * Q + R⌋ + 1 - ⌈(ν : ℝ) * Q - R⌉) with hx | hx
    · have hcast : (((⌊(ν : ℝ) * Q + R⌋ + 1 - ⌈(ν : ℝ) * Q - R⌉).toNat : ℕ) : ℝ) =
          ((⌊(ν : ℝ) * Q + R⌋ + 1 - ⌈(ν : ℝ) * Q - R⌉ : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hx
      rw [hcast]
      have h1 := Int.floor_le ((ν : ℝ) * Q + R)
      have h2 := Int.le_ceil ((ν : ℝ) * Q - R)
      push_cast; linarith
    · rw [Int.toNat_of_nonpos hx.le]; push_cast; linarith
  have hIcc : ((Finset.Icc (-M) M).card : ℝ) ≤ 2 * Tc + 1 := by
    rw [Int.card_Icc]
    have h1 : M + 1 - -M = 2 * M + 1 := by ring
    have h2 : (((2 * M + 1).toNat : ℕ) : ℝ) = ((2 * M + 1 : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [h1, h2]; push_cast; linarith
  calc ((candidateShifts k s m e).card : ℝ)
      ≤ (((Finset.Icc (-M) M).biUnion I).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ ν ∈ Finset.Icc (-M) M, ((I ν).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ ν ∈ Finset.Icc (-M) M, (2 * R + 1) := Finset.sum_le_sum (fun ν _ => hIcard ν)
    _ = ((Finset.Icc (-M) M).card : ℝ) * (2 * R + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Tc + 1) * (2 * R + 1) :=
        mul_le_mul_of_nonneg_right hIcc (by linarith)

/-- **Pigeonhole onset criterion (log form):** with `ℓ = log₂ 3`, if
`m + 8 ≤ s ℓ`, `s ℓ + 1 + b + e k < k + m`, `b + e k + 2 < k` (where `k ≤ 2^b`, `k ≥ 100`) and
`m + r < log₂((199/100)^2 · 3k/4) + s ℓ + e k`, then candidate shifts cannot inject mod `2^r`. -/
theorem not_canInjectShifts_of_log_margin {k s m r b : ℕ} {e : ℝ} (he : 0 ≤ e)
    (hk100 : 100 ≤ k) (hkb : (k : ℝ) ≤ (2 : ℝ) ^ b)
    (hT : (m : ℝ) + 8 ≤ (s : ℝ) * (Real.log 3 / Real.log 2))
    (hQ : (s : ℝ) * (Real.log 3 / Real.log 2) + 1 + b + e * k < k + m)
    (_hin : (b : ℝ) + e * k + 2 < k)
    (hmargin : (m : ℝ) + r < Real.logb 2 ((199 / 100 : ℝ) ^ 2 * (3 * (k : ℝ) / 4)) +
      (s : ℝ) * (Real.log 3 / Real.log 2) + e * k) :
    ¬ CanInjectShifts k s m r e := by
  apply not_canInjectShifts_of_card_lt
  set ℓ := Real.log 3 / Real.log 2 with hℓ
  have h3s : (3 : ℝ) ^ s = (2 : ℝ) ^ ((s : ℝ) * ℓ) := three_pow_eq_two_rpow s
  have hk_r : (100 : ℝ) ≤ k := by exact_mod_cast hk100
  have hek : 0 ≤ e * (k : ℝ) := mul_nonneg he (by linarith)
  have hE1 : (1 : ℝ) ≤ (2 : ℝ) ^ (e * (k : ℝ)) := Real.one_le_rpow (by norm_num) hek
  have hR_ge : (k : ℝ) ≤ shiftRadius k e := by unfold shiftRadius; nlinarith
  have hR_le : shiftRadius k e ≤ (2 : ℝ) ^ ((b : ℝ) + e * k) := by
    unfold shiftRadius
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right hkb (by positivity)
  have hT_eq : shiftCenterBound s m = (3 / 4) * (2 : ℝ) ^ ((s : ℝ) * ℓ - m) := by
    unfold shiftCenterBound
    rw [h3s, Real.rpow_sub (by norm_num), Real.rpow_natCast]; ring
  have hQ_eq : shiftSpacing k s m = (2 : ℝ) ^ ((k : ℝ) + m - (s : ℝ) * ℓ) := by
    unfold shiftSpacing
    rw [h3s, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), ← Nat.cast_add, Real.rpow_natCast]
  have hTge : 100 ≤ shiftCenterBound s m := by
    rw [hT_eq]
    have h1 : (2 : ℝ) ^ ((8 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((s : ℝ) * ℓ - m) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    rw [Real.rpow_natCast] at h1
    norm_num at h1
    linarith
  have h2R_lt : 2 * shiftRadius k e < shiftSpacing k s m := by
    rw [hQ_eq]
    calc 2 * shiftRadius k e ≤ 2 * (2 : ℝ) ^ ((b : ℝ) + e * k) := by linarith
      _ = (2 : ℝ) ^ (1 + ((b : ℝ) + e * k)) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2) 1, Real.rpow_one]
      _ < (2 : ℝ) ^ ((k : ℝ) + m - (s : ℝ) * ℓ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hin' : (3 / 4) * (2 : ℝ) ^ k + shiftRadius k e < (2 : ℝ) ^ k := by
    have h1 : (2 : ℝ) ^ ((b : ℝ) + e * k) < (2 : ℝ) ^ ((k : ℝ) - 2) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith [_hin])
    have h2 : (2 : ℝ) ^ ((k : ℝ) - 2) = (2 : ℝ) ^ k / 4 := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_two]; norm_num
    linarith
  have hcard := candidateShifts_card_ge (k := k) (s := s) (m := m) (e := e) (by linarith)
    h2R_lt hin'
  set Tc := shiftCenterBound s m with hTc
  set R := shiftRadius k e with hR
  have hN : Tc - 1 < (⌊Tc⌋₊ : ℝ) := by have := Nat.lt_floor_add_one Tc; linarith
  have hL : 2 * R - 1 < (⌊2 * R⌋₊ : ℝ) := by have := Nat.lt_floor_add_one (2 * R); linarith
  have hprod : (199 / 100 : ℝ) ^ 2 * Tc * R ≤ (((2 * ⌊Tc⌋₊ + 1) * ⌊2 * R⌋₊ : ℕ) : ℝ) := by
    push_cast
    have hA : (199 / 100 : ℝ) * Tc ≤ 2 * (⌊Tc⌋₊ : ℝ) + 1 := by linarith
    have hB : (199 / 100 : ℝ) * R ≤ (⌊2 * R⌋₊ : ℝ) := by linarith
    have hB0 : 0 ≤ (199 / 100 : ℝ) * R := by linarith
    calc (199 / 100 : ℝ) ^ 2 * Tc * R = ((199 / 100) * Tc) * ((199 / 100) * R) := by ring
      _ ≤ (2 * (⌊Tc⌋₊ : ℝ) + 1) * (⌊2 * R⌋₊ : ℝ) := mul_le_mul hA hB hB0 (by linarith)
  have hfpos : (0 : ℝ) < (199 / 100 : ℝ) ^ 2 * (3 * (k : ℝ) / 4) := by positivity
  have hTR : (199 / 100 : ℝ) ^ 2 * Tc * R =
      (2 : ℝ) ^ (Real.logb 2 ((199 / 100 : ℝ) ^ 2 * (3 * (k : ℝ) / 4)) +
        ((s : ℝ) * ℓ - m + e * k)) := by
    rw [hT_eq, hR]
    unfold shiftRadius
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_logb (by norm_num) (by norm_num) hfpos,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    ring
  have hr_lt : (2 : ℝ) ^ r < (199 / 100 : ℝ) ^ 2 * Tc * R := by
    rw [hTR, ← Real.rpow_natCast (2 : ℝ) r]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hfin : ((2 ^ r : ℕ) : ℝ) < ((candidateShifts k s m e).card : ℝ) := by
    push_cast
    calc (2 : ℝ) ^ r < (199 / 100 : ℝ) ^ 2 * Tc * R := hr_lt
      _ ≤ (((2 * ⌊Tc⌋₊ + 1) * ⌊2 * R⌋₊ : ℕ) : ℝ) := hprod
      _ ≤ ((candidateShifts k s m e).card : ℝ) := by exact_mod_cast hcard
  exact_mod_cast hfin

/-! ### The four onset witnesses -/

/-- Wide witness (Theorem 2, `σ = 10^{-4}`): `k = 200,061`, `s = 126,225`, `m = 101,630`,
`r = 98,451`. -/
theorem pigeonhole_floor_wide_200061 :
    ¬ CanInjectShifts 200061 126225 101630 98451 (1 / 10 ^ 7) := by
  have hc := pigeonhole_floor_wide_tight_certs
  dsimp only at hc
  have hl := log2_three_sharp_bounds
  refine not_canInjectShifts_of_log_margin (b := 18) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (by norm_num) ?_
  · push_cast; linarith [hl.1]
  · push_cast; linarith [hl.2]
  · push_cast; linarith [hc.1]

/-- Tight witness (Theorem 1, `σ = 10^{-7}`): `k = 92,000,000`, `s = 58,045,538`,
`m = 46,736,000`, `r = 45,264,038`. -/
theorem pigeonhole_floor_tight_92M :
    ¬ CanInjectShifts 92000000 58045538 46736000 45264038 (1 / 10 ^ 7) := by
  have hc := pigeonhole_floor_wide_tight_certs
  dsimp only at hc
  have hl := log2_three_sharp_bounds
  refine not_canInjectShifts_of_log_margin (b := 27) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (by norm_num) ?_
  · push_cast; linarith [hl.1]
  · push_cast; linarith [hl.2]
  · push_cast; linarith [hc.2.1]

/-- Stage-1 widened witness (`ρ₁ = 0.4882501`, `σ₁ = 1/20000`): `k = 400,290`,
`s = 253,363`, `m = ⌊0.515 k⌋ = 206,149`, `r = ⌈ρ₁ k⌉ = 195,442`. -/
theorem pigeonhole_floor_stage1_wide_400290 :
    ¬ CanInjectShifts 400290 253363 206149 195442 (1 / 10 ^ 7) := by
  have hl := log2_three_sharp_bounds
  have hf : (121 / 6 : ℝ) < Real.logb 2 ((199 / 100 : ℝ) ^ 2 * (3 * 400290 / 4)) := by
    have h1 : (2 : ℝ) ^ (121 : ℕ) < ((199 / 100 : ℝ) ^ 2 * (3 * 400290 / 4)) ^ (6 : ℕ) := by
      norm_num
    have h2 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h1
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h2
    push_cast at h2; linarith
  refine not_canInjectShifts_of_log_margin (b := 19) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (by norm_num) ?_
  · push_cast; linarith [hl.1]
  · push_cast; linarith [hl.2]
  · push_cast; linarith [hl.1]

/-- Stage-1 original witness (`ρ₁ = 0.4882002`, `σ₁ = 10^{-7}`): `k = 290,000,000`,
`s = 183,555,131`, `m = ⌊0.515 k⌋ = 149,350,000`, `r = ⌈ρ₁ k⌉ = 141,578,058`. -/
theorem pigeonhole_floor_stage1_orig_290M :
    ¬ CanInjectShifts 290000000 183555131 149350000 141578058 (1 / 10 ^ 7) := by
  have hl := log2_three_sharp_bounds
  have hf : (148 / 5 : ℝ) < Real.logb 2 ((199 / 100 : ℝ) ^ 2 * (3 * 290000000 / 4)) := by
    have h1 : (2 : ℝ) ^ (148 : ℕ) < ((199 / 100 : ℝ) ^ 2 * (3 * 290000000 / 4)) ^ (5 : ℕ) := by
      norm_num
    have h2 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h1
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h2
    push_cast at h2; linarith
  refine not_canInjectShifts_of_log_margin (b := 29) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ (by norm_num) ?_
  · push_cast; linarith [hl.1]
  · push_cast; linarith [hl.2]
  · push_cast; linarith [hl.1]

/-! ### Onset floors `k₀ > k` -/

/-- Two-window prefix split `r = ⌈(0.492 + δ + 3e + σ) k⌉` at slice `s`, `δ = s / (p k) - 1`
(the split of `HasWrapSeparation`). -/
noncomputable def twoWindowSplitR (σ : ℝ) (k s : ℕ) : ℕ :=
  Nat.ceil ((492 / 1000 + ((s : ℝ) / ((Real.log 2 / Real.log 3) * (k : ℝ)) - 1) +
    3 / 10 ^ 7 + σ) * (k : ℝ))

/-- `s / (p k) = s log₂ 3 / k`. -/
lemma div_p_mul_eq {s k : ℕ} (hk : 0 < k) :
    (s : ℝ) / ((Real.log 2 / Real.log 3) * (k : ℝ)) =
      (s : ℝ) * (Real.log 3 / Real.log 2) / (k : ℝ) := by
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have h3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

/-- Eligible two-window slice: `2^((1 - e) k) ≤ 3^s < 2^(1.012 k)`. -/
def TwoWindowEligible (k s : ℕ) : Prop :=
  (2 : ℝ) ^ ((1 - (1 : ℝ) / 10 ^ 7) * (k : ℝ)) ≤ (3 : ℝ) ^ s ∧
    (3 : ℝ) ^ s < (2 : ℝ) ^ ((1012 / 1000 : ℝ) * (k : ℝ))

/-- Eligible Stage-1 slice: `2^((1 - e) k) ≤ 3^s ≤ 2^((1 + η) k)`, `η = 0.0032`. -/
def Stage1Eligible (k s : ℕ) : Prop :=
  (2 : ℝ) ^ ((1 - (1 : ℝ) / 10 ^ 7) * (k : ℝ)) ≤ (3 : ℝ) ^ s ∧
    (3 : ℝ) ^ s ≤ (2 : ℝ) ^ ((1 + 32 / 10 ^ 4 : ℝ) * (k : ℝ))

/-- Eligibility from exponent bounds on `s log₂ 3`. -/
lemma twoWindowEligible_of {k s : ℕ}
    (hlo : (1 - (1 : ℝ) / 10 ^ 7) * (k : ℝ) ≤ (s : ℝ) * (Real.log 3 / Real.log 2))
    (hhi : (s : ℝ) * (Real.log 3 / Real.log 2) < (1012 / 1000 : ℝ) * (k : ℝ)) :
    TwoWindowEligible k s := by
  rw [TwoWindowEligible, three_pow_eq_two_rpow]
  exact ⟨Real.rpow_le_rpow_of_exponent_le (by norm_num) hlo,
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hhi⟩

lemma stage1Eligible_of {k s : ℕ}
    (hlo : (1 - (1 : ℝ) / 10 ^ 7) * (k : ℝ) ≤ (s : ℝ) * (Real.log 3 / Real.log 2))
    (hhi : (s : ℝ) * (Real.log 3 / Real.log 2) ≤ (1 + 32 / 10 ^ 4 : ℝ) * (k : ℝ)) :
    Stage1Eligible k s := by
  rw [Stage1Eligible, three_pow_eq_two_rpow]
  exact ⟨Real.rpow_le_rpow_of_exponent_le (by norm_num) hlo,
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hhi⟩

/-- **Wide onset floor `k₀ > 200,061`:** any rank `k₀` above which candidate shifts inject
modulo `2^r` (wide split, `σ = 10^{-4}`) on every eligible slice exceeds `200,061`. -/
theorem wide_onset_floor (k₀ : ℕ)
    (h : ∀ k : ℕ, k₀ ≤ k → ∀ s : ℕ, TwoWindowEligible k s →
      CanInjectShifts k s ((508 * k) / 1000) (twoWindowSplitR (1 / 10 ^ 4) k s) (1 / 10 ^ 7)) :
    200061 < k₀ := by
  by_contra hle
  push Not at hle
  have hl := log2_three_sharp_bounds
  have helig : TwoWindowEligible 200061 126225 :=
    twoWindowEligible_of (by push_cast; linarith [hl.1]) (by push_cast; linarith [hl.2])
  have hr : twoWindowSplitR (1 / 10 ^ 4) 200061 126225 = 98451 := by
    unfold twoWindowSplitR
    rw [div_p_mul_eq (by norm_num), Nat.ceil_eq_iff (by norm_num),
      show (98451 - 1 : ℕ) = 98450 by norm_num]
    push_cast
    constructor <;> nlinarith [hl.1, hl.2]
  have hinj := h 200061 hle 126225 helig
  rw [hr, show (508 * 200061) / 1000 = 101630 by norm_num] at hinj
  exact pigeonhole_floor_wide_200061 hinj

/-- **Tight onset floor `k₀ > 92,000,000`** (tight split, `σ = 10^{-7}`). -/
theorem tight_onset_floor (k₀ : ℕ)
    (h : ∀ k : ℕ, k₀ ≤ k → ∀ s : ℕ, TwoWindowEligible k s →
      CanInjectShifts k s ((508 * k) / 1000) (twoWindowSplitR (1 / 10 ^ 7) k s) (1 / 10 ^ 7)) :
    92000000 < k₀ := by
  by_contra hle
  push Not at hle
  have hl := log2_three_sharp_bounds
  have helig : TwoWindowEligible 92000000 58045538 :=
    twoWindowEligible_of (by push_cast; linarith [hl.1]) (by push_cast; linarith [hl.2])
  have hr : twoWindowSplitR (1 / 10 ^ 7) 92000000 58045538 = 45264038 := by
    unfold twoWindowSplitR
    rw [div_p_mul_eq (by norm_num), Nat.ceil_eq_iff (by norm_num),
      show (45264038 - 1 : ℕ) = 45264037 by norm_num]
    push_cast
    constructor <;> nlinarith [hl.1, hl.2]
  have hinj := h 92000000 hle 58045538 helig
  rw [hr, show (508 * 92000000) / 1000 = 46736000 by norm_num] at hinj
  exact pigeonhole_floor_tight_92M hinj

/-- **Stage-1 widened onset floor `k₀ > 400,290`** (`m₁ = ⌊0.515 k⌋`, `r = ⌈0.4882501 k⌉`). -/
theorem stage1_wide_onset_floor (k₀ : ℕ)
    (h : ∀ k : ℕ, k₀ ≤ k → ∀ s : ℕ, Stage1Eligible k s →
      CanInjectShifts k s ((515 * k) / 1000) (Nat.ceil ((4882501 / 10 ^ 7 : ℝ) * (k : ℝ)))
        (1 / 10 ^ 7)) :
    400290 < k₀ := by
  by_contra hle
  push Not at hle
  have hl := log2_three_sharp_bounds
  have helig : Stage1Eligible 400290 253363 :=
    stage1Eligible_of (by push_cast; linarith [hl.1]) (by push_cast; linarith [hl.2])
  have hr : Nat.ceil ((4882501 / 10 ^ 7 : ℝ) * ((400290 : ℕ) : ℝ)) = 195442 := by
    rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  have hinj := h 400290 hle 253363 helig
  rw [hr, show (515 * 400290) / 1000 = 206149 by norm_num] at hinj
  exact pigeonhole_floor_stage1_wide_400290 hinj

/-- **Stage-1 original onset floor `k₀ > 290,000,000`** (`r = ⌈0.4882002 k⌉`). -/
theorem stage1_orig_onset_floor (k₀ : ℕ)
    (h : ∀ k : ℕ, k₀ ≤ k → ∀ s : ℕ, Stage1Eligible k s →
      CanInjectShifts k s ((515 * k) / 1000) (Nat.ceil ((4882002 / 10 ^ 7 : ℝ) * (k : ℝ)))
        (1 / 10 ^ 7)) :
    290000000 < k₀ := by
  by_contra hle
  push Not at hle
  have hl := log2_three_sharp_bounds
  have helig : Stage1Eligible 290000000 183555131 :=
    stage1Eligible_of (by push_cast; linarith [hl.1]) (by push_cast; linarith [hl.2])
  have hr : Nat.ceil ((4882002 / 10 ^ 7 : ℝ) * ((290000000 : ℕ) : ℝ)) = 141578058 := by
    rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  have hinj := h 290000000 hle 183555131 helig
  rw [hr, show (515 * 290000000) / 1000 = 149350000 by norm_num] at hinj
  exact pigeonhole_floor_stage1_orig_290M hinj

/-- **Cutoff reversal at `k = 300,000,000`:** on the tight split (`σ = 10^{-7}`), for every
eligible slice `s` the candidate count divided by `2^r` is below `2^(-56)`. -/
theorem tight_candidate_ratio_cutoff_300M (s : ℕ)
    (hs : (2 : ℝ) ^ ((1 - (1 : ℝ) / 10 ^ 7) * ((300000000 : ℕ) : ℝ)) ≤ (3 : ℝ) ^ s) :
    ((candidateShifts 300000000 s ((508 * 300000000) / 1000) (1 / 10 ^ 7)).card : ℝ) /
        (2 : ℝ) ^ (twoWindowSplitR (1 / 10 ^ 7) 300000000 s) < (2 : ℝ) ^ (-56 : ℝ) := by
  set k : ℕ := 300000000 with hk
  have hm : (508 * k) / 1000 = 152400000 := by norm_num [hk]
  rw [hm]
  set ℓ := Real.log 3 / Real.log 2 with hℓ
  have h3s : (3 : ℝ) ^ s = (2 : ℝ) ^ ((s : ℝ) * ℓ) := three_pow_eq_two_rpow s
  have hk_r : (k : ℝ) = 300000000 := by norm_num [hk]
  -- `s ℓ ≥ (1 - e) k`
  have hsl : (1 - (1 : ℝ) / 10 ^ 7) * (k : ℝ) ≤ (s : ℝ) * ℓ := by
    rw [h3s] at hs
    exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hs
  -- `r ≥ (0.492 + δ + 4e) k = 0.492 k + s ℓ - k + 4 e k`
  have hr : (492 / 1000 : ℝ) * k + (s : ℝ) * ℓ - k + 4 / 10 ^ 7 * k ≤
      (twoWindowSplitR (1 / 10 ^ 7) k s : ℝ) := by
    unfold twoWindowSplitR
    rw [div_p_mul_eq (by norm_num [hk]), ← hℓ]
    refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
    have hk0 : (k : ℝ) ≠ 0 := by rw [hk_r]; norm_num
    have hcancel : (s : ℝ) * ℓ / (k : ℝ) * (k : ℝ) = (s : ℝ) * ℓ := div_mul_cancel₀ _ hk0
    linear_combination (-1 : ℝ) * hcancel
  have hR0 : 0 ≤ shiftRadius k (1 / 10 ^ 7) := by unfold shiftRadius; positivity
  have hcard := candidateShifts_card_le (k := k) (s := s) (m := 152400000) hR0
  -- `T_ctr ≥ 1` and `R ≥ 1`
  have hT_eq : shiftCenterBound s 152400000 = (3 / 4) * (2 : ℝ) ^ ((s : ℝ) * ℓ - 152400000) := by
    unfold shiftCenterBound
    rw [h3s, Real.rpow_sub (by norm_num), ← Real.rpow_natCast (2 : ℝ) 152400000]
    push_cast; ring
  have hT1 : 1 ≤ shiftCenterBound s 152400000 := by
    rw [hT_eq]
    have h1 : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ ((s : ℝ) * ℓ - 152400000) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hk_r] at hsl; linarith)
    rw [Real.rpow_one] at h1
    linarith
  have hR_eq : shiftRadius k (1 / 10 ^ 7) = 300000000 * (2 : ℝ) ^ (30 : ℝ) := by
    unfold shiftRadius; rw [hk_r]; norm_num
  have hR1 : 1 ≤ shiftRadius k (1 / 10 ^ 7) := by
    rw [hR_eq]
    have := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 30)
    linarith
  set Tc := shiftCenterBound s 152400000 with hTc
  set R := shiftRadius k (1 / 10 ^ 7) with hR
  have h9 : (2 * Tc + 1) * (2 * R + 1) ≤ 9 * (Tc * R) := by nlinarith
  -- `9 T R = (27/4) k 2^(s ℓ - m + 30)` and `2^r ≥ 2^(0.492 k + s ℓ - k + 120)`
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ (twoWindowSplitR (1 / 10 ^ 7) k s) := by positivity
  have h2r : (2 : ℝ) ^ ((492 / 1000 : ℝ) * k + (s : ℝ) * ℓ - k + 4 / 10 ^ 7 * k) ≤
      (2 : ℝ) ^ (twoWindowSplitR (1 / 10 ^ 7) k s) := by
    rw [← Real.rpow_natCast (2 : ℝ) (twoWindowSplitR (1 / 10 ^ 7) k s)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hr
  have hTR : 9 * (Tc * R) = (27 / 4 * 300000000 : ℝ) * (2 : ℝ) ^ ((s : ℝ) * ℓ - 152400000 + 30) := by
    rw [hT_eq, hR_eq, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring
  have hexp : (2 : ℝ) ^ ((s : ℝ) * ℓ - 152400000 + 30) =
      (2 : ℝ) ^ ((492 / 1000 : ℝ) * k + (s : ℝ) * ℓ - k + 4 / 10 ^ 7 * k) *
        (2 : ℝ) ^ (-90 : ℝ) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; rw [hk_r]; ring
  have hfinal : (27 / 4 * 300000000 : ℝ) * (2 : ℝ) ^ (-90 : ℝ) < (2 : ℝ) ^ (-56 : ℝ) := by
    have hsplit : (2 : ℝ) ^ (-90 : ℝ) = (2 : ℝ) ^ (-56 : ℝ) * (2 : ℝ) ^ (-34 : ℝ) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
    have h34 : (2 : ℝ) ^ (-34 : ℝ) = 1 / 2 ^ 34 := by
      rw [Real.rpow_neg (by norm_num), show (34 : ℝ) = ((34 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]; ring
    rw [hsplit, h34]
    have h56 : (0 : ℝ) < (2 : ℝ) ^ (-56 : ℝ) := by positivity
    nlinarith
  rw [div_lt_iff₀ h2r_pos]
  calc ((candidateShifts k s 152400000 (1 / 10 ^ 7)).card : ℝ)
      ≤ (2 * Tc + 1) * (2 * R + 1) := hcard
    _ ≤ 9 * (Tc * R) := h9
    _ = (27 / 4 * 300000000 : ℝ) * (2 : ℝ) ^ (-90 : ℝ) *
          (2 : ℝ) ^ ((492 / 1000 : ℝ) * k + (s : ℝ) * ℓ - k + 4 / 10 ^ 7 * k) := by
        rw [hTR, hexp]; ring
    _ < (2 : ℝ) ^ (-56 : ℝ) *
          (2 : ℝ) ^ ((492 / 1000 : ℝ) * k + (s : ℝ) * ℓ - k + 4 / 10 ^ 7 * k) :=
        mul_lt_mul_of_pos_right hfinal (by positivity)
    _ ≤ (2 : ℝ) ^ (-56 : ℝ) * (2 : ℝ) ^ (twoWindowSplitR (1 / 10 ^ 7) k s) :=
        mul_le_mul_of_nonneg_left h2r (by positivity)

/-! ## 2. Dyadic subgroup obstruction and shift-1 coalescence (Proposition 5(b)) -/

/-- **Dyadic subgroup ↔ shared prefix parities:** for `h ≤ k`, two starts differ by an element
of `G = 2^h ℤ / 2^k ℤ` (inside `ZMod (2^k)`) iff their first `h` shortcut parities agree. -/
theorem dyadic_subgroup_iff_parityWord {h k : ℕ} (hhk : h ≤ k) (a b : ℕ) :
    ((a : ZMod (2 ^ k)) - (b : ZMod (2 ^ k)) ∈
        AddSubgroup.zmultiples ((2 ^ h : ℕ) : ZMod (2 ^ k))) ↔
      parityWord h a = parityWord h b := by
  have hdvd_hk : (2 : ℤ) ^ h ∣ (2 : ℤ) ^ k := pow_dvd_pow 2 hhk
  have hpow : (((2 ^ h : ℕ)) : ℤ) = (2 : ℤ) ^ h := by norm_num
  have hk2 : (((2 ^ k : ℕ)) : ℤ) = (2 : ℤ) ^ k := by norm_num
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨z, hz⟩
    rw [zsmul_eq_mul] at hz
    have hcast : (((z * (2 : ℤ) ^ h : ℤ)) : ZMod (2 ^ k)) =
        (((a : ℤ) - (b : ℤ) : ℤ) : ZMod (2 ^ k)) := by
      push_cast at hz ⊢; exact hz
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, hk2] at hcast
    have h2 : (2 : ℤ) ^ h ∣ (a : ℤ) - (b : ℤ) := by
      have h1 := dvd_trans hdvd_hk hcast
      have h3 : (2 : ℤ) ^ h ∣ z * (2 : ℤ) ^ h := dvd_mul_left _ _
      have h4 := dvd_add h1 h3
      rwa [sub_add_cancel] at h4
    have h4 : ((2 ^ h : ℕ) : ℤ) ∣ (b : ℤ) - (a : ℤ) := by
      rw [hpow]; exact dvd_sub_comm.mp h2
    have hmod : a % 2 ^ h = b % 2 ^ h := Nat.modEq_iff_dvd.mpr h4
    rw [← parityWord_mod h a, ← parityWord_mod h b, hmod]
  · intro hpw
    have hmod := mod_two_pow_eq_of_parityWord_eq h hpw
    have hdvd : ((2 ^ h : ℕ) : ℤ) ∣ (b : ℤ) - (a : ℤ) := Nat.modEq_iff_dvd.mp hmod
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨-c, ?_⟩
    rw [zsmul_eq_mul]
    have hab : (a : ℤ) - (b : ℤ) = (-c) * ((2 ^ h : ℕ) : ℤ) := by linarith [hc]
    have hz : (((-c) * ((2 ^ h : ℕ) : ℤ) : ℤ) : ZMod (2 ^ k)) =
        (((a : ℤ) - (b : ℤ) : ℤ) : ZMod (2 ^ k)) := by rw [hab]
    push_cast at hz ⊢
    exact hz

/-- **Shift-1 tilted autocorrelation (Proposition 5(b), exponent form):** for every `u > 0` and
`k ≥ 3`, `G_k(1) = ∑_{n < 2^k} u^((s_k(n) + s_k(n+1)) / 2) ≥ u (1 + u)^(k - 3)`. -/
theorem shift_one_autocorrelation_rpow {k : ℕ} (hk : 3 ≤ k) {u : ℝ} (hu : 0 < u) :
    u * (1 + u) ^ (k - 3) ≤
      ∑ n ∈ Finset.range (2 ^ k),
        u ^ (((oddCount k n + oddCount k (n + 1) : ℕ) : ℝ) / 2) := by
  have h := shift_one_autocorrelation_lower hk hu.le
  have heq : ∀ n : ℕ, Real.sqrt (u ^ oddCount k n * u ^ oddCount k (n + 1)) =
      u ^ (((oddCount k n + oddCount k (n + 1) : ℕ) : ℝ) / 2) := by
    intro n
    rw [← pow_add, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast u (oddCount k n + oddCount k (n + 1)), ← Real.rpow_mul hu.le]
    congr 1; ring
  simpa only [heq] using h

/-! ## 3. Cycle lemma and the Cauchy–Schwarz self-collision floor (Proposition 5(c)) -/

/-- Shortcut odd count as a count over `range i`. -/
theorem oddCount_eq_card_range (i n : ℕ) :
    oddCount i n = ((Finset.range i).filter (fun l => T^[l] n % 2 = 1)).card := by
  induction i with
  | zero => simp [oddCount]
  | succ i ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), ← ih]; simp [oddCount, h]
    · rw [← ih]; simp [oddCount, h]

/-- Number of `l ∈ [a, b)` with `l % k ∈ S` (periodic extension of `S ⊆ [0, k)`). -/
def cyclicCount (k : ℕ) (S : Finset ℕ) (a b : ℕ) : ℕ :=
  ((Finset.Ico a b).filter (fun l => l % k ∈ S)).card

theorem cyclicCount_add {k : ℕ} (S : Finset ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    cyclicCount k S a c = cyclicCount k S a b + cyclicCount k S b c := by
  unfold cyclicCount
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc, Finset.filter_union,
    Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a b c)

theorem cyclicCount_shift {k : ℕ} (S : Finset ℕ) (a b : ℕ) :
    cyclicCount k S (a + k) (b + k) = cyclicCount k S a b := by
  unfold cyclicCount
  refine Finset.card_nbij' (fun l => l - k) (fun l => l + k) ?_ ?_ ?_ ?_
  · intro l hl
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hl ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have : l = (l - k) + k := by omega
    rw [this, Nat.add_mod_right] at hl
    simpa using hl.2
  · intro l hl
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hl ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Nat.add_mod_right]; exact hl.2
  · intro l hl
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hl
    (try simp only); omega
  · intro l _
    (try simp only); omega

theorem cyclicCount_zero_eq {k : ℕ} {S : Finset ℕ} (_hS : S ⊆ Finset.range k) {b : ℕ}
    (hb : b ≤ k) : cyclicCount k S 0 b = (S.filter (· < b)).card := by
  unfold cyclicCount
  congr 1
  ext l
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨-, hl⟩, hS'⟩
    rw [Nat.mod_eq_of_lt (by omega)] at hS'
    exact ⟨hS', hl⟩
  · rintro ⟨hl, hlb⟩
    refine ⟨⟨Nat.zero_le _, hlb⟩, ?_⟩
    rw [Nat.mod_eq_of_lt (by omega)]; exact hl

/-- Cyclic rotation of `S ⊆ [0, k)` by `j`: `l ∈ rotateSet k j S ↔ (l + j) % k ∈ S`. -/
def rotateSet (k j : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Finset.range k).filter (fun l => (l + j) % k ∈ S)

theorem rotateSet_prefix {k j : ℕ} (S : Finset ℕ) {i : ℕ} (hi : i ≤ k) :
    ((rotateSet k j S).filter (· < i)).card = cyclicCount k S j (j + i) := by
  unfold rotateSet cyclicCount
  refine Finset.card_nbij' (fun l => l + j) (fun l => l - j) ?_ ?_ ?_ ?_
  · intro l hl
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hl ⊢
    exact ⟨⟨by omega, by omega⟩, hl.1.2⟩
  · intro l hl
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hl ⊢
    refine ⟨⟨by omega, ?_⟩, by omega⟩
    rw [Nat.sub_add_cancel hl.1.1]; exact hl.2
  · intro l _
    (try simp only); omega
  · intro l hl
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hl
    (try simp only); omega

theorem rotateSet_card {k j : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range k) (hj : j ≤ k) :
    (rotateSet k j S).card = S.card := by
  have h1 : (rotateSet k j S).filter (· < k) = rotateSet k j S := by
    apply Finset.filter_true_of_mem
    intro l hl
    unfold rotateSet at hl
    exact Finset.mem_range.mp (Finset.mem_filter.mp hl).1
  rw [← h1, rotateSet_prefix S le_rfl, cyclicCount_add S hj (Nat.le_add_left k j)]
  have h2 : cyclicCount k S k (j + k) = cyclicCount k S 0 j := by
    have := cyclicCount_shift (k := k) S 0 j
    rwa [Nat.zero_add] at this
  rw [h2, add_comm, ← cyclicCount_add S (Nat.zero_le j) hj, cyclicCount_zero_eq hS le_rfl]
  congr 1
  exact Finset.filter_true_of_mem (fun l hl => Finset.mem_range.mp (hS hl))

theorem rotateSet_rotateSet {k j : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range k) (hj : j ≤ k) :
    rotateSet k (k - j) (rotateSet k j S) = S := by
  ext l
  unfold rotateSet
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hl, -, h⟩
    rwa [Nat.mod_add_mod, show l + (k - j) + j = l + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hl] at h
  · intro hlS
    have hl : l < k := Finset.mem_range.mp (hS hlS)
    refine ⟨hl, Nat.mod_lt _ (by omega), ?_⟩
    rwa [Nat.mod_add_mod, show l + (k - j) + j = l + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hl]

/-- Odd-position sets of size `s` in `[0, k)` all of whose prefixes satisfy `2^i ≤ 3^(#odd)`. -/
noncomputable def goodWords (k s : ℕ) : Finset (Finset ℕ) := by
  classical
  exact ((Finset.range k).powersetCard s).filter
    (fun S => ∀ i : ℕ, i ≤ k → 2 ^ i ≤ 3 ^ (S.filter (· < i)).card)

/-- **Cycle lemma:** if `2^k ≤ 3^s`, then `C(k, s) ≤ k · #goodWords k s` (each word has a
rotation past the minimum of its prefix surplus walk with every prefix surplus nonnegative). -/
theorem choose_le_mul_card_goodWords {k s : ℕ} (hk : 1 ≤ k) (hs : 2 ^ k ≤ 3 ^ s) :
    Nat.choose k s ≤ k * (goodWords k s).card := by
  classical
  set W := (Finset.range k).powersetCard s with hW_def
  have hW : W.card = Nat.choose k s := by rw [hW_def, Finset.card_powersetCard, Finset.card_range]
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hlog : (k : ℝ) * Real.log 2 ≤ (s : ℝ) * Real.log 3 := by
    have h := Real.log_le_log (by positivity) (show ((2 : ℝ) ^ k) ≤ (3 : ℝ) ^ s by exact_mod_cast hs)
    rwa [Real.log_pow, Real.log_pow] at h
  have hcover : W ⊆ (goodWords k s).biUnion
      (fun G => (Finset.range k).image (fun t => rotateSet k t G)) := by
    intro S hSW
    obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hSW
    let F : ℕ → ℝ := fun a => (cyclicCount k S 0 a : ℝ) * Real.log 3 - (a : ℝ) * Real.log 2
    obtain ⟨j, hj, hjmin⟩ :=
      Finset.exists_min_image (Finset.range k) F ⟨0, Finset.mem_range.mpr hk⟩
    have hjk : j < k := Finset.mem_range.mp hj
    have hcs : cyclicCount k S 0 k = s := by
      rw [cyclicCount_zero_eq hSsub le_rfl, ← hScard]
      congr 1
      exact Finset.filter_true_of_mem (fun l hl => Finset.mem_range.mp (hSsub hl))
    have hF0 : F 0 = 0 := by simp [F, cyclicCount]
    have hFk : 0 ≤ F k := by simp only [F, hcs]; linarith
    have hFadd : ∀ a b : ℕ, a ≤ b → F b - F a =
        (cyclicCount k S a b : ℝ) * Real.log 3 - ((b - a : ℕ) : ℝ) * Real.log 2 := by
      intro a b hab
      have h := cyclicCount_add (k := k) S (Nat.zero_le a) hab
      simp only [F]
      rw [h]
      push_cast [Nat.cast_sub hab]
      ring
    set G := rotateSet k j S with hG
    have hGsub : G ⊆ Finset.range k := by rw [hG]; exact Finset.filter_subset _ _
    have hGcard : G.card = s := by rw [hG, rotateSet_card hSsub hjk.le, hScard]
    have hGgood : G ∈ goodWords k s := by
      unfold goodWords
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨hGsub, hGcard⟩, fun i hi => ?_⟩
      rw [hG, rotateSet_prefix S hi]
      have hsurplus : (i : ℝ) * Real.log 2 ≤
          (cyclicCount k S j (j + i) : ℝ) * Real.log 3 := by
        have hji := hFadd j (j + i) (Nat.le_add_right j i)
        rw [show j + i - j = i by omega] at hji
        have hge : F j ≤ F (j + i) := by
          rcases lt_or_ge (j + i) k with hlt | hge
          · exact hjmin (j + i) (Finset.mem_range.mpr hlt)
          · obtain ⟨t, ht⟩ : ∃ t, j + i = k + t := ⟨j + i - k, by omega⟩
            have htk : t < k := by omega
            have hmin := hjmin t (Finset.mem_range.mpr htk)
            have e1 := hFadd k (k + t) (Nat.le_add_right k t)
            have e2 := hFadd 0 t (Nat.zero_le t)
            have hshift : cyclicCount k S k (k + t) = cyclicCount k S 0 t := by
              have := cyclicCount_shift (k := k) S 0 t
              rwa [Nat.zero_add, Nat.add_comm t k] at this
            rw [hshift, show k + t - k = t by omega] at e1
            rw [show t - 0 = t by omega] at e2
            rw [ht]
            linarith
        linarith
      have h2 : ((2 ^ i : ℕ) : ℝ) ≤ ((3 ^ (cyclicCount k S j (j + i)) : ℕ) : ℝ) := by
        push_cast
        rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        exact hsurplus
      exact_mod_cast h2
    rw [Finset.mem_biUnion]
    refine ⟨G, hGgood, Finset.mem_image.mpr ⟨(k - j) % k,
      Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩⟩
    have hrot : rotateSet k ((k - j) % k) G = rotateSet k (k - j) G := by
      unfold rotateSet
      exact Finset.filter_congr (fun l _ => by rw [Nat.add_mod_mod])
    rw [hrot, hG, rotateSet_rotateSet hSsub hjk.le]
  calc Nat.choose k s = W.card := hW.symm
    _ ≤ ((goodWords k s).biUnion
          (fun G => (Finset.range k).image (fun t => rotateSet k t G))).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ G ∈ goodWords k s, ((Finset.range k).image (fun t => rotateSet k t G)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _G ∈ goodWords k s, k :=
        Finset.sum_le_sum (fun G _ => (Finset.card_image_le).trans (by simp))
    _ = k * (goodWords k s).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Untrimmed first-window survivors: starts `n ∈ [2^k, 2^(k+1))` with `2^i ≤ 3^(s_i(n))` for
every prefix `i ≤ k` (nonnegative prefix surplus). -/
noncomputable def firstWindowSurvivors (k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
    (fun n => ∀ i : ℕ, i ≤ k → 2 ^ i ≤ 3 ^ oddCount i n)

/-- Odd-step positions of `n` among its first `k` shortcut steps. -/
def oddSet (k n : ℕ) : Finset ℕ :=
  (Finset.range k).filter (fun l => T^[l] n % 2 = 1)

/-- Every good word is the parity word of a first-window survivor (Terras bijection). -/
theorem card_goodWords_le (k s : ℕ) :
    (goodWords k s).card ≤ (firstWindowSurvivors k).card := by
  classical
  have hsub : goodWords k s ⊆ (firstWindowSurvivors k).image (oddSet k) := by
    intro G hG
    unfold goodWords at hG
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hG
    obtain ⟨⟨hGsub, -⟩, hGgood⟩ := hG
    obtain ⟨r, hr⟩ := (parityWord_bijective_shell k).2 (fun l : Fin k => decide (l.val ∈ G))
    have hpar : ∀ l, l < k → (T^[l] (2 ^ k + r.val) % 2 = 1 ↔ l ∈ G) := by
      intro l hl
      have h := congrFun hr ⟨l, hl⟩
      simp only [parityWord, stepParity] at h
      simpa using h
    have hodd : ∀ i, i ≤ k → oddCount i (2 ^ k + r.val) = (G.filter (· < i)).card := by
      intro i hi
      rw [oddCount_eq_card_range]
      congr 1
      ext l
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hli, hodd⟩; exact ⟨(hpar l (by omega)).mp hodd, hli⟩
      · rintro ⟨hlG, hli⟩; exact ⟨hli, (hpar l (by omega)).mpr hlG⟩
    rw [Finset.mem_image]
    refine ⟨2 ^ k + r.val, ?_, ?_⟩
    · unfold firstWindowSurvivors
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨Nat.le_add_right _ _, by have := r.isLt; rw [pow_succ]; omega⟩,
        fun i hi => ?_⟩
      rw [hodd i hi]; exact hGgood i hi
    · unfold oddSet
      ext l
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hl, hodd⟩; exact (hpar l hl).mp hodd
      · intro hlG
        have hl := Finset.mem_range.mp (hGsub hlG)
        exact ⟨hl, (hpar l hl).mpr hlG⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- **Binomial mode bound:** for `0 < s < k` and `x = s / k`,
`1 ≤ (k + 1) C(k, s) x^s (1 - x)^(k - s)`. -/
theorem binom_mode_ge {k s : ℕ} (hs0 : 0 < s) (hsk : s < k) :
    1 ≤ ((k : ℝ) + 1) *
      ((Nat.choose k s : ℝ) * (((s : ℝ) / k) ^ s * (1 - (s : ℝ) / k) ^ (k - s))) := by
  set x : ℝ := (s : ℝ) / k with hx_def
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hs_r : (0 : ℝ) < s := by exact_mod_cast hs0
  have hsk_r : (s : ℝ) < k := by exact_mod_cast hsk
  have hx0 : 0 < x := by rw [hx_def]; positivity
  have hx1 : x < 1 := by rw [hx_def, div_lt_one hk0]; exact hsk_r
  let t : ℕ → ℝ := fun j => (Nat.choose k j : ℝ) * x ^ j * (1 - x) ^ (k - j)
  have ht0 : ∀ j, 0 ≤ t j := fun j => by
    have : 0 ≤ 1 - x := by linarith
    positivity
  have hxs : x * ((k : ℝ) - s) = (1 - x) * s := by
    rw [hx_def]; field_simp
  have hratio : ∀ j, j < k →
      t (j + 1) * (((j : ℝ) + 1) * ((k : ℝ) - s)) = t j * (((k : ℝ) - j) * s) := by
    intro j hj
    have hc : (Nat.choose k (j + 1) : ℝ) * ((j : ℝ) + 1) =
        (Nat.choose k j : ℝ) * ((k : ℝ) - j) := by
      have h := Nat.choose_succ_right_eq k j
      have hkj : ((k - j : ℕ) : ℝ) = (k : ℝ) - j := Nat.cast_sub hj.le
      rw [← hkj]; exact_mod_cast h
    have hpow : (1 - x) ^ (k - j) = (1 - x) ^ (k - (j + 1)) * (1 - x) := by
      rw [← pow_succ]; congr 1; omega
    simp only [t]
    rw [hpow]
    calc (Nat.choose k (j + 1) : ℝ) * x ^ (j + 1) * (1 - x) ^ (k - (j + 1)) *
          (((j : ℝ) + 1) * ((k : ℝ) - s))
        = ((Nat.choose k (j + 1) : ℝ) * ((j : ℝ) + 1)) * x ^ j * (1 - x) ^ (k - (j + 1)) *
            (x * ((k : ℝ) - s)) := by ring
      _ = ((Nat.choose k j : ℝ) * ((k : ℝ) - j)) * x ^ j * (1 - x) ^ (k - (j + 1)) *
            ((1 - x) * s) := by rw [hc, hxs]
      _ = _ := by ring
  have hup : ∀ j, j < s → t j ≤ t (j + 1) := by
    intro j hj
    have h := hratio j (by omega)
    have hj' : (j : ℝ) + 1 ≤ s := by exact_mod_cast hj
    have hA : (0 : ℝ) < ((j : ℝ) + 1) * ((k : ℝ) - s) := by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      apply mul_pos <;> linarith
    have hB : ((j : ℝ) + 1) * ((k : ℝ) - s) ≤ ((k : ℝ) - j) * s := by
      nlinarith [mul_nonneg hk0.le (by linarith : (0 : ℝ) ≤ s - j - 1)]
    have h' : t j * (((j : ℝ) + 1) * ((k : ℝ) - s)) ≤
        t (j + 1) * (((j : ℝ) + 1) * ((k : ℝ) - s)) := by
      rw [h]; exact mul_le_mul_of_nonneg_left hB (ht0 j)
    exact le_of_mul_le_mul_right h' hA
  have hdown : ∀ j, s ≤ j → j < k → t (j + 1) ≤ t j := by
    intro j hsj hj
    have h := hratio j hj
    have hsj' : (s : ℝ) ≤ j := by exact_mod_cast hsj
    have hA : (0 : ℝ) < ((j : ℝ) + 1) * ((k : ℝ) - s) := by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      apply mul_pos <;> linarith
    have hB : ((k : ℝ) - j) * s ≤ ((j : ℝ) + 1) * ((k : ℝ) - s) := by
      nlinarith [mul_nonneg hk0.le (by linarith : (0 : ℝ) ≤ j - s)]
    have h' : t (j + 1) * (((j : ℝ) + 1) * ((k : ℝ) - s)) ≤
        t j * (((j : ℝ) + 1) * ((k : ℝ) - s)) := by
      rw [h]; exact mul_le_mul_of_nonneg_left hB (ht0 j)
    exact le_of_mul_le_mul_right h' hA
  have hupto : ∀ d, d ≤ s → t (s - d) ≤ t s := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 := hup (s - (d + 1)) (by omega)
      rw [show s - (d + 1) + 1 = s - d by omega] at h1
      exact h1.trans (ih (by omega))
  have hfrom : ∀ d, s + d ≤ k → t (s + d) ≤ t s := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 := hdown (s + d) (by omega) (by omega)
      rw [show s + d + 1 = s + (d + 1) by omega] at h1
      exact h1.trans (ih (by omega))
  have hmax : ∀ j, j ≤ k → t j ≤ t s := by
    intro j hj
    rcases le_total j s with h | h
    · have := hupto (s - j) (by omega); rwa [show s - (s - j) = j by omega] at this
    · have := hfrom (j - s) (by omega); rwa [show s + (j - s) = j by omega] at this
  have hsum : ∑ j ∈ Finset.range (k + 1), t j = 1 := by
    have hb := add_pow x (1 - x) k
    rw [show x + (1 - x) = 1 by ring, one_pow] at hb
    have hc : ∑ j ∈ Finset.range (k + 1), t j =
        ∑ j ∈ Finset.range (k + 1), x ^ j * (1 - x) ^ (k - j) * (Nat.choose k j : ℝ) :=
      Finset.sum_congr rfl (fun j _ => by simp only [t]; ring)
    rw [hc, ← hb]
  have hle : ∑ j ∈ Finset.range (k + 1), t j ≤ ∑ _j ∈ Finset.range (k + 1), t s :=
    Finset.sum_le_sum (fun j hj => hmax j (by have := Finset.mem_range.mp hj; omega))
  rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
  push_cast at hle
  calc (1 : ℝ) ≤ ((k : ℝ) + 1) * t s := hle
    _ = _ := by simp only [t]; ring

/-- `2^(B(k, s; s/k)) ≤ (k + 1) C(k, s)` for `0 < s < k`. -/
theorem two_rpow_crossEntropy_le_binom {k s : ℕ} (hs0 : 0 < s) (hsk : s < k) :
    (2 : ℝ) ^ crossEntropy (k : ℝ) (s : ℝ) ((s : ℝ) / k) ≤
      ((k : ℝ) + 1) * (Nat.choose k s : ℝ) := by
  have hm := binom_mode_ge hs0 hsk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hx0 : 0 < (s : ℝ) / k := by
    have : (0 : ℝ) < s := by exact_mod_cast hs0
    positivity
  have hx1 : (s : ℝ) / k < 1 := by
    rw [div_lt_one hk0]; exact_mod_cast hsk
  rw [← rpow_neg_crossEntropy_nat hx0 hx1 hsk.le, Real.rpow_neg (by norm_num)] at hm
  have h2pos : 0 < (2 : ℝ) ^ crossEntropy (k : ℝ) (s : ℝ) ((s : ℝ) / k) := by positivity
  set B := (2 : ℝ) ^ crossEntropy (k : ℝ) (s : ℝ) ((s : ℝ) / k)
  calc B = 1 * B := (one_mul _).symm
    _ ≤ (((k : ℝ) + 1) * ((Nat.choose k s : ℝ) * B⁻¹)) * B :=
        mul_le_mul_of_nonneg_right hm h2pos.le
    _ = ((k : ℝ) + 1) * (Nat.choose k s : ℝ) := by
        field_simp

/-- **Gibbs' inequality:** `H₂(p) ≤ B(1, p; x)` for `p, x ∈ (0, 1)`. -/
theorem binEntropy_le_crossEntropy {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hx0 : 0 < x)
    (hx1 : x < 1) : binEntropy p ≤ crossEntropy 1 p x := by
  unfold binEntropy crossEntropy Real.logb
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1p : 0 < 1 - p := by linarith
  have h1x : 0 < 1 - x := by linarith
  have h1 := Real.log_le_sub_one_of_pos (show 0 < x / p by positivity)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < (1 - x) / (1 - p) by positivity)
  rw [Real.log_div hx0.ne' hp0.ne'] at h1
  rw [Real.log_div h1x.ne' h1p.ne'] at h2
  have e1 : p * (Real.log x - Real.log p) ≤ p * (x / p - 1) :=
    mul_le_mul_of_nonneg_left h1 hp0.le
  have e2 : (1 - p) * (Real.log (1 - x) - Real.log (1 - p)) ≤
      (1 - p) * ((1 - x) / (1 - p) - 1) :=
    mul_le_mul_of_nonneg_left h2 h1p.le
  have e3 : p * (x / p - 1) = x - p := by field_simp
  have e4 : (1 - p) * ((1 - x) / (1 - p) - 1) = p - x := by
    field_simp
    ring
  have key : 0 ≤ -(p * (Real.log x - Real.log p) +
      (1 - p) * (Real.log (1 - x) - Real.log (1 - p))) := by linarith
  have hdiff : (1 - p) * -(Real.log (1 - x) / Real.log 2) + p * -(Real.log x / Real.log 2) -
      ((1 - p) * -(Real.log (1 - p) / Real.log 2) + p * -(Real.log p / Real.log 2)) =
      -(p * (Real.log x - Real.log p) + (1 - p) * (Real.log (1 - x) - Real.log (1 - p))) /
        Real.log 2 := by ring
  have hnn := div_nonneg key hl2.le
  linarith [hdiff, hnn]

/-- **First-window floor:** `C(k, s) / k ≤ #A_k` whenever `1 ≤ k` and `2^k ≤ 3^s`. -/
theorem choose_div_le_card_firstWindowSurvivors {k s : ℕ} (hk : 1 ≤ k) (hs : 2 ^ k ≤ 3 ^ s) :
    (Nat.choose k s : ℝ) / k ≤ ((firstWindowSurvivors k).card : ℝ) := by
  have hC := choose_le_mul_card_goodWords hk hs
  have hG := card_goodWords_le k s
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [div_le_iff₀ hk0]
  have : Nat.choose k s ≤ (firstWindowSurvivors k).card * k := by
    calc Nat.choose k s ≤ k * (goodWords k s).card := hC
      _ ≤ k * (firstWindowSurvivors k).card := Nat.mul_le_mul_left _ hG
      _ = (firstWindowSurvivors k).card * k := mul_comm _ _
  exact_mod_cast this

/-- **Cauchy–Schwarz self-collision floor (Proposition 5(c)):** for every `k ≥ 10`, every set
`A ⊇ A_k` of starts, every endpoint map `f`, and every nonempty menu `S`,
`2^((H/2) k - log₂(k + 1) - 1) ≤ √(|S| · C(A, f))`, where `H = H₂(log₃ 2)`. -/
theorem cauchy_schwarz_floor_half_entropy {k : ℕ} (hk : 10 ≤ k) {β : Type}
    [DecidableEq β] (A : Finset ℕ) (hA : firstWindowSurvivors k ⊆ A)
    (S : Finset β) (hS : 1 ≤ S.card) (f : ℕ → β) :
    (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) / 2 * (k : ℝ) -
        Real.logb 2 ((k : ℝ) + 1) - 1) ≤
      Real.sqrt ((S.card : ℝ) * (collisionCount A f : ℝ)) := by
  classical
  have hp := log3_two_bounds
  have hlag := lagarias_entropy_bounds
  set p := Real.log 2 / Real.log 3 with hp_def
  set H := binEntropy p with hH_def
  have hk_r : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set s := ⌈p * (k : ℝ)⌉₊ with hs_def
  have hs_ge : p * k ≤ s := Nat.le_ceil _
  have hs_lt : (s : ℝ) < p * k + 1 := Nat.ceil_lt_add_one (by nlinarith [hp.1])
  have hpk_hi : p * k ≤ (63092976 / 10 ^ 8) * k :=
    mul_le_mul_of_nonneg_right hp.2.le hk0.le
  have hpk_lo : (63092975 / 10 ^ 8) * k ≤ p * k :=
    mul_le_mul_of_nonneg_right hp.1.le hk0.le
  have hs0 : 0 < s := by
    have : (0 : ℝ) < s := by linarith
    exact_mod_cast this
  have hsk : s < k := by
    have : (s : ℝ) < k := by linarith
    exact_mod_cast this
  have hpl : p * Real.log 3 = Real.log 2 := by
    rw [hp_def, div_mul_cancel₀ _ hl3.ne']
  have h23 : 2 ^ k ≤ 3 ^ s := by
    have h : (k : ℝ) * Real.log 2 ≤ (s : ℝ) * Real.log 3 := by
      rw [← hpl]; nlinarith [mul_le_mul_of_nonneg_right hs_ge hl3.le]
    have h' : (2 : ℝ) ^ k ≤ (3 : ℝ) ^ s := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      exact h
    exact_mod_cast h'
  -- counting chain
  have hC := choose_le_mul_card_goodWords (by omega : 1 ≤ k) h23
  have hG := card_goodWords_le k s
  have hAc : (firstWindowSurvivors k).card ≤ A.card := Finset.card_le_card hA
  have hCA : (Nat.choose k s : ℝ) ≤ (k : ℝ) * A.card := by
    have : Nat.choose k s ≤ k * A.card := hC.trans (Nat.mul_le_mul_left _ (hG.trans hAc))
    exact_mod_cast this
  have hbin := two_rpow_crossEntropy_le_binom hs0 hsk
  set x := (s : ℝ) / k with hx_def
  have hx_lo : p ≤ x := by rw [hx_def, le_div_iff₀ hk0]; linarith
  have hx_hi : x ≤ 3 / 4 := by rw [hx_def, div_le_iff₀ hk0]; linarith
  have hp0 : 0 < p := by linarith [hp.1]
  have hp1 : p < 1 := by linarith [hp.2]
  have hB : H * k - 2 ≤ crossEntropy (k : ℝ) (s : ℝ) x := by
    have hgibbs : H ≤ crossEntropy 1 p x :=
      binEntropy_le_crossEntropy hp0 hp1 (by linarith) (by linarith : x < 1)
    have hlx : 0 ≤ -Real.logb 2 x := by
      have := Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) (by linarith) (by linarith : x ≤ 1)
      linarith
    have hl1x : -Real.logb 2 (1 - x) ≤ 2 := by
      have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 4)
        (by linarith : (1 : ℝ) / 4 ≤ 1 - x)
      have h4 : Real.logb 2 (1 / 4) = -2 := by
        have e : (1 : ℝ) / 4 = (2 : ℝ) ^ (-2 : ℝ) := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num
        rw [e, Real.logb_rpow (by norm_num) (by norm_num)]
      linarith
    unfold crossEntropy at hgibbs ⊢
    have hsp0 : 0 ≤ (s : ℝ) - p * k := by linarith
    have hsp1 : (s : ℝ) - p * k ≤ 1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hgibbs hk0.le, mul_nonneg hsp0 hlx,
      mul_le_mul_of_nonneg_left hl1x hsp0]
  have hchain : (2 : ℝ) ^ (H * k - 2) ≤ ((k : ℝ) + 1) ^ 2 * A.card := by
    have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    calc (2 : ℝ) ^ (H * k - 2) ≤ (2 : ℝ) ^ (crossEntropy (k : ℝ) (s : ℝ) x) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hB
      _ ≤ ((k : ℝ) + 1) * (Nat.choose k s : ℝ) := hbin
      _ ≤ ((k : ℝ) + 1) * ((k : ℝ) * A.card) := mul_le_mul_of_nonneg_left hCA (by positivity)
      _ ≤ ((k : ℝ) + 1) ^ 2 * A.card := by nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) hA0]
  set E := H / 2 * (k : ℝ) - Real.logb 2 ((k : ℝ) + 1) - 1 with hE_def
  have hpow2 : ((2 : ℝ) ^ E) ^ 2 = (2 : ℝ) ^ (H * k - 2) / ((k : ℝ) + 1) ^ 2 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ E) 2, ← Real.rpow_mul (by norm_num)]
    have hE2 : E * ((2 : ℕ) : ℝ) = (H * k - 2) - Real.logb 2 ((k : ℝ) + 1) * 2 := by
      rw [hE_def]; push_cast; ring
    rw [hE2, Real.rpow_sub (by norm_num), Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_two]
  have hsq : ((2 : ℝ) ^ E) ^ 2 ≤ (A.card : ℝ) := by
    rw [hpow2, div_le_iff₀ (by positivity)]
    linarith
  have hE0 : 0 ≤ (2 : ℝ) ^ E := by positivity
  calc (2 : ℝ) ^ E = Real.sqrt (((2 : ℝ) ^ E) ^ 2) := (Real.sqrt_sq hE0).symm
    _ ≤ Real.sqrt (A.card : ℝ) := Real.sqrt_le_sqrt hsq
    _ ≤ Real.sqrt ((S.card : ℝ) * (collisionCount A f : ℝ)) :=
        cauchy_schwarz_self_collision_floor A S f hS

/-! ## 3b. Balanced-slice dyadic-subgroup pair exponent (Proposition 5(b))

`balancedSlice k` is the balanced slice `A_{k,⌈p k⌉}` of first-window survivors with exactly
`⌈p k⌉` odd steps, and `dyadicPairCount k` counts its ordered pairs whose difference lies in the
dyadic subgroup `G_k = 2^⌊H k⌋ ℤ / 2^k ℤ`. The saddle `(p_*, q_*)` of
`max {H H₂(u) + 2θ H₂(v) : H u + θ v = p}` exists (intermediate value theorem on
`q ↦ H q²/(q² + (1-q)²) + θ q - p`), is optimal (Gibbs' inequality at the tilts `p_*`, `q_*`,
whose log-odds satisfy `log(p_*/(1-p_*)) = 2 log(q_*/(1-q_*))`), and the pair count grows at
exactly the rate `H H₂(p_*) + 2θ H₂(q_*)`: the tilted binomial bound gives
`P_k ≤ 2 (k + 1) 2^(E k)`, and the cycle lemma applied to good prefixes and to good suffixes
gives `c 2^(E k) ≤ (k + 1)^6 P_k` for `k ≥ 1000`. -/

/-- Balanced slice `A_{k,⌈p k⌉}`: first-window survivors with exactly `⌈p k⌉` odd steps. -/
noncomputable def balancedSlice (k : ℕ) : Finset ℕ :=
  (firstWindowSurvivors k).filter
    (fun n => oddCount k n = ⌈(Real.log 2 / Real.log 3) * (k : ℝ)⌉₊)

/-- Dyadic-subgroup pair count `P_k = #{(n, n') ∈ A_{k,⌈pk⌉}² : n - n' ∈ G_k}` with
`G_k = 2^⌊H k⌋ ℤ / 2^k ℤ` inside `ZMod (2^k)`. -/
noncomputable def dyadicPairCount (k : ℕ) : ℕ :=
  letI := Classical.propDecidable
  ((balancedSlice k ×ˢ balancedSlice k).filter (fun q =>
    (q.1 : ZMod (2 ^ k)) - (q.2 : ZMod (2 ^ k)) ∈ AddSubgroup.zmultiples
      ((2 ^ ⌊binEntropy (Real.log 2 / Real.log 3) * (k : ℝ)⌋₊ : ℕ) : ZMod (2 ^ k)))).card

/-- Slice of first-window survivors with exactly `s` odd steps among the first `k`. -/
noncomputable def survivorSlice (k s : ℕ) : Finset ℕ :=
  (firstWindowSurvivors k).filter (fun n => oddCount k n = s)

/-- Ordered pairs of `survivorSlice k s` sharing their first `h` shortcut parities. -/
noncomputable def prefixPairs (k h s : ℕ) : Finset (ℕ × ℕ) :=
  (survivorSlice k s ×ˢ survivorSlice k s).filter
    (fun q => parityWord h q.1 = parityWord h q.2)

/-- `⌊H k⌋ ≤ k` for `H = H₂(log₃ 2)`. -/
theorem floor_entropy_mul_le (k : ℕ) :
    ⌊binEntropy (Real.log 2 / Real.log 3) * (k : ℝ)⌋₊ ≤ k := by
  have hH := lagarias_entropy_bounds
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : binEntropy (Real.log 2 / Real.log 3) * (k : ℝ) ≤ k := by nlinarith [hH.2]
  have h2 : (⌊binEntropy (Real.log 2 / Real.log 3) * (k : ℝ)⌋₊ : ℝ) ≤ k :=
    (Nat.floor_le (by nlinarith [hH.1])).trans h1
  exact_mod_cast h2

/-! ### Odd-step sets on the dyadic shell -/

theorem card_oddSet (k n : ℕ) : (oddSet k n).card = oddCount k n :=
  (oddCount_eq_card_range k n).symm

theorem oddSet_subset_range (k n : ℕ) : oddSet k n ⊆ Finset.range k :=
  Finset.filter_subset _ _

theorem oddSet_filter_lt {k i : ℕ} (n : ℕ) (hi : i ≤ k) :
    (oddSet k n).filter (· < i) = oddSet i n := by
  ext l
  simp only [oddSet, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨-, h⟩, hl⟩
    exact ⟨hl, h⟩
  · rintro ⟨hl, h⟩
    exact ⟨⟨by omega, h⟩, hl⟩

theorem oddSet_eq_iff_parityWord (h a b : ℕ) :
    oddSet h a = oddSet h b ↔ parityWord h a = parityWord h b := by
  constructor
  · intro hs
    funext i
    have h1 : i.val ∈ oddSet h a ↔ i.val ∈ oddSet h b := by rw [hs]
    simp only [oddSet, Finset.mem_filter, Finset.mem_range, i.isLt, true_and] at h1
    simp only [parityWord, stepParity]
    exact decide_eq_decide.mpr h1
  · intro hp
    ext l
    simp only [oddSet, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hl, h1⟩
      have h2 := congrFun hp ⟨l, hl⟩
      simp only [parityWord, stepParity, decide_eq_decide] at h2
      exact ⟨hl, h2.mp h1⟩
    · rintro ⟨hl, h1⟩
      have h2 := congrFun hp ⟨l, hl⟩
      simp only [parityWord, stepParity, decide_eq_decide] at h2
      exact ⟨hl, h2.mpr h1⟩

/-- On the shell `[2^k, 2^(k+1))`, the odd-step set determines the start. -/
theorem eq_of_oddSet_eq_shell {k a b : ℕ} (ha : a ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)))
    (hb : b ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1))) (hab : oddSet k a = oddSet k b) : a = b := by
  have hmod := mod_two_pow_eq_of_parityWord_eq k ((oddSet_eq_iff_parityWord k a b).mp hab)
  rw [Finset.mem_Ico] at ha hb
  have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
  have ha' : a % 2 ^ k = a - 2 ^ k := by
    rw [Nat.mod_eq_sub_mod ha.1, Nat.mod_eq_of_lt (by omega)]
  have hb' : b % 2 ^ k = b - 2 ^ k := by
    rw [Nat.mod_eq_sub_mod hb.1, Nat.mod_eq_of_lt (by omega)]
  rw [ha', hb'] at hmod
  omega

theorem oddSet_split {k h : ℕ} (n : ℕ) (hhk : h ≤ k) :
    oddSet h n ∪ (oddSet k n).filter (h ≤ ·) = oddSet k n := by
  rw [← oddSet_filter_lt n hhk]
  ext l
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨h1, -⟩ | ⟨h1, -⟩) <;> exact h1
  · intro h1
    by_cases hl : l < h
    · exact Or.inl ⟨h1, hl⟩
    · exact Or.inr ⟨h1, by omega⟩

theorem card_oddSet_split {k h : ℕ} (n : ℕ) (hhk : h ≤ k) :
    (oddSet h n).card + ((oddSet k n).filter (h ≤ ·)).card = oddCount k n := by
  have hd : Disjoint (oddSet h n) ((oddSet k n).filter (h ≤ ·)) := by
    rw [Finset.disjoint_left]
    intro l h1 h2
    simp only [oddSet, Finset.mem_filter, Finset.mem_range] at h1 h2
    omega
  rw [← card_oddSet k n, ← Finset.card_union_of_disjoint hd, oddSet_split n hhk]

theorem mem_survivorSlice {k s n : ℕ} (hn : n ∈ survivorSlice k s) :
    n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)) ∧ oddCount k n = s := by
  unfold survivorSlice firstWindowSurvivors at hn
  rw [Finset.mem_filter, Finset.mem_filter] at hn
  exact ⟨hn.1.1, hn.2⟩

/-! ### Upper bound: the tilted binomial sum -/

/-- Pairs sharing an `h`-prefix inject into (prefix, suffix, suffix) odd-step triples. -/
theorem card_prefixPairs_le {k h s : ℕ} (hhk : h ≤ k) :
    (prefixPairs k h s).card ≤
      ∑ a ∈ (Finset.range (h + 1)).filter (· ≤ s),
        Nat.choose h a * Nat.choose (k - h) (s - a) * Nat.choose (k - h) (s - a) := by
  classical
  let φ : ℕ × ℕ → Finset ℕ × Finset ℕ × Finset ℕ := fun q =>
    (oddSet h q.1, (oddSet k q.1).filter (h ≤ ·), (oddSet k q.2).filter (h ≤ ·))
  have hupper : ∀ n : ℕ, (oddSet k n).filter (h ≤ ·) ⊆ Finset.Ico h k := by
    intro n l hl
    simp only [oddSet, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hl ⊢
    exact ⟨hl.2, hl.1.1⟩
  have hmaps : ∀ q ∈ prefixPairs k h s, φ q ∈ ((Finset.range (h + 1)).filter (· ≤ s)).biUnion
      (fun a => (Finset.range h).powersetCard a ×ˢ (Finset.Ico h k).powersetCard (s - a) ×ˢ
        (Finset.Ico h k).powersetCard (s - a)) := by
    intro q hq
    unfold prefixPairs at hq
    rw [Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨⟨h1, h2⟩, hpw⟩ := hq
    have hc1 := (mem_survivorSlice h1).2
    have hc2 := (mem_survivorSlice h2).2
    have hpre : oddSet h q.1 = oddSet h q.2 := (oddSet_eq_iff_parityWord h _ _).mpr hpw
    have hs1 := card_oddSet_split q.1 hhk
    have hs2 := card_oddSet_split q.2 hhk
    rw [hc1] at hs1
    rw [hc2, ← hpre] at hs2
    have hah : (oddSet h q.1).card ≤ h := by
      have := Finset.card_le_card (oddSet_subset_range h q.1)
      rwa [Finset.card_range] at this
    rw [Finset.mem_biUnion]
    refine ⟨(oddSet h q.1).card,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, ?_⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨oddSet_subset_range h q.1, rfl⟩,
        Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨hupper q.1,
            show ((oddSet k q.1).filter (h ≤ ·)).card = s - (oddSet h q.1).card by omega⟩,
          Finset.mem_powersetCard.mpr ⟨hupper q.2,
            show ((oddSet k q.2).filter (h ≤ ·)).card = s - (oddSet h q.1).card by omega⟩⟩⟩
  have hinj : Set.InjOn φ (prefixPairs k h s) := by
    intro q hq r hr hqr
    simp only [Finset.mem_coe] at hq hr
    unfold prefixPairs at hq hr
    rw [Finset.mem_filter, Finset.mem_product] at hq hr
    simp only [φ, Prod.mk.injEq] at hqr
    obtain ⟨hpre, hup1, hup2⟩ := hqr
    have hq' := (oddSet_eq_iff_parityWord h _ _).mpr hq.2
    have hr' := (oddSet_eq_iff_parityWord h _ _).mpr hr.2
    have e1 : oddSet k q.1 = oddSet k r.1 := by
      rw [← oddSet_split q.1 hhk, ← oddSet_split r.1 hhk, hpre, hup1]
    have e2 : oddSet k q.2 = oddSet k r.2 := by
      rw [← oddSet_split q.2 hhk, ← oddSet_split r.2 hhk, ← hq', ← hr', hpre, hup2]
    exact Prod.ext
      (eq_of_oddSet_eq_shell (mem_survivorSlice hq.1.1).1 (mem_survivorSlice hr.1.1).1 e1)
      (eq_of_oddSet_eq_shell (mem_survivorSlice hq.1.2).1 (mem_survivorSlice hr.1.2).1 e2)
  calc (prefixPairs k h s).card
      ≤ (((Finset.range (h + 1)).filter (· ≤ s)).biUnion
          (fun a => (Finset.range h).powersetCard a ×ˢ (Finset.Ico h k).powersetCard (s - a) ×ˢ
            (Finset.Ico h k).powersetCard (s - a))).card :=
        Finset.card_le_card_of_injOn φ (fun q hq => hmaps q hq) hinj
    _ ≤ ∑ a ∈ (Finset.range (h + 1)).filter (· ≤ s),
          ((Finset.range h).powersetCard a ×ˢ (Finset.Ico h k).powersetCard (s - a) ×ˢ
            (Finset.Ico h k).powersetCard (s - a)).card := Finset.card_biUnion_le
    _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.card_product, Finset.card_product, Finset.card_powersetCard,
          Finset.card_powersetCard, Finset.card_range, Nat.card_Ico]
        ring

/-- Tilted binomial bound `C(n, j) ≤ 2^(B(n, j; z))` for `0 < z < 1`. -/
theorem choose_le_two_rpow_crossEntropy (n j : ℕ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    (Nat.choose n j : ℝ) ≤ (2 : ℝ) ^ crossEntropy (n : ℝ) (j : ℝ) z := by
  rcases le_or_gt j n with hjn | hjn
  · have hb := add_pow z (1 - z) n
    rw [show z + (1 - z) = 1 by ring, one_pow] at hb
    have hle : z ^ j * (1 - z) ^ (n - j) * (Nat.choose n j : ℝ) ≤
        ∑ i ∈ Finset.range (n + 1), z ^ i * (1 - z) ^ (n - i) * (Nat.choose n i : ℝ) :=
      Finset.single_le_sum (f := fun i => z ^ i * (1 - z) ^ (n - i) * (Nat.choose n i : ℝ))
        (fun i _ => mul_nonneg (mul_nonneg (pow_nonneg hz0.le _)
          (pow_nonneg (by linarith) _)) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))
    rw [← hb, ← rpow_neg_crossEntropy_nat hz0 hz1 hjn, Real.rpow_neg (by norm_num)] at hle
    have hpos : 0 < (2 : ℝ) ^ crossEntropy (n : ℝ) (j : ℝ) z := by positivity
    calc (Nat.choose n j : ℝ) ≤ (2 : ℝ) ^ crossEntropy (n : ℝ) (j : ℝ) z * 1 :=
          (inv_mul_le_iff₀ hpos).mp hle
      _ = _ := mul_one _
  · rw [Nat.choose_eq_zero_of_lt hjn, Nat.cast_zero]
    positivity

/-! ### Lower bound: good prefixes, good suffixes, and the composed pairs -/

/-- Weight-`b` suffix words of length `m` whose prefix surplus never drops below the final
surplus: `3^b 2^j ≤ 3^(#(Y ∩ [0, j))) 2^m` for every `j ≤ m`. -/
noncomputable def tailWords (m b : ℕ) : Finset (Finset ℕ) := by
  classical
  exact ((Finset.range m).powersetCard b).filter
    (fun Y => ∀ j : ℕ, j ≤ m → 3 ^ b * 2 ^ j ≤ 3 ^ (Y.filter (· < j)).card * 2 ^ m)

/-- **Suffix cycle lemma:** if `3^b ≤ 2^m`, then `C(m, b) ≤ m · #tailWords m b` (rotation past
the minimum of the prefix surplus walk keeps every prefix surplus at or above the final one). -/
theorem choose_le_mul_card_tailWords {m b : ℕ} (hm : 1 ≤ m) (hb : 3 ^ b ≤ 2 ^ m) :
    Nat.choose m b ≤ m * (tailWords m b).card := by
  classical
  set W := (Finset.range m).powersetCard b with hW_def
  have hW : W.card = Nat.choose m b := by
    rw [hW_def, Finset.card_powersetCard, Finset.card_range]
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hlog : (b : ℝ) * Real.log 3 ≤ (m : ℝ) * Real.log 2 := by
    have h := Real.log_le_log (by positivity)
      (show ((3 : ℝ) ^ b) ≤ (2 : ℝ) ^ m by exact_mod_cast hb)
    rwa [Real.log_pow, Real.log_pow] at h
  have hcover : W ⊆ (tailWords m b).biUnion
      (fun G => (Finset.range m).image (fun t => rotateSet m t G)) := by
    intro S hSW
    obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hSW
    let F : ℕ → ℝ := fun a => (cyclicCount m S 0 a : ℝ) * Real.log 3 - (a : ℝ) * Real.log 2
    obtain ⟨j, hj, hjmin⟩ :=
      Finset.exists_min_image (Finset.range m) F ⟨0, Finset.mem_range.mpr hm⟩
    have hjm : j < m := Finset.mem_range.mp hj
    have hcs : cyclicCount m S 0 m = b := by
      rw [cyclicCount_zero_eq hSsub le_rfl, ← hScard]
      congr 1
      exact Finset.filter_true_of_mem (fun l hl => Finset.mem_range.mp (hSsub hl))
    have hF0 : F 0 = 0 := by simp [F, cyclicCount]
    have hFm : F m = (b : ℝ) * Real.log 3 - (m : ℝ) * Real.log 2 := by simp only [F, hcs]
    have hFadd : ∀ a c : ℕ, a ≤ c → F c - F a =
        (cyclicCount m S a c : ℝ) * Real.log 3 - ((c - a : ℕ) : ℝ) * Real.log 2 := by
      intro a c hac
      have h := cyclicCount_add (k := m) S (Nat.zero_le a) hac
      simp only [F]
      rw [h]
      push_cast [Nat.cast_sub hac]
      ring
    set G := rotateSet m j S with hG
    have hGsub : G ⊆ Finset.range m := by rw [hG]; exact Finset.filter_subset _ _
    have hGcard : G.card = b := by rw [hG, rotateSet_card hSsub hjm.le, hScard]
    have hGtail : G ∈ tailWords m b := by
      unfold tailWords
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨hGsub, hGcard⟩, fun i hi => ?_⟩
      rw [hG, rotateSet_prefix S hi]
      have hsurplus : (b : ℝ) * Real.log 3 + (i : ℝ) * Real.log 2 ≤
          (cyclicCount m S j (j + i) : ℝ) * Real.log 3 + (m : ℝ) * Real.log 2 := by
        have hji := hFadd j (j + i) (Nat.le_add_right j i)
        rw [show j + i - j = i by omega] at hji
        have hge : F j + F m ≤ F (j + i) := by
          rcases lt_or_ge (j + i) m with hlt | hge
          · have := hjmin (j + i) (Finset.mem_range.mpr hlt)
            linarith
          · obtain ⟨t, ht⟩ : ∃ t, j + i = m + t := ⟨j + i - m, by omega⟩
            have htm : t < m := by omega
            have hmin := hjmin t (Finset.mem_range.mpr htm)
            have e1 := hFadd m (m + t) (Nat.le_add_right m t)
            have e2 := hFadd 0 t (Nat.zero_le t)
            have hshift : cyclicCount m S m (m + t) = cyclicCount m S 0 t := by
              have := cyclicCount_shift (k := m) S 0 t
              rwa [Nat.zero_add, Nat.add_comm t m] at this
            rw [hshift, show m + t - m = t by omega] at e1
            rw [show t - 0 = t by omega] at e2
            rw [ht]
            linarith
        linarith
      have h2 : ((3 ^ b * 2 ^ i : ℕ) : ℝ) ≤
          ((3 ^ (cyclicCount m S j (j + i)) * 2 ^ m : ℕ) : ℝ) := by
        push_cast
        rw [← Real.log_le_log_iff (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
        exact hsurplus
      exact_mod_cast h2
    rw [Finset.mem_biUnion]
    refine ⟨G, hGtail, Finset.mem_image.mpr ⟨(m - j) % m,
      Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩⟩
    have hrot : rotateSet m ((m - j) % m) G = rotateSet m (m - j) G := by
      unfold rotateSet
      exact Finset.filter_congr (fun l _ => by rw [Nat.add_mod_mod])
    rw [hrot, hG, rotateSet_rotateSet hSsub hjm.le]
  calc Nat.choose m b = W.card := hW.symm
    _ ≤ ((tailWords m b).biUnion
          (fun G => (Finset.range m).image (fun t => rotateSet m t G))).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ G ∈ tailWords m b, ((Finset.range m).image (fun t => rotateSet m t G)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _G ∈ tailWords m b, m :=
        Finset.sum_le_sum (fun G _ => (Finset.card_image_le).trans (by simp))
    _ = m * (tailWords m b).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem union_image_filter_lt {h i : ℕ} {G : Finset ℕ} (Y : Finset ℕ)
    (_hG : G ⊆ Finset.range h) (hi : i ≤ h) :
    (G ∪ Y.image (· + h)).filter (· < i) = G.filter (· < i) := by
  ext l
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨hl | ⟨y, -, rfl⟩, hli⟩
    · exact ⟨hl, hli⟩
    · omega
  · rintro ⟨hl, hli⟩
    exact ⟨Or.inl hl, hli⟩

theorem card_union_image_filter_lt_add {h j : ℕ} {G : Finset ℕ} (Y : Finset ℕ)
    (hG : G ⊆ Finset.range h) :
    ((G ∪ Y.image (· + h)).filter (· < h + j)).card = G.card + (Y.filter (· < j)).card := by
  have hset : (G ∪ Y.image (· + h)).filter (· < h + j) =
      G ∪ (Y.filter (· < j)).image (· + h) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hl | ⟨y, hy, rfl⟩, hlt⟩
      · exact Or.inl hl
      · exact Or.inr ⟨y, ⟨hy, by omega⟩, rfl⟩
    · rintro (hl | ⟨y, ⟨hy, hyj⟩, rfl⟩)
      · exact ⟨Or.inl hl, by have := Finset.mem_range.mp (hG hl); omega⟩
      · exact ⟨Or.inr ⟨y, hy, rfl⟩, by omega⟩
  have hd : Disjoint G ((Y.filter (· < j)).image (· + h)) := by
    rw [Finset.disjoint_left]
    intro l hl hl'
    rw [Finset.mem_image] at hl'
    obtain ⟨y, -, rfl⟩ := hl'
    have := Finset.mem_range.mp (hG hl)
    omega
  rw [hset, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ (add_left_injective h)]

/-- A good prefix followed by a good suffix is a good word, provided `2^(h+m) ≤ 3^(a+b)`. -/
theorem union_mem_goodWords {h m a b : ℕ} {G Y : Finset ℕ} (hG : G ∈ goodWords h a)
    (hY : Y ∈ tailWords m b) (htot : 2 ^ (h + m) ≤ 3 ^ (a + b)) :
    G ∪ Y.image (· + h) ∈ goodWords (h + m) (a + b) := by
  unfold goodWords at hG ⊢
  unfold tailWords at hY
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hG hY ⊢
  obtain ⟨⟨hGsub, hGcard⟩, hGgood⟩ := hG
  obtain ⟨⟨hYsub, hYcard⟩, hYtail⟩ := hY
  have hsub : G ∪ Y.image (· + h) ⊆ Finset.range (h + m) := by
    intro l hl
    rw [Finset.mem_union, Finset.mem_image] at hl
    rw [Finset.mem_range]
    rcases hl with hl | ⟨y, hy, rfl⟩
    · have := Finset.mem_range.mp (hGsub hl); omega
    · have := Finset.mem_range.mp (hYsub hy); omega
  refine ⟨⟨hsub, ?_⟩, ?_⟩
  · have h1 := card_union_image_filter_lt_add (j := m) Y hGsub
    rw [Finset.filter_true_of_mem (fun l hl => Finset.mem_range.mp (hsub hl)),
      Finset.filter_true_of_mem (fun l hl => Finset.mem_range.mp (hYsub hl)), hGcard,
      hYcard] at h1
    exact h1
  · intro i hi
    rcases le_or_gt i h with hih | hih
    · rw [union_image_filter_lt Y hGsub hih]
      exact hGgood i hih
    · obtain ⟨j, rfl⟩ : ∃ j, i = h + j := ⟨i - h, by omega⟩
      rw [card_union_image_filter_lt_add Y hGsub, hGcard]
      have hj : j ≤ m := by omega
      have hYj := hYtail j hj
      have hpos : 0 < 3 ^ b * 2 ^ m := by positivity
      refine Nat.le_of_mul_le_mul_right ?_ hpos
      calc 2 ^ (h + j) * (3 ^ b * 2 ^ m) = 2 ^ (h + m) * (3 ^ b * 2 ^ j) := by ring
        _ ≤ 3 ^ (a + b) * (3 ^ (Y.filter (· < j)).card * 2 ^ m) :=
            Nat.mul_le_mul htot hYj
        _ = 3 ^ (a + (Y.filter (· < j)).card) * (3 ^ b * 2 ^ m) := by ring

/-- The shell start `n ∈ [2^k, 2^(k+1))` whose first `k` parities are the indicator of `W`. -/
noncomputable def shellOf (k : ℕ) (W : Finset ℕ) : ℕ :=
  2 ^ k + (Function.surjInv (parityWord_bijective_shell k).2
    (fun l : Fin k => decide (l.val ∈ W))).val

theorem shellOf_mem_Ico (k : ℕ) (W : Finset ℕ) :
    shellOf k W ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)) := by
  unfold shellOf
  rw [Finset.mem_Ico]
  have := (Function.surjInv (parityWord_bijective_shell k).2
    (fun l : Fin k => decide (l.val ∈ W))).isLt
  constructor
  · omega
  · rw [pow_succ]; omega

theorem oddSet_shellOf {k : ℕ} {W : Finset ℕ} (hW : W ⊆ Finset.range k) :
    oddSet k (shellOf k W) = W := by
  have hpw : parityWord k (shellOf k W) = fun l : Fin k => decide (l.val ∈ W) :=
    Function.surjInv_eq (parityWord_bijective_shell k).2 _
  ext l
  simp only [oddSet, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hl, hodd⟩
    have h1 := congrFun hpw ⟨l, hl⟩
    simp only [parityWord, stepParity] at h1
    simpa [hodd] using h1
  · intro hlW
    have hl := Finset.mem_range.mp (hW hlW)
    have h1 := congrFun hpw ⟨l, hl⟩
    simp only [parityWord, stepParity] at h1
    refine ⟨hl, ?_⟩
    simpa [hlW] using h1

theorem shellOf_mem_survivorSlice {k s : ℕ} {W : Finset ℕ} (hW : W ∈ goodWords k s) :
    shellOf k W ∈ survivorSlice k s := by
  unfold goodWords at hW
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hW
  obtain ⟨⟨hWsub, hWcard⟩, hWgood⟩ := hW
  have hodd := oddSet_shellOf hWsub
  unfold survivorSlice firstWindowSurvivors
  rw [Finset.mem_filter, Finset.mem_filter]
  refine ⟨⟨shellOf_mem_Ico k W, fun i hi => ?_⟩, ?_⟩
  · rw [← card_oddSet, ← oddSet_filter_lt _ hi, hodd]
    exact hWgood i hi
  · rw [← card_oddSet, hodd, hWcard]

/-- Every (good prefix, good suffix, good suffix) triple yields a distinct prefix-sharing pair. -/
theorem card_prefixPairs_ge {h m a b : ℕ} (htot : 2 ^ (h + m) ≤ 3 ^ (a + b)) :
    (goodWords h a).card * ((tailWords m b).card * (tailWords m b).card) ≤
      (prefixPairs (h + m) h (a + b)).card := by
  classical
  let w : Finset ℕ → Finset ℕ → Finset ℕ := fun G Y => G ∪ Y.image (· + h)
  let ψ : Finset ℕ × Finset ℕ × Finset ℕ → ℕ × ℕ := fun x =>
    (shellOf (h + m) (w x.1 x.2.1), shellOf (h + m) (w x.1 x.2.2))
  have hGsub : ∀ G ∈ goodWords h a, G ⊆ Finset.range h := fun G hG => by
    unfold goodWords at hG
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hG
    exact hG.1.1
  have hgood : ∀ G ∈ goodWords h a, ∀ Y ∈ tailWords m b,
      w G Y ∈ goodWords (h + m) (a + b) :=
    fun G hG Y hY => union_mem_goodWords hG hY htot
  have hwsub : ∀ G ∈ goodWords h a, ∀ Y ∈ tailWords m b,
      w G Y ⊆ Finset.range (h + m) := by
    intro G hG Y hY
    have h1 := hgood G hG Y hY
    unfold goodWords at h1
    rw [Finset.mem_filter, Finset.mem_powersetCard] at h1
    exact h1.1.1
  have hpre : ∀ G ∈ goodWords h a, ∀ Y ∈ tailWords m b,
      oddSet h (shellOf (h + m) (w G Y)) = G := by
    intro G hG Y hY
    rw [← oddSet_filter_lt _ (Nat.le_add_right h m), oddSet_shellOf (hwsub G hG Y hY)]
    simp only [w]
    rw [union_image_filter_lt Y (hGsub G hG) le_rfl]
    exact Finset.filter_true_of_mem (fun l hl => Finset.mem_range.mp (hGsub G hG hl))
  have hmaps : ∀ x ∈ goodWords h a ×ˢ (tailWords m b ×ˢ tailWords m b),
      ψ x ∈ prefixPairs (h + m) h (a + b) := by
    intro x hx
    rw [Finset.mem_product, Finset.mem_product] at hx
    obtain ⟨hG, hY1, hY2⟩ := hx
    unfold prefixPairs
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨shellOf_mem_survivorSlice (hgood _ hG _ hY1),
      shellOf_mem_survivorSlice (hgood _ hG _ hY2)⟩, ?_⟩
    rw [← oddSet_eq_iff_parityWord]
    simp only [ψ]
    rw [hpre _ hG _ hY1, hpre _ hG _ hY2]
  have hYinj : ∀ {G G' Y Y' : Finset ℕ}, G ⊆ Finset.range h → G' ⊆ Finset.range h →
      w G Y = w G' Y' → Y = Y' := by
    intro G G' Y Y' hG hG' hw
    ext l
    have h1 : l + h ∈ w G Y ↔ l + h ∈ w G' Y' := by rw [hw]
    have hn1 : l + h ∉ G := fun hl => by have := Finset.mem_range.mp (hG hl); omega
    have hn2 : l + h ∉ G' := fun hl => by have := Finset.mem_range.mp (hG' hl); omega
    simp only [w, Finset.mem_union, Finset.mem_image, add_left_inj, exists_eq_right, hn1,
      hn2, false_or] at h1
    exact h1
  have hGinj : ∀ {G G' Y Y' : Finset ℕ}, G ⊆ Finset.range h → G' ⊆ Finset.range h →
      w G Y = w G' Y' → G = G' := by
    intro G G' Y Y' hG hG' hw
    have h1 := congrArg (fun W => W.filter (· < h)) hw
    simp only [w] at h1
    rwa [union_image_filter_lt _ hG le_rfl, union_image_filter_lt _ hG' le_rfl,
      Finset.filter_true_of_mem (fun l hl => Finset.mem_range.mp (hG hl)),
      Finset.filter_true_of_mem (fun l hl => Finset.mem_range.mp (hG' hl))] at h1
  have hinj : Set.InjOn ψ ((goodWords h a ×ˢ (tailWords m b ×ˢ tailWords m b) :
      Finset (Finset ℕ × Finset ℕ × Finset ℕ)) : Set (Finset ℕ × Finset ℕ × Finset ℕ)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_product] at hx hy
    simp only [ψ, Prod.mk.injEq] at hxy
    obtain ⟨e1, e2⟩ := hxy
    have e1' := congrArg (oddSet (h + m)) e1
    have e2' := congrArg (oddSet (h + m)) e2
    rw [oddSet_shellOf (hwsub _ hx.1 _ hx.2.1), oddSet_shellOf (hwsub _ hy.1 _ hy.2.1)] at e1'
    rw [oddSet_shellOf (hwsub _ hx.1 _ hx.2.2), oddSet_shellOf (hwsub _ hy.1 _ hy.2.2)] at e2'
    exact Prod.ext (hGinj (hGsub _ hx.1) (hGsub _ hy.1) e1')
      (Prod.ext (hYinj (hGsub _ hx.1) (hGsub _ hy.1) e1')
        (hYinj (hGsub _ hx.1) (hGsub _ hy.1) e2'))
  have h1 := Finset.card_le_card_of_injOn ψ (fun x hx => hmaps x hx) hinj
  rwa [Finset.card_product, Finset.card_product] at h1

/-! ### Binomial lower bound off the mode (chi-square control) -/

/-- `2^(B(n, j; z)) e^(-c²/(z(1-z))) ≤ (n + 1) C(n, j)` whenever `0 < j < n` and
`|j - n z| ≤ c`. -/
theorem choose_ge_two_rpow_crossEntropy {n j : ℕ} (hj0 : 0 < j) (hjn : j < n) {z c : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) (hc : |(j : ℝ) - n * z| ≤ c) :
    (2 : ℝ) ^ crossEntropy (n : ℝ) (j : ℝ) z * Real.exp (-(c ^ 2 / (z * (1 - z)))) ≤
      ((n : ℝ) + 1) * (Nat.choose n j : ℝ) := by
  have hm := binom_mode_ge hj0 hjn
  set y : ℝ := (j : ℝ) / n with hy
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hj0r : (0 : ℝ) < j := by exact_mod_cast hj0
  have hjnr : (j : ℝ) < n := by exact_mod_cast hjn
  have hy0 : 0 < y := div_pos hj0r hn0
  have hy1 : y < 1 := by rw [hy, div_lt_one hn0]; exact hjnr
  have h1z : 0 < 1 - z := by linarith
  have h1y : 0 < 1 - y := by linarith
  have hnne : (n : ℝ) ≠ 0 := hn0.ne'
  have hzne : z ≠ 0 := hz0.ne'
  have h1zne : 1 - z ≠ 0 := h1z.ne'
  have e1 : (y / z) ^ j ≤ Real.exp ((j : ℝ) * (y / z - 1)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (div_pos hy0 hz0).le
      (by linarith [Real.add_one_le_exp (y / z - 1)]) j
  have e2 : ((1 - y) / (1 - z)) ^ (n - j) ≤
      Real.exp (((n - j : ℕ) : ℝ) * ((1 - y) / (1 - z) - 1)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (div_pos h1y h1z).le
      (by linarith [Real.add_one_le_exp ((1 - y) / (1 - z) - 1)]) (n - j)
  have hsplit : y ^ j * (1 - y) ^ (n - j) =
      (z ^ j * (1 - z) ^ (n - j)) * ((y / z) ^ j * ((1 - y) / (1 - z)) ^ (n - j)) := by
    rw [div_pow y z j, div_pow (1 - y) (1 - z) (n - j), mul_mul_mul_comm,
      mul_div_cancel₀ _ (pow_ne_zero _ hzne),
      mul_div_cancel₀ _ (pow_ne_zero _ h1zne)]
  have hexp : (j : ℝ) * (y / z - 1) + ((n - j : ℕ) : ℝ) * ((1 - y) / (1 - z) - 1) ≤
      c ^ 2 / (z * (1 - z)) := by
    have hcast : ((n - j : ℕ) : ℝ) = (n : ℝ) - j := Nat.cast_sub hjn.le
    have heq : (j : ℝ) * (y / z - 1) + ((n - j : ℕ) : ℝ) * ((1 - y) / (1 - z) - 1) =
        ((j : ℝ) - n * z) ^ 2 / (n * (z * (1 - z))) := by
      rw [hcast, hy]
      field_simp
      ring
    rw [heq]
    have hsq : ((j : ℝ) - n * z) ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs ((j : ℝ) - n * z)]
      exact pow_le_pow_left₀ (abs_nonneg _) hc 2
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hzz : 0 < z * (1 - z) := mul_pos hz0 h1z
    rw [div_le_div_iff₀ (mul_pos hn0 hzz) hzz]
    have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
    nlinarith [mul_le_mul_of_nonneg_right hsq hzz.le,
      mul_le_mul_of_nonneg_left hn1 (mul_nonneg hc2 hzz.le)]
  have hcmp : y ^ j * (1 - y) ^ (n - j) ≤
      (z ^ j * (1 - z) ^ (n - j)) * Real.exp (c ^ 2 / (z * (1 - z))) := by
    rw [hsplit]
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos (pow_pos hz0 _) (pow_pos h1z _)).le
    calc (y / z) ^ j * ((1 - y) / (1 - z)) ^ (n - j)
        ≤ Real.exp ((j : ℝ) * (y / z - 1)) *
            Real.exp (((n - j : ℕ) : ℝ) * ((1 - y) / (1 - z) - 1)) :=
          mul_le_mul e1 e2 (pow_pos (div_pos h1y h1z) _).le (Real.exp_pos _).le
      _ = Real.exp ((j : ℝ) * (y / z - 1) + ((n - j : ℕ) : ℝ) * ((1 - y) / (1 - z) - 1)) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (c ^ 2 / (z * (1 - z))) := Real.exp_le_exp.mpr hexp
  rw [← rpow_neg_crossEntropy_nat hz0 hz1 hjn.le] at hcmp
  set B := crossEntropy (n : ℝ) (j : ℝ) z
  set X := Real.exp (c ^ 2 / (z * (1 - z))) with hX
  have hXpos : 0 < X := Real.exp_pos _
  have hC0 : (0 : ℝ) ≤ Nat.choose n j := Nat.cast_nonneg _
  have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * (Nat.choose n j : ℝ) * ((2 : ℝ) ^ (-B) * X) := by
    calc (1 : ℝ) ≤ ((n : ℝ) + 1) * ((Nat.choose n j : ℝ) * (y ^ j * (1 - y) ^ (n - j))) := hm
      _ ≤ ((n : ℝ) + 1) * ((Nat.choose n j : ℝ) * ((2 : ℝ) ^ (-B) * X)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcmp hC0) (by positivity)
      _ = _ := by ring
  have h2B : (2 : ℝ) ^ B ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ (-B) * X * ((2 : ℝ) ^ B * X⁻¹) = 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    calc ((2 : ℝ) ^ B)⁻¹ * X * ((2 : ℝ) ^ B * X⁻¹)
        = (((2 : ℝ) ^ B)⁻¹ * (2 : ℝ) ^ B) * (X * X⁻¹) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ h2B, mul_inv_cancel₀ hXpos.ne', one_mul]
  calc (2 : ℝ) ^ B * Real.exp (-(c ^ 2 / (z * (1 - z))))
      = 1 * ((2 : ℝ) ^ B * X⁻¹) := by rw [Real.exp_neg, hX, one_mul]
    _ ≤ (((n : ℝ) + 1) * (Nat.choose n j : ℝ) * ((2 : ℝ) ^ (-B) * X)) *
          ((2 : ℝ) ^ B * X⁻¹) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ((n : ℝ) + 1) * (Nat.choose n j : ℝ) *
          ((2 : ℝ) ^ (-B) * X * ((2 : ℝ) ^ B * X⁻¹)) := by ring
    _ = ((n : ℝ) + 1) * (Nat.choose n j : ℝ) := by rw [h2, mul_one]

/-! ### The constrained saddle `(p_*, q_*)` -/

/-- Gibbs' inequality on the closed interval: `H₂(u) ≤ B(1, u; x)` for `u ∈ [0, 1]`,
`x ∈ (0, 1)`. -/
theorem binEntropy_le_crossEntropy_of_mem {u x : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hx0 : 0 < x) (hx1 : x < 1) : binEntropy u ≤ crossEntropy 1 u x := by
  rcases hu0.lt_or_eq with hu0' | hu0'
  · rcases hu1.lt_or_eq with hu1' | hu1'
    · exact binEntropy_le_crossEntropy hu0' hu1' hx0 hx1
    · subst hu1'
      have : Real.logb 2 x ≤ 0 := Real.logb_nonpos (by norm_num) hx0.le hx1.le
      unfold binEntropy crossEntropy
      simp only [sub_self, zero_mul, add_zero, Real.logb_one, neg_zero, mul_zero, one_mul]
      linarith
  · subst hu0'
    have : Real.logb 2 (1 - x) ≤ 0 := Real.logb_nonpos (by norm_num) (by linarith) (by linarith)
    unfold binEntropy crossEntropy
    simp only [sub_zero, zero_mul, zero_add, Real.logb_one, neg_zero, mul_zero, one_mul]
    linarith

/-- Cross-entropy at the tilt `p_* = q²/(q² + (1-q)²)` in terms of `log₂ S`, `S = q² + (1-q)²`,
and `log₂ q`, `log₂ (1 - q)`. -/
theorem crossEntropy_saddle {p_s q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hps : p_s = q ^ 2 / (q ^ 2 + (1 - q) ^ 2)) (x y : ℝ) :
    crossEntropy x y p_s = x * Real.logb 2 (q ^ 2 + (1 - q) ^ 2) -
      2 * y * (Real.logb 2 q - Real.logb 2 (1 - q)) - 2 * x * Real.logb 2 (1 - q) := by
  have hS : 0 < q ^ 2 + (1 - q) ^ 2 := by positivity
  have h1q : 0 < 1 - q := by linarith
  have h1ps : 1 - p_s = (1 - q) ^ 2 / (q ^ 2 + (1 - q) ^ 2) := by
    rw [hps, eq_div_iff hS.ne', sub_mul, div_mul_cancel₀ _ hS.ne']
    ring
  have hLp : Real.logb 2 p_s = 2 * Real.logb 2 q - Real.logb 2 (q ^ 2 + (1 - q) ^ 2) := by
    rw [hps, Real.logb_div (pow_ne_zero 2 hq0.ne') hS.ne', Real.logb_pow]
    norm_num
  have hL1p : Real.logb 2 (1 - p_s) =
      2 * Real.logb 2 (1 - q) - Real.logb 2 (q ^ 2 + (1 - q) ^ 2) := by
    rw [h1ps, Real.logb_div (pow_ne_zero 2 h1q.ne') hS.ne', Real.logb_pow]
    norm_num
  unfold crossEntropy
  rw [hLp, hL1p]
  ring

theorem crossEntropy_eq_logodds (q x y : ℝ) :
    crossEntropy x y q =
      -(y * (Real.logb 2 q - Real.logb 2 (1 - q))) - x * Real.logb 2 (1 - q) := by
  unfold crossEntropy
  ring

/-- On the constraint line `H u + θ v = p`, the tilted cross-entropy objective is constant. -/
theorem saddle_value_eq {H θ p p_s q : ℝ} (hθ : θ = 1 - H) (hq0 : 0 < q) (hq1 : q < 1)
    (hps : p_s = q ^ 2 / (q ^ 2 + (1 - q) ^ 2)) {u v : ℝ} (huv : H * u + θ * v = p) :
    H * crossEntropy 1 u p_s + 2 * θ * crossEntropy 1 v q =
      H * Real.logb 2 (q ^ 2 + (1 - q) ^ 2) - 2 * Real.logb 2 (1 - q) -
        2 * p * (Real.logb 2 q - Real.logb 2 (1 - q)) := by
  rw [crossEntropy_saddle hq0 hq1 hps, crossEntropy_eq_logodds]
  subst hθ
  linear_combination (-2 * (Real.logb 2 q - Real.logb 2 (1 - q))) * huv

/-- Total tilted cross-entropy of an `(h, a)` prefix and a doubled `(m, b)` suffix. -/
theorem crossEntropy_pair_sum {p_s q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hps : p_s = q ^ 2 / (q ^ 2 + (1 - q) ^ 2)) (h a m b : ℝ) :
    crossEntropy h a p_s + 2 * crossEntropy m b q =
      h * Real.logb 2 (q ^ 2 + (1 - q) ^ 2) - 2 * (a + b) * (Real.logb 2 q - Real.logb 2 (1 - q)) -
        2 * (h + m) * Real.logb 2 (1 - q) := by
  rw [crossEntropy_saddle hq0 hq1 hps, crossEntropy_eq_logodds]
  ring

/-- Root of `q ↦ H q²/(q² + (1-q)²) + θ q - p` enclosed in `(0.5683675, 0.5683676)`. -/
theorem saddle_root_exists :
    ∃ q : ℝ, 5683675 / 10 ^ 7 < q ∧ q < 5683676 / 10 ^ 7 ∧
      binEntropy (Real.log 2 / Real.log 3) * (q ^ 2 / (q ^ 2 + (1 - q) ^ 2)) +
        (1 - binEntropy (Real.log 2 / Real.log 3)) * q = Real.log 2 / Real.log 3 := by
  have hH := lagarias_entropy_bounds
  have hp := log3_two_bounds
  set p := Real.log 2 / Real.log 3 with hp_def
  set H := binEntropy p with hH_def
  have hHpos : 0 < H := by linarith [hH.1]
  let g : ℝ → ℝ := fun q => H * (q ^ 2 / (q ^ 2 + (1 - q) ^ 2)) + (1 - H) * q - p
  have hden : ∀ q : ℝ, q ^ 2 + (1 - q) ^ 2 ≠ 0 := fun q =>
    (show 0 < q ^ 2 + (1 - q) ^ 2 by nlinarith [sq_nonneg (2 * q - 1)]).ne'
  have hcont : Continuous g := by
    refine ((continuous_const.mul ?_).add (continuous_const.mul continuous_id)).sub
      continuous_const
    exact (continuous_pow 2).div ((continuous_pow 2).add
      ((continuous_const.sub continuous_id).pow 2)) hden
  have hgform : ∀ q : ℝ, g q = H * (q ^ 2 / (q ^ 2 + (1 - q) ^ 2) - q) + q - p := by
    intro q
    simp only [g]
    ring
  have hlo : g (5683675 / 10 ^ 7) < 0 := by
    have hr : (5683675 / 10 ^ 7 : ℝ) ^ 2 / ((5683675 / 10 ^ 7) ^ 2 + (1 - 5683675 / 10 ^ 7) ^ 2)
        < 63422546 / 10 ^ 8 := by norm_num
    have hr' : (5683675 / 10 ^ 7 : ℝ) <
        (5683675 / 10 ^ 7 : ℝ) ^ 2 / ((5683675 / 10 ^ 7) ^ 2 + (1 - 5683675 / 10 ^ 7) ^ 2) := by
      norm_num
    have h1 : H * ((5683675 / 10 ^ 7 : ℝ) ^ 2 /
          ((5683675 / 10 ^ 7) ^ 2 + (1 - 5683675 / 10 ^ 7) ^ 2) - 5683675 / 10 ^ 7) <
        (949956 / 10 ^ 6) * (63422546 / 10 ^ 8 - 5683675 / 10 ^ 7) := by
      calc _ < H * (63422546 / 10 ^ 8 - 5683675 / 10 ^ 7) :=
            mul_lt_mul_of_pos_left (by linarith) hHpos
        _ < (949956 / 10 ^ 6) * (63422546 / 10 ^ 8 - 5683675 / 10 ^ 7) :=
            mul_lt_mul_of_pos_right hH.2 (by norm_num)
    rw [hgform]
    linarith [hp.1]
  have hhi : 0 < g (5683676 / 10 ^ 7) := by
    have hr : (63422564 / 10 ^ 8 : ℝ) <
        (5683676 / 10 ^ 7 : ℝ) ^ 2 / ((5683676 / 10 ^ 7) ^ 2 + (1 - 5683676 / 10 ^ 7) ^ 2) := by
      norm_num
    have h1 : (949955 / 10 ^ 6) * (63422564 / 10 ^ 8 - 5683676 / 10 ^ 7 : ℝ) <
        H * ((5683676 / 10 ^ 7 : ℝ) ^ 2 /
          ((5683676 / 10 ^ 7) ^ 2 + (1 - 5683676 / 10 ^ 7) ^ 2) - 5683676 / 10 ^ 7) := by
      calc (949955 / 10 ^ 6) * (63422564 / 10 ^ 8 - 5683676 / 10 ^ 7 : ℝ)
          < H * (63422564 / 10 ^ 8 - 5683676 / 10 ^ 7) :=
            mul_lt_mul_of_pos_right hH.1 (by norm_num)
        _ < _ := mul_lt_mul_of_pos_left (by linarith) hHpos
    rw [hgform]
    linarith [hp.2]
  obtain ⟨c, ⟨hc1, hc2⟩, hgc⟩ :=
    intermediate_value_Ioo (by norm_num : (5683675 / 10 ^ 7 : ℝ) ≤ 5683676 / 10 ^ 7)
      hcont.continuousOn
      (show (0 : ℝ) ∈ Set.Ioo (g (5683675 / 10 ^ 7)) (g (5683676 / 10 ^ 7)) from ⟨hlo, hhi⟩)
  refine ⟨c, hc1, hc2, ?_⟩
  simp only [g] at hgc
  linarith

/-- `p_* = q²/(q² + (1-q)²) ∈ (0.6342254, 0.6342257)` for `q ∈ (0.5683675, 0.5683676)`. -/
theorem saddle_p_bounds {q : ℝ} (hql : 5683675 / 10 ^ 7 < q) (hqh : q < 5683676 / 10 ^ 7) :
    6342254 / 10 ^ 7 < q ^ 2 / (q ^ 2 + (1 - q) ^ 2) ∧
      q ^ 2 / (q ^ 2 + (1 - q) ^ 2) < 6342257 / 10 ^ 7 := by
  have hq0 : 0 < q := by linarith
  have hS : 0 < q ^ 2 + (1 - q) ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hS]
    nlinarith [mul_pos (sub_pos.mpr hql)
      (show (0 : ℝ) < 12684508 / 10 ^ 7 - 2684508 / 10 ^ 7 * (q + 5683675 / 10 ^ 7) by
        linarith)]
  · rw [div_lt_iff₀ hS]
    nlinarith [mul_pos (sub_pos.mpr hqh)
      (show (0 : ℝ) < 12684514 / 10 ^ 7 - 2684514 / 10 ^ 7 * (q + 5683676 / 10 ^ 7) by
        linarith)]

/-- Transfer a certified lower bound on `-log₂ (k / d)` to any `x ∈ (0, k / d]`. -/
theorem neg_logb2_ge_of_le_cert {k d loNum scale : ℕ} {x : ℝ} (hx : 0 < x)
    (hxk : x ≤ (k : ℝ) / (d : ℝ))
    (h : (loNum : ℝ) / (scale : ℝ) ≤ -Real.logb 2 ((k : ℝ) / (d : ℝ))) :
    (loNum : ℝ) / (scale : ℝ) ≤ -Real.logb 2 x := by
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hx hxk
  linarith

/-- Transfer a certified upper bound on `-log₂ (k / d)` to any `x ≥ k / d > 0`. -/
theorem neg_logb2_le_of_ge_cert {k d hiNum scale : ℕ} {x : ℝ}
    (hk : 0 < (k : ℝ) / (d : ℝ)) (hxk : (k : ℝ) / (d : ℝ) ≤ x)
    (h : -Real.logb 2 ((k : ℝ) / (d : ℝ)) ≤ (hiNum : ℝ) / (scale : ℝ)) :
    -Real.logb 2 x ≤ (hiNum : ℝ) / (scale : ℝ) := by
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hk hxk
  linarith

/-- Saddle value enclosure `0.998695 < H H₂(p_*) + 2θ H₂(q_*) < 0.998698`. -/
theorem saddle_value_bounds {p_s q : ℝ} (hql : 5683675 / 10 ^ 7 < q)
    (hqh : q < 5683676 / 10 ^ 7) (hpl : 6342254 / 10 ^ 7 < p_s) (hph : p_s < 6342257 / 10 ^ 7) :
    998695 / 10 ^ 6 < binEntropy (Real.log 2 / Real.log 3) * binEntropy p_s +
        2 * (1 - binEntropy (Real.log 2 / Real.log 3)) * binEntropy q ∧
      binEntropy (Real.log 2 / Real.log 3) * binEntropy p_s +
        2 * (1 - binEntropy (Real.log 2 / Real.log 3)) * binEntropy q < 998698 / 10 ^ 6 := by
  have hH := lagarias_entropy_bounds
  set H := binEntropy (Real.log 2 / Real.log 3) with hH_def
  have hps0 : 0 < p_s := by linarith
  have hps1 : 0 < 1 - p_s := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < 1 - q := by linarith
  -- certified lower bounds on `-log₂`
  have l1 : (65693173 / 10 ^ 8 : ℝ) ≤ -Real.logb 2 p_s := by
    have h := neg_logb2_ge_of_le_cert hps0 (by push_cast; linarith)
      (neg_logb2_ge_of_nat (k := 6342257) (d := 10 ^ 7) (sh := 0) (loNum := 65693173)
        (scale := 10 ^ 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    push_cast at h
    linarith
  have l2 : (145097319 / 10 ^ 8 : ℝ) ≤ -Real.logb 2 (1 - p_s) := by
    have h := neg_logb2_ge_of_le_cert hps1 (by push_cast; linarith)
      (neg_logb2_ge_of_nat (k := 3657746) (d := 10 ^ 7) (sh := 1) (loNum := 145097319)
        (scale := 10 ^ 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    push_cast at h
    linarith
  have l3 : (81510358 / 10 ^ 8 : ℝ) ≤ -Real.logb 2 q := by
    have h := neg_logb2_ge_of_le_cert hq0 (by push_cast; linarith)
      (neg_logb2_ge_of_nat (k := 5683676) (d := 10 ^ 7) (sh := 0) (loNum := 81510358)
        (scale := 10 ^ 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    push_cast at h
    linarith
  have l4 : (121212459 / 10 ^ 8 : ℝ) ≤ -Real.logb 2 (1 - q) := by
    have h := neg_logb2_ge_of_le_cert hq1 (by push_cast; linarith)
      (neg_logb2_ge_of_nat (k := 4316325) (d := 10 ^ 7) (sh := 1) (loNum := 121212459)
        (scale := 10 ^ 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    push_cast at h
    linarith
  -- certified upper bounds on `-log₂`
  have u1 : -Real.logb 2 p_s ≤ (65693244 / 10 ^ 8 : ℝ) := by
    have h := neg_logb2_le_of_ge_cert (x := p_s) (by norm_num) (by push_cast; linarith)
      (neg_logb2_le_of_nat (k := 6342254) (d := 10 ^ 7) (sh := 0) (hiNum := 65693244)
        (scale := 10 ^ 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    push_cast at h
    linarith
  have u2 : -Real.logb 2 (1 - p_s) ≤ (145097439 / 10 ^ 8 : ℝ) := by
    have h := neg_logb2_le_of_ge_cert (x := 1 - p_s) (by norm_num) (by push_cast; linarith)
      (neg_logb2_le_of_nat (k := 3657743) (d := 10 ^ 7) (sh := 1) (hiNum := 145097439)
        (scale := 10 ^ 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    push_cast at h
    linarith
  have u3 : -Real.logb 2 q ≤ (81510404 / 10 ^ 8 : ℝ) := by
    have h := neg_logb2_le_of_ge_cert (x := q) (by norm_num) (by push_cast; linarith)
      (neg_logb2_le_of_nat (k := 5683675) (d := 10 ^ 7) (sh := 0) (hiNum := 81510404)
        (scale := 10 ^ 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    push_cast at h
    linarith
  have u4 : -Real.logb 2 (1 - q) ≤ (121212494 / 10 ^ 8 : ℝ) := by
    have h := neg_logb2_le_of_ge_cert (x := 1 - q) (by norm_num) (by push_cast; linarith)
      (neg_logb2_le_of_nat (k := 4316324) (d := 10 ^ 7) (sh := 1) (hiNum := 121212494)
        (scale := 10 ^ 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    push_cast at h
    linarith
  -- entropy enclosures
  have hBp_lo : (6342254 / 10 ^ 7 : ℝ) * (65693173 / 10 ^ 8) +
      (1 - 6342257 / 10 ^ 7) * (145097319 / 10 ^ 8) ≤ binEntropy p_s := by
    unfold binEntropy crossEntropy
    have a1 := mul_le_mul hpl.le l1 (by norm_num) hps0.le
    have a2 := mul_le_mul (show (1 - 6342257 / 10 ^ 7 : ℝ) ≤ 1 - p_s by linarith) l2
      (by norm_num) hps1.le
    linarith
  have hBp_hi : binEntropy p_s ≤ (6342257 / 10 ^ 7 : ℝ) * (65693244 / 10 ^ 8) +
      (1 - 6342254 / 10 ^ 7) * (145097439 / 10 ^ 8) := by
    unfold binEntropy crossEntropy
    have a1 := mul_le_mul hph.le u1 (by linarith) (by norm_num)
    have a2 := mul_le_mul (show 1 - p_s ≤ (1 - 6342254 / 10 ^ 7 : ℝ) by linarith) u2
      (by linarith) (by norm_num)
    linarith
  have hBq_lo : (5683675 / 10 ^ 7 : ℝ) * (81510358 / 10 ^ 8) +
      (1 - 5683676 / 10 ^ 7) * (121212459 / 10 ^ 8) ≤ binEntropy q := by
    unfold binEntropy crossEntropy
    have a1 := mul_le_mul hql.le l3 (by norm_num) hq0.le
    have a2 := mul_le_mul (show (1 - 5683676 / 10 ^ 7 : ℝ) ≤ 1 - q by linarith) l4
      (by norm_num) hq1.le
    linarith
  have hBq_hi : binEntropy q ≤ (5683676 / 10 ^ 7 : ℝ) * (81510404 / 10 ^ 8) +
      (1 - 5683675 / 10 ^ 7) * (121212494 / 10 ^ 8) := by
    unfold binEntropy crossEntropy
    have a1 := mul_le_mul hqh.le u3 (by linarith) (by norm_num)
    have a2 := mul_le_mul (show 1 - q ≤ (1 - 5683675 / 10 ^ 7 : ℝ) by linarith) u4
      (by linarith) (by norm_num)
    linarith
  have hH0 : 0 < H := by linarith [hH.1]
  have hθ0 : 0 < 1 - H := by linarith [hH.2]
  constructor
  · have f1 := mul_le_mul_of_nonneg_left hBp_lo hH0.le
    have f2 := mul_le_mul_of_nonneg_left hBq_lo hθ0.le
    linarith [hH.2]
  · have f1 := mul_le_mul_of_nonneg_left hBp_hi hH0.le
    have f2 := mul_le_mul_of_nonneg_left hBq_hi hθ0.le
    linarith [hH.1]

/-- `1 - θ² < E` once `E > 0.998695` (`1 - θ² < 0.9974956`). -/
theorem one_sub_theta_sq_lt {E : ℝ} (hE : 998695 / 10 ^ 6 < E) :
    1 - (1 - binEntropy (Real.log 2 / Real.log 3)) ^ 2 < E := by
  have hH := lagarias_entropy_bounds
  nlinarith [sq_nonneg (binEntropy (Real.log 2 / Real.log 3) - 949956 / 10 ^ 6), hH.1, hH.2]

/-- **Optimality of the saddle:** on the line `H u + θ v = p`, `H H₂(u) + 2θ H₂(v)` is maximized
at `(p_*, q_*)` (Gibbs' inequality at the tilts `p_*`, `q_*`; the tilted objective is constant
on the line). -/
theorem saddle_optimal {H p p_s q : ℝ} (hH0 : 0 ≤ H) (hH1 : H ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hps : p_s = q ^ 2 / (q ^ 2 + (1 - q) ^ 2)) (hline : H * p_s + (1 - H) * q = p)
    {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (huv : H * u + (1 - H) * v = p) :
    H * binEntropy u + 2 * (1 - H) * binEntropy v ≤
      H * binEntropy p_s + 2 * (1 - H) * binEntropy q := by
  have hS : 0 < q ^ 2 + (1 - q) ^ 2 := by positivity
  have hps0 : 0 < p_s := by rw [hps]; positivity
  have hps1 : p_s < 1 := by
    rw [hps, div_lt_one hS]
    have := pow_pos (sub_pos.mpr hq1) 2
    linarith
  have e1 := saddle_value_eq (θ := 1 - H) rfl hq0 hq1 hps huv
  have e2 := saddle_value_eq (θ := 1 - H) rfl hq0 hq1 hps hline
  have g1 := binEntropy_le_crossEntropy_of_mem hu0 hu1 hps0 hps1
  have g2 := binEntropy_le_crossEntropy_of_mem hv0 hv1 hq0 hq1
  have f1 := mul_le_mul_of_nonneg_left g1 hH0
  have f2 := mul_le_mul_of_nonneg_left g2 (by linarith : 0 ≤ 2 * (1 - H))
  have e3 : binEntropy p_s = crossEntropy 1 p_s p_s := rfl
  have e4 : binEntropy q = crossEntropy 1 q q := rfl
  rw [e3, e4]
  linarith

/-- Signs of the saddle logarithms for `q ∈ [1/2, 2/3]`: `log₂ (q² + (1-q)²) ∈ [-1, 0]` and
`log₂ (q / (1 - q)) ∈ [0, 1]`. -/
theorem saddle_log_bounds {q : ℝ} (hq0 : 1 / 2 ≤ q) (hq1 : q ≤ 2 / 3) :
    -1 ≤ Real.logb 2 (q ^ 2 + (1 - q) ^ 2) ∧ Real.logb 2 (q ^ 2 + (1 - q) ^ 2) ≤ 0 ∧
      0 ≤ Real.logb 2 q - Real.logb 2 (1 - q) ∧ Real.logb 2 q - Real.logb 2 (1 - q) ≤ 1 := by
  have hq1' : 0 < 1 - q := by linarith
  have hqpos : 0 < q := by linarith
  have hS0 : 0 < q ^ 2 + (1 - q) ^ 2 := by positivity
  have hhalf : Real.logb 2 (1 / 2) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hhalf]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by nlinarith [sq_nonneg (q - 1 / 2)])
  · exact Real.logb_nonpos (by norm_num) hS0.le (by nlinarith [mul_pos hqpos hq1'])
  · have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hq1' (by linarith : 1 - q ≤ q)
    linarith
  · have h2 : Real.logb 2 q ≤ Real.logb 2 (2 * (1 - q)) :=
      Real.logb_le_logb_of_le (by norm_num) hqpos (by linarith)
    rw [Real.logb_mul (by norm_num) hq1'.ne', Real.logb_self_eq_one (by norm_num)] at h2
    linarith

/-! ### Pair-count bounds and the exact exponent -/

/-- `P_k` counts prefix-sharing pairs at height `⌊H k⌋` on the balanced slice. -/
theorem dyadicPairCount_eq (k : ℕ) :
    dyadicPairCount k = (prefixPairs k ⌊binEntropy (Real.log 2 / Real.log 3) * (k : ℝ)⌋₊
      ⌈(Real.log 2 / Real.log 3) * (k : ℝ)⌉₊).card := by
  have hle := floor_entropy_mul_le k
  unfold dyadicPairCount prefixPairs
  congr 1
  ext q
  simp only [Finset.mem_filter]
  rw [dyadic_subgroup_iff_parityWord hle]
  rfl

/-- **Upper bound:** `P_k ≤ 2 (k + 1) 2^(E k)` for every `k`, where
`E = H log₂ S - 2 log₂ (1 - q) - 2 p log₂ (q / (1 - q))` is the tilted value at the saddle. -/
theorem dyadicPairCount_le_of {p_s q E : ℝ} (hql : 5683675 / 10 ^ 7 < q)
    (hqh : q < 5683676 / 10 ^ 7) (hps : p_s = q ^ 2 / (q ^ 2 + (1 - q) ^ 2))
    (hE : E = binEntropy (Real.log 2 / Real.log 3) * Real.logb 2 (q ^ 2 + (1 - q) ^ 2) -
      2 * Real.logb 2 (1 - q) -
        2 * (Real.log 2 / Real.log 3) * (Real.logb 2 q - Real.logb 2 (1 - q))) (k : ℕ) :
    (dyadicPairCount k : ℝ) ≤ 2 * ((k : ℝ) + 1) * (2 : ℝ) ^ (E * k) := by
  have hH := lagarias_entropy_bounds
  have hp := log3_two_bounds
  have hhk := floor_entropy_mul_le k
  have hpsb := saddle_p_bounds hql hqh
  rw [← hps] at hpsb
  rw [dyadicPairCount_eq]
  set p := Real.log 2 / Real.log 3 with hp_def
  set H := binEntropy p with hH_def
  set h := ⌊H * (k : ℝ)⌋₊ with hh_def
  set s := ⌈p * (k : ℝ)⌉₊ with hs_def
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  have hps0 : 0 < p_s := by linarith [hpsb.1]
  have hps1 : p_s < 1 := by linarith [hpsb.2]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hHk0 : 0 ≤ H * (k : ℝ) := mul_nonneg (by linarith [hH.1]) hk0
  have hpk0 : 0 ≤ p * (k : ℝ) := mul_nonneg (by linarith [hp.1]) hk0
  have hh_le : (h : ℝ) ≤ H * k := Nat.floor_le hHk0
  have hh_gt : H * k < h + 1 := Nat.lt_floor_add_one _
  have hs_ge : p * k ≤ s := Nat.le_ceil _
  have hs_lt : (s : ℝ) < p * k + 1 := Nat.ceil_lt_add_one hpk0
  obtain ⟨hLS1, hLS2, hD1, hD2⟩ := saddle_log_bounds (q := q) (by linarith) (by linarith)
  have hterm : ∀ a ∈ (Finset.range (h + 1)).filter (· ≤ s),
      (Nat.choose h a : ℝ) * (Nat.choose (k - h) (s - a) : ℝ) *
          (Nat.choose (k - h) (s - a) : ℝ) ≤ 2 * (2 : ℝ) ^ (E * k) := by
    intro a ha
    have has : a ≤ s := (Finset.mem_filter.mp ha).2
    have c1 := choose_le_two_rpow_crossEntropy h a hps0 hps1
    have c2 := choose_le_two_rpow_crossEntropy (k - h) (s - a) hq0 hq1
    have hX := crossEntropy_pair_sum hq0 hq1 hps (h : ℝ) (a : ℝ) ((k - h : ℕ) : ℝ)
      ((s - a : ℕ) : ℝ)
    have e1 : (a : ℝ) + ((s - a : ℕ) : ℝ) = s := by rw [Nat.cast_sub has]; ring
    have e2 : (h : ℝ) + ((k - h : ℕ) : ℝ) = k := by rw [Nat.cast_sub hhk]; ring
    rw [e1, e2] at hX
    have hexp : crossEntropy (h : ℝ) (a : ℝ) p_s +
        2 * crossEntropy ((k - h : ℕ) : ℝ) ((s - a : ℕ) : ℝ) q ≤ E * k + 1 := by
      rw [hX, hE]
      have m1 : (H * k - h) * (-Real.logb 2 (q ^ 2 + (1 - q) ^ 2)) ≤ 1 * 1 :=
        mul_le_mul (by linarith) (by linarith) (by linarith) zero_le_one
      have m2 : 0 ≤ ((s : ℝ) - p * k) * (Real.logb 2 q - Real.logb 2 (1 - q)) :=
        mul_nonneg (by linarith) hD1
      linarith
    calc (Nat.choose h a : ℝ) * (Nat.choose (k - h) (s - a) : ℝ) *
          (Nat.choose (k - h) (s - a) : ℝ)
        ≤ (2 : ℝ) ^ crossEntropy (h : ℝ) (a : ℝ) p_s *
            (2 : ℝ) ^ crossEntropy ((k - h : ℕ) : ℝ) ((s - a : ℕ) : ℝ) q *
            (2 : ℝ) ^ crossEntropy ((k - h : ℕ) : ℝ) ((s - a : ℕ) : ℝ) q :=
          mul_le_mul (mul_le_mul c1 c2 (Nat.cast_nonneg _) (by positivity)) c2
            (Nat.cast_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (crossEntropy (h : ℝ) (a : ℝ) p_s +
            2 * crossEntropy ((k - h : ℕ) : ℝ) ((s - a : ℕ) : ℝ) q) := by
          rw [two_mul, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_assoc]
      _ ≤ (2 : ℝ) ^ (E * k + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 2 * (2 : ℝ) ^ (E * k) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
          ring
  have hcardR : ((prefixPairs k h s).card : ℝ) ≤
      ∑ a ∈ (Finset.range (h + 1)).filter (· ≤ s),
        (Nat.choose h a : ℝ) * (Nat.choose (k - h) (s - a) : ℝ) *
          (Nat.choose (k - h) (s - a) : ℝ) := by
    exact_mod_cast card_prefixPairs_le hhk
  have hFcard : (((Finset.range (h + 1)).filter (· ≤ s)).card : ℝ) ≤ (k : ℝ) + 1 := by
    have h1 := Finset.card_filter_le (Finset.range (h + 1)) (· ≤ s)
    rw [Finset.card_range] at h1
    have h2 : ((Finset.range (h + 1)).filter (· ≤ s)).card ≤ k + 1 := by omega
    exact_mod_cast h2
  calc ((prefixPairs k h s).card : ℝ)
      ≤ ∑ a ∈ (Finset.range (h + 1)).filter (· ≤ s),
          (Nat.choose h a : ℝ) * (Nat.choose (k - h) (s - a) : ℝ) *
            (Nat.choose (k - h) (s - a) : ℝ) := hcardR
    _ ≤ ∑ _a ∈ (Finset.range (h + 1)).filter (· ≤ s), 2 * (2 : ℝ) ^ (E * k) :=
        Finset.sum_le_sum hterm
    _ = (((Finset.range (h + 1)).filter (· ≤ s)).card : ℝ) * (2 * (2 : ℝ) ^ (E * k)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((k : ℝ) + 1) * (2 * (2 : ℝ) ^ (E * k)) :=
        mul_le_mul_of_nonneg_right hFcard (by positivity)
    _ = 2 * ((k : ℝ) + 1) * (2 : ℝ) ^ (E * k) := by ring

set_option maxHeartbeats 1000000 in
/-- **Lower bound:** for `k ≥ 1000`,
`e^(-1/(p_*(1-p_*))) e^(-8/(q_*(1-q_*))) / 4 · 2^(E k) ≤ (k + 1)^6 P_k` (good prefixes of weight
`⌈p_* ⌊H k⌋⌉` composed with pairs of good suffixes, by the two cycle lemmas). -/
theorem dyadicPairCount_ge_of {p_s q E : ℝ} (hql : 5683675 / 10 ^ 7 < q)
    (hqh : q < 5683676 / 10 ^ 7) (hps : p_s = q ^ 2 / (q ^ 2 + (1 - q) ^ 2))
    (hline : binEntropy (Real.log 2 / Real.log 3) * p_s +
      (1 - binEntropy (Real.log 2 / Real.log 3)) * q = Real.log 2 / Real.log 3)
    (hE : E = binEntropy (Real.log 2 / Real.log 3) * Real.logb 2 (q ^ 2 + (1 - q) ^ 2) -
      2 * Real.logb 2 (1 - q) -
        2 * (Real.log 2 / Real.log 3) * (Real.logb 2 q - Real.logb 2 (1 - q)))
    {k : ℕ} (hk : 1000 ≤ k) :
    Real.exp (-(1 ^ 2 / (p_s * (1 - p_s)))) * Real.exp (-(2 ^ 2 / (q * (1 - q)))) ^ 2 / 4 *
        (2 : ℝ) ^ (E * k) ≤ ((k : ℝ) + 1) ^ 6 * (dyadicPairCount k : ℝ) := by
  have hH := lagarias_entropy_bounds
  have hp := log3_two_bounds
  have hhk := floor_entropy_mul_le k
  have hpsb := saddle_p_bounds hql hqh
  rw [← hps] at hpsb
  obtain ⟨hpl, hph⟩ := hpsb
  rw [dyadicPairCount_eq]
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set p := Real.log 2 / Real.log 3 with hp_def
  set H := binEntropy p with hH_def
  set h := ⌊H * (k : ℝ)⌋₊ with hh_def
  set s := ⌈p * (k : ℝ)⌉₊ with hs_def
  set a := ⌈p_s * (h : ℝ)⌉₊ with ha_def
  have hpl3 : p * Real.log 3 = Real.log 2 := by rw [hp_def, div_mul_cancel₀ _ hl3.ne']
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  have hps0 : 0 < p_s := by linarith
  have hps1 : p_s < 1 := by linarith
  have hk_r : (1000 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hHk0 : 0 ≤ H * (k : ℝ) := mul_nonneg (by linarith [hH.1]) hk0
  have hpk0 : 0 ≤ p * (k : ℝ) := mul_nonneg (by linarith [hp.1]) hk0
  have hh_le : (h : ℝ) ≤ H * k := Nat.floor_le hHk0
  have hh_gt : H * k < h + 1 := Nat.lt_floor_add_one _
  have hs_ge : p * k ≤ s := Nat.le_ceil _
  have hs_lt : (s : ℝ) < p * k + 1 := Nat.ceil_lt_add_one hpk0
  have hHk : (949955 / 10 ^ 6 : ℝ) * 1000 ≤ H * k :=
    mul_le_mul hH.1.le hk_r (by norm_num) (by linarith [hH.1])
  have hh_ge : (948 : ℝ) ≤ h := by linarith
  have hh0 : (0 : ℝ) ≤ h := by linarith
  have ha_ge : p_s * h ≤ a := Nat.le_ceil _
  have ha_lt : (a : ℝ) < p_s * h + 1 := Nat.ceil_lt_add_one (mul_nonneg hps0.le hh0)
  -- the suffix length `m = k - h` is at least `θ k > 50`
  have hθk : (50044 / 10 ^ 6 : ℝ) * 1000 ≤ (1 - H) * k :=
    mul_le_mul (by linarith [hH.2]) hk_r (by norm_num) (by linarith [hH.2])
  have hm50 : (50 : ℝ) ≤ (k : ℝ) - h := by linarith
  have hmq : 50 * (5683675 / 10 ^ 7 : ℝ) ≤ ((k : ℝ) - h) * q :=
    mul_le_mul hm50 hql.le (by norm_num) (by linarith)
  have hm1q : 50 * (1 - 5683676 / 10 ^ 7 : ℝ) ≤ ((k : ℝ) - h) * (1 - q) :=
    mul_le_mul hm50 (by linarith) (by norm_num) (by linarith)
  have hmpq : 50 * (63092975 / 10 ^ 8 - 5683676 / 10 ^ 7 : ℝ) ≤ ((k : ℝ) - h) * (p - q) :=
    mul_le_mul hm50 (by linarith [hp.1]) (by norm_num) (by linarith)
  -- suffix weight `b = s - a` satisfies `|b - m q| ≤ 2`
  have hid : (s : ℝ) - a - ((k : ℝ) - h) * q =
      ((s : ℝ) - p * k) - ((a : ℝ) - p_s * h) + (p_s - q) * (H * k - h) := by
    linear_combination (-(k : ℝ)) * hline
  have hprod0 : 0 ≤ (p_s - q) * (H * k - h) := mul_nonneg (by linarith) (by linarith)
  have hprod1 : (p_s - q) * (H * k - h) ≤ 1 / 10 * 1 :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  have hba_lo : ((k : ℝ) - h) * q - 1 < (s : ℝ) - a := by linarith
  have hba_hi : (s : ℝ) - a < ((k : ℝ) - h) * q + 11 / 10 := by linarith
  have has : a < s := by
    have : (a : ℝ) < s := by linarith
    exact_mod_cast this
  have hb_r : ((s - a : ℕ) : ℝ) = s - a := Nat.cast_sub has.le
  have hm_r : ((k - h : ℕ) : ℝ) = k - h := Nat.cast_sub hhk
  have hbm : s - a < k - h := by
    have : ((s - a : ℕ) : ℝ) < ((k - h : ℕ) : ℝ) := by rw [hb_r, hm_r]; linarith
    exact_mod_cast this
  have hb0 : 0 < s - a := Nat.sub_pos_of_lt has
  have hm1 : 1 ≤ k - h := by omega
  have ha0 : 0 < a := by
    have : (0 : ℝ) < a := by
      have := mul_pos hps0 (show (0 : ℝ) < h by linarith)
      linarith
    exact_mod_cast this
  have hah : a < h := by
    have : (a : ℝ) < h := by
      have := mul_le_mul_of_nonneg_left hh_ge (show (0 : ℝ) ≤ 1 - p_s by linarith)
      linarith
    exact_mod_cast this
  have hh1 : 1 ≤ h := by omega
  -- the cycle-lemma hypotheses
  have h23 : 2 ^ h ≤ 3 ^ a := by
    have hpa : (h : ℝ) * p ≤ a := by
      have := mul_le_mul_of_nonneg_left (show p ≤ p_s by linarith [hp.2]) hh0
      linarith
    have key : (h : ℝ) * Real.log 2 ≤ (a : ℝ) * Real.log 3 := by
      rw [← hpl3]
      have := mul_le_mul_of_nonneg_right hpa hl3.le
      linarith
    have h' : (2 : ℝ) ^ h ≤ (3 : ℝ) ^ a := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      exact key
    exact_mod_cast h'
  have h32 : 3 ^ (s - a) ≤ 2 ^ (k - h) := by
    have hbp : (s : ℝ) - a ≤ ((k : ℝ) - h) * p := by linarith
    have key : ((s - a : ℕ) : ℝ) * Real.log 3 ≤ ((k - h : ℕ) : ℝ) * Real.log 2 := by
      rw [hb_r, hm_r, ← hpl3]
      have := mul_le_mul_of_nonneg_right hbp hl3.le
      linarith
    have h' : (3 : ℝ) ^ (s - a) ≤ (2 : ℝ) ^ (k - h) := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      exact key
    exact_mod_cast h'
  have h2k3s : 2 ^ k ≤ 3 ^ s := by
    have key : (k : ℝ) * Real.log 2 ≤ (s : ℝ) * Real.log 3 := by
      rw [← hpl3]
      have := mul_le_mul_of_nonneg_right hs_ge hl3.le
      linarith
    have h' : (2 : ℝ) ^ k ≤ (3 : ℝ) ^ s := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      exact key
    exact_mod_cast h'
  have htot : 2 ^ (h + (k - h)) ≤ 3 ^ (a + (s - a)) := by
    rw [Nat.add_sub_of_le hhk, Nat.add_sub_of_le has.le]
    exact h2k3s
  have hPP := card_prefixPairs_ge htot
  rw [Nat.add_sub_of_le hhk, Nat.add_sub_of_le has.le] at hPP
  -- combinatorial chain in `ℕ`
  have hnat : (h + 1) * Nat.choose h a * ((k - h + 1) * Nat.choose (k - h) (s - a)) *
      ((k - h + 1) * Nat.choose (k - h) (s - a)) ≤ (k + 1) ^ 6 * (prefixPairs k h s).card := by
    have hG := choose_le_mul_card_goodWords hh1 h23
    have hT := choose_le_mul_card_tailWords hm1 h32
    have hA : (h + 1) * h * ((k - h + 1) * (k - h)) * ((k - h + 1) * (k - h)) ≤
        (k + 1) ^ 6 := by
      have i1 : h + 1 ≤ k + 1 := by omega
      have i2 : h ≤ k + 1 := by omega
      have i3 : k - h + 1 ≤ k + 1 := by omega
      have i4 : k - h ≤ k + 1 := by omega
      calc (h + 1) * h * ((k - h + 1) * (k - h)) * ((k - h + 1) * (k - h))
          ≤ (k + 1) * (k + 1) * ((k + 1) * (k + 1)) * ((k + 1) * (k + 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul i1 i2) (Nat.mul_le_mul i3 i4))
              (Nat.mul_le_mul i3 i4)
        _ = (k + 1) ^ 6 := by ring
    calc (h + 1) * Nat.choose h a * ((k - h + 1) * Nat.choose (k - h) (s - a)) *
          ((k - h + 1) * Nat.choose (k - h) (s - a))
        ≤ (h + 1) * (h * (goodWords h a).card) *
            ((k - h + 1) * ((k - h) * (tailWords (k - h) (s - a)).card)) *
            ((k - h + 1) * ((k - h) * (tailWords (k - h) (s - a)).card)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hG) (Nat.mul_le_mul_left _ hT))
            (Nat.mul_le_mul_left _ hT)
      _ = ((h + 1) * h * ((k - h + 1) * (k - h)) * ((k - h + 1) * (k - h))) *
            ((goodWords h a).card *
              ((tailWords (k - h) (s - a)).card * (tailWords (k - h) (s - a)).card)) := by
          ring
      _ ≤ (k + 1) ^ 6 * (prefixPairs k h s).card := Nat.mul_le_mul hA hPP
  have hnatR : ((h : ℝ) + 1) * (Nat.choose h a : ℝ) *
      ((((k - h : ℕ) : ℝ) + 1) * (Nat.choose (k - h) (s - a) : ℝ)) *
      ((((k - h : ℕ) : ℝ) + 1) * (Nat.choose (k - h) (s - a) : ℝ)) ≤
        ((k : ℝ) + 1) ^ 6 * ((prefixPairs k h s).card : ℝ) := by
    exact_mod_cast hnat
  -- analytic chain
  have habs1 : |(a : ℝ) - (h : ℝ) * p_s| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have habs2 : |((s - a : ℕ) : ℝ) - ((k - h : ℕ) : ℝ) * q| ≤ 2 := by
    rw [hb_r, hm_r]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hb1 := choose_ge_two_rpow_crossEntropy ha0 hah hps0 hps1 habs1
  have hb2 := choose_ge_two_rpow_crossEntropy hb0 hbm hq0 hq1 habs2
  have hX := crossEntropy_pair_sum hq0 hq1 hps (h : ℝ) (a : ℝ) ((k - h : ℕ) : ℝ)
    ((s - a : ℕ) : ℝ)
  have e1 : (a : ℝ) + ((s - a : ℕ) : ℝ) = s := by rw [hb_r]; ring
  have e2 : (h : ℝ) + ((k - h : ℕ) : ℝ) = k := by rw [hm_r]; ring
  rw [e1, e2] at hX
  obtain ⟨hLS1, hLS2, hD1, hD2⟩ := saddle_log_bounds (q := q) (by linarith) (by linarith)
  have hXlo : E * k - 2 ≤ crossEntropy (h : ℝ) (a : ℝ) p_s +
      2 * crossEntropy ((k - h : ℕ) : ℝ) ((s - a : ℕ) : ℝ) q := by
    rw [hX, hE]
    have m1 : 0 ≤ (H * k - h) * (-Real.logb 2 (q ^ 2 + (1 - q) ^ 2)) :=
      mul_nonneg (by linarith) (by linarith)
    have m2 : ((s : ℝ) - p * k) * (Real.logb 2 q - Real.logb 2 (1 - q)) ≤ 1 * 1 :=
      mul_le_mul (by linarith) hD2 hD1 zero_le_one
    linarith
  have h4 : (2 : ℝ) ^ (E * k) ≤ 4 * (2 : ℝ) ^ (crossEntropy (h : ℝ) (a : ℝ) p_s +
      2 * crossEntropy ((k - h : ℕ) : ℝ) ((s - a : ℕ) : ℝ) q) := by
    have e : (2 : ℝ) ^ (E * k) = (2 : ℝ) ^ (E * k - 2) * (2 : ℝ) ^ (2 : ℝ) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_add_cancel]
    rw [e, Real.rpow_two, show (2 : ℝ) ^ 2 = 4 by norm_num]
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hXlo
    linarith
  have hsplit : (2 : ℝ) ^ (crossEntropy (h : ℝ) (a : ℝ) p_s +
      2 * crossEntropy ((k - h : ℕ) : ℝ) ((s - a : ℕ) : ℝ) q) =
        (2 : ℝ) ^ crossEntropy (h : ℝ) (a : ℝ) p_s *
          (2 : ℝ) ^ crossEntropy ((k - h : ℕ) : ℝ) ((s - a : ℕ) : ℝ) q *
          (2 : ℝ) ^ crossEntropy ((k - h : ℕ) : ℝ) ((s - a : ℕ) : ℝ) q := by
    rw [two_mul, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_assoc]
  have hmain : (2 : ℝ) ^ (crossEntropy (h : ℝ) (a : ℝ) p_s +
      2 * crossEntropy ((k - h : ℕ) : ℝ) ((s - a : ℕ) : ℝ) q) *
        (Real.exp (-(1 ^ 2 / (p_s * (1 - p_s)))) * Real.exp (-(2 ^ 2 / (q * (1 - q)))) ^ 2) ≤
      ((h : ℝ) + 1) * (Nat.choose h a : ℝ) *
        ((((k - h : ℕ) : ℝ) + 1) * (Nat.choose (k - h) (s - a) : ℝ)) *
        ((((k - h : ℕ) : ℝ) + 1) * (Nat.choose (k - h) (s - a) : ℝ)) := by
    rw [hsplit]
    calc (2 : ℝ) ^ crossEntropy (h : ℝ) (a : ℝ) p_s *
          (2 : ℝ) ^ crossEntropy ((k - h : ℕ) : ℝ) ((s - a : ℕ) : ℝ) q *
          (2 : ℝ) ^ crossEntropy ((k - h : ℕ) : ℝ) ((s - a : ℕ) : ℝ) q *
          (Real.exp (-(1 ^ 2 / (p_s * (1 - p_s)))) * Real.exp (-(2 ^ 2 / (q * (1 - q)))) ^ 2)
        = ((2 : ℝ) ^ crossEntropy (h : ℝ) (a : ℝ) p_s *
              Real.exp (-(1 ^ 2 / (p_s * (1 - p_s))))) *
            ((2 : ℝ) ^ crossEntropy ((k - h : ℕ) : ℝ) ((s - a : ℕ) : ℝ) q *
              Real.exp (-(2 ^ 2 / (q * (1 - q))))) *
            ((2 : ℝ) ^ crossEntropy ((k - h : ℕ) : ℝ) ((s - a : ℕ) : ℝ) q *
              Real.exp (-(2 ^ 2 / (q * (1 - q))))) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul hb1 hb2 (by positivity) (by positivity)) hb2
            (by positivity) (by positivity)
  calc Real.exp (-(1 ^ 2 / (p_s * (1 - p_s)))) * Real.exp (-(2 ^ 2 / (q * (1 - q)))) ^ 2 / 4 *
        (2 : ℝ) ^ (E * k)
      ≤ Real.exp (-(1 ^ 2 / (p_s * (1 - p_s)))) * Real.exp (-(2 ^ 2 / (q * (1 - q)))) ^ 2 / 4 *
          (4 * (2 : ℝ) ^ (crossEntropy (h : ℝ) (a : ℝ) p_s +
            2 * crossEntropy ((k - h : ℕ) : ℝ) ((s - a : ℕ) : ℝ) q)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = (2 : ℝ) ^ (crossEntropy (h : ℝ) (a : ℝ) p_s +
          2 * crossEntropy ((k - h : ℕ) : ℝ) ((s - a : ℕ) : ℝ) q) *
        (Real.exp (-(1 ^ 2 / (p_s * (1 - p_s)))) * Real.exp (-(2 ^ 2 / (q * (1 - q)))) ^ 2) := by
        ring
    _ ≤ _ := hmain
    _ ≤ _ := hnatR

/-- `log₂ (k + 1) / k → 0`. -/
theorem tendsto_logb_succ_div :
    Filter.Tendsto (fun k : ℕ => Real.logb 2 ((k : ℝ) + 1) / k) Filter.atTop (nhds 0) := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
  have h2 : Filter.Tendsto (fun k : ℕ => (k : ℝ) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have h3 := (h1.comp h2).div_const (Real.log 2)
  rw [zero_div] at h3
  refine h3.congr (fun k => ?_)
  simp only [Function.comp_apply, pow_one, one_mul, Real.logb]
  rw [show (k : ℝ) + 1 + -1 = k by ring, div_right_comm]

/-- Two-sided exponential bounds pin the growth exponent:
if `P k ≤ 2 (k + 1) 2^(E k)` always and `c 2^(E k) ≤ (k + 1)^6 P k` eventually, then
`log₂ (P k) / k → E`. -/
theorem tendsto_logb_div_of_bounds {P : ℕ → ℝ} {E c : ℝ} (hc : 0 < c) (k₀ : ℕ)
    (hup : ∀ k : ℕ, P k ≤ 2 * ((k : ℝ) + 1) * (2 : ℝ) ^ (E * k))
    (hlo : ∀ k : ℕ, k₀ ≤ k → c * (2 : ℝ) ^ (E * k) ≤ ((k : ℝ) + 1) ^ 6 * P k) :
    Filter.Tendsto (fun k : ℕ => Real.logb 2 (P k) / k) Filter.atTop (nhds E) := by
  have hL := tendsto_logb_succ_div
  have hlow : Filter.Tendsto
      (fun k : ℕ => E + Real.logb 2 c / k - 6 * (Real.logb 2 ((k : ℝ) + 1) / k))
      Filter.atTop (nhds E) := by
    have h := ((tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => E) Filter.atTop (nhds E)).add
      (tendsto_const_div_atTop_nhds_zero_nat (Real.logb 2 c))).sub (hL.const_mul 6)
    rwa [add_zero, mul_zero, sub_zero] at h
  have hupp : Filter.Tendsto
      (fun k : ℕ => E + 1 / k + Real.logb 2 ((k : ℝ) + 1) / k) Filter.atTop (nhds E) := by
    have h := ((tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => E) Filter.atTop (nhds E)).add
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))).add hL
    rwa [add_zero, add_zero] at h
  have hpos_of : ∀ k : ℕ, k₀ ≤ k → 0 < P k := by
    intro k hk
    have h1 := hlo k hk
    have hpos : 0 < c * (2 : ℝ) ^ (E * k) := by positivity
    have hk6 : (0 : ℝ) < ((k : ℝ) + 1) ^ 6 := by positivity
    rcases le_or_gt (P k) 0 with hneg | hneg
    · have := mul_le_mul_of_nonneg_left hneg hk6.le
      linarith
    · exact hneg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (max k₀ 1)] with k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast le_of_max_le_right hk
    have hk0 : (0 : ℝ) < k := by linarith
    have hkne : (k : ℝ) ≠ 0 := hk0.ne'
    have h1 := hlo k (le_of_max_le_left hk)
    have hP := hpos_of k (le_of_max_le_left hk)
    have hpos : 0 < c * (2 : ℝ) ^ (E * k) := by positivity
    have hk6 : (0 : ℝ) < ((k : ℝ) + 1) ^ 6 := by positivity
    have h2E : (2 : ℝ) ^ (E * k) ≠ 0 := by positivity
    have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos h1
    rw [Real.logb_mul hc.ne' h2E, Real.logb_rpow (by norm_num) (by norm_num),
      Real.logb_mul hk6.ne' hP.ne', Real.logb_pow] at h2
    push_cast at h2
    have key : E + Real.logb 2 c / k - 6 * (Real.logb 2 ((k : ℝ) + 1) / k) =
        (E * k + Real.logb 2 c - 6 * Real.logb 2 ((k : ℝ) + 1)) / k := by
      rw [sub_div, add_div, mul_div_cancel_right₀ _ hkne, mul_div_assoc]
    rw [key]
    gcongr
    linarith
  · filter_upwards [Filter.eventually_ge_atTop (max k₀ 1)] with k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast le_of_max_le_right hk
    have hk0 : (0 : ℝ) < k := by linarith
    have hkne : (k : ℝ) ≠ 0 := hk0.ne'
    have hP := hpos_of k (le_of_max_le_left hk)
    have hk1' : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have h2E : (2 : ℝ) ^ (E * k) ≠ 0 := by positivity
    have h2k : (2 : ℝ) * ((k : ℝ) + 1) ≠ 0 := by positivity
    have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hP (hup k)
    rw [Real.logb_mul h2k h2E, Real.logb_mul (by norm_num) hk1'.ne',
      Real.logb_rpow (by norm_num) (by norm_num), Real.logb_self_eq_one (by norm_num)] at h2
    have key : E + 1 / k + Real.logb 2 ((k : ℝ) + 1) / k =
        (E * k + 1 + Real.logb 2 ((k : ℝ) + 1)) / k := by
      rw [add_div, add_div, mul_div_cancel_right₀ _ hkne]
    rw [key]
    gcongr
    linarith

/-- **Proposition 5(b), exact balanced-slice pair exponent.** With `p = log₃ 2`, `H = H₂(p)`,
`θ = 1 - H`: the saddle `(p_*, q_*)` exists with `p_* = q_*²/(q_*² + (1-q_*)²)` on the line
`H p_* + θ q_* = p`, maximizes `H H₂(u) + 2θ H₂(v)` on that line, satisfies
`q_* ∈ (0.5683675, 0.5683676)` and `E = H H₂(p_*) + 2θ H₂(q_*) ∈ (0.998695, 0.998698)`,
`E > 1 - θ²`; and the balanced-slice `G_k`-pair count obeys `P_k ≤ 2 (k + 1) 2^(E k)` for all
`k`, `c 2^(E k) ≤ (k + 1)^6 P_k` for `k ≥ 1000`, hence `log₂ P_k / k → E`. -/
theorem dyadic_pair_exponent :
    let p := Real.log 2 / Real.log 3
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
        (nhds (H * binEntropy p_s + 2 * θ * binEntropy q_s)) := by
  intro p H θ
  obtain ⟨q, hql, hqh, hline⟩ := saddle_root_exists
  obtain ⟨hpl, hph⟩ := saddle_p_bounds hql hqh
  have hH := lagarias_entropy_bounds
  have hH0 : (0 : ℝ) ≤ binEntropy (Real.log 2 / Real.log 3) := by linarith [hH.1]
  have hH1 : binEntropy (Real.log 2 / Real.log 3) ≤ 1 := by linarith [hH.2]
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  have hEeq := saddle_value_eq (θ := 1 - binEntropy (Real.log 2 / Real.log 3)) rfl hq0 hq1
    rfl hline
  have hVB := saddle_value_bounds hql hqh hpl hph
  have hup := fun k => dyadicPairCount_le_of hql hqh rfl hEeq k
  have hlo := fun k (hk : 1000 ≤ k) => dyadicPairCount_ge_of hql hqh rfl hline hEeq hk
  have hc : 0 < Real.exp (-(1 ^ 2 / (q ^ 2 / (q ^ 2 + (1 - q) ^ 2) *
      (1 - q ^ 2 / (q ^ 2 + (1 - q) ^ 2))))) * Real.exp (-(2 ^ 2 / (q * (1 - q)))) ^ 2 / 4 := by
    positivity
  exact ⟨q ^ 2 / (q ^ 2 + (1 - q) ^ 2), q, by linarith, by linarith, hq0, hq1, rfl, hline,
    one_sub_theta_sq_lt hVB.1,
    fun u v hu0 hu1 hv0 hv1 huv =>
      saddle_optimal hH0 hH1 hq0 hq1 rfl hline hu0 hu1 hv0 hv1 huv,
    ⟨hql, hqh⟩, hVB, hup, ⟨1000, _, hc, hlo⟩, tendsto_logb_div_of_bounds hc 1000 hup hlo⟩

/-! ## 4. Proposition 5, bundled -/

/-- **Proposition 5 (`prop:limits`), all three parts, unconditional:**
(a) the four candidate-shift pigeonhole onset floors `k₀ > 200,061`, `400,290`, `92,000,000`,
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
  refine ⟨wide_onset_floor, stage1_wide_onset_floor, tight_onset_floor, stage1_orig_onset_floor,
    tight_candidate_ratio_cutoff_300M, ?_, dyadic_pair_exponent,
    fun t => ⟨(coalescence_8k_plus_4_5 t).1, (coalescence_8k_plus_4_5 t).2.1⟩,
    fun k hk u hu => shift_one_autocorrelation_rpow hk hu, ?_,
    fun k hk β _ A hA S hS f => cauchy_schwarz_floor_half_entropy hk A hA S hS f,
    lagarias_half_entropy_bounds⟩
  · intro k a b
    have hH := lagarias_entropy_bounds
    have hle : ⌊binEntropy (Real.log 2 / Real.log 3) * (k : ℝ)⌋₊ ≤ k := by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h1 : binEntropy (Real.log 2 / Real.log 3) * (k : ℝ) ≤ k := by nlinarith [hH.2]
      have h2 : (⌊binEntropy (Real.log 2 / Real.log 3) * (k : ℝ)⌋₊ : ℝ) ≤ k :=
        (Nat.floor_le (by nlinarith [hH.1])).trans h1
      exact_mod_cast h2
    exact ⟨hle, dyadic_subgroup_iff_parityWord hle a b⟩
  · intro k hk
    have hp := log3_two_bounds
    have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hs_ge := Nat.le_ceil ((Real.log 2 / Real.log 3) * (k : ℝ))
    have hpl : (Real.log 2 / Real.log 3) * Real.log 3 = Real.log 2 := div_mul_cancel₀ _ hl3.ne'
    have h23 : 2 ^ k ≤ 3 ^ ⌈(Real.log 2 / Real.log 3) * (k : ℝ)⌉₊ := by
      have h : (k : ℝ) * Real.log 2 ≤
          (⌈(Real.log 2 / Real.log 3) * (k : ℝ)⌉₊ : ℝ) * Real.log 3 := by
        have h1 := mul_le_mul_of_nonneg_right hs_ge hl3.le
        have h2 : (Real.log 2 / Real.log 3) * (k : ℝ) * Real.log 3 = (k : ℝ) * Real.log 2 := by
          rw [mul_right_comm, hpl, mul_comm]
        linarith
      have h' : (2 : ℝ) ^ k ≤ (3 : ℝ) ^ ⌈(Real.log 2 / Real.log 3) * (k : ℝ)⌉₊ := by
        rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        exact h
      exact_mod_cast h'
    exact choose_div_le_card_firstWindowSurvivors hk h23

end CollatzTwoWindow
