-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ArtinHolomorphy.Core.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

@[expose] public section

namespace ArtinHolomorphy

open scoped BigOperators Matrix

private lemma quartic_moment_le_108 (x : ℝ) (hx : -1 ≤ x) : quarticMomentP x ≤ 108 := by
  have h1 : 0 ≤ x + 1 := by linarith
  have h2 : 0 ≤ (x + 1) * (x - 5) ^ 2 + 2 * (x - 23 / 4) ^ 2 + 135 / 8 := by positivity
  have hid : 108 - quarticMomentP x =
      (x + 1) * ((x + 1) * (x - 5) ^ 2 + 2 * (x - 23 / 4) ^ 2 + 135 / 8) := by
    unfold quarticMomentP
    ring
  nlinarith

private lemma quartic_cubic_fibre (x y : ℝ) (hxy : x ≠ y)
    (hcub : (x - 1) ^ 3 - 3 * (x - 1) = (y - 1) ^ 3 - 3 * (y - 1)) :
    let s := x + y
    x * y = s ^ 2 - 3 * s ∧ 0 ≤ s ∧ s ≤ 4 ∧
    quarticMomentP x + quarticMomentP y = s * (s - 1) ^ 2 * (s - 10) ∧
    quarticMomentP x + quarticMomentP y ≤ 0 := by
  intro s
  have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hfac : (x - y) * (s ^ 2 - 3 * s - x * y) = 0 := by
    dsimp only [s]
    linear_combination hcub
  have hp : x * y = s ^ 2 - 3 * s := by
    have := (mul_eq_zero.mp hfac).resolve_left hne
    linarith
  have hdisc : (x - y) ^ 2 = 3 * s * (4 - s) := by
    dsimp only [s] at hp ⊢
    nlinarith
  have hpos : 0 < 3 * s * (4 - s) := by
    rw [← hdisc]
    exact sq_pos_of_ne_zero hne
  have hs0 : 0 ≤ s := by nlinarith
  have hs4 : s ≤ 4 := by nlinarith
  have hsumP : quarticMomentP x + quarticMomentP y = s * (s - 1) ^ 2 * (s - 10) := by
    unfold quarticMomentP
    have h2 : x ^ 2 + y ^ 2 = s ^ 2 - 2 * (x * y) := by dsimp only [s]; ring
    have h3 : x ^ 3 + y ^ 3 = s ^ 3 - 3 * s * (x * y) := by dsimp only [s]; ring
    have h4 : x ^ 4 + y ^ 4 = s ^ 4 - 4 * s ^ 2 * (x * y) + 2 * (x * y) ^ 2 := by
      dsimp only [s]; ring
    have hexp : -x * (x - 5) ^ 2 * (x + 4) + -y * (y - 5) ^ 2 * (y + 4) =
        -(x ^ 4 + y ^ 4) + 6 * (x ^ 3 + y ^ 3) + 15 * (x ^ 2 + y ^ 2) - 100 * s := by
      dsimp only [s]; ring
    rw [hexp, h4, h3, h2, hp]
    ring
  have hle0 : quarticMomentP x + quarticMomentP y ≤ 0 := by
    rw [hsumP]
    have h1 : 0 ≤ s * (s - 1) ^ 2 := by positivity
    have h2 : s - 10 ≤ 0 := by linarith
    nlinarith
  exact ⟨hp, hs0, hs4, hsumP, hle0⟩

private lemma quartic_moment_density_bound (ι : Type) (s : Finset ι) (w x y : ι → ℝ)
    (m : ι → Prop) [DecidablePred m]
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hxy : ∀ i ∈ s, -1 ≤ x i ∧ -1 ≤ y i)
    (hnonmatch : ∀ i ∈ s, ¬ m i → quarticMomentP (x i) + quarticMomentP (y i) ≤ 0)
    (_hwsum : ∑ i ∈ s, w i = 1)
    (hx : ∑ i ∈ s, w i * x i = 0 ∧ ∑ i ∈ s, w i * x i ^ 2 = 1 ∧
      ∑ i ∈ s, w i * x i ^ 3 = 1 ∧ ∑ i ∈ s, w i * x i ^ 4 = 3)
    (hy : ∑ i ∈ s, w i * y i = 0 ∧ ∑ i ∈ s, w i * y i ^ 2 = 1 ∧
      ∑ i ∈ s, w i * y i ^ 3 = 1 ∧ ∑ i ∈ s, w i * y i ^ 4 = 3) :
    (1 / 6 : ℝ) ≤ ∑ i ∈ s.filter m, w i := by
  have hmean : ∀ z : ι → ℝ,
      (∑ i ∈ s, w i * z i = 0 ∧ ∑ i ∈ s, w i * z i ^ 2 = 1 ∧
        ∑ i ∈ s, w i * z i ^ 3 = 1 ∧ ∑ i ∈ s, w i * z i ^ 4 = 3) →
      ∑ i ∈ s, w i * quarticMomentP (z i) = 18 := by
    intro z hz
    have hexp : ∀ i, w i * quarticMomentP (z i) =
        -(w i * z i ^ 4) + 6 * (w i * z i ^ 3) + 15 * (w i * z i ^ 2) - 100 * (w i * z i) := by
      intro i; unfold quarticMomentP; ring
    simp_rw [hexp]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]
  have htot : ∑ i ∈ s, w i * (quarticMomentP (x i) + quarticMomentP (y i)) = 36 := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, hmean x hx, hmean y hy]
    norm_num
  have hle : ∑ i ∈ s, w i * (quarticMomentP (x i) + quarticMomentP (y i)) ≤
      ∑ i ∈ s, if m i then 216 * w i else 0 := by
    refine Finset.sum_le_sum fun i hi => ?_
    by_cases hm : m i
    · simp only [hm, ↓reduceIte]
      have hx1 := quartic_moment_le_108 (x i) (hxy i hi).1
      have hy1 := quartic_moment_le_108 (y i) (hxy i hi).2
      nlinarith [hw i hi]
    · simp only [hm, ↓reduceIte]
      exact mul_nonpos_of_nonneg_of_nonpos (hw i hi) (hnonmatch i hi hm)
  rw [← Finset.sum_filter, ← Finset.mul_sum] at hle
  linarith

private lemma two_haar_integral :
    (3 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 3), (-(1 - Real.cos φ - Real.sqrt 3 * Real.sin φ) / 3) =
      Real.sqrt 3 / Real.pi - 1 / 3 := by
  let F : ℝ → ℝ := fun φ => (-φ + Real.sin φ - Real.sqrt 3 * Real.cos φ) / 3
  have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) (Real.pi / 3),
      HasDerivAt F (-(1 - Real.cos φ - Real.sqrt 3 * Real.sin φ) / 3) φ := by
    intro φ _
    have h1 : HasDerivAt (fun x : ℝ => -x + Real.sin x - Real.sqrt 3 * Real.cos x)
        (-1 + Real.cos φ - Real.sqrt 3 * (-Real.sin φ)) φ := by
      exact (((hasDerivAt_id φ).neg.add (Real.hasDerivAt_sin φ)).sub
        ((Real.hasDerivAt_cos φ).const_mul (Real.sqrt 3)))
    convert h1.div_const 3 using 1
    ring
  have hcont : Continuous (fun φ : ℝ => -(1 - Real.cos φ - Real.sqrt 3 * Real.sin φ) / 3) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  dsimp only [F]
  rw [Real.sin_pi_div_three, Real.cos_pi_div_three, Real.sin_zero, Real.cos_zero]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]
  ring

private lemma one_haar_diff_identity (x y : ℝ) (hxy : x < y)
    (hcub : (x - 1) ^ 3 - 3 * (x - 1) = (y - 1) ^ 3 - 3 * (y - 1)) :
    oneHaarP0 x - oneHaarP0 y = (y - x) * oneHaarF (x + y) ∧
    y - x = Real.sqrt (3 * (x + y) * (4 - (x + y))) := by
  have hne : x ≠ y := ne_of_lt hxy
  have hfac : (x - y) * ((x + y) ^ 2 - 3 * (x + y) - x * y) = 0 := by
    linear_combination hcub
  have hp : x * y = (x + y) ^ 2 - 3 * (x + y) := by
    have := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
    linarith
  have hsq : (y - x) ^ 2 = 3 * (x + y) * (4 - (x + y)) := by nlinarith
  refine ⟨?_, ?_⟩
  · unfold oneHaarP0 oneHaarF
    have h2 : x ^ 2 + y ^ 2 = (x + y) ^ 2 - 2 * (x * y) := by ring
    have h4 : x ^ 4 - y ^ 4 = -(y - x) * (x + y) * (x ^ 2 + y ^ 2) := by ring
    have hexp : (-20 * x + 21 * x ^ 2 - 2 * x ^ 4) / 9 - (-20 * y + 21 * y ^ 2 - 2 * y ^ 4) / 9 =
        (y - x) * (20 - 21 * (x + y) + 2 * (x + y) * (x ^ 2 + y ^ 2)) / 9 := by ring
    rw [hexp, h2, hp]
    ring
  · rw [← hsq, Real.sqrt_sq (by linarith)]

private lemma one_haar_max_bound (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.sqrt (3 * s * (4 - s)) * oneHaarF s ≤ 49 * Real.sqrt 21 / 72 := by
  have hFnn : 0 ≤ oneHaarF s := by
    unfold oneHaarF
    have h4 : 0 ≤ 4 - s := by linarith
    positivity
  have hLnn : 0 ≤ Real.sqrt (3 * s * (4 - s)) * oneHaarF s :=
    mul_nonneg (Real.sqrt_nonneg _) hFnn
  have hRnn : 0 ≤ 49 * Real.sqrt 21 / 72 := by positivity
  rw [← sq_le_sq₀ hLnn hRnn]
  rw [mul_pow, Real.sq_sqrt (by nlinarith), div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  unfold oneHaarF
  have ht : 0 ≤ 1 - s := by linarith
  have hq : 0 ≤ 192 * (1 - s) ^ 6 + 1728 * (1 - s) ^ 5 + 5712 * (1 - s) ^ 4 +
      9888 * (1 - s) ^ 3 + 14076 * (1 - s) ^ 2 + 15060 * (1 - s) + 3765 := by positivity
  have hid : 50421 - 192 * s * (4 - s) ^ 3 * (2 * (s - 1) ^ 2 + 3) ^ 2 =
      (2 * s - 1) ^ 2 * (192 * (1 - s) ^ 6 + 1728 * (1 - s) ^ 5 + 5712 * (1 - s) ^ 4 +
      9888 * (1 - s) ^ 3 + 14076 * (1 - s) ^ 2 + 15060 * (1 - s) + 3765) := by ring
  have hnonneg : 0 ≤ 50421 - 192 * s * (4 - s) ^ 3 * (2 * (s - 1) ^ 2 + 3) ^ 2 := by
    rw [hid]
    exact mul_nonneg (sq_nonneg _) hq
  nlinarith

private lemma one_haar_max_at_half :
    Real.sqrt (3 * (1 / 2) * (4 - 1 / 2)) * oneHaarF (1 / 2) = 49 * Real.sqrt 21 / 72 := by
  unfold oneHaarF
  have h1 : (3 : ℝ) * (1 / 2) * (4 - 1 / 2) = 21 / 4 := by norm_num
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h1, Real.sqrt_div (by norm_num), h4]
  ring

private lemma arcsin_half_eq : Real.arcsin (1 / 2) = Real.pi / 6 := by
  rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

private lemma integral_sqrt_four_sub_sq :
    ∫ q in (1 : ℝ)..2, Real.sqrt (4 - q ^ 2) = 2 * Real.pi / 3 - Real.sqrt 3 / 2 := by
  let F : ℝ → ℝ := fun q => (q / 2) * Real.sqrt (4 - q ^ 2) + 2 * Real.arcsin (q / 2)
  have hcontF : ContinuousOn F (Set.Icc 1 2) := by
    unfold F
    fun_prop
  have hderivF : ∀ q ∈ Set.Ioo (1 : ℝ) 2, HasDerivAt F (Real.sqrt (4 - q ^ 2)) q := by
    intro q hq
    have hpos : 0 < 4 - q ^ 2 := by nlinarith [hq.1, hq.2]
    have hne : 4 - q ^ 2 ≠ 0 := ne_of_gt hpos
    have hsqrt_pos : 0 < Real.sqrt (4 - q ^ 2) := Real.sqrt_pos.mpr hpos
    have hsqrt_ne : Real.sqrt (4 - q ^ 2) ≠ 0 := ne_of_gt hsqrt_pos
    have hd1 : HasDerivAt (fun x : ℝ => 4 - x ^ 2) (-2 * q) q := by
      convert (hasDerivAt_const q (4 : ℝ)).fun_sub (hasDerivAt_pow 2 q) using 1
      ring
    have hd_sq : HasDerivAt (fun x : ℝ => Real.sqrt (4 - x ^ 2)) (-q / Real.sqrt (4 - q ^ 2)) q := by
      have h := (Real.hasDerivAt_sqrt hne).comp q hd1
      dsimp only [Function.comp_def] at h
      convert h using 1
      field_simp [hsqrt_ne]
    have hd_prod : HasDerivAt (fun x : ℝ => (x / 2) * Real.sqrt (4 - x ^ 2))
        ((1 / 2) * Real.sqrt (4 - q ^ 2) + (q / 2) * (-q / Real.sqrt (4 - q ^ 2))) q := by
      have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) q := by
        simpa using (hasDerivAt_id q).div_const 2
      exact h1.fun_mul hd_sq
    have hd_asin : HasDerivAt (fun x : ℝ => 2 * Real.arcsin (x / 2))
        (2 * (1 / Real.sqrt (1 - (q / 2) ^ 2) * (1 / 2))) q := by
      have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) q := by
        simpa using (hasDerivAt_id q).div_const 2
      have h2 := (Real.hasDerivAt_arcsin (by linarith [hq.1]) (by linarith [hq.2])).comp q h1
      dsimp only [Function.comp_def] at h2
      exact h2.const_mul 2
    have hd_sum := hd_prod.fun_add hd_asin
    convert hd_sum using 1
    have hsq_half : Real.sqrt (1 - (q / 2) ^ 2) = Real.sqrt (4 - q ^ 2) / 2 := by
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [show 1 - (q / 2) ^ 2 = (4 - q ^ 2) / 4 by ring, Real.sqrt_div (le_of_lt hpos), h4]
    rw [hsq_half]
    have hsq2 : Real.sqrt (4 - q ^ 2) ^ 2 = 4 - q ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    field_simp [hsqrt_ne]
    linarith [hsq2]
  have hint : IntervalIntegrable (fun q : ℝ => Real.sqrt (4 - q ^ 2)) MeasureTheory.volume 1 2 :=
    (by fun_prop : Continuous (fun q : ℝ => Real.sqrt (4 - q ^ 2))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcontF hderivF hint]
  dsimp only [F]
  have h2 : (4 : ℝ) - 2 ^ 2 = 0 := by norm_num
  have h1 : (4 : ℝ) - 1 ^ 2 = 3 := by norm_num
  have ha2 : (2 : ℝ) / 2 = 1 := by norm_num
  rw [h2, h1, ha2, Real.sqrt_zero, Real.arcsin_one, arcsin_half_eq]
  ring

private lemma integral_q_sqrt_four_sub_sq :
    ∫ q in (1 : ℝ)..2, q * Real.sqrt (4 - q ^ 2) = Real.sqrt 3 := by
  let F : ℝ → ℝ := fun q => -(1 / 3) * (4 - q ^ 2) * Real.sqrt (4 - q ^ 2)
  have hcontF : ContinuousOn F (Set.Icc 1 2) := by
    unfold F
    fun_prop
  have hderivF : ∀ q ∈ Set.Ioo (1 : ℝ) 2, HasDerivAt F (q * Real.sqrt (4 - q ^ 2)) q := by
    intro q hq
    have hpos : 0 < 4 - q ^ 2 := by nlinarith [hq.1, hq.2]
    have hne : 4 - q ^ 2 ≠ 0 := ne_of_gt hpos
    have hsqrt_ne : Real.sqrt (4 - q ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    have hd1 : HasDerivAt (fun x : ℝ => 4 - x ^ 2) (-2 * q) q := by
      convert (hasDerivAt_const q (4 : ℝ)).fun_sub (hasDerivAt_pow 2 q) using 1
      ring
    have hd_sq : HasDerivAt (fun x : ℝ => Real.sqrt (4 - x ^ 2)) (-q / Real.sqrt (4 - q ^ 2)) q := by
      have h := (Real.hasDerivAt_sqrt hne).comp q hd1
      dsimp only [Function.comp_def] at h
      convert h using 1
      field_simp [hsqrt_ne]
    have hd := (hd1.const_mul (-(1 / 3 : ℝ))).fun_mul hd_sq
    convert hd using 1
    have hsq2 : Real.sqrt (4 - q ^ 2) ^ 2 = 4 - q ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    field_simp [hsqrt_ne]
    linear_combination q * hsq2
  have hint : IntervalIntegrable (fun q : ℝ => q * Real.sqrt (4 - q ^ 2)) MeasureTheory.volume 1 2 :=
    (by fun_prop : Continuous (fun q : ℝ => q * Real.sqrt (4 - q ^ 2))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcontF hderivF hint]
  dsimp only [F]
  norm_num

private lemma integral_q3_sqrt_four_sub_sq :
    ∫ q in (1 : ℝ)..2, q ^ 3 * Real.sqrt (4 - q ^ 2) = 11 * Real.sqrt 3 / 5 := by
  let F : ℝ → ℝ := fun q =>
    ((1 / 5) * (4 - q ^ 2) ^ 2 - (4 / 3) * (4 - q ^ 2)) * Real.sqrt (4 - q ^ 2)
  have hcontF : ContinuousOn F (Set.Icc 1 2) := by
    unfold F
    fun_prop
  have hderivF : ∀ q ∈ Set.Ioo (1 : ℝ) 2, HasDerivAt F (q ^ 3 * Real.sqrt (4 - q ^ 2)) q := by
    intro q hq
    have hpos : 0 < 4 - q ^ 2 := by nlinarith [hq.1, hq.2]
    have hne : 4 - q ^ 2 ≠ 0 := ne_of_gt hpos
    have hsqrt_ne : Real.sqrt (4 - q ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    have hd1 : HasDerivAt (fun x : ℝ => 4 - x ^ 2) (-2 * q) q := by
      convert (hasDerivAt_const q (4 : ℝ)).fun_sub (hasDerivAt_pow 2 q) using 1
      ring
    have hd_sq : HasDerivAt (fun x : ℝ => Real.sqrt (4 - x ^ 2)) (-q / Real.sqrt (4 - q ^ 2)) q := by
      have h := (Real.hasDerivAt_sqrt hne).comp q hd1
      dsimp only [Function.comp_def] at h
      convert h using 1
      field_simp [hsqrt_ne]
    have hd_p : HasDerivAt (fun x : ℝ => (1 / 5) * (4 - x ^ 2) ^ 2 - (4 / 3) * (4 - x ^ 2))
        ((1 / 5) * (2 * (4 - q ^ 2) * (-2 * q)) - (4 / 3) * (-2 * q)) q := by
      have h2 := ((hasDerivAt_pow 2 (4 - q ^ 2)).comp q hd1).const_mul (1 / 5 : ℝ)
      dsimp only [Function.comp_def] at h2
      have h3 := hd1.const_mul (4 / 3 : ℝ)
      convert h2.fun_sub h3 using 1
      ring
    have hd := hd_p.fun_mul hd_sq
    convert hd using 1
    have hsq2 : Real.sqrt (4 - q ^ 2) ^ 2 = 4 - q ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    field_simp [hsqrt_ne]
    ring_nf
    rw [hsq2]
    ring
  have hint : IntervalIntegrable (fun q : ℝ => q ^ 3 * Real.sqrt (4 - q ^ 2)) MeasureTheory.volume 1 2 :=
    (by fun_prop : Continuous (fun q : ℝ => q ^ 3 * Real.sqrt (4 - q ^ 2))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcontF hderivF hint]
  dsimp only [F]
  have h2 : (4 : ℝ) - 2 ^ 2 = 0 := by norm_num
  have h1 : (4 : ℝ) - 1 ^ 2 = 3 := by norm_num
  rw [h2, h1, Real.sqrt_zero]
  ring

private lemma one_haar_integral_I :
    ∫ q in (1 : ℝ)..2, (Real.sqrt (3 * (4 - q ^ 2)) - 2 + q) * oneHaarF (2 - q) =
      20 * Real.pi * Real.sqrt 3 / 27 - 82 / 45 := by
  have hrew : ∀ q ∈ Set.uIcc (1 : ℝ) 2,
      (Real.sqrt (3 * (4 - q ^ 2)) - 2 + q) * oneHaarF (2 - q) =
      (10 * Real.sqrt 3 / 9) * Real.sqrt (4 - q ^ 2) +
      (-Real.sqrt 3 / 3) * (q * Real.sqrt (4 - q ^ 2)) +
      (2 * Real.sqrt 3 / 9) * (q ^ 3 * Real.sqrt (4 - q ^ 2)) +
      (2 * q ^ 4 - 4 * q ^ 3 - 3 * q ^ 2 + 16 * q - 20) / 9 := by
    intro q _
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    unfold oneHaarF
    ring
  rw [intervalIntegral.integral_congr hrew]
  have hc1 : IntervalIntegrable (fun q : ℝ => (10 * Real.sqrt 3 / 9) * Real.sqrt (4 - q ^ 2)) MeasureTheory.volume 1 2 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hc2 : IntervalIntegrable (fun q : ℝ => (-Real.sqrt 3 / 3) * (q * Real.sqrt (4 - q ^ 2))) MeasureTheory.volume 1 2 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hc3 : IntervalIntegrable (fun q : ℝ => (2 * Real.sqrt 3 / 9) * (q ^ 3 * Real.sqrt (4 - q ^ 2))) MeasureTheory.volume 1 2 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hc4 : IntervalIntegrable (fun q : ℝ => (2 * q ^ 4 - 4 * q ^ 3 - 3 * q ^ 2 + 16 * q - 20) / 9) MeasureTheory.volume 1 2 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ((hc1.add hc2).add hc3) hc4,
    intervalIntegral.integral_add (hc1.add hc2) hc3,
    intervalIntegral.integral_add hc1 hc2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_sqrt_four_sub_sq, integral_q_sqrt_four_sub_sq, integral_q3_sqrt_four_sub_sq]
  have hpoly : ∫ q in (1 : ℝ)..2, (2 * q ^ 4 - 4 * q ^ 3 - 3 * q ^ 2 + 16 * q - 20) / 9 = -28 / 45 := by
    let P : ℝ → ℝ := fun q => (2 * q ^ 5 / 5 - q ^ 4 - q ^ 3 + 8 * q ^ 2 - 20 * q) / 9
    have hd : ∀ q ∈ Set.uIcc (1 : ℝ) 2,
        HasDerivAt P ((2 * q ^ 4 - 4 * q ^ 3 - 3 * q ^ 2 + 16 * q - 20) / 9) q := by
      intro q _
      have h1 : HasDerivAt (fun x : ℝ => 2 * x ^ 5 / 5 - x ^ 4 - x ^ 3 + 8 * x ^ 2 - 20 * x)
          (2 * (5 * q ^ 4) / 5 - 4 * q ^ 3 - 3 * q ^ 2 + 8 * (2 * q) - 20 * 1) q := by
        convert ((((((hasDerivAt_pow 5 q).const_mul 2).div_const 5).fun_sub (hasDerivAt_pow 4 q)).fun_sub
          (hasDerivAt_pow 3 q)).fun_add ((hasDerivAt_pow 2 q).const_mul 8)).fun_sub
          ((hasDerivAt_id' q).const_mul 20) using 1
        ring
      convert h1.div_const 9 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc4]
    dsimp only [P]
    norm_num
  rw [hpoly]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

private lemma one_haar_integral_J :
    ∫ q in (1 : ℝ)..2, (4 - q - Real.sqrt (3 * (4 - q ^ 2))) * oneHaarF (2 + q) =
      188 / 45 - 20 * Real.pi * Real.sqrt 3 / 27 := by
  have hrew : ∀ q ∈ Set.uIcc (1 : ℝ) 2,
      (4 - q - Real.sqrt (3 * (4 - q ^ 2))) * oneHaarF (2 + q) =
      (-10 * Real.sqrt 3 / 9) * Real.sqrt (4 - q ^ 2) +
      (-Real.sqrt 3 / 3) * (q * Real.sqrt (4 - q ^ 2)) +
      (2 * Real.sqrt 3 / 9) * (q ^ 3 * Real.sqrt (4 - q ^ 2)) +
      (2 * q ^ 4 - 8 * q ^ 3 - 3 * q ^ 2 + 2 * q + 40) / 9 := by
    intro q _
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    unfold oneHaarF
    ring
  rw [intervalIntegral.integral_congr hrew]
  have hc1 : IntervalIntegrable (fun q : ℝ => (-10 * Real.sqrt 3 / 9) * Real.sqrt (4 - q ^ 2)) MeasureTheory.volume 1 2 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hc2 : IntervalIntegrable (fun q : ℝ => (-Real.sqrt 3 / 3) * (q * Real.sqrt (4 - q ^ 2))) MeasureTheory.volume 1 2 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hc3 : IntervalIntegrable (fun q : ℝ => (2 * Real.sqrt 3 / 9) * (q ^ 3 * Real.sqrt (4 - q ^ 2))) MeasureTheory.volume 1 2 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hc4 : IntervalIntegrable (fun q : ℝ => (2 * q ^ 4 - 8 * q ^ 3 - 3 * q ^ 2 + 2 * q + 40) / 9) MeasureTheory.volume 1 2 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ((hc1.add hc2).add hc3) hc4,
    intervalIntegral.integral_add (hc1.add hc2) hc3,
    intervalIntegral.integral_add hc1 hc2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_sqrt_four_sub_sq, integral_q_sqrt_four_sub_sq, integral_q3_sqrt_four_sub_sq]
  have hpoly : ∫ q in (1 : ℝ)..2, (2 * q ^ 4 - 8 * q ^ 3 - 3 * q ^ 2 + 2 * q + 40) / 9 = 92 / 45 := by
    let P : ℝ → ℝ := fun q => (2 * q ^ 5 / 5 - 2 * q ^ 4 - q ^ 3 + q ^ 2 + 40 * q) / 9
    have hd : ∀ q ∈ Set.uIcc (1 : ℝ) 2,
        HasDerivAt P ((2 * q ^ 4 - 8 * q ^ 3 - 3 * q ^ 2 + 2 * q + 40) / 9) q := by
      intro q _
      have h1 : HasDerivAt (fun x : ℝ => 2 * x ^ 5 / 5 - 2 * x ^ 4 - x ^ 3 + x ^ 2 + 40 * x)
          (2 * (5 * q ^ 4) / 5 - 2 * (4 * q ^ 3) - 3 * q ^ 2 + 2 * q + 40 * 1) q := by
        convert ((((((hasDerivAt_pow 5 q).const_mul 2).div_const 5).fun_sub
          ((hasDerivAt_pow 4 q).const_mul 2)).fun_sub (hasDerivAt_pow 3 q)).fun_add
          (hasDerivAt_pow 2 q)).fun_add ((hasDerivAt_id' q).const_mul 40) using 1
        ring
      convert h1.div_const 9 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc4]
    dsimp only [P]
    norm_num
  rw [hpoly]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

private lemma one_haar_strict_bound :
    (188 / 1000 : ℝ) < (5 / 3 - 88 * Real.sqrt 3 / (45 * Real.pi)) * 72 / (49 * Real.sqrt 21) := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hs3 : Real.sqrt 3 < 1.7321 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hs21 : Real.sqrt 21 < 4.5826 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hs21_pos : 0 < Real.sqrt 21 := Real.sqrt_pos.mpr (by norm_num)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hfrac : 88 * Real.sqrt 3 / (45 * Real.pi) < 88 * 1.7321 / (45 * 3.1415) := by
    have h1 : 88 * Real.sqrt 3 < 88 * 1.7321 := by linarith
    have h2 : 45 * 3.1415 < 45 * Real.pi := by linarith
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.sqrt_nonneg 3]
  have hnum : (5 / 3 : ℝ) - 88 * 1.7321 / (45 * 3.1415) < 5 / 3 - 88 * Real.sqrt 3 / (45 * Real.pi) := by
    linarith
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

/-- Target 09 (Proposition 9.1 & §9.2): Exact quartic cubic-fibre moment polynomial
`P(x) = -x(x - 5)²(x + 4)` satisfying `P(x) ≤ 108` on `[-1, ∞)` (attained at `-1`),
`P(x) + P(y) = s(s - 1)²(s - 10) ≤ 0` along every distinct cubic-fibre pair, and forcing lower
inert agreement density `≥ 1/6` (`≥ 4/9` overall) for moments `(0, 1, 1, 3)`; together with the
exact two-Haar optimum `√3 / π - 1/3` and the one-Haar polynomial `P_0`, maximum `49√21 / 72`,
closed-form integrals `I, J`, and strict bound `> 0.188`. -/
theorem t09_cubic_fibre_quartic_barrier_and_haar_integrals :
    ((∀ x : ℝ, -1 ≤ x → quarticMomentP x ≤ 108) ∧
      quarticMomentP (-1) = 108 ∧
      quarticMomentP 2 + quarticMomentP 2 = -216 ∧
      (∀ x y : ℝ, x ≠ y → (x - 1) ^ 3 - 3 * (x - 1) = (y - 1) ^ 3 - 3 * (y - 1) →
        let s := x + y
        x * y = s ^ 2 - 3 * s ∧ 0 ≤ s ∧ s ≤ 4 ∧
        quarticMomentP x + quarticMomentP y = s * (s - 1) ^ 2 * (s - 10) ∧
        quarticMomentP x + quarticMomentP y ≤ 0) ∧
      (∀ (ι : Type) (s : Finset ι) (w x y : ι → ℝ) (m : ι → Prop) [DecidablePred m],
        (∀ i ∈ s, 0 ≤ w i) →
        (∀ i ∈ s, -1 ≤ x i ∧ -1 ≤ y i) →
        (∀ i ∈ s, ¬ m i → quarticMomentP (x i) + quarticMomentP (y i) ≤ 0) →
        (∑ i ∈ s, w i = 1) →
        (∑ i ∈ s, w i * x i = 0 ∧ ∑ i ∈ s, w i * x i ^ 2 = 1 ∧
          ∑ i ∈ s, w i * x i ^ 3 = 1 ∧ ∑ i ∈ s, w i * x i ^ 4 = 3) →
        (∑ i ∈ s, w i * y i = 0 ∧ ∑ i ∈ s, w i * y i ^ 2 = 1 ∧
          ∑ i ∈ s, w i * y i ^ 3 = 1 ∧ ∑ i ∈ s, w i * y i ^ 4 = 3) →
        (1 / 6 : ℝ) ≤ ∑ i ∈ s.filter m, w i)) ∧
    ((3 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 3), (-(1 - Real.cos φ - Real.sqrt 3 * Real.sin φ) / 3) =
      Real.sqrt 3 / Real.pi - 1 / 3) ∧
    ((∀ x y : ℝ, x < y → (x - 1) ^ 3 - 3 * (x - 1) = (y - 1) ^ 3 - 3 * (y - 1) →
      oneHaarP0 x - oneHaarP0 y = (y - x) * oneHaarF (x + y) ∧
      y - x = Real.sqrt (3 * (x + y) * (4 - (x + y)))) ∧
      (∀ s : ℝ, 0 ≤ s → s ≤ 1 → Real.sqrt (3 * s * (4 - s)) * oneHaarF s ≤ 49 * Real.sqrt 21 / 72) ∧
      Real.sqrt (3 * (1 / 2) * (4 - 1 / 2)) * oneHaarF (1 / 2) = 49 * Real.sqrt 21 / 72 ∧
      (∫ q in (1 : ℝ)..2, (Real.sqrt (3 * (4 - q ^ 2)) - 2 + q) * oneHaarF (2 - q) =
        20 * Real.pi * Real.sqrt 3 / 27 - 82 / 45) ∧
      (∫ q in (1 : ℝ)..2, (4 - q - Real.sqrt (3 * (4 - q ^ 2))) * oneHaarF (2 + q) =
        188 / 45 - 20 * Real.pi * Real.sqrt 3 / 27) ∧
      (188 / 1000 : ℝ) < (5 / 3 - 88 * Real.sqrt 3 / (45 * Real.pi)) * 72 / (49 * Real.sqrt 21)) := by
  exact ⟨⟨quartic_moment_le_108, by norm_num [quarticMomentP], by norm_num [quarticMomentP],
      quartic_cubic_fibre, quartic_moment_density_bound⟩,
    two_haar_integral,
    ⟨one_haar_diff_identity, one_haar_max_bound, one_haar_max_at_half,
      one_haar_integral_I, one_haar_integral_J, one_haar_strict_bound⟩⟩

end ArtinHolomorphy
