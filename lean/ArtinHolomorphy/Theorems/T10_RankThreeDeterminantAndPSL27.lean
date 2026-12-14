-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ArtinHolomorphy.Core.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

@[expose] public section

namespace ArtinHolomorphy

open scoped BigOperators Matrix

private lemma norm_sq_eq_mul_star (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * star z := by
  rw [RCLike.star_def, Complex.mul_conj']

private lemma star_eq_inv_of_norm_one {u : ℂ} (hu : ‖u‖ = 1) : star u = u⁻¹ := by
  have h1 : u * star u = 1 := by
    rw [← norm_sq_eq_mul_star, hu]
    norm_num
  exact eq_inv_of_mul_eq_one_right h1

private lemma ne_zero_of_norm_one {u : ℂ} (hu : ‖u‖ = 1) : u ≠ 0 := by
  intro h
  rw [h, norm_zero] at hu
  norm_num at hu

private lemma omega3_re_val : omega3.re = -1 / 2 := by
  unfold omega3
  rw [show (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  rw [Complex.exp_ofReal_mul_I_re,
    show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

private lemma omega3_im_val : omega3.im = Real.sqrt 3 / 2 := by
  unfold omega3
  rw [show (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  rw [Complex.exp_ofReal_mul_I_im,
    show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

private lemma omega3_norm_one : ‖omega3‖ = 1 := by
  unfold omega3
  rw [show (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma omega3_cube : omega3 ^ 3 = 1 := by
  unfold omega3
  rw [← Complex.exp_nat_mul]
  have h : (3 : ℕ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma omega3_star : star omega3 = omega3 ^ 2 := by
  rw [star_eq_inv_of_norm_one omega3_norm_one]
  exact (eq_inv_of_mul_eq_one_right (by rw [← pow_succ' omega3 2, omega3_cube])).symm

private lemma rank3_newton_and_det (a b c : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    let t := a + b + c
    let d := a * b * c
    let T := ‖t‖ ^ 2
    let x := T - 1
    let z := (a ^ 3 + b ^ 3 + c ^ 3) / d
    z = t ^ 3 / d - 3 * (x : ℂ) ∧
    (x ^ 2 - ‖t ^ 2 - 2 * d * star t‖ ^ 2 + 1) / 2 = 2 * z.re + 3 * x - 2 ∧
    (∀ (ξ : ℂ), ξ ^ 2 + ξ + 1 = 0 →
      z.re + (ξ * z).re ≤ ‖t‖ ^ 3 - 3 * x / 2) := by
  intro t d T x z
  have ha0 : a ≠ 0 := ne_zero_of_norm_one ha
  have hb0 : b ≠ 0 := ne_zero_of_norm_one hb
  have hc0 : c ≠ 0 := ne_zero_of_norm_one hc
  have hd0 : d ≠ 0 := mul_ne_zero (mul_ne_zero ha0 hb0) hc0
  have hd1 : ‖d‖ = 1 := by simp [d, ha, hb, hc]
  have hsa : star a = a⁻¹ := star_eq_inv_of_norm_one ha
  have hsb : star b = b⁻¹ := star_eq_inv_of_norm_one hb
  have hsc : star c = c⁻¹ := star_eq_inv_of_norm_one hc
  have hst : star t = a⁻¹ + b⁻¹ + c⁻¹ := by
    simp only [t, star_add, hsa, hsb, hsc]
  have hTC : (T : ℂ) = t * star t := by
    dsimp only [T]
    rw [Complex.ofReal_pow, norm_sq_eq_mul_star]
  have hxC : (x : ℂ) = (a + b + c) * (a⁻¹ + b⁻¹ + c⁻¹) - 1 := by
    dsimp only [x]
    push_cast
    rw [hTC, hst]
  have hz_eq : z = t ^ 3 / d - 3 * (x : ℂ) := by
    rw [hxC]
    dsimp only [z, t, d]
    field_simp [ha0, hb0, hc0]
    ring
  have hquad_eq : t ^ 2 - 2 * d * star t = a ^ 2 + b ^ 2 + c ^ 2 := by
    rw [hst]
    dsimp only [t, d]
    field_simp [ha0, hb0, hc0]
    ring
  have hstar_q : star (a ^ 2 + b ^ 2 + c ^ 2) = a⁻¹ ^ 2 + b⁻¹ ^ 2 + c⁻¹ ^ 2 := by
    simp only [star_add, star_pow, hsa, hsb, hsc]
  have hstar_z : star z = (a⁻¹ ^ 3 + b⁻¹ ^ 3 + c⁻¹ ^ 3) * d := by
    dsimp only [z]
    rw [star_div₀, star_add, star_add, star_pow, star_pow, star_pow, hsa, hsb, hsc,
      star_eq_inv_of_norm_one hd1, div_inv_eq_mul]
  have hex_sq : (x ^ 2 - ‖t ^ 2 - 2 * d * star t‖ ^ 2 + 1) / 2 = 2 * z.re + 3 * x - 2 := by
    apply Complex.ofReal_injective
    have h2re' : (2 : ℂ) * (z.re : ℂ) = z + star z := by
      rw [RCLike.star_def, Complex.add_conj]
      push_cast; ring
    have hqnorm : (‖t ^ 2 - 2 * d * star t‖ : ℂ) ^ 2 =
        (a ^ 2 + b ^ 2 + c ^ 2) * (a⁻¹ ^ 2 + b⁻¹ ^ 2 + c⁻¹ ^ 2) := by
      rw [norm_sq_eq_mul_star, hquad_eq, hstar_q]
    push_cast
    rw [h2re', hstar_z, hqnorm, hxC]
    dsimp only [z, d]
    field_simp [ha0, hb0, hc0]
    ring
  refine ⟨hz_eq, hex_sq, ?_⟩
  intro ξ hξ
  have hre : ξ.re = -1 / 2 := by
    have him : (ξ ^ 2 + ξ + 1).im = 0 := by rw [hξ]; simp
    have hre0 : (ξ ^ 2 + ξ + 1).re = 0 := by rw [hξ]; simp
    simp only [sq, Complex.add_im, Complex.mul_im, Complex.one_im, add_zero] at him
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re] at hre0
    have hfac : ξ.im * (2 * ξ.re + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with him0 | h2re
    · exfalso
      nlinarith [sq_nonneg (ξ.re + 1 / 2)]
    · linarith
  have h1ξ_norm : ‖1 + ξ‖ = 1 := by
    have hre0 : (ξ ^ 2 + ξ + 1).re = 0 := by rw [hξ]; simp
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re] at hre0
    have him2 : ξ.im ^ 2 = 3 / 4 := by nlinarith [hre]
    have hns : ‖1 + ξ‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
      nlinarith [hre, him2]
    nlinarith [norm_nonneg (1 + ξ)]
  have hsum_re : z.re + (ξ * z).re = ((1 + ξ) * (t ^ 3 / d)).re - 3 * x / 2 := by
    have h1 : z.re + (ξ * z).re = ((1 + ξ) * z).re := by
      rw [add_mul, one_mul, Complex.add_re]
    have h2 : ((1 + ξ) * (3 * (x : ℂ))).re = 3 * x / 2 := by
      rw [show (3 : ℂ) * (x : ℂ) = ((3 * x : ℝ) : ℂ) by push_cast; ring]
      simp [hre]
      ring
    rw [h1, hz_eq, mul_sub, Complex.sub_re, h2]
  rw [hsum_re]
  have hle : ((1 + ξ) * (t ^ 3 / d)).re ≤ ‖(1 + ξ) * (t ^ 3 / d)‖ := Complex.re_le_norm _
  have hnorm_val : ‖(1 + ξ) * (t ^ 3 / d)‖ = ‖t‖ ^ 3 := by
    rw [norm_mul, h1ξ_norm, one_mul, norm_div, norm_pow, hd1, div_one]
  linarith

private lemma rank3_quadratic_identities (a b c : ℂ) (ha : ‖a‖ = 1) (hbc : ‖b + c‖ ^ 2 ≤ 4) :
    let t := a + b + c
    let t' := a - b - c
    let x := ‖t‖ ^ 2 - 1
    let y := ‖t'‖ ^ 2 - 1
    x + y = 2 * ‖b + c‖ ^ 2 ∧
    x ^ 2 + y ^ 2 ≤ 2 * (‖b + c‖ ^ 2) ^ 2 + 8 * ‖b + c‖ ^ 2 ∧
    x ^ 2 + y ^ 2 - 8 * (x + y) ≤ 0 := by
  intro t t' x y
  set w : ℂ := b + c
  have ht : t = a + w := by dsimp only [t, w]; ring
  have ht' : t' = a - w := by dsimp only [t', w]; ring
  have hx : x = ‖w‖ ^ 2 + 2 * (a * star w).re := by
    apply Complex.ofReal_injective
    have h1 : (‖a + w‖ : ℂ) ^ 2 = (a + w) * star (a + w) := norm_sq_eq_mul_star _
    have h2 : (‖a‖ : ℂ) ^ 2 = a * star a := norm_sq_eq_mul_star _
    have h3 : (‖w‖ : ℂ) ^ 2 = w * star w := norm_sq_eq_mul_star _
    have h4 : (2 : ℂ) * ((a * star w).re : ℂ) = a * star w + star (a * star w) := by
      rw [RCLike.star_def, Complex.add_conj]; push_cast; ring
    dsimp only [x]
    rw [ht]
    push_cast
    rw [h4, h1, h3, star_add, star_mul', star_star]
    rw [ha] at h2
    have h2' : a * star a = 1 := by simpa using h2.symm
    linear_combination h2'
  have hy : y = ‖w‖ ^ 2 - 2 * (a * star w).re := by
    apply Complex.ofReal_injective
    have h1 : (‖a - w‖ : ℂ) ^ 2 = (a - w) * star (a - w) := norm_sq_eq_mul_star _
    have h2 : (‖a‖ : ℂ) ^ 2 = a * star a := norm_sq_eq_mul_star _
    have h3 : (‖w‖ : ℂ) ^ 2 = w * star w := norm_sq_eq_mul_star _
    have h4 : (2 : ℂ) * ((a * star w).re : ℂ) = a * star w + star (a * star w) := by
      rw [RCLike.star_def, Complex.add_conj]; push_cast; ring
    dsimp only [y]
    rw [ht']
    push_cast
    rw [h4, h1, h3, star_sub, star_mul', star_star]
    rw [ha] at h2
    have h2' : a * star a = 1 := by simpa using h2.symm
    linear_combination h2'
  have hsum : x + y = 2 * ‖w‖ ^ 2 := by linarith
  have hre_le : ((a * star w).re) ^ 2 ≤ ‖w‖ ^ 2 := by
    have h1 : |(a * star w).re| ≤ ‖a * star w‖ := Complex.abs_re_le_norm _
    have h2 : ‖a * star w‖ = ‖w‖ := by rw [norm_mul, ha, one_mul, norm_star]
    rw [h2] at h1
    calc ((a * star w).re) ^ 2 = |(a * star w).re| ^ 2 := (sq_abs _).symm
      _ ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hsq : x ^ 2 + y ^ 2 ≤ 2 * (‖w‖ ^ 2) ^ 2 + 8 * ‖w‖ ^ 2 := by
    have hid : x ^ 2 + y ^ 2 = 2 * (‖w‖ ^ 2) ^ 2 + 8 * ((a * star w).re) ^ 2 := by
      rw [hx, hy]; ring
    linarith
  have hneg : x ^ 2 + y ^ 2 - 8 * (x + y) ≤ 0 := by
    nlinarith [sq_nonneg ‖w‖]
  exact ⟨hsum, hsq, hneg⟩

private lemma rank3_cubic_g_le (t d : ℂ) (hd : ‖d‖ = 1) : rank3CubicG t d ≤ 27 / 16 := by
  unfold rank3CubicG
  have hre : (t ^ 3 / d).re ≤ ‖t‖ ^ 3 := by
    calc (t ^ 3 / d).re ≤ ‖t ^ 3 / d‖ := Complex.re_le_norm _
      _ = ‖t‖ ^ 3 := by rw [norm_div, norm_pow, hd, div_one]
  nlinarith [sq_nonneg (‖t‖ - 3 / 2), sq_nonneg (‖t‖ + 1 / 2),
    mul_nonneg (sq_nonneg (‖t‖ - 3 / 2)) (add_nonneg (sq_nonneg (‖t‖ + 1 / 2)) (by norm_num : (0 : ℝ) ≤ 1 / 2))]

private lemma rank3_cubic_g_sum (a b c : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    let t := a + b + c
    let t' := a + omega3 * b + omega3 ^ 2 * c
    let d := a * b * c
    rank3CubicG t d + rank3CubicG t' d = -((‖t‖ ^ 2 - ‖t'‖ ^ 2) ^ 2) / 3 := by
  intro t t' d
  have ha0 : a ≠ 0 := ne_zero_of_norm_one ha
  have hb0 : b ≠ 0 := ne_zero_of_norm_one hb
  have hc0 : c ≠ 0 := ne_zero_of_norm_one hc
  have hωb : ‖omega3 * b‖ = 1 := by rw [norm_mul, omega3_norm_one, hb, mul_one]
  have hω2c : ‖omega3 ^ 2 * c‖ = 1 := by rw [norm_mul, norm_pow, omega3_norm_one, hc]; norm_num
  have hnew1 := (rank3_newton_and_det a b c ha hb hc).1
  have hnew2 := (rank3_newton_and_det a (omega3 * b) (omega3 ^ 2 * c) ha hωb hω2c).1
  have hd' : a * (omega3 * b) * (omega3 ^ 2 * c) = d := by
    dsimp only [d]
    calc a * (omega3 * b) * (omega3 ^ 2 * c) = omega3 ^ 3 * (a * b * c) := by ring
      _ = a * b * c := by rw [omega3_cube, one_mul]
  have hcub' : a ^ 3 + (omega3 * b) ^ 3 + (omega3 ^ 2 * c) ^ 3 = a ^ 3 + b ^ 3 + c ^ 3 := by
    have hω6 : (omega3 ^ 2) ^ 3 = 1 := by
      rw [← pow_mul, show (2 : ℕ) * 3 = 3 * 2 by norm_num, pow_mul, omega3_cube, one_pow]
    rw [mul_pow, mul_pow, omega3_cube, hω6, one_mul, one_mul]
  set z : ℂ := (a ^ 3 + b ^ 3 + c ^ 3) / d
  have ht3 : (t ^ 3 / d).re = z.re + 3 * (‖t‖ ^ 2 - 1) := by
    have h : t ^ 3 / d = z + ((3 * (‖t‖ ^ 2 - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
      linear_combination -hnew1
    rw [h, Complex.add_re, Complex.ofReal_re]
  have ht'3 : (t' ^ 3 / d).re = z.re + 3 * (‖t'‖ ^ 2 - 1) := by
    rw [hd', hcub'] at hnew2
    have h : t' ^ 3 / d = z + ((3 * (‖t'‖ ^ 2 - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
      linear_combination -hnew2
    rw [h, Complex.add_re, Complex.ofReal_re]
  set h : ℂ := a / b + b / c + c / a
  have hsh : star h = b / a + c / b + a / c := by
    simp only [h, star_add, star_div₀, star_eq_inv_of_norm_one ha, star_eq_inv_of_norm_one hb,
      star_eq_inv_of_norm_one hc]
    field_simp [ha0, hb0, hc0]
  have hT_eq : ‖t‖ ^ 2 = 3 + 2 * h.re := by
    apply Complex.ofReal_injective
    have h1 : (‖t‖ : ℂ) ^ 2 = t * star t := norm_sq_eq_mul_star t
    have h2 : (2 : ℂ) * (h.re : ℂ) = h + star h := by
      rw [RCLike.star_def, Complex.add_conj]; push_cast; ring
    push_cast
    rw [h1, h2, hsh]
    simp only [t, h, star_add, star_eq_inv_of_norm_one ha, star_eq_inv_of_norm_one hb,
      star_eq_inv_of_norm_one hc]
    field_simp [ha0, hb0, hc0]
    ring
  have hU_eq : ‖t'‖ ^ 2 = 3 + 2 * (omega3 ^ 2 * h).re := by
    apply Complex.ofReal_injective
    have h1 : (‖t'‖ : ℂ) ^ 2 = t' * star t' := norm_sq_eq_mul_star t'
    have h2 : (2 : ℂ) * ((omega3 ^ 2 * h).re : ℂ) = omega3 ^ 2 * h + star (omega3 ^ 2 * h) := by
      rw [RCLike.star_def, Complex.add_conj]; push_cast; ring
    push_cast
    rw [h1, h2]
    have hsω2 : star (omega3 ^ 2) = omega3 := by
      rw [star_pow, omega3_star, ← pow_mul]
      calc omega3 ^ 4 = omega3 ^ 3 * omega3 := by rw [← pow_succ]
        _ = omega3 := by rw [omega3_cube, one_mul]
    rw [star_mul', hsh, hsω2]
    simp only [t', h, star_add, star_mul', star_eq_inv_of_norm_one ha, star_eq_inv_of_norm_one hb,
      star_eq_inv_of_norm_one hc, omega3_star, hsω2]
    have hω3 : omega3 ^ 3 = 1 := omega3_cube
    have hω4 : omega3 ^ 4 = omega3 := by rw [pow_succ, hω3, one_mul]
    field_simp [ha0, hb0, hc0]
    ring_nf
    rw [hω4, hω3]
    ring
  have hnorm_h : ‖h‖ ^ 2 = 3 + 2 * z.re := by
    apply Complex.ofReal_injective
    have h1 : (‖h‖ : ℂ) ^ 2 = h * star h := norm_sq_eq_mul_star h
    have h2 : (2 : ℂ) * (z.re : ℂ) = z + star z := by
      rw [RCLike.star_def, Complex.add_conj]; push_cast; ring
    have hd1 : ‖d‖ = 1 := by simp [d, ha, hb, hc]
    have hsz : star z = (a⁻¹ ^ 3 + b⁻¹ ^ 3 + c⁻¹ ^ 3) * d := by
      dsimp only [z]
      rw [star_div₀, star_add, star_add, star_pow, star_pow, star_pow,
        star_eq_inv_of_norm_one ha, star_eq_inv_of_norm_one hb, star_eq_inv_of_norm_one hc,
        star_eq_inv_of_norm_one hd1, div_inv_eq_mul]
    push_cast
    rw [h1, h2, hsh, hsz]
    dsimp only [h, z, d]
    field_simp [ha0, hb0, hc0]
    ring
  have hω2_re : (omega3 ^ 2).re = -1 / 2 := by
    rw [sq, Complex.mul_re, omega3_re_val, omega3_im_val]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hω2_im : (omega3 ^ 2).im = -Real.sqrt 3 / 2 := by
    rw [sq, Complex.mul_im, omega3_re_val, omega3_im_val]
    ring
  have hω2h : (omega3 ^ 2 * h).re = -h.re / 2 + Real.sqrt 3 * h.im / 2 := by
    rw [Complex.mul_re, hω2_re, hω2_im]
    ring
  have hns_h : ‖h‖ ^ 2 = h.re ^ 2 + h.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  unfold rank3CubicG
  rw [ht3, ht'3, hT_eq, hU_eq, hω2h]
  nlinarith [hnorm_h, hns_h, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

private lemma zeta7_props :
    zeta7 ^ 7 = 1 ∧ 1 + zeta7 + zeta7 ^ 2 + zeta7 ^ 3 + zeta7 ^ 4 + zeta7 ^ 5 + zeta7 ^ 6 = 0 ∧
    ‖zeta7‖ = 1 := by
  have hnorm : ‖zeta7‖ = 1 := by
    unfold zeta7
    rw [show (2 * Real.pi * Complex.I / 7 : ℂ) = ((2 * Real.pi / 7 : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hpow7 : zeta7 ^ 7 = 1 := by
    unfold zeta7
    rw [← Complex.exp_nat_mul]
    have h : (7 : ℕ) * (2 * Real.pi * Complex.I / 7) = 2 * Real.pi * Complex.I := by push_cast; ring
    rw [h, Complex.exp_two_pi_mul_I]
  have hne1 : zeta7 ≠ 1 := by
    intro h1
    have him : zeta7.im = 0 := by rw [h1]; simp
    have him2 : zeta7.im = Real.sin (2 * Real.pi / 7) := by
      unfold zeta7
      rw [show (2 * Real.pi * Complex.I / 7 : ℂ) = ((2 * Real.pi / 7 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I_im]
    have hpos : 0 < Real.sin (2 * Real.pi / 7) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith
  have hfac : (zeta7 - 1) * (1 + zeta7 + zeta7 ^ 2 + zeta7 ^ 3 + zeta7 ^ 4 + zeta7 ^ 5 + zeta7 ^ 6) = 0 := by
    linear_combination hpow7
  exact ⟨hpow7, (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1), hnorm⟩

private lemma psl27_order_seven :
    let a := zeta7
    let t := a + a ^ 2 + a ^ 4
    let v : ℝ := (a ^ 2 + a ^ 5).re
    v ^ 3 + v ^ 2 - 2 * v - 1 = 0 ∧
    psl27PolyQ (2 * a - t) - psl27PolyQ t = 68 + 36 * v ∧
    0 < 68 + 36 * v := by
  intro a t v
  obtain ⟨h7, hsum, hnorm⟩ := zeta7_props
  have hsa : star a = a ^ 6 := by
    rw [star_eq_inv_of_norm_one hnorm]
    exact (eq_inv_of_mul_eq_one_right (by rw [← pow_succ' a 6, h7])).symm
  have hpow : ∀ k : ℕ, star (a ^ k) = (a ^ 6) ^ k := fun k => by rw [star_pow, hsa]
  have hreal_pair : ∀ (z : ℂ), star z = z → (z.re : ℂ) = z := by
    intro z hz
    have h1 : z + star z = 2 * (z.re : ℂ) := by
      rw [RCLike.star_def, Complex.add_conj]
      push_cast; ring
    rw [hz] at h1
    linear_combination -h1 / 2
  have h8 : a ^ 8 = a := by rw [show (8 : ℕ) = 7 + 1 by norm_num, pow_add, h7, one_mul, pow_one]
  have h9 : a ^ 9 = a ^ 2 := by rw [show (9 : ℕ) = 7 + 2 by norm_num, pow_add, h7, one_mul]
  have h10 : a ^ 10 = a ^ 3 := by rw [show (10 : ℕ) = 7 + 3 by norm_num, pow_add, h7, one_mul]
  have h12 : a ^ 12 = a ^ 5 := by rw [show (12 : ℕ) = 7 + 5 by norm_num, pow_add, h7, one_mul]
  have h15 : a ^ 15 = a := by
    rw [show (15 : ℕ) = 7 * 2 + 1 by norm_num, pow_add, pow_mul, h7, one_pow, one_mul, pow_one]
  have h24 : a ^ 24 = a ^ 3 := by
    rw [show (24 : ℕ) = 7 * 3 + 3 by norm_num, pow_add, pow_mul, h7, one_pow, one_mul]
  have h30 : a ^ 30 = a ^ 2 := by
    rw [show (30 : ℕ) = 7 * 4 + 2 by norm_num, pow_add, pow_mul, h7, one_pow, one_mul]
  have hvC : (v : ℂ) = a ^ 2 + a ^ 5 := by
    apply hreal_pair
    rw [star_add, hpow 2, hpow 5, ← pow_mul, ← pow_mul, h12, h30, add_comm]
  have hcub : v ^ 3 + v ^ 2 - 2 * v - 1 = 0 := by
    apply Complex.ofReal_injective
    push_cast
    rw [hvC]
    linear_combination hsum + h15 + 3 * h12 + 3 * h9 + h10 + 2 * h7
  have hst : star t = a ^ 6 + a ^ 5 + a ^ 3 := by
    simp only [t, star_add, hsa, hpow 2, hpow 4, ← pow_mul, h12, h24]
  have ht_norm : ‖t‖ ^ 2 = 2 := by
    apply Complex.ofReal_injective
    push_cast
    rw [norm_sq_eq_mul_star, hst]
    dsimp only [t]
    linear_combination hsum + 3 * h7 + h8 + h9 + h10
  have ht_re : t.re = -1 / 2 := by
    apply Complex.ofReal_injective
    have h1 : t + star t = 2 * (t.re : ℂ) := by
      rw [RCLike.star_def, Complex.add_conj]; push_cast; ring
    rw [hst] at h1
    dsimp only [t] at h1
    push_cast
    linear_combination (hsum - h1) / 2
  have hQt : psl27PolyQ t = 2 := by
    unfold psl27PolyQ
    rw [show ‖t‖ ^ 4 = (‖t‖ ^ 2) ^ 2 by ring, ht_norm, ht_re]
    norm_num
  set s : ℂ := 2 * a - t
  have hs_eq : s = a - a ^ 2 - a ^ 4 := by dsimp only [s, t]; ring
  have hss : star s = a ^ 6 - a ^ 5 - a ^ 3 := by
    rw [hs_eq, star_sub, star_sub, hsa, hpow 2, hpow 4, ← pow_mul, ← pow_mul, h12, h24]
  have hs_norm : ‖s‖ ^ 2 = 4 + 2 * v := by
    apply Complex.ofReal_injective
    push_cast
    rw [norm_sq_eq_mul_star, hss, hs_eq, hvC]
    linear_combination -hsum + 3 * h7 - h8 + h9 - h10
  have hs_re : s.re = (3 - 2 * v - 2 * v ^ 2) / 2 := by
    apply Complex.ofReal_injective
    have h1 : (a - a ^ 2 - a ^ 4) + (a ^ 6 - a ^ 5 - a ^ 3) = 2 * (s.re : ℂ) := by
      rw [← hs_eq, ← hss, RCLike.star_def, Complex.add_conj]; push_cast; ring
    push_cast
    rw [hvC]
    linear_combination (-h1 + hsum) / 2 + h10 + 2 * h7
  have hQs : psl27PolyQ s = 70 + 36 * v := by
    unfold psl27PolyQ
    rw [show ‖s‖ ^ 4 = (‖s‖ ^ 2) ^ 2 by ring, hs_norm, hs_re]
    linear_combination 24 * hcub
  have hpos : 0 < 68 + 36 * v := by
    by_contra hle
    push Not at hle
    set y : ℝ := -17 / 9 - v
    have hy : 0 ≤ y := by dsimp only [y]; linarith
    have hneg : -(v ^ 3 + v ^ 2 - 2 * v - 1) =
        y ^ 3 + (14 / 3) * y ^ 2 + (133 / 27) * y + 287 / 729 := by
      dsimp only [y]; ring
    have hgt : 0 < -(v ^ 3 + v ^ 2 - 2 * v - 1) := by
      rw [hneg]; positivity
    linarith [hcub]
  exact ⟨hcub, by linarith [hQs, hQt], hpos⟩

/-- Target 10 (§§9.3, 9.4, 9.5): Rank-3 Newton/exterior-square identity Eq. (9.2) and
wrong-determinant contradiction `2 ≤ √(1 + r) ≤ √3`; rank-3 quadratic (`1/9` inert, `5/9`
overall) and cubic (`g(t, d) ≤ 27/16`, `g(t, d) + g(t', d) = -(T - U)² / 3`, density
`8 δ² c₀ / (81 + 8 δ²)`) identities; and the `PSL₂(7)` (order `168`) complex-three quadratic
test `Q(t)` (`68 + 36 v > 0`, `≥ 83/84` inert / `167/168` overall) and cubic linear-programming
bounds (`≥ 79/252` exact / `101/168` projective inert, `≥ 205/378` exact overall). -/
theorem t10_rank_three_determinant_densities_and_psl2_7 :
    (∀ (a b c : ℂ), ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 →
      let t := a + b + c
      let d := a * b * c
      let T := ‖t‖ ^ 2
      let x := T - 1
      let z := (a ^ 3 + b ^ 3 + c ^ 3) / d
      z = t ^ 3 / d - 3 * (x : ℂ) ∧
      (x ^ 2 - ‖t ^ 2 - 2 * d * star t‖ ^ 2 + 1) / 2 = 2 * z.re + 3 * x - 2 ∧
      (∀ (ξ : ℂ), ξ ^ 2 + ξ + 1 = 0 →
        z.re + (ξ * z).re ≤ ‖t‖ ^ 3 - 3 * x / 2)) ∧
    (∀ (a b c : ℂ), ‖a‖ = 1 → ‖b + c‖ ^ 2 ≤ 4 →
      let t := a + b + c
      let t' := a - b - c
      let x := ‖t‖ ^ 2 - 1
      let y := ‖t'‖ ^ 2 - 1
      x + y = 2 * ‖b + c‖ ^ 2 ∧
      x ^ 2 + y ^ 2 ≤ 2 * (‖b + c‖ ^ 2) ^ 2 + 8 * ‖b + c‖ ^ 2 ∧
      x ^ 2 + y ^ 2 - 8 * (x + y) ≤ 0) ∧
    (∀ (t d : ℂ), ‖d‖ = 1 → rank3CubicG t d ≤ 27 / 16) ∧
    (∀ (a b c : ℂ), ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 →
      let t := a + b + c
      let t' := a + omega3 * b + omega3 ^ 2 * c
      let d := a * b * c
      rank3CubicG t d + rank3CubicG t' d = -((‖t‖ ^ 2 - ‖t'‖ ^ 2) ^ 2) / 3) ∧
    (∑ i : Fin 6, psl27ClassSizes i = 168 ∧
      (psl27PolyQ (2 * 1 - 3) - psl27PolyQ 3 = 0) ∧
      (psl27PolyQ (2 * (-1) - (-1)) - psl27PolyQ (-1) = 0) ∧
      (psl27PolyQ (2 * 1 - 0) - psl27PolyQ 0 = 48) ∧
      (psl27PolyQ (2 * omega3 - 0) - psl27PolyQ 0 = 36) ∧
      (psl27PolyQ (2 * Complex.I - 1) - psl27PolyQ 1 = 16) ∧
      (let a := zeta7
       let t := a + a ^ 2 + a ^ 4
       let v : ℝ := (a ^ 2 + a ^ 5).re
       v ^ 3 + v ^ 2 - 2 * v - 1 = 0 ∧
       psl27PolyQ (2 * a - t) - psl27PolyQ t = 68 + 36 * v ∧
       0 < 68 + 36 * v) ∧
      (∀ (e m : ℝ), 0 ≤ e → 2 * m ≥ 27 + 63 + 27 * e → m ≤ 90 →
        e ≤ 10 / 3 ∧ 56 - e + m ≥ 101 ∧
        (56 - e) / 168 ≥ 79 / 252 ∧
        (1 / 3 : ℝ) + (2 / 3) * (79 / 252) = 205 / 378)) := by
  refine ⟨rank3_newton_and_det, rank3_quadratic_identities, rank3_cubic_g_le, rank3_cubic_g_sum, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, psl27_order_seven, ?_⟩
  · simp [Fin.sum_univ_six, psl27ClassSizes]
  · unfold psl27PolyQ; norm_num
  · unfold psl27PolyQ; norm_num
  · unfold psl27PolyQ; norm_num
  · unfold psl27PolyQ
    have h1 : ‖(2 : ℂ) * omega3 - 0‖ = 2 := by
      rw [sub_zero, norm_mul, omega3_norm_one, mul_one]; norm_num
    have h2 : ((2 : ℂ) * omega3 - 0).re = -1 := by
      simp [omega3_re_val]
      norm_num
    rw [h1, h2]
    norm_num
  · unfold psl27PolyQ
    have h1 : ‖(2 : ℂ) * Complex.I - 1‖ ^ 2 = 5 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      norm_num
    have h2 : ((2 : ℂ) * Complex.I - 1).re = -1 := by simp
    rw [show ‖(2 : ℂ) * Complex.I - 1‖ ^ 4 = (‖(2 : ℂ) * Complex.I - 1‖ ^ 2) ^ 2 by ring,
      h1, h2]
    norm_num
  · intro e m he h1 h2
    refine ⟨by linarith, by linarith, by linarith, by norm_num⟩

end ArtinHolomorphy
