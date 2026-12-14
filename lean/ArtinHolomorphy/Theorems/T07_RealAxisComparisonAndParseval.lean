-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ArtinHolomorphy.Core.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

@[expose] public section

namespace ArtinHolomorphy

open scoped BigOperators Matrix

private lemma omega3_re : omega3.re = -1 / 2 := by
  unfold omega3
  rw [show (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  rw [Complex.exp_ofReal_mul_I_re]
  have h : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  exact h

private lemma omega3_im : omega3.im = Real.sqrt 3 / 2 := by
  unfold omega3
  rw [show (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  rw [Complex.exp_ofReal_mul_I_im]
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

private lemma omega3_sq : omega3 ^ 2 = -1 - omega3 := by
  apply Complex.ext
  · simp [sq, omega3_re, omega3_im]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · simp [sq, omega3_re, omega3_im]
    ring

private lemma norm_sq_eq_mul_star (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * star z := by
  rw [RCLike.star_def, Complex.mul_conj']

private lemma gaussian_fourier_integral (T ω : ℝ) (hT : 0 < T) :
    ∫ t : ℝ, (Real.exp (-((t - 3 * T / 2) / T) ^ 2) : ℂ) *
      Complex.exp (-Complex.I * (t : ℂ) * (ω : ℂ)) =
      (T : ℂ) * Complex.exp (-Complex.I * ((3 * T / 2 : ℝ) : ℂ) * (ω : ℂ)) *
        (Real.sqrt Real.pi : ℂ) * Complex.exp (-(((T * ω) ^ 2 / 4 : ℝ) : ℂ)) := by
  have h1 : ∀ t : ℝ,
      (Real.exp (-((t - 3 * T / 2) / T) ^ 2) : ℂ) *
        Complex.exp (-Complex.I * (t : ℂ) * (ω : ℂ)) =
      Complex.exp (-Complex.I * ((3 * T / 2 : ℝ) : ℂ) * (ω : ℂ)) *
        Complex.exp (-(((T * ω) ^ 2 / 4 : ℝ) : ℂ)) *
        Complex.exp (-(1 : ℂ) * (((t - 3 * T / 2) / T : ℝ) + (T * ω / 2 : ℝ) * Complex.I) ^ 2) := by
    intro t
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hTne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hT)
    push_cast
    field_simp [hTne]
    ring_nf
    simp only [Complex.I_sq]
    ring
  simp_rw [h1]
  rw [MeasureTheory.integral_const_mul]
  have hsub :
      ∫ t : ℝ, Complex.exp (-(1 : ℂ) * (((t - 3 * T / 2) / T : ℝ) + (T * ω / 2 : ℝ) * Complex.I) ^ 2) =
      (T : ℂ) * ∫ u : ℝ, Complex.exp (-(1 : ℂ) * ((u : ℂ) + (T * ω / 2 : ℝ) * Complex.I) ^ 2) := by
    have hshift :
        ∫ t : ℝ, Complex.exp (-(1 : ℂ) * (((t - 3 * T / 2) / T : ℝ) + (T * ω / 2 : ℝ) * Complex.I) ^ 2) =
        ∫ s : ℝ, Complex.exp (-(1 : ℂ) * (((1 / T) * s : ℝ) + (T * ω / 2 : ℝ) * Complex.I) ^ 2) := by
      have htr := MeasureTheory.integral_sub_right_eq_self
        (μ := MeasureTheory.volume)
        (f := fun s : ℝ => Complex.exp (-(1 : ℂ) * (((1 / T) * s : ℝ) + (T * ω / 2 : ℝ) * Complex.I) ^ 2))
        (3 * T / 2)
      rw [← htr]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      have heq : (t - 3 * T / 2) / T = 1 / T * (t - 3 * T / 2) := by ring
      rw [heq]
    rw [hshift]
    have hmul := MeasureTheory.Measure.integral_comp_mul_left
      (g := fun u : ℝ => Complex.exp (-(1 : ℂ) * ((u : ℂ) + (T * ω / 2 : ℝ) * Complex.I) ^ 2))
      (a := (1 / T : ℝ))
    have hinv : |(1 / T : ℝ)⁻¹| = T := by
      rw [one_div, inv_inv, abs_of_pos hT]
    rw [hmul, hinv]
    simp [Complex.real_smul]
  rw [hsub]
  have hgauss := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I (b := (1 : ℂ)) (by simp) (T * ω / 2)
  rw [hgauss]
  have hpi : ((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    rw [div_one, Real.sqrt_eq_rpow, Complex.ofReal_cpow (le_of_lt Real.pi_pos)]
    push_cast
    rfl
  rw [hpi]
  ring

private lemma integrable_gaussian_trig (T ω : ℝ) (hT : 0 < T) :
    MeasureTheory.Integrable (fun t : ℝ =>
      (Real.exp (-((t - 3 * T / 2) / T) ^ 2) : ℂ) *
        Complex.exp (-Complex.I * (t : ℂ) * (ω : ℂ))) := by
  have hbase : MeasureTheory.Integrable (fun u : ℝ => Real.exp (-u ^ 2)) := by
    simpa [neg_mul, one_mul] using integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one
  have hcomp : MeasureTheory.Integrable (fun t : ℝ => Real.exp (-((t - 3 * T / 2) / T) ^ 2)) := by
    have h1 := hbase.comp_mul_left' (div_ne_zero one_ne_zero (ne_of_gt hT))
    have h2 := h1.comp_add_right (-3 * T / 2)
    refine h2.congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [Function.comp_apply]
    congr 2
    have hTne : T ≠ 0 := ne_of_gt hT
    field_simp [hTne]
    ring
  refine hcomp.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    fun_prop
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hunit : ‖Complex.exp (-Complex.I * (t : ℂ) * (ω : ℂ))‖ = 1 := by
      rw [show -Complex.I * (t : ℂ) * (ω : ℂ) = ((-(t * ω) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hunit, mul_one]

private lemma geometric_decay_sum_bound (J : Finset ℤ) (j : ℤ) :
    ∑ j' ∈ J, Real.exp (-(((Int.natAbs (j - j') - 1 : ℕ) : ℝ) ^ 2) / 4) ≤
      1 + 2 / (1 - Real.exp (-1 / 4)) := by
  set r : ℝ := Real.exp (-1 / 4)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hterm : ∀ j' ∈ J,
      Real.exp (-(((Int.natAbs (j - j') - 1 : ℕ) : ℝ) ^ 2) / 4) ≤
        if j' = j then 1 else r ^ (Int.natAbs (j - j') - 1) := by
    intro j' _
    by_cases hjj : j' = j
    · subst hjj
      simp
    · simp only [hjj, ↓reduceIte]
      have hn : ((Int.natAbs (j - j') - 1 : ℕ) : ℝ) ≤
          ((Int.natAbs (j - j') - 1 : ℕ) : ℝ) ^ 2 := by
        have hnat : Int.natAbs (j - j') - 1 ≤ (Int.natAbs (j - j') - 1) ^ 2 :=
          Nat.le_self_pow (by norm_num) _
        exact_mod_cast hnat
      rw [show r ^ (Int.natAbs (j - j') - 1) =
          Real.exp (((Int.natAbs (j - j') - 1 : ℕ) : ℝ) * (-1 / 4)) by
        rw [← Real.exp_nat_mul]]
      apply Real.exp_le_exp.mpr
      linarith
  have hJ_le : ∑ j' ∈ J, Real.exp (-(((Int.natAbs (j - j') - 1 : ℕ) : ℝ) ^ 2) / 4) ≤
      (if j ∈ J then (1 : ℝ) else 0) +
      (∑ j' ∈ J.filter (fun x => j < x), r ^ (Int.natAbs (j - j') - 1)) +
      (∑ j' ∈ J.filter (fun x => x < j), r ^ (Int.natAbs (j - j') - 1)) := by
    calc ∑ j' ∈ J, Real.exp (-(((Int.natAbs (j - j') - 1 : ℕ) : ℝ) ^ 2) / 4)
        ≤ ∑ j' ∈ J, (if j' = j then (1 : ℝ) else r ^ (Int.natAbs (j - j') - 1)) :=
          Finset.sum_le_sum hterm
      _ = ∑ j' ∈ J, ((if j' = j then (1 : ℝ) else 0) +
            (if j < j' then r ^ (Int.natAbs (j - j') - 1) else 0) +
            (if j' < j then r ^ (Int.natAbs (j - j') - 1) else 0)) := by
          refine Finset.sum_congr rfl fun j' _ => ?_
          rcases lt_trichotomy j' j with hlt | rfl | hgt
          · have hne : j' ≠ j := ne_of_lt hlt
            have hnotgt : ¬ (j < j') := not_lt.mpr (le_of_lt hlt)
            simp [hne, hlt, hnotgt]
          · simp
          · have hne : j' ≠ j := ne_of_gt hgt
            have hnotlt : ¬ (j' < j) := not_lt.mpr (le_of_lt hgt)
            simp [hne, hgt, hnotlt]
      _ = (∑ j' ∈ J, if j' = j then (1 : ℝ) else 0) +
          (∑ j' ∈ J, if j < j' then r ^ (Int.natAbs (j - j') - 1) else 0) +
          (∑ j' ∈ J, if j' < j then r ^ (Int.natAbs (j - j') - 1) else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = _ := by
          rw [Finset.sum_ite_eq' J j (fun _ => (1 : ℝ)), ← Finset.sum_filter, ← Finset.sum_filter]
  have hgeom : ∀ (S : Finset ℕ), ∑ n ∈ S, r ^ n ≤ 1 / (1 - r) := by
    intro S
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ∈ S, n < N :=
      ⟨S.sup id + 1, fun n hn => Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)⟩
    have hsub : S ⊆ Finset.range N := fun n hn => Finset.mem_range.mpr (hN n hn)
    calc ∑ n ∈ S, r ^ n
        ≤ ∑ n ∈ Finset.range N, r ^ n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg (le_of_lt hr0) _
      _ = (1 - r ^ N) / (1 - r) := by
          rw [geom_sum_eq (ne_of_lt hr1)]
          have hr1ne : r - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hr1)
          field_simp [ne_of_gt h1r, hr1ne]
          ring
      _ ≤ 1 / (1 - r) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt h1r)
          linarith [pow_nonneg (le_of_lt hr0) N]
  have hpos : ∑ j' ∈ J.filter (fun x => j < x), r ^ (Int.natAbs (j - j') - 1) ≤ 1 / (1 - r) := by
    have hinj : Set.InjOn (fun x : ℤ => Int.natAbs (j - x) - 1)
        (J.filter (fun x => j < x) : Set ℤ) := by
      intro x hx y hy hxy
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
      dsimp only at hxy
      have hx1 : 1 ≤ Int.natAbs (j - x) := by omega
      have hy1 : 1 ≤ Int.natAbs (j - y) := by omega
      have heq : Int.natAbs (j - x) = Int.natAbs (j - y) := by omega
      omega
    rw [← Finset.sum_image hinj]
    exact hgeom _
  have hneg : ∑ j' ∈ J.filter (fun x => x < j), r ^ (Int.natAbs (j - j') - 1) ≤ 1 / (1 - r) := by
    have hinj : Set.InjOn (fun x : ℤ => Int.natAbs (j - x) - 1)
        (J.filter (fun x => x < j) : Set ℤ) := by
      intro x hx y hy hxy
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
      dsimp only at hxy
      have hx1 : 1 ≤ Int.natAbs (j - x) := by omega
      have hy1 : 1 ≤ Int.natAbs (j - y) := by omega
      have heq : Int.natAbs (j - x) = Int.natAbs (j - y) := by omega
      omega
    rw [← Finset.sum_image hinj]
    exact hgeom _
  have hcenter : (if j ∈ J then (1 : ℝ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  have htwo : 1 / (1 - r) + 1 / (1 - r) = 2 / (1 - r) := by ring
  linarith

private lemma mean_square_trig_ineq :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 1 ≤ T → ∀ (ι : Type) (s : Finset ι)
      (lam : ι → ℝ) (d : ι → ℂ),
      (1 / T) * ∫ t in T..(2 * T), ‖∑ i ∈ s, d i * Complex.exp (-Complex.I * (t : ℂ) * (lam i : ℂ))‖ ^ 2 ≤
        C * ∑ j ∈ s.image (fun i => Int.floor (lam i)),
          (∑ i ∈ s.filter (fun i => Int.floor (lam i) = j), ‖d i‖) ^ 2 := by
  let K0 : ℝ := 1 + 2 / (1 - Real.exp (-1 / 4))
  refine ⟨Real.exp (1 / 4) * Real.sqrt Real.pi * K0, ?_, ?_⟩
  · have h1 : 0 < 1 - Real.exp (-1 / 4) := by
      have : Real.exp (-1 / 4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    have hK0 : 0 < K0 := by positivity
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    positivity
  · intro T hT ι s lam d
    have hTpos : 0 < T := by linarith
    let F : ℝ → ℂ := fun t => ∑ i ∈ s, d i * Complex.exp (-Complex.I * (t : ℂ) * (lam i : ℂ))
    let g : ℝ → ℝ := fun t => Real.exp (-((t - 3 * T / 2) / T) ^ 2)
    have hFcont : Continuous F := by
      unfold F
      fun_prop
    have hgcont : Continuous g := by
      unfold g
      fun_prop
    have hint_gF : MeasureTheory.Integrable (fun t : ℝ => g t * ‖F t‖ ^ 2) := by
      have hbd : ∃ M : ℝ, ∀ t : ℝ, ‖F t‖ ^ 2 ≤ M := by
        refine ⟨(∑ i ∈ s, ‖d i‖) ^ 2, fun t => ?_⟩
        have h1 : ‖F t‖ ≤ ∑ i ∈ s, ‖d i‖ := by
          calc ‖F t‖ ≤ ∑ i ∈ s, ‖d i * Complex.exp (-Complex.I * (t : ℂ) * (lam i : ℂ))‖ :=
                norm_sum_le _ _
            _ = ∑ i ∈ s, ‖d i‖ := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [norm_mul, show -Complex.I * (t : ℂ) * (lam i : ℂ) =
                  ((-(t * lam i) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I, mul_one]
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      rcases hbd with ⟨M, hM⟩
      have hg_int : MeasureTheory.Integrable g := by
        have hbase : MeasureTheory.Integrable (fun u : ℝ => Real.exp (-u ^ 2)) := by
          simpa [neg_mul, one_mul] using integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one
        have h1 := hbase.comp_mul_left' (div_ne_zero one_ne_zero (ne_of_gt hTpos))
        have h2 := h1.comp_add_right (-3 * T / 2)
        refine h2.congr (Filter.Eventually.of_forall fun t => ?_)
        dsimp only [Function.comp_apply, g]
        congr 2
        have hTne : T ≠ 0 := ne_of_gt hTpos
        field_simp [hTne]
        ring
      refine (hg_int.const_mul M).mono' (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
      rw [mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM t) (Real.exp_nonneg _)
    have hstep1 : ∫ t in T..(2 * T), ‖F t‖ ^ 2 ≤
        Real.exp (1 / 4) * ∫ t : ℝ, g t * ‖F t‖ ^ 2 := by
      have hle_on : ∀ t ∈ Set.uIcc T (2 * T), ‖F t‖ ^ 2 ≤ Real.exp (1 / 4) * (g t * ‖F t‖ ^ 2) := by
        intro t ht
        rw [Set.uIcc_of_le (by linarith)] at ht
        have habs : ((t - 3 * T / 2) / T) ^ 2 ≤ 1 / 4 := by
          have h1 : -(T / 2) ≤ t - 3 * T / 2 := by linarith [ht.1]
          have h2 : t - 3 * T / 2 ≤ T / 2 := by linarith [ht.2]
          have h3 : -(1 / 2 : ℝ) ≤ (t - 3 * T / 2) / T := by
            rw [le_div_iff₀ hTpos]; linarith
          have h4 : (t - 3 * T / 2) / T ≤ 1 / 2 := by
            rw [div_le_iff₀ hTpos]; linarith
          nlinarith
        have hge1 : 1 ≤ Real.exp (1 / 4) * g t := by
          dsimp only [g]
          rw [← Real.exp_add]
          exact Real.one_le_exp (by linarith)
        calc ‖F t‖ ^ 2 = 1 * ‖F t‖ ^ 2 := (one_mul _).symm
          _ ≤ (Real.exp (1 / 4) * g t) * ‖F t‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hge1 (sq_nonneg _)
          _ = Real.exp (1 / 4) * (g t * ‖F t‖ ^ 2) := by ring
      calc ∫ t in T..(2 * T), ‖F t‖ ^ 2
          ≤ ∫ t in T..(2 * T), Real.exp (1 / 4) * (g t * ‖F t‖ ^ 2) :=
            intervalIntegral.integral_mono_on (by linarith)
              ((hFcont.norm.pow 2).intervalIntegrable _ _)
              ((continuous_const.mul (hgcont.mul (hFcont.norm.pow 2))).intervalIntegrable _ _)
              (fun t ht => hle_on t (by rw [Set.uIcc_of_le (by linarith)]; exact ht))
        _ = Real.exp (1 / 4) * ∫ t in T..(2 * T), g t * ‖F t‖ ^ 2 :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ Real.exp (1 / 4) * ∫ t : ℝ, g t * ‖F t‖ ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
            rw [intervalIntegral.integral_of_le (by linarith)]
            exact MeasureTheory.setIntegral_le_integral hint_gF
              (Filter.Eventually.of_forall fun t => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
    have hexpand : ∀ t : ℝ, ((g t * ‖F t‖ ^ 2 : ℝ) : ℂ) =
        ∑ i ∈ s, ∑ i' ∈ s, (d i * star (d i')) *
          ((g t : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * ((lam i - lam i' : ℝ) : ℂ))) := by
      intro t
      have hnorm : ((‖F t‖ ^ 2 : ℝ) : ℂ) = F t * star (F t) := by
        rw [Complex.ofReal_pow, norm_sq_eq_mul_star]
      rw [Complex.ofReal_mul, hnorm]
      dsimp only [F]
      rw [star_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun i' _ => ?_
      have hstar_exp : star (Complex.exp (-Complex.I * (t : ℂ) * (lam i' : ℂ))) =
          Complex.exp (Complex.I * (t : ℂ) * (lam i' : ℂ)) := by
        rw [RCLike.star_def, ← Complex.exp_conj]
        congr 1
        simp [mul_assoc]
      rw [star_mul', hstar_exp]
      have hexp : Complex.exp (-Complex.I * (t : ℂ) * (lam i : ℂ)) *
          Complex.exp (Complex.I * (t : ℂ) * (lam i' : ℂ)) =
          Complex.exp (-Complex.I * (t : ℂ) * ((lam i - lam i' : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc (g t : ℂ) * (d i * Complex.exp (-Complex.I * (t : ℂ) * (lam i : ℂ)) *
            (star (d i') * Complex.exp (Complex.I * (t : ℂ) * (lam i' : ℂ))))
          = (d i * star (d i')) * ((g t : ℂ) *
              (Complex.exp (-Complex.I * (t : ℂ) * (lam i : ℂ)) *
                Complex.exp (Complex.I * (t : ℂ) * (lam i' : ℂ)))) := by ring
        _ = (d i * star (d i')) *
              ((g t : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * ((lam i - lam i' : ℝ) : ℂ))) := by
            rw [hexp]
    have hstep2 : ∫ t : ℝ, g t * ‖F t‖ ^ 2 ≤
        T * Real.sqrt Real.pi * ∑ i ∈ s, ∑ i' ∈ s,
          ‖d i‖ * ‖d i'‖ * Real.exp (-((lam i - lam i') ^ 2) / 4) := by
      have hc : ((∫ t : ℝ, g t * ‖F t‖ ^ 2 : ℝ) : ℂ) =
          ∑ i ∈ s, ∑ i' ∈ s, (d i * star (d i')) *
            ∫ t : ℝ, (g t : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * ((lam i - lam i' : ℝ) : ℂ)) := by
        have hlift : ((∫ t : ℝ, g t * ‖F t‖ ^ 2 : ℝ) : ℂ) =
            ∫ t : ℝ, ((g t * ‖F t‖ ^ 2 : ℝ) : ℂ) :=
          (Complex.ofRealCLM.integral_comp_comm hint_gF).symm
        rw [hlift]
        simp_rw [hexpand]
        rw [MeasureTheory.integral_finsetSum _ fun i _ =>
          MeasureTheory.integrable_finsetSum _ fun i' _ =>
            (integrable_gaussian_trig T (lam i - lam i') hTpos).const_mul _]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [MeasureTheory.integral_finsetSum _ fun i' _ =>
          (integrable_gaussian_trig T (lam i - lam i') hTpos).const_mul _]
        refine Finset.sum_congr rfl fun i' _ => ?_
        exact MeasureTheory.integral_const_mul _ _
      have hre : ∫ t : ℝ, g t * ‖F t‖ ^ 2 ≤
          ‖((∫ t : ℝ, g t * ‖F t‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real]
        exact le_abs_self _
      calc ∫ t : ℝ, g t * ‖F t‖ ^ 2
          ≤ ‖∑ i ∈ s, ∑ i' ∈ s, (d i * star (d i')) *
              ∫ t : ℝ, (g t : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * ((lam i - lam i' : ℝ) : ℂ))‖ := by
            rw [← hc]; exact hre
        _ ≤ ∑ i ∈ s, ∑ i' ∈ s, ‖(d i * star (d i')) *
              ∫ t : ℝ, (g t : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * ((lam i - lam i' : ℝ) : ℂ))‖ := by
            calc _ ≤ ∑ i ∈ s, ‖∑ i' ∈ s, (d i * star (d i')) *
                  ∫ t : ℝ, (g t : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * ((lam i - lam i' : ℝ) : ℂ))‖ :=
                  norm_sum_le _ _
              _ ≤ _ := Finset.sum_le_sum fun i _ => norm_sum_le _ _
        _ ≤ ∑ i ∈ s, ∑ i' ∈ s,
              T * Real.sqrt Real.pi * (‖d i‖ * ‖d i'‖ * Real.exp (-((lam i - lam i') ^ 2) / 4)) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => ?_
            rw [gaussian_fourier_integral T (lam i - lam i') hTpos]
            have hcexp_norm : ‖Complex.exp (-(((T * (lam i - lam i')) ^ 2 / 4 : ℝ) : ℂ))‖ =
                Real.exp (-((T * (lam i - lam i')) ^ 2 / 4)) := by
              rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
                Real.norm_of_nonneg (Real.exp_nonneg _)]
            rw [norm_mul, norm_mul, norm_star, norm_mul, norm_mul, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg (le_of_lt hTpos),
              show -Complex.I * ((3 * T / 2 : ℝ) : ℂ) * ((lam i - lam i' : ℝ) : ℂ) =
                ((-(3 * T / 2 * (lam i - lam i')) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one,
              Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
              hcexp_norm]
            have hexp_le : Real.exp (-((T * (lam i - lam i')) ^ 2 / 4)) ≤
                Real.exp (-((lam i - lam i') ^ 2) / 4) := by
              apply Real.exp_le_exp.mpr
              have hTsq : 1 ≤ T ^ 2 := by nlinarith
              nlinarith [sq_nonneg (lam i - lam i')]
            have hcoef : 0 ≤ ‖d i‖ * ‖d i'‖ * (T * Real.sqrt Real.pi) := by positivity
            calc ‖d i‖ * ‖d i'‖ * (T * Real.sqrt Real.pi * Real.exp (-((T * (lam i - lam i')) ^ 2 / 4)))
                = ‖d i‖ * ‖d i'‖ * (T * Real.sqrt Real.pi) * Real.exp (-((T * (lam i - lam i')) ^ 2 / 4)) := by ring
              _ ≤ ‖d i‖ * ‖d i'‖ * (T * Real.sqrt Real.pi) * Real.exp (-((lam i - lam i') ^ 2) / 4) :=
                  mul_le_mul_of_nonneg_left hexp_le hcoef
              _ = T * Real.sqrt Real.pi * (‖d i‖ * ‖d i'‖ * Real.exp (-((lam i - lam i') ^ 2) / 4)) := by ring
        _ = T * Real.sqrt Real.pi * ∑ i ∈ s, ∑ i' ∈ s,
              ‖d i‖ * ‖d i'‖ * Real.exp (-((lam i - lam i') ^ 2) / 4) := by
            simp_rw [← Finset.mul_sum]
    set J : Finset ℤ := s.image (fun i => Int.floor (lam i))
    let A : ℤ → ℝ := fun j => ∑ i ∈ s.filter (fun i => Int.floor (lam i) = j), ‖d i‖
    have hA_nonneg : ∀ j, 0 ≤ A j := fun j => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hstep3 : ∑ i ∈ s, ∑ i' ∈ s, ‖d i‖ * ‖d i'‖ * Real.exp (-((lam i - lam i') ^ 2) / 4) ≤
        ∑ j ∈ J, ∑ j' ∈ J, A j * A j' * Real.exp (-(((Int.natAbs (j - j') - 1 : ℕ) : ℝ) ^ 2) / 4) := by
      have hgroup : ∀ (f : ι → ℝ), ∑ i ∈ s, f i =
          ∑ j ∈ J, ∑ i ∈ s.filter (fun i => Int.floor (lam i) = j), f i := fun f =>
        (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem _ hi) f).symm
      rw [hgroup]
      refine Finset.sum_le_sum fun j _ => ?_
      have hinner : ∑ i ∈ s.filter (fun i => Int.floor (lam i) = j),
            ∑ i' ∈ s, ‖d i‖ * ‖d i'‖ * Real.exp (-((lam i - lam i') ^ 2) / 4) =
          ∑ j' ∈ J, ∑ i ∈ s.filter (fun i => Int.floor (lam i) = j),
            ∑ i' ∈ s.filter (fun i' => Int.floor (lam i') = j'),
              ‖d i‖ * ‖d i'‖ * Real.exp (-((lam i - lam i') ^ 2) / 4) := by
        trans ∑ i ∈ s.filter (fun i => Int.floor (lam i) = j),
            ∑ j' ∈ J, ∑ i' ∈ s.filter (fun i' => Int.floor (lam i') = j'),
              ‖d i‖ * ‖d i'‖ * Real.exp (-((lam i - lam i') ^ 2) / 4)
        · exact Finset.sum_congr rfl fun i _ => hgroup _
        · exact Finset.sum_comm
      rw [hinner]
      refine Finset.sum_le_sum fun j' _ => ?_
      calc ∑ i ∈ s.filter (fun i => Int.floor (lam i) = j),
            ∑ i' ∈ s.filter (fun i' => Int.floor (lam i') = j'),
              ‖d i‖ * ‖d i'‖ * Real.exp (-((lam i - lam i') ^ 2) / 4)
          ≤ ∑ i ∈ s.filter (fun i => Int.floor (lam i) = j),
            ∑ i' ∈ s.filter (fun i' => Int.floor (lam i') = j'),
              ‖d i‖ * ‖d i'‖ * Real.exp (-(((Int.natAbs (j - j') - 1 : ℕ) : ℝ) ^ 2) / 4) := by
            refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun i' hi' => ?_
            have hfi : Int.floor (lam i) = j := (Finset.mem_filter.mp hi).2
            have hfi' : Int.floor (lam i') = j' := (Finset.mem_filter.mp hi').2
            have hlo1 : (j : ℝ) ≤ lam i := by rw [← hfi]; exact Int.floor_le _
            have hhi1 : lam i < (j : ℝ) + 1 := by rw [← hfi]; exact Int.lt_floor_add_one _
            have hlo2 : (j' : ℝ) ≤ lam i' := by rw [← hfi']; exact Int.floor_le _
            have hhi2 : lam i' < (j' : ℝ) + 1 := by rw [← hfi']; exact Int.lt_floor_add_one _
            have hsq : (((Int.natAbs (j - j') - 1 : ℕ) : ℝ) ^ 2) ≤ (lam i - lam i') ^ 2 := by
              by_cases h0 : Int.natAbs (j - j') ≤ 1
              · have hz : Int.natAbs (j - j') - 1 = 0 := Nat.sub_eq_zero_of_le h0
                rw [hz]
                simp [sq_nonneg]
              · have hge1 : 1 ≤ Int.natAbs (j - j') := by omega
                have hcast : ((Int.natAbs (j - j') - 1 : ℕ) : ℝ) = |(j : ℝ) - (j' : ℝ)| - 1 := by
                  rw [Nat.cast_sub hge1, Nat.cast_one]
                  have habs : ((Int.natAbs (j - j') : ℕ) : ℝ) = |(j : ℝ) - (j' : ℝ)| := by
                    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]
                  rw [habs]
                rw [hcast]
                have hdiff : |(j : ℝ) - (j' : ℝ)| - 1 ≤ |lam i - lam i'| := by
                  have h1 : (j : ℝ) - (j' : ℝ) - 1 ≤ lam i - lam i' := by linarith
                  have h2 : (j' : ℝ) - (j : ℝ) - 1 ≤ lam i' - lam i := by linarith
                  rcases le_total (j : ℝ) (j' : ℝ) with hle | hle
                  · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
                    have : (j' : ℝ) - (j : ℝ) - 1 ≤ -(lam i - lam i') := by linarith
                    linarith [neg_le_abs (lam i - lam i')]
                  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
                    linarith [le_abs_self (lam i - lam i')]
                have hnn : 0 ≤ |(j : ℝ) - (j' : ℝ)| - 1 := by
                  rw [← hcast]; exact Nat.cast_nonneg _
                calc (|(j : ℝ) - (j' : ℝ)| - 1) ^ 2 ≤ |lam i - lam i'| ^ 2 :=
                      pow_le_pow_left₀ hnn hdiff 2
                  _ = (lam i - lam i') ^ 2 := sq_abs _
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            apply Real.exp_le_exp.mpr
            linarith
        _ = A j * A j' * Real.exp (-(((Int.natAbs (j - j') - 1 : ℕ) : ℝ) ^ 2) / 4) := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
            rw [← Finset.sum_mul]
    have hstep4 : ∑ j ∈ J, ∑ j' ∈ J,
          A j * A j' * Real.exp (-(((Int.natAbs (j - j') - 1 : ℕ) : ℝ) ^ 2) / 4) ≤
        K0 * ∑ j ∈ J, (A j) ^ 2 := by
      let K : ℤ → ℤ → ℝ := fun j j' => Real.exp (-(((Int.natAbs (j - j') - 1 : ℕ) : ℝ) ^ 2) / 4)
      have hKsym : ∀ j j', K j j' = K j' j := by
        intro j j'
        dsimp only [K]
        rw [show j - j' = -(j' - j) by ring, Int.natAbs_neg]
      have hKnn : ∀ j j', 0 ≤ K j j' := fun _ _ => Real.exp_nonneg _
      have hamgm : ∑ j ∈ J, ∑ j' ∈ J, A j * A j' * K j j' ≤
          (1 / 2 : ℝ) * ∑ j ∈ J, ∑ j' ∈ J, ((A j) ^ 2 + (A j') ^ 2) * K j j' := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j' _ => ?_
        have hsq : 0 ≤ (A j - A j') ^ 2 := sq_nonneg _
        have hK := hKnn j j'
        nlinarith
      have hsplit : ∑ j ∈ J, ∑ j' ∈ J, ((A j) ^ 2 + (A j') ^ 2) * K j j' =
          2 * ∑ j ∈ J, (A j) ^ 2 * ∑ j' ∈ J, K j j' := by
        have h1 : ∑ j ∈ J, ∑ j' ∈ J, ((A j) ^ 2 + (A j') ^ 2) * K j j' =
            (∑ j ∈ J, ∑ j' ∈ J, (A j) ^ 2 * K j j') +
            (∑ j ∈ J, ∑ j' ∈ J, (A j') ^ 2 * K j j') := by
          simp_rw [add_mul, Finset.sum_add_distrib]
        have h2 : ∑ j ∈ J, ∑ j' ∈ J, (A j') ^ 2 * K j j' =
            ∑ j ∈ J, ∑ j' ∈ J, (A j) ^ 2 * K j j' := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
          rw [hKsym j' j]
        rw [h1, h2, ← two_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      calc ∑ j ∈ J, ∑ j' ∈ J, A j * A j' * K j j'
          ≤ (1 / 2 : ℝ) * (2 * ∑ j ∈ J, (A j) ^ 2 * ∑ j' ∈ J, K j j') := by
            rw [← hsplit]; exact hamgm
        _ = ∑ j ∈ J, (A j) ^ 2 * ∑ j' ∈ J, K j j' := by ring
        _ ≤ ∑ j ∈ J, (A j) ^ 2 * K0 :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (geometric_decay_sum_bound J j) (sq_nonneg _)
        _ = K0 * ∑ j ∈ J, (A j) ^ 2 := by rw [← Finset.sum_mul, mul_comm]
    have hcomb : ∫ t in T..(2 * T), ‖F t‖ ^ 2 ≤
        T * (Real.exp (1 / 4) * Real.sqrt Real.pi * K0) * ∑ j ∈ J, (A j) ^ 2 := by
      have h12 : ∫ t in T..(2 * T), ‖F t‖ ^ 2 ≤
          Real.exp (1 / 4) * (T * Real.sqrt Real.pi *
            ∑ i ∈ s, ∑ i' ∈ s, ‖d i‖ * ‖d i'‖ * Real.exp (-((lam i - lam i') ^ 2) / 4)) :=
        hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (Real.exp_nonneg _))
      have h34 : ∑ i ∈ s, ∑ i' ∈ s, ‖d i‖ * ‖d i'‖ * Real.exp (-((lam i - lam i') ^ 2) / 4) ≤
          K0 * ∑ j ∈ J, (A j) ^ 2 := hstep3.trans hstep4
      have hcoef : 0 ≤ Real.exp (1 / 4) * (T * Real.sqrt Real.pi) := by positivity
      calc ∫ t in T..(2 * T), ‖F t‖ ^ 2
          ≤ Real.exp (1 / 4) * (T * Real.sqrt Real.pi) *
              ∑ i ∈ s, ∑ i' ∈ s, ‖d i‖ * ‖d i'‖ * Real.exp (-((lam i - lam i') ^ 2) / 4) := by
            linarith [h12]
        _ ≤ Real.exp (1 / 4) * (T * Real.sqrt Real.pi) * (K0 * ∑ j ∈ J, (A j) ^ 2) :=
            mul_le_mul_of_nonneg_left h34 hcoef
        _ = T * (Real.exp (1 / 4) * Real.sqrt Real.pi * K0) * ∑ j ∈ J, (A j) ^ 2 := by ring
    calc (1 / T) * ∫ t in T..(2 * T), ‖F t‖ ^ 2
        ≤ (1 / T) * (T * (Real.exp (1 / 4) * Real.sqrt Real.pi * K0) * ∑ j ∈ J, (A j) ^ 2) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = Real.exp (1 / 4) * Real.sqrt Real.pi * K0 * ∑ j ∈ J, (A j) ^ 2 := by
          field_simp [ne_of_gt hTpos]

private lemma parseval_root_multiplicity_rigidity (d n : ℕ) (m : Fin d → ℕ)
    (hd : 2 ≤ d) (hndvd : ¬ (d ∣ n))
    (hsum : ∑ j : Fin d, m j = n) (hsq : d * ∑ j : Fin d, (m j) ^ 2 = n ^ 2 + d - 1) :
    (n % d = 1 ∨ n % d = d - 1) ∧
      ∃ (u : ℕ) (j₀ : Fin d),
        (∀ j : Fin d, j ≠ j₀ → m j = u) ∧ (m j₀ = u + 1 ∨ u = m j₀ + 1) := by
  set u : ℕ := n / d
  set r : ℕ := n % d
  have hd_pos : 0 < d := by omega
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
  have hr_lt : r < d := Nat.mod_lt n hd_pos
  have hn_eq : n = d * u + r := (Nat.div_add_mod n d).symm
  let z : Fin d → ℤ := fun j => (m j : ℤ) - (u : ℤ)
  have hz_sum : ∑ j : Fin d, z j = (r : ℤ) := by
    have hsumZ : ∑ j : Fin d, (m j : ℤ) = (n : ℤ) := by exact_mod_cast hsum
    calc ∑ j : Fin d, ((m j : ℤ) - (u : ℤ))
        = (∑ j : Fin d, (m j : ℤ)) - ∑ _j : Fin d, (u : ℤ) := Finset.sum_sub_distrib _ _
      _ = (n : ℤ) - (d : ℤ) * (u : ℤ) := by simp [hsumZ]
      _ = (r : ℤ) := by omega
  have hz_sq : (d : ℤ) * ∑ j : Fin d, (z j) ^ 2 = (r : ℤ) ^ 2 + (d : ℤ) - 1 := by
    have hsqZ : (d : ℤ) * ∑ j : Fin d, ((m j : ℤ) ^ 2) = (n : ℤ) ^ 2 + (d : ℤ) - 1 := by
      have h1 : 1 ≤ n ^ 2 + d := by omega
      zify [h1] at hsq
      exact hsq
    have hsumZ : ∑ j : Fin d, (m j : ℤ) = (n : ℤ) := by exact_mod_cast hsum
    have hexp : ∑ j : Fin d, (z j) ^ 2 =
        (∑ j : Fin d, (m j : ℤ) ^ 2) - 2 * (u : ℤ) * (n : ℤ) + (d : ℤ) * (u : ℤ) ^ 2 := by
      have h1 : ∑ j : Fin d, ((m j : ℤ) - (u : ℤ)) ^ 2 =
          ∑ j : Fin d, ((m j : ℤ) ^ 2 - 2 * (u : ℤ) * (m j : ℤ) + (u : ℤ) ^ 2) :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumZ]
      simp [mul_assoc]
    rw [hexp]
    have hnZ : (n : ℤ) = (d : ℤ) * (u : ℤ) + (r : ℤ) := by exact_mod_cast hn_eq
    nlinarith [hsqZ, hnZ]
  have hge_lin : ∀ j : Fin d, z j ≤ (z j) ^ 2 := by
    intro j
    have : 0 ≤ z j * (z j - 1) := by
      rcases le_or_gt (z j) 0 with h | h
      · nlinarith
      · have : 1 ≤ z j := by omega
        nlinarith
    nlinarith
  have hsum_le : (r : ℤ) ≤ ∑ j : Fin d, (z j) ^ 2 := by
    rw [← hz_sum]
    exact Finset.sum_le_sum fun j _ => hge_lin j
  have hprod_le : ((r : ℤ) - 1) * ((d : ℤ) - 1 - (r : ℤ)) ≤ 0 := by nlinarith
  have hprod_ge : 0 ≤ ((r : ℤ) - 1) * ((d : ℤ) - 1 - (r : ℤ)) := by
    have h1 : 0 ≤ (r : ℤ) - 1 := by omega
    have h2 : 0 ≤ (d : ℤ) - 1 - (r : ℤ) := by omega
    exact mul_nonneg h1 h2
  have hprod_eq : ((r : ℤ) - 1) * ((d : ℤ) - 1 - (r : ℤ)) = 0 := le_antisymm hprod_le hprod_ge
  have hr_cases : r = 1 ∨ r = d - 1 := by
    rcases mul_eq_zero.mp hprod_eq with h1 | h2
    · left; omega
    · right; omega
  have hsum_eq : ∑ j : Fin d, ((z j) ^ 2 - z j) = 0 := by
    rw [Finset.sum_sub_distrib, hz_sum]
    have hd_ne : (d : ℤ) ≠ 0 := by omega
    have hdiff : (d : ℤ) * (∑ j : Fin d, (z j) ^ 2 - (r : ℤ)) = 0 := by
      rcases hr_cases with hr1 | hrd
      · have hrZ : (r : ℤ) = 1 := by exact_mod_cast hr1
        nlinarith [hz_sq, hrZ]
      · have hrZ : (r : ℤ) = (d : ℤ) - 1 := by omega
        nlinarith [hz_sq, hrZ]
    exact (mul_eq_zero.mp hdiff).resolve_left hd_ne
  have hz_bin : ∀ j : Fin d, z j = 0 ∨ z j = 1 := by
    intro j
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ (z i) ^ 2 - z i := fun i _ =>
      sub_nonneg.mpr (hge_lin i)
    have h0 : (z j) ^ 2 - z j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_eq j (Finset.mem_univ j)
    have hfac : z j * (z j - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  refine ⟨hr_cases, ?_⟩
  rcases hr_cases with hr1 | hrd
  · have hex : ∃ j₀ : Fin d, z j₀ = 1 := by
      by_contra hall
      push Not at hall
      have hall0 : ∀ j : Fin d, z j = 0 := fun j => (hz_bin j).resolve_right (hall j)
      have : ∑ j : Fin d, z j = 0 := Finset.sum_eq_zero fun j _ => hall0 j
      omega
    rcases hex with ⟨j₀, hj₀⟩
    refine ⟨u, j₀, ?_, Or.inl (by dsimp only [z] at hj₀; omega)⟩
    intro j hj
    rcases hz_bin j with hz0 | hz1
    · dsimp only [z] at hz0; omega
    · exfalso
      have hge2 : (2 : ℤ) ≤ ∑ i : Fin d, z i := by
        have hsub : ({j₀, j} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := z) hsub fun i _ _ => by
          rcases hz_bin i with h | h <;> omega
        rw [Finset.sum_pair (Ne.symm hj), hj₀, hz1] at hle
        linarith
      omega
  · have hex : ∃ j₀ : Fin d, z j₀ = 0 := by
      by_contra hall
      push Not at hall
      have hall1 : ∀ j : Fin d, z j = 1 := fun j => (hz_bin j).resolve_left (hall j)
      have htot : ∑ j : Fin d, z j = (d : ℤ) := by
        simp [hall1]
      omega
    rcases hex with ⟨j₀, hj₀⟩
    refine ⟨u + 1, j₀, ?_, Or.inr (by dsimp only [z] at hj₀; omega)⟩
    intro j hj
    rcases hz_bin j with hz0 | hz1
    · exfalso
      have hle : ∑ i : Fin d, z i ≤ (d : ℤ) - 2 := by
        have hcomp : ∑ i : Fin d, (1 - z i) ≥ 2 := by
          have hsub : ({j₀, j} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
          have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => 1 - z i) hsub fun i _ _ => by
            rcases hz_bin i with h | h <;> omega
          rw [Finset.sum_pair (Ne.symm hj), hj₀, hz0] at h1
          linarith
        rw [Finset.sum_sub_distrib] at hcomp
        simp at hcomp
        linarith
      omega
    · dsimp only [z] at hz1; omega

private lemma eisenstein_d6_rigidity (a b : ℤ) (a' b' : ℤ)
    (hα : ‖(a : ℂ) + (b : ℂ) * omega3‖ = 1)
    (hβ : ‖(a' : ℂ) + (b' : ℂ) * omega3‖ = 1)
    (h2a : (2 : ℤ) ∣ (a - a')) (h2b : (2 : ℤ) ∣ (b - b'))
    (h3 : (3 : ℤ) ∣ ((a - a') + (b - b'))) :
    (a : ℂ) + (b : ℂ) * omega3 = (a' : ℂ) + (b' : ℂ) * omega3 := by
  set x : ℤ := a - a'
  set y : ℤ := b - b'
  have hdiff : ((a : ℂ) + (b : ℂ) * omega3) - ((a' : ℂ) + (b' : ℂ) * omega3) =
      (x : ℂ) + (y : ℂ) * omega3 := by push_cast [x, y]; ring
  have hnorm_sq : ‖(x : ℂ) + (y : ℂ) * omega3‖ ^ 2 = ((x ^ 2 - x * y + y ^ 2 : ℤ) : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.intCast_im,
      Complex.add_im, Complex.mul_im, omega3_re, omega3_im]
    push_cast
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hle4 : x ^ 2 - x * y + y ^ 2 ≤ 4 := by
    have htri : ‖(x : ℂ) + (y : ℂ) * omega3‖ ≤ 2 := by
      rw [← hdiff]
      calc ‖((a : ℂ) + (b : ℂ) * omega3) - ((a' : ℂ) + (b' : ℂ) * omega3)‖
          ≤ ‖(a : ℂ) + (b : ℂ) * omega3‖ + ‖(a' : ℂ) + (b' : ℂ) * omega3‖ := norm_sub_le _ _
        _ = 2 := by rw [hα, hβ]; norm_num
    have hsq : ‖(x : ℂ) + (y : ℂ) * omega3‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg ((x : ℂ) + (y : ℂ) * omega3)]
    rw [hnorm_sq] at hsq
    exact_mod_cast hsq
  have hge0 : 0 ≤ x ^ 2 - x * y + y ^ 2 := by
    have : 0 ≤ (2 * x - y) ^ 2 + 3 * y ^ 2 := by positivity
    linarith
  rcases h2a with ⟨xa, hxa⟩
  rcases h2b with ⟨yb, hyb⟩
  rcases h3 with ⟨k, hk⟩
  have hdvd4 : (4 : ℤ) ∣ (x ^ 2 - x * y + y ^ 2) :=
    ⟨xa ^ 2 - xa * yb + yb ^ 2, by rw [hxa, hyb]; ring⟩
  have hdvd3 : (3 : ℤ) ∣ (x ^ 2 - x * y + y ^ 2) :=
    ⟨3 * k ^ 2 - x * y, by linear_combination (x + y + 3 * k) * hk⟩
  have h0 : x ^ 2 - x * y + y ^ 2 = 0 := by
    rcases hdvd4 with ⟨q4, hq4⟩
    rcases hdvd3 with ⟨q3, hq3⟩
    omega
  have hn0 : ‖(x : ℂ) + (y : ℂ) * omega3‖ = 0 := by
    have : ‖(x : ℂ) + (y : ℂ) * omega3‖ ^ 2 = 0 := by
      rw [hnorm_sq, h0]; norm_num
    exact sq_eq_zero_iff.mp this
  rw [← hdiff, norm_eq_zero, sub_eq_zero] at hn0
  exact hn0

private lemma order_twelve_empty_row_or_col (m : Fin 3 → Fin 4 → ℤ)
    (hodd : ∀ j : Fin 3, m j 2 = -m j 0 ∧ m j 3 = -m j 1)
    (hcol : ∀ k : Fin 4, ∑ j : Fin 3, m j k = 0)
    (hempty : (∃ j₀ : Fin 3, ∀ k : Fin 4, m j₀ k = 0) ∨ (∃ k₀ : Fin 4, ∀ j : Fin 3, m j k₀ = 0))
    (hne : ∃ j k, m j k ≠ 0) :
    (12 : ℝ) ≤ ‖∑ j : Fin 3, ∑ k : Fin 4, (m j k : ℂ) * omega3 ^ j.val * Complex.I ^ k.val‖ ^ 2 := by
  have hsum_simp :
      (∑ j : Fin 3, ∑ k : Fin 4, (m j k : ℂ) * omega3 ^ j.val * Complex.I ^ k.val) =
      2 * (((m 0 0 : ℂ) + (m 0 1 : ℂ) * Complex.I) +
           ((m 1 0 : ℂ) + (m 1 1 : ℂ) * Complex.I) * omega3 +
           ((m 2 0 : ℂ) + (m 2 1 : ℂ) * Complex.I) * omega3 ^ 2) := by
    simp only [Fin.sum_univ_three, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      pow_zero, pow_one, mul_one, hodd 0, hodd 1, hodd 2]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    have h3 : (3 : Fin 4).val = 3 := rfl
    simp only [h3, hI2, hI3]
    push_cast
    ring
  rw [hsum_simp, omega3_sq]
  have hc0 : m 0 0 + m 1 0 + m 2 0 = 0 := by
    simpa [Fin.sum_univ_three] using hcol 0
  have hc1 : m 0 1 + m 1 1 + m 2 1 = 0 := by
    simpa [Fin.sum_univ_three] using hcol 1
  have hne01 : ∃ j : Fin 3, m j 0 ≠ 0 ∨ m j 1 ≠ 0 := by
    rcases hne with ⟨j, k, hjk⟩
    refine ⟨j, ?_⟩
    fin_cases k
    · exact Or.inl hjk
    · exact Or.inr hjk
    · left; have h2 : m j 2 ≠ 0 := hjk; have := (hodd j).1; omega
    · right; have h3 : m j 3 ≠ 0 := hjk; have := (hodd j).2; omega
  have hre_im :
      let S : ℂ := 2 * (((m 0 0 : ℂ) + (m 0 1 : ℂ) * Complex.I) +
           ((m 1 0 : ℂ) + (m 1 1 : ℂ) * Complex.I) * omega3 +
           ((m 2 0 : ℂ) + (m 2 1 : ℂ) * Complex.I) * (-1 - omega3))
      ‖S‖ ^ 2 = (2 * (m 0 0 - m 2 0) - (m 1 0 - m 2 0) - Real.sqrt 3 * (m 1 1 - m 2 1)) ^ 2 +
                (2 * (m 0 1 - m 2 1) - (m 1 1 - m 2 1) + Real.sqrt 3 * (m 1 0 - m 2 0)) ^ 2 := by
    intro S
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : S.re = 2 * (m 0 0 - m 2 0) - (m 1 0 - m 2 0) - Real.sqrt 3 * (m 1 1 - m 2 1) := by
      dsimp only [S]
      simp [omega3_re, omega3_im]
      ring
    have him : S.im = 2 * (m 0 1 - m 2 1) - (m 1 1 - m 2 1) + Real.sqrt 3 * (m 1 0 - m 2 0) := by
      dsimp only [S]
      simp [omega3_re, omega3_im]
      ring
    rw [hre, him]
    ring
  rw [hre_im]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc0R : (m 0 0 : ℝ) + m 1 0 + m 2 0 = 0 := by exact_mod_cast hc0
  have hc1R : (m 0 1 : ℝ) + m 1 1 + m 2 1 = 0 := by exact_mod_cast hc1
  have hFin3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by
    intro j; fin_cases j <;> simp
  have hsq_pos : ∀ (a : ℤ), a ≠ 0 → 1 ≤ a ^ 2 := by
    intro a ha
    rcases lt_or_gt_of_ne ha with h | h <;> nlinarith
  rcases hempty with ⟨j₀, hj₀⟩ | ⟨k₀, hk₀⟩
  · rcases hFin3 j₀ with rfl | rfl | rfl
    · have h00 : m 0 0 = 0 := hj₀ 0
      have h01 : m 0 1 = 0 := hj₀ 1
      have h10 : m 2 0 = -m 1 0 := by omega
      have h11 : m 2 1 = -m 1 1 := by omega
      have hsq_ge : (1 : ℤ) ≤ m 1 0 ^ 2 + m 1 1 ^ 2 := by
        rcases hne01 with ⟨j, hj⟩
        rcases hFin3 j with rfl | rfl | rfl
        · rcases hj with h | h <;> omega
        · rcases hj with h | h
          · have := hsq_pos _ h; nlinarith [sq_nonneg (m 1 1)]
          · have := hsq_pos _ h; nlinarith [sq_nonneg (m 1 0)]
        · rcases hj with h | h
          · have h' : m 1 0 ≠ 0 := by omega
            have := hsq_pos _ h'; nlinarith [sq_nonneg (m 1 1)]
          · have h' : m 1 1 ≠ 0 := by omega
            have := hsq_pos _ h'; nlinarith [sq_nonneg (m 1 0)]
      have hsq_geR : (1 : ℝ) ≤ (m 1 0 : ℝ) ^ 2 + (m 1 1 : ℝ) ^ 2 := by exact_mod_cast hsq_ge
      have h00R : (m 0 0 : ℝ) = 0 := by exact_mod_cast h00
      have h01R : (m 0 1 : ℝ) = 0 := by exact_mod_cast h01
      have h10R : (m 2 0 : ℝ) = -(m 1 0 : ℝ) := by exact_mod_cast h10
      have h11R : (m 2 1 : ℝ) = -(m 1 1 : ℝ) := by exact_mod_cast h11
      rw [h00R, h01R, h10R, h11R]
      have hid : (2 * ((0 : ℝ) - -(m 1 0 : ℝ)) - ((m 1 0 : ℝ) - -(m 1 0 : ℝ)) -
            Real.sqrt 3 * ((m 1 1 : ℝ) - -(m 1 1 : ℝ))) ^ 2 +
          (2 * ((0 : ℝ) - -(m 1 1 : ℝ)) - ((m 1 1 : ℝ) - -(m 1 1 : ℝ)) +
            Real.sqrt 3 * ((m 1 0 : ℝ) - -(m 1 0 : ℝ))) ^ 2 =
          12 * ((m 1 0 : ℝ) ^ 2 + (m 1 1 : ℝ) ^ 2) := by
        ring_nf; rw [hsq3]; ring
      rw [hid]; linarith
    · have h10 : m 1 0 = 0 := hj₀ 0
      have h11 : m 1 1 = 0 := hj₀ 1
      have h20 : m 2 0 = -m 0 0 := by omega
      have h21 : m 2 1 = -m 0 1 := by omega
      have hsq_ge : (1 : ℤ) ≤ m 0 0 ^ 2 + m 0 1 ^ 2 := by
        rcases hne01 with ⟨j, hj⟩
        rcases hFin3 j with rfl | rfl | rfl
        · rcases hj with h | h
          · have := hsq_pos _ h; nlinarith [sq_nonneg (m 0 1)]
          · have := hsq_pos _ h; nlinarith [sq_nonneg (m 0 0)]
        · rcases hj with h | h <;> omega
        · rcases hj with h | h
          · have h' : m 0 0 ≠ 0 := by omega
            have := hsq_pos _ h'; nlinarith [sq_nonneg (m 0 1)]
          · have h' : m 0 1 ≠ 0 := by omega
            have := hsq_pos _ h'; nlinarith [sq_nonneg (m 0 0)]
      have hsq_geR : (1 : ℝ) ≤ (m 0 0 : ℝ) ^ 2 + (m 0 1 : ℝ) ^ 2 := by exact_mod_cast hsq_ge
      have h10R : (m 1 0 : ℝ) = 0 := by exact_mod_cast h10
      have h11R : (m 1 1 : ℝ) = 0 := by exact_mod_cast h11
      have h20R : (m 2 0 : ℝ) = -(m 0 0 : ℝ) := by exact_mod_cast h20
      have h21R : (m 2 1 : ℝ) = -(m 0 1 : ℝ) := by exact_mod_cast h21
      rw [h10R, h11R, h20R, h21R]
      have hid : (2 * ((m 0 0 : ℝ) - -(m 0 0 : ℝ)) - ((0 : ℝ) - -(m 0 0 : ℝ)) -
            Real.sqrt 3 * ((0 : ℝ) - -(m 0 1 : ℝ))) ^ 2 +
          (2 * ((m 0 1 : ℝ) - -(m 0 1 : ℝ)) - ((0 : ℝ) - -(m 0 1 : ℝ)) +
            Real.sqrt 3 * ((0 : ℝ) - -(m 0 0 : ℝ))) ^ 2 =
          12 * ((m 0 0 : ℝ) ^ 2 + (m 0 1 : ℝ) ^ 2) := by
        ring_nf; rw [hsq3]; ring
      rw [hid]; linarith
    · have h20 : m 2 0 = 0 := hj₀ 0
      have h21 : m 2 1 = 0 := hj₀ 1
      have h10 : m 1 0 = -m 0 0 := by omega
      have h11 : m 1 1 = -m 0 1 := by omega
      have hsq_ge : (1 : ℤ) ≤ m 0 0 ^ 2 + m 0 1 ^ 2 := by
        rcases hne01 with ⟨j, hj⟩
        rcases hFin3 j with rfl | rfl | rfl
        · rcases hj with h | h
          · have := hsq_pos _ h; nlinarith [sq_nonneg (m 0 1)]
          · have := hsq_pos _ h; nlinarith [sq_nonneg (m 0 0)]
        · rcases hj with h | h
          · have h' : m 0 0 ≠ 0 := by omega
            have := hsq_pos _ h'; nlinarith [sq_nonneg (m 0 1)]
          · have h' : m 0 1 ≠ 0 := by omega
            have := hsq_pos _ h'; nlinarith [sq_nonneg (m 0 0)]
        · rcases hj with h | h <;> omega
      have hsq_geR : (1 : ℝ) ≤ (m 0 0 : ℝ) ^ 2 + (m 0 1 : ℝ) ^ 2 := by exact_mod_cast hsq_ge
      have h20R : (m 2 0 : ℝ) = 0 := by exact_mod_cast h20
      have h21R : (m 2 1 : ℝ) = 0 := by exact_mod_cast h21
      have h10R : (m 1 0 : ℝ) = -(m 0 0 : ℝ) := by exact_mod_cast h10
      have h11R : (m 1 1 : ℝ) = -(m 0 1 : ℝ) := by exact_mod_cast h11
      rw [h20R, h21R, h10R, h11R]
      have hid : (2 * ((m 0 0 : ℝ) - 0) - (-(m 0 0 : ℝ) - 0) -
            Real.sqrt 3 * (-(m 0 1 : ℝ) - 0)) ^ 2 +
          (2 * ((m 0 1 : ℝ) - 0) - (-(m 0 1 : ℝ) - 0) +
            Real.sqrt 3 * (-(m 0 0 : ℝ) - 0)) ^ 2 =
          12 * ((m 0 0 : ℝ) ^ 2 + (m 0 1 : ℝ) ^ 2) := by
        ring_nf; rw [hsq3]; ring
      rw [hid]; linarith
  · have hcol_zero : (∀ j : Fin 3, m j 0 = 0) ∨ (∀ j : Fin 3, m j 1 = 0) := by
      fin_cases k₀
      · exact Or.inl hk₀
      · exact Or.inr hk₀
      · left; intro j; have h2 : m j 2 = 0 := hk₀ j; have := (hodd j).1; omega
      · right; intro j; have h3 : m j 3 = 0 := hk₀ j; have := (hodd j).2; omega
    rcases hcol_zero with hz0 | hz1
    · have hq : (1 : ℤ) ≤ m 0 1 ^ 2 + m 0 1 * m 1 1 + m 1 1 ^ 2 := by
        have hnz : m 0 1 ≠ 0 ∨ m 1 1 ≠ 0 := by
          rcases hne01 with ⟨j, hj⟩
          have hj1 : m j 1 ≠ 0 := hj.resolve_left (by simp [hz0 j])
          fin_cases j
          · left; exact hj1
          · right; exact hj1
          · have h2 : m 2 1 ≠ 0 := hj1
            by_contra hall
            push Not at hall
            omega
        have h2 : 2 * (m 0 1 ^ 2 + m 0 1 * m 1 1 + m 1 1 ^ 2) =
            m 0 1 ^ 2 + m 1 1 ^ 2 + (m 0 1 + m 1 1) ^ 2 := by ring
        rcases hnz with h | h
        · have := hsq_pos _ h
          nlinarith [sq_nonneg (m 1 1), sq_nonneg (m 0 1 + m 1 1)]
        · have := hsq_pos _ h
          nlinarith [sq_nonneg (m 0 1), sq_nonneg (m 0 1 + m 1 1)]
      have hqR : (1 : ℝ) ≤ (m 0 1 : ℝ) ^ 2 + (m 0 1 : ℝ) * (m 1 1 : ℝ) + (m 1 1 : ℝ) ^ 2 := by
        exact_mod_cast hq
      have h00R : (m 0 0 : ℝ) = 0 := by exact_mod_cast hz0 0
      have h10R : (m 1 0 : ℝ) = 0 := by exact_mod_cast hz0 1
      have h20R : (m 2 0 : ℝ) = 0 := by exact_mod_cast hz0 2
      have h21R : (m 2 1 : ℝ) = -(m 0 1 : ℝ) - (m 1 1 : ℝ) := by linarith
      rw [h00R, h10R, h20R, h21R]
      have hid : (2 * ((0 : ℝ) - 0) - (0 - 0) - Real.sqrt 3 * ((m 1 1 : ℝ) - (-(m 0 1 : ℝ) - (m 1 1 : ℝ)))) ^ 2 +
          (2 * ((m 0 1 : ℝ) - (-(m 0 1 : ℝ) - (m 1 1 : ℝ))) - ((m 1 1 : ℝ) - (-(m 0 1 : ℝ) - (m 1 1 : ℝ))) +
            Real.sqrt 3 * (0 - 0)) ^ 2 =
          12 * ((m 0 1 : ℝ) ^ 2 + (m 0 1 : ℝ) * (m 1 1 : ℝ) + (m 1 1 : ℝ) ^ 2) := by
        ring_nf
        rw [hsq3]
        ring
      rw [hid]
      linarith
    · have hq : (1 : ℤ) ≤ m 0 0 ^ 2 + m 0 0 * m 1 0 + m 1 0 ^ 2 := by
        have hnz : m 0 0 ≠ 0 ∨ m 1 0 ≠ 0 := by
          rcases hne01 with ⟨j, hj⟩
          have hj0 : m j 0 ≠ 0 := hj.resolve_right (by simp [hz1 j])
          fin_cases j
          · left; exact hj0
          · right; exact hj0
          · have h2 : m 2 0 ≠ 0 := hj0
            by_contra hall
            push Not at hall
            omega
        have h2 : 2 * (m 0 0 ^ 2 + m 0 0 * m 1 0 + m 1 0 ^ 2) =
            m 0 0 ^ 2 + m 1 0 ^ 2 + (m 0 0 + m 1 0) ^ 2 := by ring
        rcases hnz with h | h
        · have := hsq_pos _ h
          nlinarith [sq_nonneg (m 1 0), sq_nonneg (m 0 0 + m 1 0)]
        · have := hsq_pos _ h
          nlinarith [sq_nonneg (m 0 0), sq_nonneg (m 0 0 + m 1 0)]
      have hqR : (1 : ℝ) ≤ (m 0 0 : ℝ) ^ 2 + (m 0 0 : ℝ) * (m 1 0 : ℝ) + (m 1 0 : ℝ) ^ 2 := by
        exact_mod_cast hq
      have h01R : (m 0 1 : ℝ) = 0 := by exact_mod_cast hz1 0
      have h11R : (m 1 1 : ℝ) = 0 := by exact_mod_cast hz1 1
      have h21R : (m 2 1 : ℝ) = 0 := by exact_mod_cast hz1 2
      have h20R : (m 2 0 : ℝ) = -(m 0 0 : ℝ) - (m 1 0 : ℝ) := by linarith
      rw [h01R, h11R, h21R, h20R]
      have hid : (2 * ((m 0 0 : ℝ) - (-(m 0 0 : ℝ) - (m 1 0 : ℝ))) - ((m 1 0 : ℝ) - (-(m 0 0 : ℝ) - (m 1 0 : ℝ))) -
            Real.sqrt 3 * (0 - 0)) ^ 2 +
          (2 * ((0 : ℝ) - 0) - (0 - 0) + Real.sqrt 3 * ((m 1 0 : ℝ) - (-(m 0 0 : ℝ) - (m 1 0 : ℝ)))) ^ 2 =
          12 * ((m 0 0 : ℝ) ^ 2 + (m 0 0 : ℝ) * (m 1 0 : ℝ) + (m 1 0 : ℝ) ^ 2) := by
        ring_nf
        rw [hsq3]
        ring
      rw [hid]
      linarith

private lemma order_twelve_counterexample :
    ∃ (m : Fin 3 → Fin 4 → ℤ),
      (∀ j : Fin 3, m j 2 = -m j 0 ∧ m j 3 = -m j 1) ∧
      (∀ k : Fin 4, ∑ j : Fin 3, m j k = 0) ∧
      (∃ j k, m j k ≠ 0) ∧
      (∀ (j : Fin 3) (k : Fin 4),
        0 ≤ ((![2, 1, 1] j : ℤ) * (![3, 2, 2, 2] k : ℤ) + m j k)) ∧
      ‖(1 : ℂ) + ∑ j : Fin 3, ∑ k : Fin 4, (m j k : ℂ) * omega3 ^ j.val * Complex.I ^ k.val‖ ^ 2 =
        25 - 14 * Real.sqrt 3 ∧
      25 - 14 * Real.sqrt 3 < 1 := by
  let m : Fin 3 → Fin 4 → ℤ := ![![0, 1, 0, -1], ![-1, 0, 1, 0], ![1, -1, -1, 1]]
  refine ⟨m, ?_, ?_, ⟨0, 1, by decide⟩, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> decide
  · intro k; fin_cases k <;> decide
  · intro j k; fin_cases j <;> fin_cases k <;> decide
  · have hsum : (1 : ℂ) + ∑ j : Fin 3, ∑ k : Fin 4,
        (m j k : ℂ) * omega3 ^ j.val * Complex.I ^ k.val =
        ((1 - Real.sqrt 3 : ℝ) : ℂ) + ((3 - 2 * Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
      simp only [Fin.sum_univ_three, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
        pow_zero, pow_one, mul_one, m, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
      have h3 : (3 : Fin 4).val = 3 := rfl
      simp only [h3, hI2, hI3, omega3_sq]
      apply Complex.ext <;> simp [omega3_re, omega3_im] <;> ring
    rw [hsum, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im, mul_zero, mul_one, sub_zero, add_zero,
      zero_add]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpos : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    nlinarith

/-- Target 07 (Lemma 7.1, Props. 7.2–7.3, §7.4): Mean-square trigonometric/Gaussian inequality
Eq. (7.2) with explicit constant, Parseval root-multiplicity rigidity (`d ∑ m_j² = n² + d - 1`)
forcing `n ≡ ±1 (mod d)` and unique extra/missing root, Eisenstein `d = 6` unit-distance
rigidity (`|α - β|² ≤ 4 < 6`), and the mixed order-12 dichotomy of Eq. (7.5) (distance `≥ 2√3`
with an empty row or column vs. explicit `(2,1,1) × (3,2,2,2)` local counterexample with squared
trace norm `25 - 14√3 < 1`). -/
theorem t07_real_axis_mean_square_parseval_and_order_twelve :
    (∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 1 ≤ T → ∀ (ι : Type) (s : Finset ι)
      (lam : ι → ℝ) (d : ι → ℂ),
      (1 / T) * ∫ t in T..(2 * T), ‖∑ i ∈ s, d i * Complex.exp (-Complex.I * (t : ℂ) * (lam i : ℂ))‖ ^ 2 ≤
        C * ∑ j ∈ s.image (fun i => Int.floor (lam i)),
          (∑ i ∈ s.filter (fun i => Int.floor (lam i) = j), ‖d i‖) ^ 2) ∧
    (∀ (d n : ℕ) (m : Fin d → ℕ), 2 ≤ d → ¬ (d ∣ n) →
      ∑ j : Fin d, m j = n → d * ∑ j : Fin d, (m j) ^ 2 = n ^ 2 + d - 1 →
      (n % d = 1 ∨ n % d = d - 1) ∧
      ∃ (u : ℕ) (j₀ : Fin d),
        (∀ j : Fin d, j ≠ j₀ → m j = u) ∧ (m j₀ = u + 1 ∨ u = m j₀ + 1)) ∧
    (∀ (a b : ℤ),
      let α : ℂ := (a : ℂ) + (b : ℂ) * omega3
      ∀ (a' b' : ℤ),
      let β : ℂ := (a' : ℂ) + (b' : ℂ) * omega3
      ‖α‖ = 1 → ‖β‖ = 1 →
      (2 : ℤ) ∣ (a - a') → (2 : ℤ) ∣ (b - b') → (3 : ℤ) ∣ ((a - a') + (b - b')) →
      α = β) ∧
    (∀ (m : Fin 3 → Fin 4 → ℤ),
      (∀ j : Fin 3, m j 2 = -m j 0 ∧ m j 3 = -m j 1) →
      (∀ k : Fin 4, ∑ j : Fin 3, m j k = 0) →
      ((∃ j₀ : Fin 3, ∀ k : Fin 4, m j₀ k = 0) ∨ (∃ k₀ : Fin 4, ∀ j : Fin 3, m j k₀ = 0)) →
      (∃ j k, m j k ≠ 0) →
      (12 : ℝ) ≤ ‖∑ j : Fin 3, ∑ k : Fin 4, (m j k : ℂ) * omega3 ^ j.val * Complex.I ^ k.val‖ ^ 2) ∧
    (∃ (m : Fin 3 → Fin 4 → ℤ),
      (∀ j : Fin 3, m j 2 = -m j 0 ∧ m j 3 = -m j 1) ∧
      (∀ k : Fin 4, ∑ j : Fin 3, m j k = 0) ∧
      (∃ j k, m j k ≠ 0) ∧
      (∀ (j : Fin 3) (k : Fin 4),
        0 ≤ ((![2, 1, 1] j : ℤ) * (![3, 2, 2, 2] k : ℤ) + m j k)) ∧
      ‖(1 : ℂ) + ∑ j : Fin 3, ∑ k : Fin 4, (m j k : ℂ) * omega3 ^ j.val * Complex.I ^ k.val‖ ^ 2 =
        25 - 14 * Real.sqrt 3 ∧
      25 - 14 * Real.sqrt 3 < 1) := by
  exact ⟨mean_square_trig_ineq,
    parseval_root_multiplicity_rigidity,
    eisenstein_d6_rigidity,
    order_twelve_empty_row_or_col,
    order_twelve_counterexample⟩

end ArtinHolomorphy
