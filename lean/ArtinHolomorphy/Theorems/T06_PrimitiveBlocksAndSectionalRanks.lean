-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ArtinHolomorphy.Core.Basic
import ArtinHolomorphy.Theorems.T01_GroupClassesAndSections
import ArtinHolomorphy.Theorems.T03_StrongTransferAssembly
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace ArtinHolomorphy

open scoped BigOperators Pointwise

/-! ### Part 1: Lemma 6.1 Sign-Parity and Gaussian-Unit Trace Identification (`d = 2, 4`) -/

private lemma neg_one_pow_eq_iff_parity (k₁ k₂ : ℕ) :
    ((-1 : ℂ) ^ k₁ = (-1 : ℂ) ^ k₂) → k₁ % 2 = k₂ % 2 := by
  intro h
  have h1 : (-1 : ℂ) ^ k₁ = if k₁ % 2 = 0 then 1 else -1 := by
    rcases Nat.even_or_odd k₁ with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have : (m + m) % 2 = 0 := by omega
      simp only [this, ↓reduceIte]; rw [← two_mul, pow_mul]; norm_num
    · have : (2 * m + 1) % 2 ≠ 0 := by omega
      simp only [this, ↓reduceIte]; rw [pow_succ, pow_mul]; norm_num
  have h2 : (-1 : ℂ) ^ k₂ = if k₂ % 2 = 0 then 1 else -1 := by
    rcases Nat.even_or_odd k₂ with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have : (m + m) % 2 = 0 := by omega
      simp only [this, ↓reduceIte]; rw [← two_mul, pow_mul]; norm_num
    · have : (2 * m + 1) % 2 ≠ 0 := by omega
      simp only [this, ↓reduceIte]; rw [pow_succ, pow_mul]; norm_num
  rw [h1, h2] at h
  by_cases hp1 : k₁ % 2 = 0 <;> by_cases hp2 : k₂ % 2 = 0
  · omega
  · simp only [hp1, hp2, ↓reduceIte] at h
    norm_num at h
  · simp only [hp1, hp2, ↓reduceIte] at h
    norm_num at h
  · omega

private lemma lemma_6_1_d2
    (n : ℕ) (a b : Fin n → ℂ)
    (ha : ∀ i, a i = 1 ∨ a i = -1) (hb : ∀ i, b i = 1 ∨ b i = -1)
    (hprod : ∏ i, a i = ∏ i, b i) (hna : ‖∑ i, a i‖ = 1) (hnb : ‖∑ i, b i‖ = 1) :
    ∑ i, a i = ∑ i, b i := by
  classical
  have hdecomp : ∀ (f : Fin n → ℂ), (∀ i, f i = 1 ∨ f i = -1) →
      let k := (Finset.univ.filter (fun i : Fin n => f i = -1)).card
      (∑ i, f i = (((n : ℤ) - 2 * (k : ℤ)) : ℂ)) ∧ (∏ i, f i = (-1 : ℂ) ^ k) := by
    intro f hf
    dsimp only
    let Sneg := Finset.univ.filter (fun i : Fin n => f i = -1)
    let Spos := Finset.univ.filter (fun i : Fin n => f i ≠ -1)
    have hdisj : Disjoint Sneg Spos := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hunion : Sneg ∪ Spos = Finset.univ := Finset.filter_union_filter_not_eq _ _
    have hpos_val : ∀ i ∈ Spos, f i = 1 := fun i hi =>
      (hf i).resolve_right (Finset.mem_filter.mp hi).2
    have hneg_val : ∀ i ∈ Sneg, f i = -1 := fun i hi => (Finset.mem_filter.mp hi).2
    have hcard_sum : Sneg.card + Spos.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    constructor
    · conv_lhs => rw [← hunion]
      rw [Finset.sum_union hdisj, Finset.sum_congr rfl hneg_val,
        Finset.sum_congr rfl hpos_val, Finset.sum_const, Finset.sum_const]
      simp only [nsmul_eq_mul, mul_neg_one, mul_one]
      have hcast : (Spos.card : ℂ) = (n : ℂ) - (Sneg.card : ℂ) := by
        have : (Sneg.card : ℂ) + (Spos.card : ℂ) = (n : ℂ) := by exact_mod_cast hcard_sum
        linear_combination this
      rw [hcast]
      change -(Sneg.card : ℂ) + ((n : ℂ) - (Sneg.card : ℂ)) = (((n : ℤ) - 2 * (Sneg.card : ℤ)) : ℂ)
      push_cast
      ring
    · conv_lhs => rw [← hunion]
      rw [Finset.prod_union hdisj, Finset.prod_congr rfl hneg_val,
        Finset.prod_congr rfl hpos_val, Finset.prod_const, Finset.prod_const, one_pow, mul_one]
  obtain ⟨hsa, hpa⟩ := hdecomp a ha
  obtain ⟨hsb, hpb⟩ := hdecomp b hb
  set ka := (Finset.univ.filter (fun i : Fin n => a i = -1)).card
  set kb := (Finset.univ.filter (fun i : Fin n => b i = -1)).card
  rw [hpa, hpb] at hprod
  have hpar : ka % 2 = kb % 2 := neg_one_pow_eq_iff_parity ka kb hprod
  have hnorm_int : ∀ z : ℤ, ‖(z : ℂ)‖ = 1 → z = 1 ∨ z = -1 := by
    intro z hz
    rw [Complex.norm_intCast] at hz
    have habs : |(z : ℝ)| = 1 := hz
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with h1 | h2
    · left; exact_mod_cast h1
    · right; exact_mod_cast h2
  have hsa' : ∑ i, a i = (((n : ℤ) - 2 * (ka : ℤ) : ℤ) : ℂ) := by
    rw [hsa]; push_cast; rfl
  have hsb' : ∑ i, b i = (((n : ℤ) - 2 * (kb : ℤ) : ℤ) : ℂ) := by
    rw [hsb]; push_cast; rfl
  rw [hsa'] at hna
  rw [hsb'] at hnb
  have hza : (n : ℤ) - 2 * ka = 1 ∨ (n : ℤ) - 2 * ka = -1 := hnorm_int _ hna
  have hzb : (n : ℤ) - 2 * kb = 1 ∨ (n : ℤ) - 2 * kb = -1 := hnorm_int _ hnb
  have heq : (n : ℤ) - 2 * ka = (n : ℤ) - 2 * kb := by omega
  rw [hsa', hsb', heq]

private lemma lemma_6_1_d4
    (n : ℕ) (a b : Fin n → ℂ)
    (ha : ∀ i, a i ^ 4 = 1) (hb : ∀ i, b i ^ 4 = 1)
    (hreal : (Finset.univ.filter (fun i => a i ^ 2 = 1)).card =
      (Finset.univ.filter (fun i => b i ^ 2 = 1)).card)
    (hprod : ∏ i, a i = ∏ i, b i) (hna : ‖∑ i, a i‖ = 1) (hnb : ‖∑ i, b i‖ = 1) :
    ∑ i, a i = ∑ i, b i := by
  classical
  have hcases : ∀ z : ℂ, z ^ 4 = 1 → z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I := by
    intro z hz
    have hsq : (z ^ 2 - 1) * (z ^ 2 + 1) = 0 := by linear_combination hz
    rcases mul_eq_zero.mp hsq with h1 | h2
    · have : z ^ 2 = 1 ^ 2 := by linear_combination h1
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with rfl | rfl
      · left; rfl
      · right; left; rfl
    · have : z ^ 2 = Complex.I ^ 2 := by
        rw [Complex.I_sq]; linear_combination h2
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with rfl | rfl
      · right; right; left; rfl
      · right; right; right; rfl
  set m := (Finset.univ.filter (fun i : Fin n => a i ^ 2 = 1)).card
  have hdecomp : ∀ (f : Fin n → ℂ), (∀ i, f i ^ 4 = 1) →
      (Finset.univ.filter (fun i => f i ^ 2 = 1)).card = m →
      let rn := (Finset.univ.filter (fun i : Fin n => f i = -1)).card
      let jn := (Finset.univ.filter (fun i : Fin n => f i = -Complex.I)).card
      rn ≤ m ∧ jn ≤ n - m ∧ m ≤ n ∧
      (∑ i, f i = (((m : ℤ) - 2 * (rn : ℤ)) : ℂ) +
        ((((n - m : ℕ) : ℤ) - 2 * (jn : ℤ)) : ℂ) * Complex.I) ∧
      (∏ i, f i = Complex.I ^ (n - m) * (-1 : ℂ) ^ (rn + jn)) := by
    intro f hf hm
    dsimp only
    let S1 := Finset.univ.filter (fun i : Fin n => f i = 1)
    let Sm1 := Finset.univ.filter (fun i : Fin n => f i = -1)
    let SI := Finset.univ.filter (fun i : Fin n => f i = Complex.I)
    let SmI := Finset.univ.filter (fun i : Fin n => f i = -Complex.I)
    let Sreal := Finset.univ.filter (fun i : Fin n => f i ^ 2 = 1)
    let Simag := Finset.univ.filter (fun i : Fin n => f i ^ 2 ≠ 1)
    have hI_ne1 : Complex.I ≠ (1 : ℂ) := by intro h; have := congrArg Complex.im h; simp at this
    have hI_nem1 : Complex.I ≠ (-1 : ℂ) := by intro h; have := congrArg Complex.im h; simp at this
    have hmI_ne1 : -Complex.I ≠ (1 : ℂ) := by intro h; have := congrArg Complex.im h; simp at this
    have hmI_nem1 : -Complex.I ≠ (-1 : ℂ) := by intro h; have := congrArg Complex.im h; simp at this
    have hI_nemI : Complex.I ≠ -Complex.I := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have h1_nem1 : (1 : ℂ) ≠ -1 := by norm_num
    have hSreal_eq : S1 ∪ Sm1 = Sreal := by
      ext i; simp only [S1, Sm1, Sreal, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (h | h) <;> rw [h] <;> norm_num
      · intro h; exact sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using h)
    have hSimag_eq : SI ∪ SmI = Simag := by
      ext i; simp only [SI, SmI, Simag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (h | h) <;> rw [h] <;> simp <;> norm_num
      · intro h
        rcases hcases (f i) (hf i) with h1 | h2 | h3 | h4
        · exfalso; exact h (by rw [h1]; norm_num)
        · exfalso; exact h (by rw [h2]; norm_num)
        · left; exact h3
        · right; exact h4
    have hd1 : Disjoint S1 Sm1 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h1_nem1 (h1.symm.trans h2))
    have hd2 : Disjoint SI SmI := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => hI_nemI (h1.symm.trans h2))
    have hd3 : Disjoint Sreal Simag := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hunion : Sreal ∪ Simag = Finset.univ := Finset.filter_union_filter_not_eq _ _
    have hcard_real : S1.card + Sm1.card = m := by
      rw [← Finset.card_union_of_disjoint hd1, hSreal_eq, hm]
    have hcard_tot : m + Simag.card = n := by
      rw [← hm, ← Finset.card_union_of_disjoint hd3, hunion, Finset.card_univ, Fintype.card_fin]
    have hmn : m ≤ n := by omega
    have hcard_imag : SI.card + SmI.card = n - m := by
      rw [← Finset.card_union_of_disjoint hd2, hSimag_eq]; omega
    have hrn_le : Sm1.card ≤ m := by omega
    have hjn_le : SmI.card ≤ n - m := by omega
    refine ⟨hrn_le, hjn_le, hmn, ?_, ?_⟩
    · conv_lhs => rw [← hunion]
      rw [Finset.sum_union hd3, ← hSreal_eq, ← hSimag_eq,
        Finset.sum_union hd1, Finset.sum_union hd2]
      rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2),
        Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2),
        Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2),
        Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2)]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]
      have hc1 : (S1.card : ℂ) = (m : ℂ) - (Sm1.card : ℂ) := by
        have : (S1.card : ℂ) + (Sm1.card : ℂ) = (m : ℂ) := by exact_mod_cast hcard_real
        linear_combination this
      have hc2 : (SI.card : ℂ) = ((n - m : ℕ) : ℂ) - (SmI.card : ℂ) := by
        have : (SI.card : ℂ) + (SmI.card : ℂ) = ((n - m : ℕ) : ℂ) := by exact_mod_cast hcard_imag
        linear_combination this
      rw [hc1, hc2]
      change ((m : ℂ) - (Sm1.card : ℂ) + -(Sm1.card : ℂ)) +
        ((((n - m : ℕ) : ℂ) - (SmI.card : ℂ)) * Complex.I + -((SmI.card : ℂ) * Complex.I)) =
        (((m : ℤ) - 2 * (Sm1.card : ℤ)) : ℂ) +
        ((((n - m : ℕ) : ℤ) - 2 * (SmI.card : ℤ)) : ℂ) * Complex.I
      push_cast
      ring
    · conv_lhs => rw [← hunion]
      rw [Finset.prod_union hd3, ← hSreal_eq, ← hSimag_eq,
        Finset.prod_union hd1, Finset.prod_union hd2]
      rw [Finset.prod_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2),
        Finset.prod_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2),
        Finset.prod_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2),
        Finset.prod_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2)]
      simp only [Finset.prod_const, one_pow, one_mul]
      have hnegI : (-Complex.I) ^ SmI.card = (-1 : ℂ) ^ SmI.card * Complex.I ^ SmI.card := by
        rw [← mul_pow, neg_one_mul]
      rw [hnegI]
      change (-1 : ℂ) ^ Sm1.card * (Complex.I ^ SI.card * ((-1 : ℂ) ^ SmI.card * Complex.I ^ SmI.card)) =
        Complex.I ^ (n - m) * (-1 : ℂ) ^ (Sm1.card + SmI.card)
      rw [pow_add (-1 : ℂ), ← hcard_imag, pow_add Complex.I]
      ring
  obtain ⟨_, _, _, hsa, hpa⟩ := hdecomp a ha rfl
  obtain ⟨_, _, _, hsb, hpb⟩ := hdecomp b hb hreal.symm
  set rna := (Finset.univ.filter (fun i : Fin n => a i = -1)).card
  set jna := (Finset.univ.filter (fun i : Fin n => a i = -Complex.I)).card
  set rnb := (Finset.univ.filter (fun i : Fin n => b i = -1)).card
  set jnb := (Finset.univ.filter (fun i : Fin n => b i = -Complex.I)).card
  rw [hpa, hpb] at hprod
  have hIpow_ne : Complex.I ^ (n - m) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hneg_eq : (-1 : ℂ) ^ (rna + jna) = (-1 : ℂ) ^ (rnb + jnb) := mul_left_cancel₀ hIpow_ne hprod
  have hpar : (rna + jna) % 2 = (rnb + jnb) % 2 := neg_one_pow_eq_iff_parity _ _ hneg_eq
  have hnorm_gauss : ∀ x y : ℤ, ‖(x : ℂ) + (y : ℂ) * Complex.I‖ = 1 → x ^ 2 + y ^ 2 = 1 := by
    intro x y hxy
    have hsq : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = 1 := by rw [hxy]; norm_num
    rw [Complex.sq_norm, Complex.normSq_apply] at hsq
    simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.intCast_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add] at hsq
    have hcast : ((x ^ 2 + y ^ 2 : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hcast
  set xa : ℤ := (m : ℤ) - 2 * (rna : ℤ)
  set ya : ℤ := ((n - m : ℕ) : ℤ) - 2 * (jna : ℤ)
  set xb : ℤ := (m : ℤ) - 2 * (rnb : ℤ)
  set yb : ℤ := ((n - m : ℕ) : ℤ) - 2 * (jnb : ℤ)
  have hsa' : ∑ i, a i = (xa : ℂ) + (ya : ℂ) * Complex.I := by
    rw [hsa]; simp only [xa, ya]; push_cast; rfl
  have hsb' : ∑ i, b i = (xb : ℂ) + (yb : ℂ) * Complex.I := by
    rw [hsb]; simp only [xb, yb]; push_cast; rfl
  rw [hsa'] at hna
  rw [hsb'] at hnb
  have hsqa : xa ^ 2 + ya ^ 2 = 1 := hnorm_gauss xa ya hna
  have hsqb : xb ^ 2 + yb ^ 2 = 1 := hnorm_gauss xb yb hnb
  have hunit : ∀ x y : ℤ, x ^ 2 + y ^ 2 = 1 →
      ((x = 1 ∨ x = -1) ∧ y = 0) ∨ (x = 0 ∧ (y = 1 ∨ y = -1)) := by
    intro x y h
    have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y, sq_nonneg (x + 1)]
    have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg (x - 1)]
    have hy1 : -1 ≤ y := by nlinarith [sq_nonneg x, sq_nonneg (y + 1)]
    have hy2 : y ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg (y - 1)]
    interval_cases x <;> interval_cases y <;> first | (exfalso; omega) | decide
  rcases hunit xa ya hsqa with ⟨hxa, hya⟩ | ⟨hxa, hya⟩ <;>
    rcases hunit xb yb hsqb with ⟨hxb, hyb⟩ | ⟨hxb, hyb⟩
  · have heq : xa = xb ∧ ya = yb := by omega
    rw [hsa', hsb', heq.1, heq.2]
  · exfalso; omega
  · exfalso; omega
  · have heq : xa = xb ∧ ya = yb := by omega
    rw [hsa', hsb', heq.1, heq.2]

/-! ### Part 2: Non-Metacyclicity of `ExtraSpecialT` and Hereditary Closure (§6.2) -/

private lemma isMetacyclic_of_section {H G : Type*} [Group H] [Group G]
    (hsec : IsSectionOf H G) (hG : IsMetacyclic G) : IsMetacyclic H := by
  rcases hG with ⟨N, hNnorm, hNcyc, hQcyc⟩
  rcases hsec with ⟨K, M, hMnorm, ⟨e⟩⟩
  -- Step 1: `K` is metacyclic via `N_K = N.subgroupOf K`.
  let NK : Subgroup K := N.subgroupOf K
  have hNK_norm : NK.Normal := Subgroup.Normal.subgroupOf hNnorm K
  have hNK_cyc : IsCyclic NK := by
    let f : NK →* N :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hf_inj : Function.Injective f := fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (fun x : N => x.1) h))
    have : IsCyclic f.range := inferInstance
    let eNK : f.range ≃* NK := (MulEquiv.ofBijective f.rangeRestrict
      ⟨fun a b h => hf_inj (congrArg (fun x : f.range => x.1) h), MonoidHom.rangeRestrict_surjective f⟩).symm
    exact isCyclic_of_surjective eNK eNK.surjective
  have hKQ_cyc : IsCyclic (K ⧸ NK) := by
    let g : K →* G ⧸ N := (QuotientGroup.mk' N).comp K.subtype
    have hker : g.ker = NK := by
      ext k
      simp [g, NK, Subgroup.mem_subgroupOf, QuotientGroup.eq_one_iff]
    let e1 : K ⧸ NK ≃* g.range :=
      (QuotientGroup.quotientMulEquivOfEq hker.symm).trans (QuotientGroup.quotientKerEquivRange g)
    have : IsCyclic g.range := inferInstance
    exact isCyclic_of_surjective e1.symm e1.symm.surjective
  -- Step 2: `K ⧸ M` is metacyclic via `N' = NK.map (QuotientGroup.mk' M)`.
  let N' : Subgroup (K ⧸ M) := NK.map (QuotientGroup.mk' M)
  have hN'_norm : N'.Normal := Subgroup.Normal.map hNK_norm (QuotientGroup.mk' M) (QuotientGroup.mk'_surjective M)
  have hN'_cyc : IsCyclic N' := by
    let f : NK →* N' :=
      { toFun := fun x => ⟨QuotientGroup.mk' M x.1, ⟨x.1, x.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun a b => Subtype.ext (map_mul _ _ _) }
    have hf_surj : Function.Surjective f := by
      rintro ⟨y, ⟨x, hx, rfl⟩⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    exact isCyclic_of_surjective f hf_surj
  have hQ'_cyc : IsCyclic ((K ⧸ M) ⧸ N') := by
    let q : K →* (K ⧸ M) ⧸ N' := (QuotientGroup.mk' N').comp (QuotientGroup.mk' M)
    have hq_surj : Function.Surjective q :=
      (QuotientGroup.mk'_surjective N').comp (QuotientGroup.mk'_surjective M)
    have hNK_le : ∀ x ∈ NK, q x = 1 := by
      intro x hx
      show QuotientGroup.mk' N' (QuotientGroup.mk' M x) = 1
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact ⟨x, hx, rfl⟩
    let qbar : (K ⧸ NK) →* (K ⧸ M) ⧸ N' := QuotientGroup.lift NK q hNK_le
    have hqbar_surj : Function.Surjective qbar := by
      intro y
      obtain ⟨k, rfl⟩ := hq_surj y
      exact ⟨QuotientGroup.mk k, rfl⟩
    exact isCyclic_of_surjective qbar hqbar_surj
  -- Step 3: Transport along `e : K ⧸ M ≃* H`.
  let NH : Subgroup H := N'.map e.toMonoidHom
  have hNH_norm : NH.Normal := Subgroup.Normal.map hN'_norm e.toMonoidHom e.surjective
  refine ⟨NH, hNH_norm, ?_, ?_⟩
  · let f : N' →* NH :=
      { toFun := fun x => ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one e)
        map_mul' := fun a b => Subtype.ext (map_mul e _ _) }
    exact isCyclic_of_surjective f (by rintro ⟨_, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩)
  · let q : K ⧸ M →* H ⧸ NH := (QuotientGroup.mk' NH).comp e.toMonoidHom
    have hq_surj : Function.Surjective q := (QuotientGroup.mk'_surjective NH).comp e.surjective
    have hN'_le : ∀ x ∈ N', q x = 1 := by
      intro x hx
      show QuotientGroup.mk' NH (e x) = 1
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact ⟨x, hx, rfl⟩
    let qbar : ((K ⧸ M) ⧸ N') →* H ⧸ NH := QuotientGroup.lift N' q hN'_le
    exact isCyclic_of_surjective qbar (fun y => by obtain ⟨x, rfl⟩ := hq_surj y; exact ⟨QuotientGroup.mk x, rfl⟩)

private lemma not_isMetacyclic_extraSpecialT : ¬ IsMetacyclic ExtraSpecialT := by
  rintro ⟨N, hNnorm, hNcyc, hQcyc⟩
  have hcard_le3 : ∀ (A : Type) [Group A] [Finite A], IsCyclic A → (∀ x : A, x ^ 3 = 1) →
      Nat.card A ≤ 3 := by
    intro A _ _ hA h3
    obtain ⟨g, hg⟩ := hA.exists_generator
    have hord : orderOf g = Nat.card A := orderOf_eq_card_of_forall_mem_zpowers hg
    have hdvd : orderOf g ∣ 3 := orderOf_dvd_of_pow_eq_one (h3 g)
    rw [← hord]
    exact Nat.le_of_dvd (by norm_num) hdvd
  have hN_le : Nat.card N ≤ 3 :=
    hcard_le3 N hNcyc (fun x => Subtype.ext (pow_three_extraSpecialT x.1))
  have hQ_le : Nat.card (ExtraSpecialT ⧸ N) ≤ 3 :=
    hcard_le3 (ExtraSpecialT ⧸ N) hQcyc (fun q => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
      rw [← map_pow, pow_three_extraSpecialT, map_one])
  have hmul : Nat.card N * Nat.card (ExtraSpecialT ⧸ N) = Nat.card ExtraSpecialT :=
    Subgroup.card_mul_index N
  rw [card_extraSpecialT] at hmul
  nlinarith

/-! ### Part 3: §6.4 Abelian Modular Alternating-Form Exclusion -/

/-- Any ring involution `σ` of a finite field `R` of size `p ^ n` (`CharP R p`) is either
the identity or a Frobenius power `x ↦ x ^ (p ^ m)`. -/
private lemma finite_field_involution_eq_id_or_frob
    {R : Type*} [Field R] [Fintype R] {p n : ℕ} (hp : p.Prime) [CharP R p]
    (hR_card : Nat.card R = p ^ n) (σ : R →+* R) (hσ_invol : ∀ r : R, σ (σ r) = r) :
    (∀ r : R, σ r = r) ∨ ∃ m : ℕ, ∀ r : R, σ r = r ^ (p ^ m) := by
  classical
  by_cases hσid : ∀ r : R, σ r = r
  · exact Or.inl hσid
  · right
    push Not at hσid
    obtain ⟨α, hαne⟩ := hσid
    let K : Subfield R :=
      { carrier := {r | σ r = r}
        mul_mem' := fun {a b} ha hb => by show σ (a * b) = a * b; rw [map_mul, ha, hb]
        one_mem' := map_one σ
        add_mem' := fun {a b} ha hb => by show σ (a + b) = a + b; rw [map_add, ha, hb]
        zero_mem' := map_zero σ
        neg_mem' := fun {a} ha => by show σ (-a) = -a; rw [map_neg, ha]
        inv_mem' := fun {a} ha => by show σ a⁻¹ = a⁻¹; rw [map_inv₀, ha] }
    have hαdiff_ne : α - σ α ≠ 0 := sub_ne_zero.mpr (Ne.symm hαne)
    let toPair : R → K × K := fun r =>
      let c₁ : R := (r - σ r) * (α - σ α)⁻¹
      have hc₁ : c₁ ∈ K := by
        show σ ((r - σ r) * (α - σ α)⁻¹) = (r - σ r) * (α - σ α)⁻¹
        rw [map_mul, map_sub, hσ_invol, map_inv₀, map_sub, hσ_invol]
        have h1 : σ r - r = -(r - σ r) := by ring
        have h2 : σ α - α = -(α - σ α) := by ring
        rw [h1, h2, inv_neg, neg_mul_neg]
      let c₀ : R := r - c₁ * α
      have hc₀ : c₀ ∈ K := by
        show σ (r - c₁ * α) = r - c₁ * α
        rw [map_sub, map_mul, hc₁]
        have hlin : c₁ * (α - σ α) = r - σ r := by
          dsimp [c₁]; rw [mul_assoc, inv_mul_cancel₀ hαdiff_ne, mul_one]
        linear_combination hlin
      (⟨c₀, hc₀⟩, ⟨c₁, hc₁⟩)
    let ofPair : K × K → R := fun p => p.1.1 + p.2.1 * α
    have hleft_p : Function.LeftInverse ofPair toPair := fun r => by dsimp [ofPair, toPair]; ring
    have hright_p : Function.RightInverse ofPair toPair := by
      rintro ⟨⟨c₀, hc₀⟩, ⟨c₁, hc₁⟩⟩
      have hdiff : ofPair (⟨c₀, hc₀⟩, ⟨c₁, hc₁⟩) - σ (ofPair (⟨c₀, hc₀⟩, ⟨c₁, hc₁⟩)) =
          c₁ * (α - σ α) := by
        dsimp [ofPair]; rw [map_add, map_mul, hc₀, hc₁]; ring
      have hc₁_eq : (ofPair (⟨c₀, hc₀⟩, ⟨c₁, hc₁⟩) - σ (ofPair (⟨c₀, hc₀⟩, ⟨c₁, hc₁⟩))) *
          (α - σ α)⁻¹ = c₁ := by
        rw [hdiff, mul_assoc, mul_inv_cancel₀ hαdiff_ne, mul_one]
      apply Prod.ext
      · apply Subtype.ext; show (c₀ + c₁ * α) - _ * α = c₀; rw [hc₁_eq]; ring
      · apply Subtype.ext; exact hc₁_eq
    have hR_eq_Ksq : Nat.card R = Nat.card K ^ 2 := by
      rw [Nat.card_congr ⟨toPair, ofPair, hleft_p, hright_p⟩, Nat.card_prod, sq]
    have hq₀_sq : Nat.card K ^ 2 = p ^ n := hR_eq_Ksq.symm.trans hR_card
    have h2n : 2 ∣ n := by
      have hfac := congrArg (fun k => k.factorization p) hq₀_sq
      simp only [Nat.factorization_pow, hp.factorization_self, Finsupp.smul_apply, smul_eq_mul,
        mul_one] at hfac
      exact ⟨(Nat.card K).factorization p, hfac.symm⟩
    obtain ⟨m, hm⟩ := h2n
    have hq₀_eq : Nat.card K = p ^ m := by
      have hsq_eq : Nat.card K ^ 2 = (p ^ m) ^ 2 := by rw [hq₀_sq, hm, ← pow_mul, mul_comm]
      exact (Nat.pow_left_injective (by norm_num : 2 ≠ 0)) hsq_eq
    have : Fintype K := Fintype.ofFinite K
    have hq₀_gt1 : 1 < Nat.card K := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩
    have hfrob_add : ∀ x y : R, (x + y) ^ (Nat.card K) = x ^ (Nat.card K) + y ^ (Nat.card K) := by
      rw [hq₀_eq]
      have : Fact p.Prime := ⟨hp⟩
      intro x y
      clear hm hq₀_eq
      induction m with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ, pow_mul, pow_mul, pow_mul, ihk, add_pow_char]
    have hK_fixed : ∀ c : K, (c.1 : R) ^ (Nat.card K) = c.1 := by
      intro c
      by_cases hc0 : c = 0
      · subst hc0; simp
      · have hKunits_card : Nat.card Kˣ = Nat.card K - 1 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card]
        let u : Kˣ := Units.mk0 c hc0
        have hu : u ^ (Nat.card K - 1) = 1 := by rw [← hKunits_card]; exact pow_natCard_eq_one u
        have hc_pow : c ^ (Nat.card K - 1) = 1 := congrArg Units.val hu
        have hc_q : c ^ (Nat.card K) = c := by
          calc c ^ (Nat.card K) = c ^ ((Nat.card K - 1) + 1) := by congr 1; omega
            _ = c ^ (Nat.card K - 1) * c := pow_succ c (Nat.card K - 1)
            _ = 1 * c := by rw [hc_pow]
            _ = c := one_mul c
        exact congrArg Subtype.val hc_q
    have hα_frob_ne : α ^ (Nat.card K) ≠ α := by
      intro hfix
      have hα0 : α ≠ 0 := fun h0 => hαne (by rw [h0, map_zero])
      have hα_notK : α ∉ K := hαne
      have hRcyc : IsCyclic Rˣ := isCyclic_of_injective_ringHom (Units.coeHom R) Units.val_injective
      obtain ⟨g, hg⟩ := hRcyc.exists_generator
      have hgord : orderOf g = Nat.card K ^ 2 - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
          Fintype.card_units, ← Nat.card_eq_fintype_card, hR_eq_Ksq]
      let S : Finset Rˣ := Finset.univ.filter (fun u : Rˣ => u ^ (Nat.card K - 1) = 1)
      have hS_ge : Nat.card K ≤ S.card := by
        let embK : Kˣ → Rˣ := Units.map K.subtype.toMonoidHom
        have hembK_inj : Function.Injective embK := fun a b h =>
          Units.ext (Subtype.ext (congrArg Units.val h))
        let uα : Rˣ := Units.mk0 α hα0
        have huα_mem : uα ∈ S := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          apply Units.ext
          have h1 : α ^ (Nat.card K - 1) * α = 1 * α := by
            rw [← pow_succ, show Nat.card K - 1 + 1 = Nat.card K by omega, hfix, one_mul]
          exact mul_right_cancel₀ hα0 h1
        have huα_not : uα ∉ Finset.univ.image embK := by
          intro hmem
          obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hmem
          have hval : c.1.1 = α := congrArg Units.val hc
          exact hα_notK (hval ▸ c.1.2)
        have himg_sub : insert uα (Finset.univ.image embK) ⊆ S := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | himg
          · exact huα_mem
          · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp himg
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            apply Units.ext
            have hc1 : (c.1.1 : R) ^ (Nat.card K - 1) * c.1.1 = 1 * c.1.1 := by
              rw [← pow_succ, show Nat.card K - 1 + 1 = Nat.card K by omega, hK_fixed c.1, one_mul]
            exact mul_right_cancel₀ (fun h0 => c.ne_zero (Subtype.ext h0)) hc1
        have hKunits_card : Fintype.card Kˣ = Nat.card K - 1 := by
          rw [Fintype.card_units, ← Nat.card_eq_fintype_card]
        calc Nat.card K = 1 + (Nat.card K - 1) := by omega
          _ = 1 + Fintype.card Kˣ := by rw [hKunits_card]
          _ = 1 + (Finset.univ.image embK).card := by rw [Finset.card_image_of_injective _ hembK_inj, Finset.card_univ]
          _ = (insert uα (Finset.univ.image embK)).card := by rw [Finset.card_insert_of_notMem huα_not]; omega
          _ ≤ S.card := Finset.card_le_card himg_sub
      have hS_le : S.card ≤ Nat.card K - 1 := by
        let f : Fin (Nat.card K - 1) → Rˣ := fun j => g ^ ((Nat.card K + 1) * j.val)
        have hS_sub : S ⊆ Finset.univ.image f := by
          intro u hu
          have hu1 : u ^ (Nat.card K - 1) = 1 := (Finset.mem_filter.mp hu).2
          obtain ⟨t, ht⟩ := hg u
          have ht' : g ^ t = u := ht
          have hsq4 : 4 ≤ Nat.card K ^ 2 := by nlinarith
          have hgpow_ne0 : 0 < Nat.card K ^ 2 - 1 := by omega
          let k : ℕ := (t % ((Nat.card K ^ 2 - 1 : ℕ) : ℤ)).toNat
          have hk_lt : k < Nat.card K ^ 2 - 1 := by
            have hlt := Int.emod_lt_of_pos t (by exact_mod_cast hgpow_ne0 : (0 : ℤ) < (Nat.card K ^ 2 - 1 : ℕ))
            have hnn := Int.emod_nonneg t (by exact_mod_cast hgpow_ne0.ne' : ((Nat.card K ^ 2 - 1 : ℕ) : ℤ) ≠ 0)
            omega
          have hu_eq : u = g ^ k := by
            rw [← ht']
            have hmod : t = (k : ℤ) + ((Nat.card K ^ 2 - 1 : ℕ) : ℤ) * (t / ((Nat.card K ^ 2 - 1 : ℕ) : ℤ)) := by
              have hnn := Int.emod_nonneg t (by exact_mod_cast hgpow_ne0.ne' : ((Nat.card K ^ 2 - 1 : ℕ) : ℤ) ≠ 0)
              have hk_eq : (k : ℤ) = t % ((Nat.card K ^ 2 - 1 : ℕ) : ℤ) := Int.toNat_of_nonneg hnn
              rw [hk_eq]
              exact (Int.emod_add_mul_ediv t _).symm
            conv_lhs => rw [hmod]
            rw [zpow_add, zpow_mul, zpow_natCast, zpow_natCast, ← hgord, pow_orderOf_eq_one, one_zpow, mul_one]
          rw [hu_eq, ← pow_mul] at hu1
          have hdvd : Nat.card K ^ 2 - 1 ∣ k * (Nat.card K - 1) := by
            rw [← hgord]; exact orderOf_dvd_of_pow_eq_one hu1
          have hfact : Nat.card K ^ 2 - 1 = (Nat.card K + 1) * (Nat.card K - 1) := by
            zify [show 1 ≤ Nat.card K by omega, show 1 ≤ Nat.card K ^ 2 by omega]; ring
          rw [hfact] at hdvd
          have hdvd' : Nat.card K + 1 ∣ k := Nat.dvd_of_mul_dvd_mul_right (by omega : 0 < Nat.card K - 1) hdvd
          obtain ⟨j, hj⟩ := hdvd'
          have hj_lt : j < Nat.card K - 1 := by
            have h1 : (Nat.card K + 1) * j < (Nat.card K + 1) * (Nat.card K - 1) := by
              rw [← hj, ← hfact]; exact hk_lt
            exact Nat.lt_of_mul_lt_mul_left h1
          exact Finset.mem_image.mpr ⟨⟨j, hj_lt⟩, Finset.mem_univ _, by
            show g ^ ((Nat.card K + 1) * j) = u; rw [← hj, ← hu_eq]⟩
        calc S.card ≤ (Finset.univ.image f).card := Finset.card_le_card hS_sub
          _ ≤ (Finset.univ : Finset (Fin (Nat.card K - 1))).card := Finset.card_image_le
          _ = Nat.card K - 1 := by simp
      omega
    have hα_frob : α ^ (Nat.card K) = σ α := by
      let s : K := ⟨α + σ α, by show σ (α + σ α) = α + σ α; rw [map_add, hσ_invol, add_comm]⟩
      let t : K := ⟨α * σ α, by show σ (α * σ α) = α * σ α; rw [map_mul, hσ_invol, mul_comm]⟩
      have hquad : α ^ 2 - s.1 * α + t.1 = 0 := by dsimp [s, t]; ring
      have hquad_frob : (α ^ (Nat.card K)) ^ 2 - s.1 * (α ^ (Nat.card K)) + t.1 = 0 := by
        have h1 : (α ^ 2 + t.1) ^ (Nat.card K) = (s.1 * α) ^ (Nat.card K) := by
          congr 1; linear_combination hquad
        rw [hfrob_add (α ^ 2) t.1, mul_pow s.1 α, hK_fixed s, hK_fixed t,
          ← pow_mul, mul_comm 2 (Nat.card K), pow_mul] at h1
        linear_combination h1
      have hfact : (α ^ (Nat.card K) - α) * (α ^ (Nat.card K) - σ α) = 0 := by
        have : (α ^ (Nat.card K) - α) * (α ^ (Nat.card K) - σ α) =
            (α ^ (Nat.card K)) ^ 2 - s.1 * (α ^ (Nat.card K)) + t.1 := by
          dsimp [s, t]; ring
        rw [this, hquad_frob]
      rcases mul_eq_zero.mp hfact with h1 | h2
      · exact absurd (sub_eq_zero.mp h1) hα_frob_ne
      · exact sub_eq_zero.mp h2
    refine ⟨m, fun r => ?_⟩
    rw [← hq₀_eq]
    have hr : r = (toPair r).1.1 + (toPair r).2.1 * α := (hleft_p r).symm
    conv_lhs => rw [hr]
    conv_rhs => rw [hr]
    rw [map_add, map_mul, (toPair r).1.2, (toPair r).2.2,
      hfrob_add, mul_pow, hK_fixed (toPair r).1, hK_fixed (toPair r).2, hα_frob]

private lemma abelian_modular_symplectic_empty
    (p : ℕ) (H : Type) [CommGroup H] [Fintype H] (hp : p.Prime)
    (_hcop : Nat.Coprime p (Nat.card H))
    (_hp2 : p = 2 → Odd (Nat.card H))
    (hsylow2 : ∀ (P : Sylow 2 H) (x : P), (x : H) ^ 2 = 1)
    (hodd_ord : ∀ q : ℕ, q.Prime → Odd q → q ∣ Nat.card H → Odd (orderOf (p : ZMod q))) :
    IsEmpty (FaithfulSimpleSymplecticMod p H) := by
  classical
  refine ⟨fun M => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  let n := M.dim
  have hn : 1 ≤ n := M.dim_pos
  let V := Fin n → ZMod p
  have hHcyc : IsCyclic H :=
    abelian_faithful_irred_isCyclic hp hn M.act M.faithful M.simple
  obtain ⟨h₀, hh₀gen⟩ := hHcyc.exists_generator
  have hh₀ord : orderOf h₀ = Nat.card H := orderOf_eq_card_of_forall_mem_zpowers hh₀gen
  -- Build the linear action `toLin : H →* Module.End (ZMod p) V` and its generated subring `R`.
  let toLin : H →* (Module.End (ZMod p) V) :=
    { toFun := fun h =>
        let f : V →+ V :=
          { toFun := fun v => Multiplicative.toAdd (M.act h (Multiplicative.ofAdd v))
            map_zero' := by simp
            map_add' := fun u v => by
              change Multiplicative.toAdd (M.act h (Multiplicative.ofAdd u * Multiplicative.ofAdd v)) = _
              rw [map_mul, toAdd_mul] }
        { toFun := f
          map_add' := f.map_add
          map_smul' := fun c v => by
            simp only [RingHom.id_apply]
            have hc : c = (c.val : ZMod p) := (ZMod.natCast_zmod_val c).symm
            rw [hc, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
            exact f.map_nsmul c.val v }
      map_one' := by ext v; simp
      map_mul' := fun h₁ h₂ => by ext v; simp }
  let R : Subring (Module.End (ZMod p) V) := Subring.closure (Set.range toLin)
  have hcomm_gen : ∀ a ∈ Set.range toLin, ∀ b ∈ Set.range toLin, a * b = b * a := by
    rintro _ ⟨h₁, rfl⟩ _ ⟨h₂, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm h₁ h₂]
  have hR_comm : ∀ x ∈ R, ∀ y ∈ R, x * y = y * x := by
    intro x hx
    refine Subring.closure_induction (p := fun x _ => ∀ y ∈ R, x * y = y * x)
      ?_ ?_ ?_ ?_ ?_ ?_ hx
    · intro a ha y hy
      refine Subring.closure_induction (p := fun y _ => a * y = y * a)
        ?_ ?_ ?_ ?_ ?_ ?_ hy
      · intro b hb; exact hcomm_gen a ha b hb
      · simp
      · simp
      · intro y₁ y₂ _ _ h₁ h₂; rw [mul_add, add_mul, h₁, h₂]
      · intro y₁ _ h₁
        calc a * -y₁ = -(a * y₁) := mul_neg a y₁
          _ = -(y₁ * a) := by rw [h₁]
          _ = -y₁ * a := (neg_mul y₁ a).symm
      · intro y₁ y₂ _ _ h₁ h₂; rw [← mul_assoc, h₁, mul_assoc, h₂, ← mul_assoc]
    · intro y _; simp
    · intro y _; simp
    · intro x₁ x₂ _ _ h₁ h₂ y hy; rw [add_mul, mul_add, h₁ y hy, h₂ y hy]
    · intro x₁ _ h₁ y hy
      calc -x₁ * y = -(x₁ * y) := neg_mul x₁ y
        _ = -(y * x₁) := by rw [h₁ y hy]
        _ = y * -x₁ := (mul_neg y x₁).symm
    · intro x₁ x₂ _ _ h₁ h₂ y hy; rw [mul_assoc, h₂ y hy, ← mul_assoc, h₁ y hy, mul_assoc]
  let : CommRing R :=
    { (inferInstance : Ring R) with
      mul_comm := fun x y => Subtype.ext (hR_comm x.1 x.2 y.1 y.2) }
  have hR_inj : ∀ r : R, r ≠ 0 → Function.Injective r.1 := by
    intro r hr
    let Ksub : Subgroup (Multiplicative V) :=
      { carrier := {v | r.1 (Multiplicative.toAdd v) = 0}
        mul_mem' := fun {u v} hu hv => by
          show r.1 (Multiplicative.toAdd (u * v)) = 0
          rw [toAdd_mul, map_add, hu, hv, add_zero]
        one_mem' := by show r.1 0 = 0; exact map_zero r.1
        inv_mem' := fun {u} hu => by
          show r.1 (Multiplicative.toAdd u⁻¹) = 0
          rw [toAdd_inv, map_neg, hu, neg_zero] }
    have hKinv : ∀ h : H, Ksub.map (M.act h).toMonoidHom = Ksub := by
      intro h
      have hcm : r.1 * toLin h = toLin h * r.1 :=
        hR_comm r.1 r.2 (toLin h) (Subring.subset_closure ⟨h, rfl⟩)
      have hcomm_app : ∀ v : V, r.1 (toLin h v) = toLin h (r.1 v) := fun v =>
        congrArg (fun f : Module.End (ZMod p) V => f v) hcm
      ext w
      constructor
      · rintro ⟨u, hu, rfl⟩
        change r.1 (toLin h (Multiplicative.toAdd u)) = 0
        rw [hcomm_app, hu, map_zero]
      · intro hw
        refine ⟨(M.act h)⁻¹ w, ?_, by simp⟩
        change r.1 (Multiplicative.toAdd ((M.act h)⁻¹ w)) = 0
        have h1 : toLin h (r.1 (Multiplicative.toAdd ((M.act h)⁻¹ w))) = 0 := by
          rw [← hcomm_app]
          have h2 : toLin h (Multiplicative.toAdd ((M.act h)⁻¹ w)) = Multiplicative.toAdd w := by
            change Multiplicative.toAdd (M.act h (Multiplicative.ofAdd (Multiplicative.toAdd ((M.act h)⁻¹ w)))) = _
            simp
          rw [h2]
          exact hw
        have hlin_inj : Function.Injective (toLin h) := by
          intro a b hab
          have : M.act h (Multiplicative.ofAdd a) = M.act h (Multiplicative.ofAdd b) :=
            Multiplicative.toAdd.injective hab
          exact Multiplicative.ofAdd.injective ((M.act h).injective this)
        exact hlin_inj (h1.trans (map_zero (toLin h)).symm)
    rcases M.simple Ksub hKinv with hbot | htop
    · intro a b hab
      have hdiff : Multiplicative.ofAdd (a - b) ∈ Ksub := by
        show r.1 (a - b) = 0
        rw [map_sub, hab, sub_self]
      rw [hbot] at hdiff
      have h0 : a - b = 0 := Multiplicative.ofAdd.injective hdiff
      exact sub_eq_zero.mp h0
    · exfalso
      apply hr
      apply Subtype.ext
      apply LinearMap.ext
      intro v
      have hv : Multiplicative.ofAdd v ∈ Ksub := htop ▸ Subgroup.mem_top _
      exact hv
  have : Nontrivial R := by
    refine ⟨⟨0, 1, ?_⟩⟩
    intro h01
    have hv : (0 : Module.End (ZMod p) V) (fun _ => 1) = (1 : Module.End (ZMod p) V) (fun _ => 1) :=
      congrArg (fun x : R => x.1 (fun _ => 1)) h01
    have h01' : (0 : ZMod p) = 1 := congrFun hv ⟨0, hn⟩
    exact zero_ne_one h01'
  have : NoZeroDivisors R :=
    ⟨fun {a b} hab => by
      by_contra h
      push Not at h
      obtain ⟨ha, hb⟩ := h
      have hne : ∃ v : V, b.1 v ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hb; apply Subtype.ext; apply LinearMap.ext; exact hall
      obtain ⟨v, hv⟩ := hne
      have hzero : a.1 (b.1 v) = 0 := congrArg (fun x : R => x.1 v) hab
      exact hv (hR_inj a ha (hzero.trans (map_zero a.1).symm))⟩
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  have : Finite (Module.End (ZMod p) V) :=
    Finite.of_injective (fun f : Module.End (ZMod p) V => (f : V → V)) DFunLike.coe_injective
  have : Fintype R := Fintype.ofFinite R
  let : DecidableEq R := Classical.decEq R
  let : Field R := Fintype.fieldOfDomain R
  -- Characteristic of `R` is `p`, and `Nat.card R = p ^ n` via `r ↦ r.1 v₀`.
  have hR_charp : CharP R p := by
    have hnat_apply : ∀ (k : ℕ) (v : V), ((k : Module.End (ZMod p) V) v) = (k : ZMod p) • v := by
      intro k v
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Nat.cast_succ, LinearMap.add_apply, ihk, Module.End.one_apply, Nat.cast_succ, add_smul, one_smul]
    refine ⟨fun k => ?_⟩
    constructor
    · intro hk
      have hv : ((k : R).1 (fun _ : Fin n => (1 : ZMod p))) ⟨0, hn⟩ = 0 := by
        rw [hk]; rfl
      have h1 : ((k : R) : Module.End (ZMod p) V) = (k : Module.End (ZMod p) V) := rfl
      rw [h1, hnat_apply] at hv
      have hcast : (k : ZMod p) = 0 := by
        change (k : ZMod p) * 1 = 0 at hv
        rwa [mul_one] at hv
      exact (ZMod.natCast_eq_zero_iff k p).mp hcast
    · intro hpk
      apply Subtype.ext
      apply LinearMap.ext
      intro v
      have h1 : ((k : R) : Module.End (ZMod p) V) = (k : Module.End (ZMod p) V) := rfl
      rw [h1, hnat_apply, (ZMod.natCast_eq_zero_iff k p).mpr hpk, zero_smul]
      rfl
  let v₀ : V := fun _ => 1
  have hv₀ne : v₀ ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, hn⟩)
  have hR_card : Nat.card R = p ^ n := by
    let ev : R → V := fun r => r.1 v₀
    have hev_inj : Function.Injective ev := by
      intro r₁ r₂ h
      by_contra hne
      have hdiff : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hne
      have hzero : (r₁ - r₂).1 v₀ = 0 := by
        show r₁.1 v₀ - r₂.1 v₀ = 0; exact sub_eq_zero.mpr h
      exact hv₀ne (hR_inj (r₁ - r₂) hdiff (hzero.trans (map_zero _).symm))
    have hev_surj : Function.Surjective ev := by
      let W : Subgroup (Multiplicative V) :=
        { carrier := {w | ∃ r : R, r.1 v₀ = Multiplicative.toAdd w}
          mul_mem' := fun {a b} ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ =>
            ⟨r₁ + r₂, by rw [toAdd_mul, ← h₁, ← h₂]; rfl⟩
          one_mem' := ⟨0, rfl⟩
          inv_mem' := fun {a} ⟨r, hr⟩ =>
            ⟨-r, by rw [toAdd_inv, ← hr]; rfl⟩ }
      have hWne : W ≠ ⊥ := by
        intro hbot
        have hvmem : Multiplicative.ofAdd v₀ ∈ W := ⟨1, by simp⟩
        rw [hbot, Subgroup.mem_bot] at hvmem
        exact hv₀ne (Multiplicative.ofAdd.injective hvmem)
      have hWinv : ∀ h : H, W.map (M.act h).toMonoidHom = W := by
        intro h
        ext w
        constructor
        · rintro ⟨_, ⟨r, hr⟩, rfl⟩
          refine ⟨⟨toLin h, Subring.subset_closure ⟨h, rfl⟩⟩ * r, ?_⟩
          show toLin h (r.1 v₀) = _
          rw [hr]; simp [toLin]
        · rintro ⟨r, hr⟩
          refine ⟨(M.act h)⁻¹ w, ⟨⟨toLin h⁻¹, Subring.subset_closure ⟨h⁻¹, rfl⟩⟩ * r, ?_⟩, by simp⟩
          show toLin h⁻¹ (r.1 v₀) = Multiplicative.toAdd ((M.act h)⁻¹ w)
          rw [hr]; simp [toLin]
      have hWtop : W = ⊤ := (M.simple W hWinv).resolve_left hWne
      intro v
      have hv : Multiplicative.ofAdd v ∈ W := hWtop ▸ Subgroup.mem_top _
      obtain ⟨r, hr⟩ := hv
      exact ⟨r, by simpa using hr⟩
    rw [Nat.card_congr (Equiv.ofBijective ev ⟨hev_inj, hev_surj⟩),
      Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  -- Useful properties of the alternating form `M.form`.
  have hform_zero_l : ∀ v : V, M.form 0 v = 0 := fun v => by
    have h := M.form_add_left 0 0 v
    rw [zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hform_zero_r : ∀ u : V, M.form u 0 = 0 := fun u => by
    have h := M.form_add_right u 0 0
    rw [zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hform_neg_l : ∀ u v : V, M.form (-u) v = -M.form u v := fun u v => by
    apply eq_neg_of_add_eq_zero_left
    rw [← M.form_add_left, neg_add_cancel, hform_zero_l]
  have hform_neg_r : ∀ u v : V, M.form u (-v) = -M.form u v := fun u v => by
    apply eq_neg_of_add_eq_zero_left
    rw [← M.form_add_right, neg_add_cancel, hform_zero_r]
  have hform_skew : ∀ u v : V, M.form u v = -M.form v u := fun u v => by
    have h0 := M.form_alt (u + v)
    rw [M.form_add_left, M.form_add_right, M.form_add_right, M.form_alt, M.form_alt,
      zero_add, add_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hform_smul_r : ∀ (c : ZMod p) (u v : V), M.form u (c • v) = c * M.form u v := by
    intro c u v
    have hnsmul : ∀ k : ℕ, M.form u (k • v) = (k : ZMod p) * M.form u v := by
      intro k
      induction k with
      | zero => simp [hform_zero_r]
      | succ k ih =>
        rw [succ_nsmul, M.form_add_right, ih, Nat.cast_succ, add_mul, one_mul]
    have hc : c = (c.val : ZMod p) := (ZMod.natCast_zmod_val c).symm
    rw [hc, Nat.cast_smul_eq_nsmul]
    exact hnsmul c.val
  -- Helper: if `h₀ ^ 2 = 1`, derive contradiction because `V` becomes 1-dimensional!
  have hnot_sq_one : h₀ ^ 2 ≠ 1 := by
    intro hh₀2
    let u₀ : R := ⟨toLin h₀, Subring.subset_closure ⟨h₀, rfl⟩⟩
    have hu₀2 : u₀ ^ 2 = 1 := by
      apply Subtype.ext
      show toLin h₀ * toLin h₀ = 1
      rw [← map_mul, ← sq, hh₀2, map_one]
    have hu₀pm : u₀ = 1 ∨ u₀ = -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using hu₀2)
    have hact_pm : ∀ h : H, toLin h = 1 ∨ toLin h = -1 := by
      intro h
      obtain ⟨k, rfl⟩ := hh₀gen h
      have hlin_u : toLin h₀ = 1 ∨ toLin h₀ = -1 := by
        rcases hu₀pm with h1 | h2
        · left; exact congrArg Subtype.val h1
        · right; exact congrArg Subtype.val h2
      have hpow : ∀ t : ℤ, toLin (h₀ ^ t) = 1 ∨ toLin (h₀ ^ t) = -1 := by
        intro t
        induction t using Int.induction_on with
        | zero => left; simp
        | succ m ihm =>
          rw [zpow_add, zpow_one, map_mul]
          rcases ihm with h1 | h1 <;> rcases hlin_u with h2 | h2 <;> rw [h1, h2]
          · left; exact mul_one _
          · right; exact one_mul _
          · right; exact mul_one _
          · left; apply LinearMap.ext; intro v; exact neg_neg v
        | pred m ihm =>
          have hinv : toLin h₀⁻¹ = 1 ∨ toLin h₀⁻¹ = -1 := by
            have h1 : h₀⁻¹ = h₀ := by rw [inv_eq_iff_mul_eq_one, ← sq]; exact hh₀2
            rw [h1]; exact hlin_u
          rw [sub_eq_add_neg, zpow_add, zpow_neg_one, map_mul]
          rcases ihm with h1 | h1 <;> rcases hinv with h2 | h2 <;> rw [h1, h2]
          · left; exact mul_one _
          · right; exact one_mul _
          · right; exact mul_one _
          · left; apply LinearMap.ext; intro v; exact neg_neg v
      exact hpow k
    -- Then the 1-dimensional subspace `ZMod p • v₀` is `H`-invariant!
    let W1 : Subgroup (Multiplicative V) :=
      { carrier := {w | ∃ c : ZMod p, c • v₀ = Multiplicative.toAdd w}
        mul_mem' := fun {a b} ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ =>
          ⟨c₁ + c₂, by rw [toAdd_mul, ← h₁, ← h₂, add_smul]⟩
        one_mem' := ⟨0, by simp⟩
        inv_mem' := fun {a} ⟨c, hc⟩ => ⟨-c, by rw [toAdd_inv, ← hc, neg_smul]⟩ }
    have hW1_ne : W1 ≠ ⊥ := by
      intro hbot
      have hvmem : Multiplicative.ofAdd v₀ ∈ W1 := ⟨1, by simp⟩
      rw [hbot, Subgroup.mem_bot] at hvmem
      exact hv₀ne (Multiplicative.ofAdd.injective hvmem)
    have hW1_inv : ∀ h : H, W1.map (M.act h).toMonoidHom = W1 := by
      intro h
      ext w
      constructor
      · rintro ⟨u, ⟨c, hc⟩, rfl⟩
        have hu : u = Multiplicative.ofAdd (c • v₀) := by
          apply Multiplicative.toAdd.injective; simpa using hc.symm
        have hw' : Multiplicative.toAdd ((M.act h).toMonoidHom u) = toLin h (c • v₀) := by
          rw [hu]; rfl
        rcases hact_pm h with h1 | h1
        · refine ⟨c, ?_⟩
          rw [hw', h1]; rfl
        · refine ⟨-c, ?_⟩
          rw [hw', h1]
          change (-c) • v₀ = -(c • v₀)
          rw [neg_smul]
      · rintro ⟨c, hc⟩
        refine ⟨(M.act h)⁻¹ w, ?_, by simp⟩
        have hact_inv : Multiplicative.toAdd ((M.act h)⁻¹ w) = toLin h⁻¹ (c • v₀) := by
          have hw' : w = Multiplicative.ofAdd (c • v₀) := by
            apply Multiplicative.toAdd.injective; simpa using hc.symm
          rw [hw', ← map_inv]; rfl
        rcases hact_pm h⁻¹ with h1 | h1
        · exact ⟨c, by rw [hact_inv, h1]; rfl⟩
        · exact ⟨-c, by rw [hact_inv, h1]; change (-c) • v₀ = -(c • v₀); rw [neg_smul]⟩
    have hW1_top : W1 = ⊤ := (M.simple W1 hW1_inv).resolve_left hW1_ne
    have horth : ∀ v : V, M.form v₀ v = 0 := by
      intro v
      have hv : Multiplicative.ofAdd v ∈ W1 := hW1_top ▸ Subgroup.mem_top _
      obtain ⟨c, hc⟩ := hv
      have hv_eq : v = c • v₀ := by simpa using hc.symm
      rw [hv_eq, hform_smul_r, M.form_alt, mul_zero]
    exact hv₀ne (M.form_nondeg v₀ horth)
  -- Construct the adjoint involution `σ : R →+* R` with `∀ u v, M.form (r u) v = M.form u (σ r v)`.
  have hex_adj : ∀ r ∈ R, ∃ s ∈ R, ∀ u v : V, M.form (r u) v = M.form u (s v) := by
    intro r hr
    refine Subring.closure_induction
      (p := fun r _ => ∃ s ∈ R, ∀ u v : V, M.form (r u) v = M.form u (s v))
      ?_ ?_ ?_ ?_ ?_ ?_ hr
    · rintro _ ⟨h, rfl⟩
      refine ⟨toLin h⁻¹, Subring.subset_closure ⟨h⁻¹, rfl⟩, fun u v => ?_⟩
      have h1 := M.form_inv h u (toLin h⁻¹ v)
      have h2 : Multiplicative.toAdd (M.act h (Multiplicative.ofAdd (toLin h⁻¹ v))) = v := by
        change (toLin h * toLin h⁻¹) v = v
        rw [← map_mul, mul_inv_cancel, map_one]; rfl
      rw [h2] at h1
      exact h1
    · exact ⟨0, R.zero_mem, fun u v => by simp [hform_zero_l, hform_zero_r]⟩
    · exact ⟨1, R.one_mem, fun u v => rfl⟩
    · rintro r₁ r₂ _ _ ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩
      exact ⟨s₁ + s₂, R.add_mem hs₁ hs₂, fun u v => by
        show M.form (r₁ u + r₂ u) v = M.form u (s₁ v + s₂ v)
        rw [M.form_add_left, M.form_add_right, h₁, h₂]⟩
    · rintro r₁ _ ⟨s₁, hs₁, h₁⟩
      exact ⟨-s₁, R.neg_mem hs₁, fun u v => by
        show M.form (-r₁ u) v = M.form u (-s₁ v)
        rw [hform_neg_l, hform_neg_r, h₁]⟩
    · rintro r₁ r₂ _ _ ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩
      exact ⟨s₂ * s₁, R.mul_mem hs₂ hs₁, fun u v => by
        show M.form (r₁ (r₂ u)) v = M.form u (s₂ (s₁ v))
        rw [h₁, h₂]⟩
  have hadj_uniq : ∀ (r s₁ s₂ : R),
      (∀ u v : V, M.form (r.1 u) v = M.form u (s₁.1 v)) →
      (∀ u v : V, M.form (r.1 u) v = M.form u (s₂.1 v)) → s₁ = s₂ := by
    intro r s₁ s₂ h₁ h₂
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    have hdiff : s₁.1 v - s₂.1 v = 0 := by
      apply M.form_nondeg
      intro u
      rw [hform_skew, sub_eq_add_neg, M.form_add_right, hform_neg_r, ← h₁ u v, ← h₂ u v,
        add_neg_cancel, neg_zero]
    exact sub_eq_zero.mp hdiff
  let σFun : R → R := fun r => ⟨(hex_adj r.1 r.2).choose, (hex_adj r.1 r.2).choose_spec.1⟩
  have hσ_spec : ∀ (r : R) (u v : V), M.form (r.1 u) v = M.form u ((σFun r).1 v) :=
    fun r => (hex_adj r.1 r.2).choose_spec.2
  let σ : R →+* R :=
    { toFun := σFun
      map_one' := hadj_uniq 1 (σFun 1) 1 (hσ_spec 1) (fun _ _ => rfl)
      map_mul' := fun r₁ r₂ =>
        hadj_uniq (r₁ * r₂) (σFun (r₁ * r₂)) (σFun r₁ * σFun r₂) (hσ_spec (r₁ * r₂))
          (fun u v => by
            rw [mul_comm (σFun r₁) (σFun r₂)]
            show M.form (r₁.1 (r₂.1 u)) v = M.form u ((σFun r₂).1 ((σFun r₁).1 v))
            rw [hσ_spec r₁, hσ_spec r₂])
      map_zero' := hadj_uniq 0 (σFun 0) 0 (hσ_spec 0) (fun u v => by simp [hform_zero_l, hform_zero_r])
      map_add' := fun r₁ r₂ =>
        hadj_uniq (r₁ + r₂) (σFun (r₁ + r₂)) (σFun r₁ + σFun r₂) (hσ_spec (r₁ + r₂))
          (fun u v => by
            show M.form (r₁.1 u + r₂.1 u) v = M.form u ((σFun r₁).1 v + (σFun r₂).1 v)
            rw [M.form_add_left, M.form_add_right, hσ_spec r₁, hσ_spec r₂]) }
  have hσ_invol : ∀ r : R, σ (σ r) = r := by
    intro r
    refine hadj_uniq (σ r) (σ (σ r)) r (hσ_spec (σ r)) (fun u v => ?_)
    change M.form ((σFun r).1 u) v = M.form u (r.1 v)
    rw [hform_skew ((σFun r).1 u) v, ← hσ_spec r v u, hform_skew (r.1 v) u, neg_neg]
  let u₀ : R := ⟨toLin h₀, Subring.subset_closure ⟨h₀, rfl⟩⟩
  let u₀inv : R := ⟨toLin h₀⁻¹, Subring.subset_closure ⟨h₀⁻¹, rfl⟩⟩
  have hu₀_inv : u₀ * u₀inv = 1 := by
    apply Subtype.ext; show toLin h₀ * toLin h₀⁻¹ = 1
    rw [← map_mul, mul_inv_cancel, map_one]
  have hσ_u₀ : σ u₀ = u₀inv := by
    refine hadj_uniq u₀ (σ u₀) u₀inv (hσ_spec u₀) (fun u v => ?_)
    have h1 := M.form_inv h₀ u (toLin h₀⁻¹ v)
    have h2 : Multiplicative.toAdd (M.act h₀ (Multiplicative.ofAdd (toLin h₀⁻¹ v))) = v := by
      change (toLin h₀ * toLin h₀⁻¹) v = v
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
    rw [h2] at h1
    exact h1
  -- Classify `σ` using `finite_field_involution_eq_id_or_frob`.
  rcases finite_field_involution_eq_id_or_frob hp hR_card σ hσ_invol with hσid | ⟨m, hσ_eq_frob⟩
  · have hu₀2 : u₀ ^ 2 = 1 := by
      calc u₀ ^ 2 = u₀ * σ u₀ := by rw [sq, hσid u₀]
        _ = u₀ * u₀inv := by rw [hσ_u₀]
        _ = 1 := hu₀_inv
    apply hnot_sq_one
    apply M.faithful
    apply MulEquiv.ext
    intro v
    rw [map_one]
    apply Multiplicative.toAdd.injective
    have hlin2 : toLin (h₀ ^ 2) = 1 := by
      rw [map_pow]; exact congrArg Subtype.val hu₀2
    exact congrArg (fun f : Module.End (ZMod p) V => f (Multiplicative.toAdd v)) hlin2
  · have hu₀_pow : u₀ ^ (p ^ m + 1) = 1 := by
      rw [pow_succ, ← hσ_eq_frob u₀, hσ_u₀, mul_comm, hu₀_inv]
    have hh₀_pow : h₀ ^ (p ^ m + 1) = 1 := by
      apply M.faithful
      apply MulEquiv.ext
      intro v
      rw [map_one]
      apply Multiplicative.toAdd.injective
      have hlin : toLin (h₀ ^ (p ^ m + 1)) = 1 := by
        rw [map_pow]; exact congrArg Subtype.val hu₀_pow
      exact congrArg (fun f : Module.End (ZMod p) V => f (Multiplicative.toAdd v)) hlin
    have hH_dvd : Nat.card H ∣ p ^ m + 1 := by
      rw [← hh₀ord]; exact orderOf_dvd_of_pow_eq_one hh₀_pow
    -- Show `H` has NO odd prime divisors!
    have hH_2grp : IsPGroup 2 H := by
      rw [isPGroup_iff_prime_dvd (by decide : Nat.Prime 2)]
      intro q hq hqH
      by_contra hqne2
      have hqodd : Odd q := hq.odd_of_ne_two hqne2
      have : Fact q.Prime := ⟨hq⟩
      have hqdvd : q ∣ p ^ m + 1 := hqH.trans hH_dvd
      have hpm_neg1 : (p : ZMod q) ^ m = -1 := by
        have h0 : ((p ^ m + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqdvd
        push_cast at h0
        exact eq_neg_of_add_eq_zero_left h0
      have hpm_ne1 : (p : ZMod q) ^ m ≠ 1 := by
        rw [hpm_neg1]
        intro h
        have h2zero : ((2 : ℕ) : ZMod q) = 0 := by
          push_cast; linear_combination -h
        have hq2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2zero
        have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hq2
        have h2 := hq.two_le
        omega
      have hp2m : (p : ZMod q) ^ (2 * m) = 1 := by
        rw [mul_comm, pow_mul, hpm_neg1]; norm_num
      have hdvd2m : orderOf (p : ZMod q) ∣ 2 * m := orderOf_dvd_of_pow_eq_one hp2m
      have hndvdm : ¬ (orderOf (p : ZMod q) ∣ m) := fun h => hpm_ne1 (orderOf_dvd_iff_pow_eq_one.mp h)
      have hord_odd : Odd (orderOf (p : ZMod q)) := hodd_ord q hq hqodd hqH
      have hcop2 : Nat.Coprime (orderOf (p : ZMod q)) 2 := by
        obtain ⟨t, ht⟩ := hord_odd
        rw [ht]
        exact (Nat.coprime_two_right).mpr (by exact ⟨t, rfl⟩)
      exact hndvdm (hcop2.dvd_of_dvd_mul_left hdvd2m)
    -- Therefore `H` is a `2`-group, so `h₀ ^ 2 = 1` by `hsylow2`, contradicting `hnot_sq_one`!
    have : Fact (Nat.Prime 2) := ⟨by decide⟩
    let P2 : Sylow 2 H := Classical.arbitrary (Sylow 2 H)
    have hP2_top : (P2 : Subgroup H) = ⊤ := by
      have hP2_card : Nat.card P2 = Nat.card H := by
        rw [P2.card_eq_multiplicity]
        obtain ⟨k, hk⟩ := hH_2grp.exists_card_eq
        rw [hk, (by decide : Nat.Prime 2).factorization_pow]
        simp
      exact Subgroup.eq_top_of_card_eq _ hP2_card
    have hh₀_in : h₀ ∈ (P2 : Subgroup H) := hP2_top ▸ Subgroup.mem_top h₀
    exact hnot_sq_one (hsylow2 P2 ⟨h₀, hh₀_in⟩)

/-! ### Part 4: Exact Symplectic Order & Multiplicative Order Arithmetic (Theorem 6.2) -/

private lemma theorem_6_2_arithmetic :
    2 ^ 4 * (4 ^ 1 - 1) * (4 ^ 2 - 1) = 720 ∧
    orderOf (2 : ZMod 5) = 4 ∧
    orderOf (2 : ZMod 7) = 3 ∧
    orderOf (3 : ZMod 7) = 6 ∧
    ∀ q : ℕ, q.Prime →
      q ∣ (2 ^ 16 * (4 ^ 1 - 1) * (4 ^ 2 - 1) * (4 ^ 3 - 1) * (4 ^ 4 - 1)) →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 17 := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [orderOf_eq_iff (by norm_num)]
    exact ⟨by decide, fun m hm hm4 => by interval_cases m <;> decide⟩
  · rw [orderOf_eq_iff (by norm_num)]
    exact ⟨by decide, fun m hm hm3 => by interval_cases m <;> decide⟩
  · rw [orderOf_eq_iff (by norm_num)]
    exact ⟨by decide, fun m hm hm6 => by interval_cases m <;> decide⟩
  · intro q hq hdvd
    have hval : 2 ^ 16 * (4 ^ 1 - 1) * (4 ^ 2 - 1) * (4 ^ 3 - 1) * (4 ^ 4 - 1) =
        2 ^ 16 * 3 ^ 5 * 5 ^ 2 * 7 * 17 := by norm_num
    rw [hval] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h17
    · rcases hq.dvd_mul.mp h1 with h2 | h7
      · rcases hq.dvd_mul.mp h2 with h3 | h5
        · rcases hq.dvd_mul.mp h3 with h2p | h3p
          · left
            exact ((by decide : Nat.Prime 2).eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow h2p)).resolve_left hq.ne_one
          · right; left
            exact ((by decide : Nat.Prime 3).eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow h3p)).resolve_left hq.ne_one
        · right; right; left
          exact ((by decide : Nat.Prime 5).eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow h5)).resolve_left hq.ne_one
      · right; right; right; left
        exact ((by decide : Nat.Prime 7).eq_one_or_self_of_dvd q h7).resolve_left hq.ne_one
    · right; right; right; right
      exact ((by decide : Nat.Prime 17).eq_one_or_self_of_dvd q h17).resolve_left hq.ne_one

/-! ### Part 5: Target 06 Main Theorem -/

/-- Target 06 (Lemma 6.1, Theorem C & Theorem 6.2 algebraic cores, §§6.1–6.5): Gaussian-unit and
sign-parity trace identification for `d = 2, 4` (Lemma 6.1 & Prop. 7.3), non-metacyclicity of
`ExtraSpecialT` and vacuity of the Theorem C hypothesis for metacyclic groups (§6.2), modular
alternating-form exclusion for abelian groups under odd multiplicative orders (§6.4), and exact
sectional-rank symplectic order arithmetic (`|Sp_{2r}(2)|`, `r ≤ 4`, Theorem 6.2). -/
theorem t06_primitive_blocks_alternating_test_and_sectional_ranks :
    (∀ (n : ℕ) (a b : Fin n → ℂ),
      (∀ i, a i = 1 ∨ a i = -1) → (∀ i, b i = 1 ∨ b i = -1) →
      ∏ i, a i = ∏ i, b i → ‖∑ i, a i‖ = 1 → ‖∑ i, b i‖ = 1 →
      ∑ i, a i = ∑ i, b i) ∧
    (∀ (n : ℕ) (a b : Fin n → ℂ),
      (∀ i, a i ^ 4 = 1) → (∀ i, b i ^ 4 = 1) →
      (Finset.univ.filter (fun i => a i ^ 2 = 1)).card =
        (Finset.univ.filter (fun i => b i ^ 2 = 1)).card →
      ∏ i, a i = ∏ i, b i → ‖∑ i, a i‖ = 1 → ‖∑ i, b i‖ = 1 →
      ∑ i, a i = ∑ i, b i) ∧
    (¬ IsMetacyclic ExtraSpecialT ∧
      ∀ (G : Type) [Group G] [Fintype G], IsMetacyclic G → ¬ IsSectionOf ExtraSpecialT G) ∧
    (∀ (p : ℕ) (H : Type) [CommGroup H] [Fintype H], p.Prime →
      Nat.Coprime p (Nat.card H) →
      (p = 2 → Odd (Nat.card H)) →
      (∀ (P : Sylow 2 H) (x : P), (x : H) ^ 2 = 1) →
      (∀ q : ℕ, q.Prime → Odd q → q ∣ Nat.card H → Odd (orderOf (p : ZMod q))) →
      IsEmpty (FaithfulSimpleSymplecticMod p H)) ∧
    (2 ^ 4 * (4 ^ 1 - 1) * (4 ^ 2 - 1) = 720 ∧
      orderOf (2 : ZMod 5) = 4 ∧
      orderOf (2 : ZMod 7) = 3 ∧
      orderOf (3 : ZMod 7) = 6 ∧
      ∀ q : ℕ, q.Prime →
        q ∣ (2 ^ 16 * (4 ^ 1 - 1) * (4 ^ 2 - 1) * (4 ^ 3 - 1) * (4 ^ 4 - 1)) →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 17) :=
  ⟨lemma_6_1_d2,
    lemma_6_1_d4,
    ⟨not_isMetacyclic_extraSpecialT,
      fun _ _ _ hG hsec => not_isMetacyclic_extraSpecialT (isMetacyclic_of_section hsec hG)⟩,
    abelian_modular_symplectic_empty,
    theorem_6_2_arithmetic⟩

end ArtinHolomorphy
