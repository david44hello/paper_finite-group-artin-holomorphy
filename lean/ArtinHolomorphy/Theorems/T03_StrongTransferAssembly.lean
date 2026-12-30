-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ArtinHolomorphy.Core.Basic
import ArtinHolomorphy.Theorems.T01_GroupClassesAndSections
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace ArtinHolomorphy

open scoped BigOperators Matrix Pointwise commutatorElement

/-! ### Part 1: Eq. (3.2) Opposite-Determinant Binary Trace Identity -/

private lemma opposite_det_binary_trace_identity
    (a₁ a₂ t₁ t₂ : ℂ) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (_ht₁ : t₁ ≠ 0) (_ht₂ : t₂ ≠ 0)
    (hsq : (t₁ ^ 2 = a₁ ^ 2 ∧ t₂ ^ 2 = a₂ ^ 2) ∨ (t₁ ^ 2 = a₂ ^ 2 ∧ t₂ ^ 2 = a₁ ^ 2))
    (hdet : t₁ * t₂ = -(a₁ * a₂))
    (j : ℕ) (hj : Odd j) :
    (t₁ ^ j + t₂ ^ j) * ((t₁ ^ j)⁻¹ + (t₂ ^ j)⁻¹) =
      4 - (a₁ ^ j + a₂ ^ j) * ((a₁ ^ j)⁻¹ + (a₂ ^ j)⁻¹) := by
  have helper : ∀ u₁ u₂ : ℂ, u₁ ≠ 0 → u₂ ≠ 0 →
      t₁ ^ 2 = u₁ ^ 2 → t₂ ^ 2 = u₂ ^ 2 → t₁ * t₂ = -(u₁ * u₂) →
      (t₁ ^ j + t₂ ^ j) * ((t₁ ^ j)⁻¹ + (t₂ ^ j)⁻¹) =
        4 - (u₁ ^ j + u₂ ^ j) * ((u₁ ^ j)⁻¹ + (u₂ ^ j)⁻¹) := by
    intro u₁ u₂ hu₁ hu₂ h1 h2 hprod
    have h1' : t₁ = u₁ ∨ t₁ = -u₁ := sq_eq_sq_iff_eq_or_eq_neg.mp h1
    have h2' : t₂ = u₂ ∨ t₂ = -u₂ := sq_eq_sq_iff_eq_or_eq_neg.mp h2
    have hu₁j : u₁ ^ j ≠ 0 := pow_ne_zero j hu₁
    have hu₂j : u₂ ^ j ≠ 0 := pow_ne_zero j hu₂
    rcases h1' with h1e | h1e <;> rcases h2' with h2e | h2e
    · exfalso
      rw [h1e, h2e] at hprod
      have : (2 : ℂ) * (u₁ * u₂) = 0 := by linear_combination hprod
      exact mul_ne_zero hu₁ hu₂ ((mul_eq_zero.mp this).resolve_left (by norm_num))
    · rw [h1e, h2e, hj.neg_pow]
      field_simp [hu₁j, hu₂j]
      ring
    · rw [h1e, h2e, hj.neg_pow]
      field_simp [hu₁j, hu₂j]
      ring
    · exfalso
      rw [h1e, h2e] at hprod
      have : (2 : ℂ) * (u₁ * u₂) = 0 := by linear_combination hprod
      exact mul_ne_zero hu₁ hu₂ ((mul_eq_zero.mp this).resolve_left (by norm_num))
  rcases hsq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact helper a₁ a₂ ha₁ ha₂ h1 h2 hdet
  · have h := helper a₂ a₁ ha₂ ha₁ h1 h2 (by rw [mul_comm a₂ a₁]; exact hdet)
    rw [h]
    ring

/-! ### Part 2: Finite Abelian Character Duality and Eq. (3.4) Orbit-Induction Identity -/

private lemma one_lt_index_of_ne_top {G : Type*} [Group G] [Finite G] {K : Subgroup G}
    (hK : K ≠ ⊤) : 1 < K.index := by
  have hne1 : K.index ≠ 1 := mt Subgroup.index_eq_one.mp hK
  have hpos : 0 < K.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  omega

private lemma card_lt_of_lt {G : Type*} [Group G] [Finite G] {K M : Subgroup G}
    (hKM : K < M) : Nat.card K < Nat.card M := by
  have hsub : K.subgroupOf M ≠ ⊤ := by
    intro htop
    apply hKM.not_ge
    intro x hx
    have : (⟨x, hx⟩ : M) ∈ K.subgroupOf M := htop ▸ Subgroup.mem_top _
    exact this
  have hcard := Subgroup.card_mul_index (K.subgroupOf M)
  have hind : 1 < (K.subgroupOf M).index := one_lt_index_of_ne_top hsub
  have hpos : 0 < Nat.card (K.subgroupOf M) := Nat.card_pos
  have heq : Nat.card (K.subgroupOf M) = Nat.card K := by
    rw [card_subgroupOf_eq_card_inf, inf_eq_right.mpr hKM.le]
  rw [heq] at hcard
  nlinarith

private lemma exists_prime_index_subgroup_of_comm {Q : Type} [CommGroup Q] [Finite Q]
    (hQ : 1 < Nat.card Q) :
    ∃ K : Subgroup Q, K.index.Prime := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  have hbot : (⊥ : Subgroup Q) < ⊤ := lt_top_iff_ne_top.mpr fun h => by
    have h1 : Nat.card Q = 1 := by
      have := Subgroup.card_top (G := Q)
      rw [← h, Subgroup.card_bot] at this
      exact this.symm
    omega
  let S : Finset (Subgroup Q) := Finset.univ.filter (fun H : Subgroup Q => H < ⊤)
  have hS : S.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbot⟩⟩
  obtain ⟨K, hKmem, hKmax⟩ := S.exists_max_image (fun H : Subgroup Q => Nat.card H) hS
  have hKlt : K < ⊤ := (Finset.mem_filter.mp hKmem).2
  have hKcoat : ∀ M : Subgroup Q, K < M → M = ⊤ := by
    intro M hKM
    by_contra hMne
    have hMmem : M ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_top_iff_ne_top.mpr hMne⟩
    have hle := hKmax M hMmem
    have hlt := card_lt_of_lt hKM
    omega
  refine ⟨K, ?_⟩
  have hK_norm : K.Normal := Subgroup.normal_of_isMulCommutative K
  have hQcard : 1 < Nat.card (Q ⧸ K) := by
    change 1 < K.index
    exact one_lt_index_of_ne_top (ne_of_lt hKlt)
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card (Q ⧸ K) ≠ 1)
  have : Fact p.Prime := ⟨hp⟩
  have : Fintype (Q ⧸ K) := Fintype.ofFinite _
  have hdvd' : p ∣ Fintype.card (Q ⧸ K) := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨q, hqord⟩ := exists_prime_orderOf_dvd_card p hdvd'
  let C : Subgroup (Q ⧸ K) := Subgroup.zpowers q
  have hCcard : Nat.card C = p := by
    rw [Nat.card_zpowers, hqord]
  let M : Subgroup Q := C.comap (QuotientGroup.mk' K)
  have hKM : K < M := by
    refine lt_of_le_of_ne ?_ ?_
    · intro x hx
      show QuotientGroup.mk' K x ∈ C
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
      exact C.one_mem
    · intro heq
      obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective K q
      have hxM : x ∈ M := by
        show QuotientGroup.mk' K x ∈ C
        rw [hx]; exact Subgroup.mem_zpowers q
      rw [← heq] at hxM
      have hq1 : q = 1 := by
        rw [← hx, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hxM]
      rw [hq1, orderOf_one] at hqord
      exact hp.ne_one hqord.symm
  have hMtop : M = ⊤ := hKcoat M hKM
  have hCtop : C = ⊤ := by
    ext y
    refine ⟨fun _ => Subgroup.mem_top _, fun _ => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K y
    have hxM : x ∈ M := hMtop ▸ Subgroup.mem_top x
    exact hxM
  have hind : K.index = p := by
    change Nat.card (Q ⧸ K) = p
    rw [← Subgroup.card_top (G := Q ⧸ K), ← hCtop, hCcard]
  rw [hind]
  exact hp

private lemma exists_complexUnits_pow_eq (w : ℂˣ) {p : ℕ} (hp : p ≠ 0) :
    ∃ z : ℂˣ, z ^ p = w := by
  have hw0 : (w : ℂ) ≠ 0 := w.ne_zero
  let zc : ℂ := Complex.exp (Complex.log (w : ℂ) / (p : ℂ))
  have hzc0 : zc ≠ 0 := Complex.exp_ne_zero _
  refine ⟨Units.mk0 zc hzc0, ?_⟩
  apply Units.ext
  change zc ^ p = (w : ℂ)
  rw [← Complex.exp_nat_mul]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  rw [mul_div_cancel₀ _ hpC, Complex.exp_log hw0]

private lemma card_complexUnits_pow_eq (w : ℂˣ) {p : ℕ} (hp : 0 < p) :
    Nat.card {z : ℂˣ // z ^ p = w} = p := by
  obtain ⟨z₀, hz₀⟩ := exists_complexUnits_pow_eq w hp.ne'
  have : NeZero p := ⟨hp.ne'⟩
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / p)) p :=
    Complex.isPrimitiveRoot_exp p hp.ne'
  have hcard_roots : Nat.card (rootsOfUnity p ℂ) = p := hprim.card_rootsOfUnity
  let e : {z : ℂˣ // z ^ p = w} ≃ rootsOfUnity p ℂ :=
    { toFun := fun z => ⟨z.1 * z₀⁻¹, by
        rw [mem_rootsOfUnity]
        show (z.1 * z₀⁻¹) ^ p = 1
        rw [mul_pow, inv_pow, z.2, hz₀, mul_inv_cancel]⟩
      invFun := fun u => ⟨(u : ℂˣ) * z₀, by
        have hu : (u : ℂˣ) ^ p = 1 := by
          have := (mem_rootsOfUnity p (u : ℂˣ)).mp u.2
          simpa using this
        rw [mul_pow, hu, one_mul, hz₀]⟩
      left_inv := fun z => by ext; simp
      right_inv := fun u => by ext; simp }
  rw [Nat.card_congr e, hcard_roots]

lemma card_hom_complexUnits_eq_and_sep (Q : Type) [CommGroup Q] [Finite Q] :
    Nat.card (Q →* ℂˣ) = Nat.card Q ∧
      ∀ q : Q, q ≠ 1 → ∃ χ : Q →* ℂˣ, χ q ≠ 1 := by
  classical
  suffices hmain : ∀ n : ℕ, ∀ (Q : Type) [CommGroup Q] [Finite Q], Nat.card Q = n →
      Nat.card (Q →* ℂˣ) = Nat.card Q ∧ ∀ q : Q, q ≠ 1 → ∃ χ : Q →* ℂˣ, χ q ≠ 1 by
    exact hmain (Nat.card Q) Q rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Q _ _ hQn
    have : Fintype Q := Fintype.ofFinite Q
    by_cases h1 : Nat.card Q ≤ 1
    · have : Subsingleton Q :=
        Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; exact h1)
      have hcardQ : Nat.card Q = 1 := Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩
      have : Subsingleton (Q →* ℂˣ) :=
        ⟨fun f g => by ext x; rw [Subsingleton.elim x 1, map_one, map_one]⟩
      refine ⟨?_, fun q hq => (hq (Subsingleton.elim q 1)).elim⟩
      rw [hcardQ, Nat.card_eq_one_iff_unique]
      exact ⟨inferInstance, ⟨1⟩⟩
    · have hgt : 1 < Nat.card Q := by omega
      obtain ⟨K, hp⟩ := exists_prime_index_subgroup_of_comm (Q := Q) hgt
      set p := K.index
      have hp_pos : 0 < p := hp.pos
      have hK_lt : Nat.card K < n := by
        rw [← hQn]
        have := Subgroup.card_mul_index K
        have hpos : 0 < Nat.card K := Nat.card_pos
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      obtain ⟨hKcard, hKsep⟩ := ih (Nat.card K) hK_lt K rfl
      have hK_norm : K.Normal := Subgroup.normal_of_isMulCommutative K
      have hKne : K ≠ ⊤ := by
        intro htop
        have h1' : K.index = 1 := Subgroup.index_eq_one.mpr htop
        exact hp.ne_one h1'
      have hex : ∃ x₀ : Q, x₀ ∉ K := by
        by_contra h
        push Not at h
        apply hKne
        ext x; exact ⟨fun _ => Subgroup.mem_top _, fun _ => h x⟩
      obtain ⟨x₀, hx₀⟩ := hex
      have hqcard : Nat.card (Q ⧸ K) = p := rfl
      have hx₀p : x₀ ^ p ∈ K := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hqcard]
        exact pow_natCard_eq_one (QuotientGroup.mk x₀ : Q ⧸ K)
      have hord : orderOf (QuotientGroup.mk x₀ : Q ⧸ K) = p := by
        have hdvd : orderOf (QuotientGroup.mk x₀ : Q ⧸ K) ∣ p := by
          rw [← hqcard]
          exact orderOf_dvd_natCard _
        rcases hp.eq_one_or_self_of_dvd _ hdvd with h1' | hp'
        · exfalso
          exact hx₀ ((QuotientGroup.eq_one_iff x₀).mp (orderOf_eq_one_iff.mp h1'))
        · exact hp'
      have : Fintype (Q ⧸ K) := Fintype.ofFinite _
      let fpow : Fin p → Q ⧸ K := fun r => (QuotientGroup.mk x₀ : Q ⧸ K) ^ r.val
      have hf_inj : Function.Injective fpow := by
        have hlt_imp : ∀ r₁ r₂ : Fin p, r₁.val < r₂.val → fpow r₁ ≠ fpow r₂ := by
          intro r₁ r₂ hlt h
          have hpow : (QuotientGroup.mk x₀ : Q ⧸ K) ^ (r₂.val - r₁.val) = 1 := by
            have h1' : (QuotientGroup.mk x₀ : Q ⧸ K) ^ r₁.val *
                (QuotientGroup.mk x₀ : Q ⧸ K) ^ (r₂.val - r₁.val) =
                (QuotientGroup.mk x₀ : Q ⧸ K) ^ r₁.val * 1 := by
              rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one]
              exact h.symm
            exact mul_left_cancel h1'
          have hdvd := orderOf_dvd_of_pow_eq_one hpow
          rw [hord] at hdvd
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
        intro r₁ r₂ h
        apply Fin.ext
        rcases lt_trichotomy r₁.val r₂.val with hlt | heq | hgt'
        · exact (hlt_imp r₁ r₂ hlt h).elim
        · exact heq
        · exact (hlt_imp r₂ r₁ hgt' h.symm).elim
      have hf_bij : Function.Bijective fpow :=
        (Fintype.bijective_iff_injective_and_card fpow).mpr
          ⟨hf_inj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hqcard]⟩
      have hdecomp : ∀ q : Q, ∃! r : Fin p, q * (x₀ ^ r.val)⁻¹ ∈ K := by
        intro q
        obtain ⟨r, hr⟩ := hf_bij.2 (QuotientGroup.mk q)
        refine ⟨r, ?_, ?_⟩
        · dsimp only
          rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
            QuotientGroup.mk_pow]
          change (QuotientGroup.mk q : Q ⧸ K) * (fpow r)⁻¹ = 1
          rw [hr, mul_inv_cancel]
        · intro r' hr'
          have h1' : (QuotientGroup.mk q : Q ⧸ K) = fpow r' := by
            have hq1 := (QuotientGroup.eq_one_iff _).mpr hr'
            rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow] at hq1
            exact mul_inv_eq_one.mp hq1
          exact hf_inj (h1'.symm.trans hr.symm)
      let rOf : Q → Fin p := fun q => (hdecomp q).choose
      have hrOf_mem : ∀ q : Q, q * (x₀ ^ (rOf q).val)⁻¹ ∈ K := fun q => (hdecomp q).choose_spec.1
      have hrOf_uniq : ∀ (q : Q) (r : Fin p), q * (x₀ ^ r.val)⁻¹ ∈ K → rOf q = r :=
        fun q r hr => ((hdecomp q).choose_spec.2 r hr).symm
      let res : (Q →* ℂˣ) → Σ χ : (K →* ℂˣ), {z : ℂˣ // z ^ p = χ ⟨x₀ ^ p, hx₀p⟩} :=
        fun μ => ⟨μ.comp K.subtype, ⟨μ x₀, by rw [← map_pow]; rfl⟩⟩
      let extHom : (Σ χ : (K →* ℂˣ), {z : ℂˣ // z ^ p = χ ⟨x₀ ^ p, hx₀p⟩}) → (Q →* ℂˣ) :=
        fun ⟨χ, z, hz⟩ =>
          { toFun := fun q =>
              χ ⟨q * (x₀ ^ (rOf q).val)⁻¹, hrOf_mem q⟩ * z ^ (rOf q).val
            map_one' := by
              have hr0 : rOf 1 = ⟨0, hp_pos⟩ := hrOf_uniq 1 ⟨0, hp_pos⟩ (by simp)
              have hval : (rOf 1).val = 0 := congrArg Fin.val hr0
              have hk1 : (⟨1 * (x₀ ^ (rOf 1).val)⁻¹, hrOf_mem 1⟩ : K) = 1 := by
                apply Subtype.ext; show 1 * (x₀ ^ (rOf 1).val)⁻¹ = 1; rw [hval]; simp
              rw [hk1, hval, map_one, pow_zero, mul_one]
            map_mul' := fun q₁ q₂ => by
              set r₁ := rOf q₁
              set r₂ := rOf q₂
              set r₃ := rOf (q₁ * q₂)
              have hk₁ : q₁ * (x₀ ^ r₁.val)⁻¹ ∈ K := hrOf_mem q₁
              have hk₂ : q₂ * (x₀ ^ r₂.val)⁻¹ ∈ K := hrOf_mem q₂
              have hk₃ : (q₁ * q₂) * (x₀ ^ r₃.val)⁻¹ ∈ K := hrOf_mem (q₁ * q₂)
              by_cases hsum : r₁.val + r₂.val < p
              · have hmul : (q₁ * q₂) * (x₀ ^ (r₁.val + r₂.val))⁻¹ =
                    (q₁ * (x₀ ^ r₁.val)⁻¹) * (q₂ * (x₀ ^ r₂.val)⁻¹) := by
                  rw [pow_add, mul_inv]; ac_rfl
                have hr₃ : r₃ = ⟨r₁.val + r₂.val, hsum⟩ :=
                  hrOf_uniq (q₁ * q₂) ⟨r₁.val + r₂.val, hsum⟩ (hmul ▸ K.mul_mem hk₁ hk₂)
                have hval : r₃.val = r₁.val + r₂.val := congrArg Fin.val hr₃
                have hkeq : (⟨(q₁ * q₂) * (x₀ ^ r₃.val)⁻¹, hk₃⟩ : K) =
                    ⟨q₁ * (x₀ ^ r₁.val)⁻¹, hk₁⟩ * ⟨q₂ * (x₀ ^ r₂.val)⁻¹, hk₂⟩ := by
                  apply Subtype.ext
                  show (q₁ * q₂) * (x₀ ^ r₃.val)⁻¹ = (q₁ * (x₀ ^ r₁.val)⁻¹) * (q₂ * (x₀ ^ r₂.val)⁻¹)
                  rw [hval, hmul]
                change χ ⟨(q₁ * q₂) * (x₀ ^ r₃.val)⁻¹, hk₃⟩ * z ^ r₃.val =
                  (χ ⟨q₁ * (x₀ ^ r₁.val)⁻¹, hk₁⟩ * z ^ r₁.val) *
                  (χ ⟨q₂ * (x₀ ^ r₂.val)⁻¹, hk₂⟩ * z ^ r₂.val)
                rw [hkeq, map_mul, hval, pow_add]
                ac_rfl
              · have hsub : r₁.val + r₂.val - p < p := by omega
                have hadd : (r₁.val + r₂.val - p) + p = r₁.val + r₂.val := by omega
                have hmul_id : (q₁ * q₂) * (x₀ ^ (r₁.val + r₂.val - p))⁻¹ =
                    (q₁ * (x₀ ^ r₁.val)⁻¹) * (q₂ * (x₀ ^ r₂.val)⁻¹) * (x₀ ^ p) := by
                  have hx : x₀ ^ (r₁.val + r₂.val - p) * x₀ ^ p = x₀ ^ r₁.val * x₀ ^ r₂.val := by
                    rw [← pow_add, hadd, pow_add]
                  have hinv_eq : (x₀ ^ (r₁.val + r₂.val - p))⁻¹ * (x₀ ^ p)⁻¹ =
                      (x₀ ^ r₁.val)⁻¹ * (x₀ ^ r₂.val)⁻¹ := by
                    rw [← mul_inv, hx, mul_inv]
                  calc (q₁ * q₂) * (x₀ ^ (r₁.val + r₂.val - p))⁻¹
                      = (q₁ * q₂) * ((x₀ ^ (r₁.val + r₂.val - p))⁻¹ * (x₀ ^ p)⁻¹) * x₀ ^ p := by
                        group
                    _ = (q₁ * q₂) * ((x₀ ^ r₁.val)⁻¹ * (x₀ ^ r₂.val)⁻¹) * x₀ ^ p := by rw [hinv_eq]
                    _ = (q₁ * (x₀ ^ r₁.val)⁻¹) * (q₂ * (x₀ ^ r₂.val)⁻¹) * x₀ ^ p := by ac_rfl
                have hr₃ : r₃ = ⟨r₁.val + r₂.val - p, hsub⟩ :=
                  hrOf_uniq (q₁ * q₂) ⟨r₁.val + r₂.val - p, hsub⟩
                    (hmul_id ▸ K.mul_mem (K.mul_mem hk₁ hk₂) hx₀p)
                have hval : r₃.val = r₁.val + r₂.val - p := congrArg Fin.val hr₃
                have hkeq : (⟨(q₁ * q₂) * (x₀ ^ r₃.val)⁻¹, hk₃⟩ : K) =
                    ⟨q₁ * (x₀ ^ r₁.val)⁻¹, hk₁⟩ * ⟨q₂ * (x₀ ^ r₂.val)⁻¹, hk₂⟩ * ⟨x₀ ^ p, hx₀p⟩ := by
                  apply Subtype.ext
                  show (q₁ * q₂) * (x₀ ^ r₃.val)⁻¹ =
                    (q₁ * (x₀ ^ r₁.val)⁻¹) * (q₂ * (x₀ ^ r₂.val)⁻¹) * x₀ ^ p
                  rw [hval, hmul_id]
                change χ ⟨(q₁ * q₂) * (x₀ ^ r₃.val)⁻¹, hk₃⟩ * z ^ r₃.val =
                  (χ ⟨q₁ * (x₀ ^ r₁.val)⁻¹, hk₁⟩ * z ^ r₁.val) *
                  (χ ⟨q₂ * (x₀ ^ r₂.val)⁻¹, hk₂⟩ * z ^ r₂.val)
                rw [hkeq, map_mul, map_mul, ← hz, hval]
                have hzpow : z ^ p * z ^ (r₁.val + r₂.val - p) = z ^ r₁.val * z ^ r₂.val := by
                  rw [← pow_add, add_comm p, hadd, pow_add]
                calc χ ⟨q₁ * (x₀ ^ r₁.val)⁻¹, hk₁⟩ * χ ⟨q₂ * (x₀ ^ r₂.val)⁻¹, hk₂⟩ * z ^ p *
                      z ^ (r₁.val + r₂.val - p)
                    = χ ⟨q₁ * (x₀ ^ r₁.val)⁻¹, hk₁⟩ * χ ⟨q₂ * (x₀ ^ r₂.val)⁻¹, hk₂⟩ *
                      (z ^ p * z ^ (r₁.val + r₂.val - p)) := by ac_rfl
                  _ = χ ⟨q₁ * (x₀ ^ r₁.val)⁻¹, hk₁⟩ * χ ⟨q₂ * (x₀ ^ r₂.val)⁻¹, hk₂⟩ *
                      (z ^ r₁.val * z ^ r₂.val) := by rw [hzpow]
                  _ = χ ⟨q₁ * (x₀ ^ r₁.val)⁻¹, hk₁⟩ * z ^ r₁.val *
                      (χ ⟨q₂ * (x₀ ^ r₂.val)⁻¹, hk₂⟩ * z ^ r₂.val) := by ac_rfl }
      have hleft : Function.LeftInverse extHom res := by
        intro μ
        apply MonoidHom.ext
        intro q
        show μ (q * (x₀ ^ (rOf q).val)⁻¹) * (μ x₀) ^ (rOf q).val = μ q
        rw [map_mul, map_inv, map_pow]
        group
      have hright' : Function.RightInverse extHom res := by
        rintro ⟨χ, z, hz⟩
        have hfst : (extHom ⟨χ, z, hz⟩).comp K.subtype = χ := by
          ext k
          dsimp [extHom]
          have hr0 : rOf k.1 = ⟨0, hp_pos⟩ := hrOf_uniq k.1 ⟨0, hp_pos⟩ (by simp)
          have hval : (rOf k.1).val = 0 := congrArg Fin.val hr0
          have hkk : (⟨k.1 * (x₀ ^ (rOf k.1).val)⁻¹, hrOf_mem k.1⟩ : K) = k := by
            apply Subtype.ext; show k.1 * (x₀ ^ (rOf k.1).val)⁻¹ = k.1; rw [hval]; simp
          rw [hkk, hval, pow_zero, mul_one]
        have hsnd : extHom ⟨χ, z, hz⟩ x₀ = z := by
          dsimp [extHom]
          have hp1 : 1 < p := hp.one_lt
          have hr1 : rOf x₀ = ⟨1, hp1⟩ := hrOf_uniq x₀ ⟨1, hp1⟩ (by simp)
          have hval : (rOf x₀).val = 1 := congrArg Fin.val hr1
          have hk1 : (⟨x₀ * (x₀ ^ (rOf x₀).val)⁻¹, hrOf_mem x₀⟩ : K) = 1 := by
            apply Subtype.ext; show x₀ * (x₀ ^ (rOf x₀).val)⁻¹ = 1; rw [hval]; simp
          rw [hk1, hval, map_one, pow_one, one_mul]
        have hpair : ∀ (a b : K →* ℂˣ) (ha : {w : ℂˣ // w ^ p = a ⟨x₀ ^ p, hx₀p⟩})
            (hb : {w : ℂˣ // w ^ p = b ⟨x₀ ^ p, hx₀p⟩}),
            a = b → ha.1 = hb.1 → (⟨a, ha⟩ : Σ f : K →* ℂˣ, {w : ℂˣ // w ^ p = f ⟨x₀ ^ p, hx₀p⟩}) = ⟨b, hb⟩ := by
          rintro a _ ⟨w₁, h1'⟩ ⟨w₂, h2'⟩ rfl hw
          subst hw
          rfl
        exact hpair _ _ _ _ hfst hsnd
      let eqv : (Q →* ℂˣ) ≃ Σ χ : (K →* ℂˣ), {z : ℂˣ // z ^ p = χ ⟨x₀ ^ p, hx₀p⟩} :=
        { toFun := res, invFun := extHom, left_inv := hleft, right_inv := hright' }
      refine ⟨?_, ?_⟩
      · rw [Nat.card_congr eqv]
        have : Fintype (K →* ℂˣ) := by
          have : Finite (K →* ℂˣ) :=
            Nat.finite_of_card_ne_zero (by rw [hKcard]; exact Nat.card_pos.ne')
          exact Fintype.ofFinite _
        have : ∀ χ : K →* ℂˣ, Fintype {z : ℂˣ // z ^ p = χ ⟨x₀ ^ p, hx₀p⟩} := fun χ => by
          have : Finite {z : ℂˣ // z ^ p = χ ⟨x₀ ^ p, hx₀p⟩} :=
            Nat.finite_of_card_ne_zero (by rw [card_complexUnits_pow_eq _ hp_pos]; exact hp_pos.ne')
          exact Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
        simp_rw [← Nat.card_eq_fintype_card, card_complexUnits_pow_eq _ hp_pos]
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
          hKcard, mul_comm, ← Subgroup.card_mul_index K, mul_comm]
      · intro q hq
        by_cases hqK : q ∈ K
        · obtain ⟨χ, hχ⟩ := hKsep ⟨q, hqK⟩ (fun h => hq (congrArg Subtype.val h))
          obtain ⟨z, hz⟩ := exists_complexUnits_pow_eq (χ ⟨x₀ ^ p, hx₀p⟩) hp_pos.ne'
          refine ⟨extHom ⟨χ, z, hz⟩, ?_⟩
          have hres : (extHom ⟨χ, z, hz⟩).comp K.subtype = χ :=
            congrArg Sigma.fst (hright' ⟨χ, z, hz⟩)
          have hval : extHom ⟨χ, z, hz⟩ q = χ ⟨q, hqK⟩ :=
            congrArg (fun f : K →* ℂˣ => f ⟨q, hqK⟩) hres
          rw [hval]
          exact hχ
        · let ζc : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
          have hprim : IsPrimitiveRoot ζc p := Complex.isPrimitiveRoot_exp p hp_pos.ne'
          let ζ : ℂˣ := Units.mk0 ζc (Complex.exp_ne_zero _)
          have hζp : ζ ^ p = (1 : K →* ℂˣ) ⟨x₀ ^ p, hx₀p⟩ := by
            apply Units.ext
            change ζc ^ p = 1
            exact hprim.pow_eq_one
          refine ⟨extHom ⟨1, ζ, hζp⟩, ?_⟩
          dsimp [extHom]
          change (1 : ℂˣ) * ζ ^ (rOf q).val ≠ 1
          rw [one_mul]
          have hr_ne0 : (rOf q).val ≠ 0 := by
            intro h0
            have hk : q * (x₀ ^ (rOf q).val)⁻¹ ∈ K := hrOf_mem q
            rw [h0, pow_zero, inv_one, mul_one] at hk
            exact hqK hk
          intro h1'
          have h1c : ζc ^ (rOf q).val = 1 := congrArg Units.val h1'
          have hdvd := hprim.dvd_of_pow_eq_one (rOf q).val h1c
          have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hr_ne0) hdvd
          exact absurd hle (not_le.mpr (rOf q).isLt)

private lemma sum_characters_complex (Q : Type) [CommGroup Q] [Fintype Q] [DecidableEq Q]
    [Fintype (Q →* ℂˣ)] (q : Q) :
    (∑ μ : Q →* ℂˣ, (μ q : ℂ)) = if q = 1 then (Nat.card Q : ℂ) else 0 := by
  by_cases hq : q = 1
  · subst hq
    simp only [map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ↓reduceIte]
    rw [← Nat.card_eq_fintype_card, (card_hom_complexUnits_eq_and_sep Q).1]
  · simp only [hq, ↓reduceIte]
    obtain ⟨μ₀, hμ₀⟩ := (card_hom_complexUnits_eq_and_sep Q).2 q hq
    have hshift : (μ₀ q : ℂ) * ∑ μ : Q →* ℂˣ, (μ q : ℂ) = ∑ μ : Q →* ℂˣ, (μ q : ℂ) := by
      rw [Finset.mul_sum]
      let e : (Q →* ℂˣ) ≃ (Q →* ℂˣ) :=
        { toFun := fun μ => μ₀ * μ
          invFun := fun μ => μ₀⁻¹ * μ
          left_inv := fun μ => by ext x; simp
          right_inv := fun μ => by ext x; simp }
      calc ∑ μ : Q →* ℂˣ, (μ₀ q : ℂ) * (μ q : ℂ)
          = ∑ μ : Q →* ℂˣ, ((e μ) q : ℂ) := by
            refine Finset.sum_congr rfl (fun μ _ => ?_)
            simp [e]
        _ = ∑ μ : Q →* ℂˣ, (μ q : ℂ) := Equiv.sum_comp e (fun μ => (μ q : ℂ))
    have hne : (μ₀ q : ℂ) - 1 ≠ 0 := by
      intro h
      apply hμ₀
      apply Units.ext
      exact sub_eq_zero.mp h
    have hzero : ((μ₀ q : ℂ) - 1) * ∑ μ : Q →* ℂˣ, (μ q : ℂ) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left hne

private lemma fourier_orbit_induction_fixed_point
    (N H : Type) [CommGroup N] [Fintype N] [DecidableEq N] [Fintype (N →* ℂˣ)]
    [Group H] [Fintype H] (φ : H →* MulAut N) (g : N ⋊[φ] H) :
    ((Finset.univ.filter (fun n : N => g.1 * φ g.2 n = n)).card : ℂ) =
      ∑ lam : N →* ℂˣ,
        if (∀ n : N, lam (φ g.2 n) = lam n) then (lam g.1 : ℂ) else 0 := by
  classical
  let A : MulAut N := φ g.2
  let f : N →* N :=
    { toFun := fun n => A n * n⁻¹
      map_one' := by simp
      map_mul' := fun x y => by rw [map_mul, mul_inv]; ac_rfl }
  let I : Subgroup N := f.range
  have : I.Normal := Subgroup.normal_of_isMulCommutative I
  have : Fintype (N ⧸ I) := Fintype.ofFinite _
  have : Fintype ((N ⧸ I) →* ℂˣ) := by
    have : Finite ((N ⧸ I) →* ℂˣ) :=
      Nat.finite_of_card_ne_zero (by rw [(card_hom_complexUnits_eq_and_sep (N ⧸ I)).1]; exact Nat.card_pos.ne')
    exact Fintype.ofFinite _
  let invSet : Finset (N →* ℂˣ) :=
    Finset.univ.filter (fun lam : N →* ℂˣ => ∀ n : N, lam (A n) = lam n)
  have hRHS1 : (∑ lam : N →* ℂˣ,
      if (∀ n : N, lam (φ g.2 n) = lam n) then (lam g.1 : ℂ) else 0) =
      ∑ lam ∈ invSet, (lam g.1 : ℂ) := by
    rw [Finset.sum_filter]
  have hmem_inv : ∀ lam : N →* ℂˣ,
      (∀ n : N, lam (A n) = lam n) ↔ ∀ x ∈ I, lam x = 1 := by
    intro lam
    constructor
    · rintro h x ⟨n, rfl⟩
      show lam (A n * n⁻¹) = 1
      rw [map_mul, map_inv, h n, mul_inv_cancel]
    · intro h n
      have h1 : lam (A n * n⁻¹) = 1 := h (f n) ⟨n, rfl⟩
      rw [map_mul, map_inv] at h1
      exact mul_inv_eq_one.mp h1
  have hRHS2 : (∑ lam ∈ invSet, (lam g.1 : ℂ)) =
      ∑ μ : (N ⧸ I) →* ℂˣ, (μ (QuotientGroup.mk g.1) : ℂ) := by
    symm
    refine Finset.sum_nbij' (fun μ => μ.comp (QuotientGroup.mk' I))
      (fun lam => if h : I ≤ lam.ker then QuotientGroup.lift I lam (fun x hx => h hx) else 1)
      ?_ ?_ ?_ ?_ ?_
    · intro μ _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (hmem_inv _).mpr ?_⟩
      intro x hx
      simp [(QuotientGroup.eq_one_iff x).mpr hx]
    · intro lam _
      exact Finset.mem_univ _
    · intro μ _
      have hker : I ≤ (μ.comp (QuotientGroup.mk' I)).ker := by
        intro x hx
        show μ (QuotientGroup.mk' I x) = 1
        simp [(QuotientGroup.eq_one_iff x).mpr hx]
      simp only [hker, ↓reduceDIte]
      apply MonoidHom.ext
      intro q
      obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective I q
      rw [← hx]
      rfl
    · intro lam hlam
      have hker : I ≤ lam.ker := fun x hx => (hmem_inv lam).mp (Finset.mem_filter.mp hlam).2 x hx
      simp only [hker, ↓reduceDIte]
      apply MonoidHom.ext
      intro x
      rfl
    · intro μ _
      rfl
  rw [hRHS1, hRHS2, sum_characters_complex]
  by_cases hg : g.1 ∈ I
  · have hq1 : (QuotientGroup.mk g.1 : N ⧸ I) = 1 := (QuotientGroup.eq_one_iff g.1).mpr hg
    simp only [hq1, ↓reduceIte]
    have hg_inv : g.1⁻¹ ∈ I := I.inv_mem hg
    obtain ⟨n₀, hn₀⟩ := hg_inv
    have hcard_eq : (Finset.univ.filter (fun n : N => g.1 * φ g.2 n = n)).card =
        Nat.card f.ker := by
      have hfilt : ∀ n : N, g.1 * φ g.2 n = n ↔ f (n * n₀⁻¹) = 1 := by
        intro n
        have hf_eq : f (n * n₀⁻¹) = (A n * n⁻¹) * g.1 := by
          rw [map_mul, map_inv, hn₀, inv_inv]
          rfl
        rw [hf_eq]
        constructor
        · intro h
          calc A n * n⁻¹ * g.1 = (g.1 * A n) * n⁻¹ := by ac_rfl
            _ = n * n⁻¹ := by rw [h]
            _ = 1 := mul_inv_cancel n
        · intro h
          calc g.1 * A n = (A n * n⁻¹ * g.1) * n := by
                calc g.1 * A n = (g.1 * A n) * (n⁻¹ * n) := by rw [inv_mul_cancel, mul_one]
                  _ = (A n * n⁻¹ * g.1) * n := by ac_rfl
            _ = 1 * n := by rw [h]
            _ = n := one_mul n
      let e : {n : N // g.1 * φ g.2 n = n} ≃ f.ker :=
        { toFun := fun n => ⟨n.1 * n₀⁻¹, (hfilt n.1).mp n.2⟩
          invFun := fun k => ⟨k.1 * n₀, (hfilt (k.1 * n₀)).mpr (by
            have hk1 : f k.1 = 1 := k.2
            simpa [mul_inv_cancel_right] using hk1)⟩
          left_inv := fun n => by ext; simp
          right_inv := fun k => by ext; simp }
      rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hker_eq : Nat.card f.ker = Nat.card (N ⧸ I) := by
      have h1 : Nat.card f.ker * Nat.card f.range = Nat.card N := by
        have hmul := Subgroup.card_mul_index f.ker
        have hidx : f.ker.index = Nat.card f.range :=
          Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv
        rwa [hidx] at hmul
      have h2 : Nat.card I * Nat.card (N ⧸ I) = Nat.card N := Subgroup.card_mul_index I
      have hpos : 0 < Nat.card I := Nat.card_pos
      have hmul_eq : Nat.card I * Nat.card f.ker = Nat.card I * Nat.card (N ⧸ I) := by
        calc Nat.card I * Nat.card f.ker = Nat.card f.ker * Nat.card f.range := mul_comm _ _
          _ = Nat.card N := h1
          _ = Nat.card I * Nat.card (N ⧸ I) := h2.symm
      exact Nat.eq_of_mul_eq_mul_left hpos hmul_eq
    rw [hcard_eq, hker_eq]
  · have hqne : (QuotientGroup.mk g.1 : N ⧸ I) ≠ 1 := by
      intro h; exact hg ((QuotientGroup.eq_one_iff g.1).mp h)
    simp only [hqne, ↓reduceIte]
    have hempty : Finset.univ.filter (fun n : N => g.1 * φ g.2 n = n) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n _ h
      apply hg
      have hf : f n = g.1⁻¹ := by
        show A n * n⁻¹ = g.1⁻¹
        calc A n * n⁻¹ = g.1⁻¹ * (g.1 * A n) * n⁻¹ := by rw [inv_mul_cancel_left]
          _ = g.1⁻¹ * n * n⁻¹ := by rw [h]
          _ = g.1⁻¹ := mul_inv_cancel_right _ _
      have hinv : g.1⁻¹ ∈ I := ⟨n, hf⟩
      simpa using I.inv_mem hinv
    rw [hempty, Finset.card_empty, Nat.cast_zero]

/-! ### Part 3: Adjoint Trace Identity and Self-Duality Normalization -/

private lemma adjoint_trace_identity (M : Matrix (Fin 2) (Fin 2) ℂ) (hdet : M.det ≠ 0) :
    M.trace ^ 2 / M.det - 1 = 1 + (M * M).trace / M.det := by
  simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at hdet ⊢
  field_simp [hdet]
  ring

private lemma self_duality_normalization (G : Type) [CommGroup G] (χ ω : G)
    (h : χ ^ 3 = ω⁻¹ ^ 2) :
    let μ := (χ * ω)⁻¹
    μ ^ 2 = χ ∧ μ ^ 3 = ω⁻¹ := by
  dsimp only
  constructor
  · calc (χ * ω)⁻¹ ^ 2 = χ⁻¹ ^ 2 * ω⁻¹ ^ 2 := by rw [mul_inv, mul_pow, mul_comm]
      _ = χ⁻¹ ^ 2 * χ ^ 3 := by rw [← h]
      _ = χ := by group
  · calc (χ * ω)⁻¹ ^ 3 = (χ ^ 3)⁻¹ * ω⁻¹ ^ 3 := by
          rw [mul_inv, mul_pow, inv_pow, mul_comm]
      _ = (ω⁻¹ ^ 2)⁻¹ * ω⁻¹ ^ 3 := by rw [h]
      _ = ω⁻¹ := by group

/-! ### Part 4: Schur's Lemma for Abelian Faithful Irreducible Modules & Nilpotent Fixed Points -/

/-- Schur's lemma for finite abelian groups: a finite abelian group acting faithfully and
irreducibly on a nontrivial finite elementary abelian `p`-group is cyclic. -/
lemma abelian_faithful_irred_isCyclic
    {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {M : Type*} [CommGroup M] [Finite M]
    (φ : M →* MulAut (Multiplicative (Fin n → ZMod p)))
    (hfaith : Function.Injective φ)
    (hirred : ∀ W : Subgroup (Multiplicative (Fin n → ZMod p)),
      (∀ m : M, W.map (φ m).toMonoidHom = W) → W = ⊥ ∨ W = ⊤) :
    IsCyclic M := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let toLin : M →* (Module.End (ZMod p) (Fin n → ZMod p)) :=
    { toFun := fun m =>
        let f : (Fin n → ZMod p) →+ (Fin n → ZMod p) :=
          { toFun := fun v => Multiplicative.toAdd (φ m (Multiplicative.ofAdd v))
            map_zero' := by simp
            map_add' := fun u v => by
              change Multiplicative.toAdd (φ m (Multiplicative.ofAdd u * Multiplicative.ofAdd v)) = _
              rw [map_mul, toAdd_mul] }
        { toFun := f
          map_add' := f.map_add
          map_smul' := fun c v => by
            simp only [RingHom.id_apply]
            have hc : c = (c.val : ZMod p) := (ZMod.natCast_zmod_val c).symm
            rw [hc, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
            exact f.map_nsmul c.val v }
      map_one' := by ext v; simp
      map_mul' := fun m₁ m₂ => by ext v; simp }
  let R : Subring (Module.End (ZMod p) (Fin n → ZMod p)) :=
    Subring.closure (Set.range toLin)
  have hcomm_gen : ∀ a ∈ Set.range toLin, ∀ b ∈ Set.range toLin, a * b = b * a := by
    rintro _ ⟨m₁, rfl⟩ _ ⟨m₂, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm m₁ m₂]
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
    let Ksub : Subgroup (Multiplicative (Fin n → ZMod p)) :=
      { carrier := {v | r.1 (Multiplicative.toAdd v) = 0}
        mul_mem' := fun {u v} hu hv => by
          show r.1 (Multiplicative.toAdd (u * v)) = 0
          rw [toAdd_mul, map_add, hu, hv, add_zero]
        one_mem' := by show r.1 0 = 0; exact map_zero r.1
        inv_mem' := fun {u} hu => by
          show r.1 (Multiplicative.toAdd u⁻¹) = 0
          rw [toAdd_inv, map_neg, hu, neg_zero] }
    have hKinv : ∀ m : M, Ksub.map (φ m).toMonoidHom = Ksub := by
      intro m
      have hcm : r.1 * toLin m = toLin m * r.1 :=
        hR_comm r.1 r.2 (toLin m) (Subring.subset_closure ⟨m, rfl⟩)
      have hcomm_app : ∀ v : Fin n → ZMod p, r.1 (toLin m v) = toLin m (r.1 v) := fun v =>
        congrArg (fun f : Module.End (ZMod p) (Fin n → ZMod p) => f v) hcm
      ext w
      constructor
      · rintro ⟨u, hu, rfl⟩
        change r.1 (toLin m (Multiplicative.toAdd u)) = 0
        rw [hcomm_app, hu, map_zero]
      · intro hw
        refine ⟨(φ m)⁻¹ w, ?_, by simp⟩
        change r.1 (Multiplicative.toAdd ((φ m)⁻¹ w)) = 0
        have h1 : toLin m (r.1 (Multiplicative.toAdd ((φ m)⁻¹ w))) = 0 := by
          rw [← hcomm_app]
          have h2 : toLin m (Multiplicative.toAdd ((φ m)⁻¹ w)) = Multiplicative.toAdd w := by
            change Multiplicative.toAdd (φ m (Multiplicative.ofAdd (Multiplicative.toAdd ((φ m)⁻¹ w)))) = _
            simp
          rw [h2]
          exact hw
        have hlin_inj : Function.Injective (toLin m) := by
          intro a b hab
          have : φ m (Multiplicative.ofAdd a) = φ m (Multiplicative.ofAdd b) :=
            Multiplicative.toAdd.injective hab
          exact Multiplicative.ofAdd.injective ((φ m).injective this)
        exact hlin_inj (h1.trans (map_zero (toLin m)).symm)
    rcases hirred Ksub hKinv with hbot | htop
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
    have hv : (0 : Module.End (ZMod p) (Fin n → ZMod p)) (fun _ => 1) =
        (1 : Module.End (ZMod p) (Fin n → ZMod p)) (fun _ => 1) :=
      congrArg (fun x : R => x.1 (fun _ => 1)) h01
    have h01' : (0 : ZMod p) = 1 := congrFun hv ⟨0, hn⟩
    exact zero_ne_one h01'
  have : NoZeroDivisors R :=
    ⟨fun {a b} hab => by
      by_contra h
      push Not at h
      obtain ⟨ha, hb⟩ := h
      have hne : ∃ v : Fin n → ZMod p, b.1 v ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hb; apply Subtype.ext; apply LinearMap.ext; exact hall
      obtain ⟨v, hv⟩ := hne
      have hzero : a.1 (b.1 v) = 0 := congrArg (fun x : R => x.1 v) hab
      exact hv (hR_inj a ha (hzero.trans (map_zero a.1).symm))⟩
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  let emb : M →* R :=
    { toFun := fun m => ⟨toLin m, Subring.subset_closure ⟨m, rfl⟩⟩
      map_one' := Subtype.ext (map_one toLin)
      map_mul' := fun m₁ m₂ => Subtype.ext (map_mul toLin m₁ m₂) }
  have hemb_inj : Function.Injective emb := by
    intro m₁ m₂ h
    apply hfaith
    apply MulEquiv.ext
    intro v
    apply Multiplicative.toAdd.injective
    have hlin : toLin m₁ = toLin m₂ := congrArg Subtype.val h
    exact congrArg (fun f : Module.End (ZMod p) (Fin n → ZMod p) => f (Multiplicative.toAdd v)) hlin
  exact isCyclic_of_injective_ringHom emb hemb_inj

/-- In any finite nilpotent group, every nontrivial normal subgroup intersects the center
nontrivially. -/
private lemma inf_center_ne_bot_of_nilpotent {F : Type*} [Group F] [Finite F]
    [Group.IsNilpotent F] {V : Subgroup F} [V.Normal] (hV : V ≠ ⊥) :
    V ⊓ Subgroup.center F ≠ ⊥ := by
  classical
  have hk : Subgroup.upperCentralSeries F (Group.nilpotencyClass F) = ⊤ :=
    Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr le_rfl
  have hex : ∃ m : ℕ, V ⊓ Subgroup.upperCentralSeries F m ≠ ⊥ :=
    ⟨Group.nilpotencyClass F, by rw [hk, inf_top_eq]; exact hV⟩
  let m := Nat.find hex
  have hm_ne : V ⊓ Subgroup.upperCentralSeries F m ≠ ⊥ := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have h0' : m = 0 := by omega
    rw [h0', Subgroup.upperCentralSeries_zero, inf_bot_eq] at hm_ne
    exact hm_ne rfl
  have hm_prev : V ⊓ Subgroup.upperCentralSeries F (m - 1) = ⊥ :=
    not_not.mp (Nat.find_min hex (by omega : m - 1 < m))
  obtain ⟨⟨x, hxmem⟩, hxne1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hm_ne
  have hx_cent : x ∈ Subgroup.center F := by
    rw [Subgroup.mem_center_iff]
    intro g
    have hstep : m = (m - 1) + 1 := by omega
    have hxU : x ∈ Subgroup.upperCentralSeries F ((m - 1) + 1) := hstep ▸ hxmem.2
    have hcommU : ⁅x, g⁆ ∈ Subgroup.upperCentralSeries F (m - 1) :=
      (Subgroup.mem_upperCentralSeriesStep (Subgroup.upperCentralSeries F (m - 1)) x).mp hxU g
    have hcommV : ⁅x, g⁆ ∈ V := by
      rw [commutatorElement_def]
      have h1 : g * x⁻¹ * g⁻¹ ∈ V := Subgroup.Normal.conj_mem ‹V.Normal› x⁻¹ (V.inv_mem hxmem.1) g
      have : x * (g * x⁻¹ * g⁻¹) ∈ V := V.mul_mem hxmem.1 h1
      simpa [mul_assoc] using this
    have hcomm1 : ⁅x, g⁆ = 1 := by
      have : ⁅x, g⁆ ∈ V ⊓ Subgroup.upperCentralSeries F (m - 1) := ⟨hcommV, hcommU⟩
      rwa [hm_prev, Subgroup.mem_bot] at this
    rw [commutatorElement_def] at hcomm1
    calc g * x = (x * g * x⁻¹ * g⁻¹)⁻¹ * (x * g) := by group
      _ = 1⁻¹ * (x * g) := by rw [hcomm1]
      _ = x * g := by simp
  refine Subgroup.ne_bot_iff_exists_ne_one.mpr ⟨⟨x, hxmem.1, hx_cent⟩, fun h => ?_⟩
  apply hxne1
  apply Subtype.ext
  exact congrArg (fun a : (V ⊓ Subgroup.center F : Subgroup F) => a.1) h

/-- A finite `p`-group acting on a nontrivial finite `p`-group has a nontrivial fixed point. -/
lemma pgroup_action_exists_fixed {p : ℕ} (hp : p.Prime)
    {V P : Type*} [CommGroup V] [Finite V] [Group P] [Finite P]
    (hVp : IsPGroup p V) (hPp : IsPGroup p P) (hV : 1 < Nat.card V)
    (φ : P →* MulAut V) :
    ∃ v : V, v ≠ 1 ∧ ∀ x : P, φ x v = v := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let G := V ⋊[φ] P
  have : Finite G := Finite.of_equiv (V × P)
    { toFun := fun q => ⟨q.1, q.2⟩
      invFun := fun g => (g.left, g.right)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hGcard : Nat.card G = Nat.card V * Nat.card P := by
    rw [← Nat.card_prod]
    exact Nat.card_congr
      { toFun := fun g => (g.left, g.right)
        invFun := fun q => ⟨q.1, q.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hGp : IsPGroup p G := by
    rw [isPGroup_iff_prime_dvd hp] at hVp hPp ⊢
    intro q hq hdvd
    rw [hGcard] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · exact hVp q hq h1
    · exact hPp q hq h2
  have : Group.IsNilpotent G := hGp.isNilpotent
  let Vsub : Subgroup G := (SemidirectProduct.inl : V →* G).range
  have : Vsub.Normal := by
    have heq : Vsub = (SemidirectProduct.rightHom : G →* P).ker :=
      semidirectProduct_ker_rightHom.symm
    rw [heq]
    exact MonoidHom.normal_ker _
  have hVne : Vsub ≠ ⊥ := by
    intro hbot
    have h1 : Nat.card V = 1 := by
      let eV : V ≃ Vsub :=
        { toFun := fun v => ⟨SemidirectProduct.inl v, ⟨v, rfl⟩⟩
          invFun := fun y => y.1.left
          left_inv := fun _ => rfl
          right_inv := fun y => by
            obtain ⟨v, hv⟩ := y.2
            apply Subtype.ext
            show SemidirectProduct.inl y.1.left = y.1
            rw [← hv]; rfl }
      rw [Nat.card_congr eV, hbot, Subgroup.card_bot]
    omega
  obtain ⟨⟨z, hzmem⟩, hzne1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp (inf_center_ne_bot_of_nilpotent hVne)
  obtain ⟨v, hv⟩ := hzmem.1
  have hvne1 : v ≠ 1 := by
    intro hv1
    apply hzne1
    apply Subtype.ext
    show z = 1
    rw [← hv, hv1, map_one]
  refine ⟨v, hvne1, fun x => ?_⟩
  have hcomm := (Subgroup.mem_center_iff.mp hzmem.2) (SemidirectProduct.inr x)
  rw [← hv] at hcomm
  have hconj : (SemidirectProduct.inr x : G) * (SemidirectProduct.inl v : G) *
      (SemidirectProduct.inr x : G)⁻¹ = (SemidirectProduct.inl (φ x v) : G) := by
    apply SemidirectProduct.ext <;> simp
  have heq : (SemidirectProduct.inl (φ x v) : G) = (SemidirectProduct.inl v : G) := by
    rw [← hconj, hcomm, mul_inv_cancel_right]
  exact SemidirectProduct.inl_injective heq

/-! ### Part 5: Core-Free Maximal Subgroup Descent & Theorem A Assembly -/

private lemma strongChange_of_coreFree_maximal
    (S : BaseChangeTransferSystem) (G : Type) [Group G] [Fintype G]
    (hC : InClassC G)
    (ih : ∀ (G' : Type) [Group G'] [Fintype G'],
      Nat.card G' < Nat.card G → InClassC G' → ∀ (K : Subgroup G'), S.StrongChange G' K)
    (M : Subgroup G) (hMlt : M < ⊤)
    (hMcoat : ∀ M' : Subgroup G, M < M' → M' = ⊤)
    (hMcorefree : ∀ N : Subgroup G, N.Normal → N ≤ M → N = ⊥) :
    S.StrongChange G M := by
  classical
  have hGne : (⊤ : Subgroup G) ≠ ⊥ := by
    intro h
    apply hMlt.ne
    exact le_antisymm le_top (h ▸ bot_le)
  let Nset : Finset (Subgroup G) := Finset.univ.filter (fun V : Subgroup G => V.Normal ∧ V ≠ ⊥)
  have hNset : Nset.Nonempty := ⟨⊤, Finset.mem_filter.mpr ⟨Finset.mem_univ _, inferInstance, hGne⟩⟩
  obtain ⟨V, hVmem, hVmin⟩ := Nset.exists_min_image (fun V : Subgroup G => Nat.card V) hNset
  have hVnorm : V.Normal := (Finset.mem_filter.mp hVmem).2.1
  have : V.Normal := hVnorm
  have hVne : V ≠ ⊥ := (Finset.mem_filter.mp hVmem).2.2
  have hVatom : ∀ W : Subgroup G, W.Normal → W < V → W = ⊥ := by
    intro W hW hWV
    by_contra hWne
    have hWmem : W ∈ Nset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW, hWne⟩
    have hle := hVmin W hWmem
    have hlt := card_lt_of_lt hWV
    omega
  have hVM_sup : V ⊔ M = ⊤ := by
    apply hMcoat
    refine lt_of_le_of_ne le_sup_right ?_
    intro heq
    have hVM : V ≤ M := sup_eq_right.mp heq.symm
    exact hVne (hMcorefree V hVnorm hVM)
  have hGsolv : Group.IsSolvable G := hC.1.1
  have hVcomm : ∀ u v : V, u * v = v * u := by
    let D : Subgroup G := (commutator V).map V.subtype
    have hDV : D ≤ V := Subgroup.map_subtype_le _
    have hDnorm : D.Normal := normal_map_of_characteristic V (commutator V)
    have hDlt : D < V := by
      refine lt_of_le_of_ne hDV ?_
      intro heq
      have : Group.IsSolvable V := inferInstance
      have hcomm_top : commutator V = ⊤ := by
        ext x
        refine ⟨fun _ => Subgroup.mem_top _, fun _ => ?_⟩
        have hxD : (x : G) ∈ D := by rw [heq]; exact x.2
        obtain ⟨y, hy, hyx⟩ := hxD
        exact (Subtype.ext hyx) ▸ hy
      have hder : ∀ k : ℕ, derivedSeries V k = ⊤ := by
        intro k
        induction k with
        | zero => exact derivedSeries_zero V
        | succ k ihk =>
          rw [derivedSeries_succ, ihk]
          exact hcomm_top
      obtain ⟨k, hk⟩ := (Group.isSolvable_def V).mp inferInstance
      rw [hder k] at hk
      apply hVne
      ext x
      refine ⟨fun hx => ?_, fun hx => hx ▸ V.one_mem⟩
      have : (⟨x, hx⟩ : V) ∈ (⊥ : Subgroup V) := hk ▸ Subgroup.mem_top _
      exact congrArg Subtype.val this
    have hDbot : D = ⊥ := hVatom D hDnorm hDlt
    intro u v
    have hcomm_mem : (⁅u, v⁆ : V).1 ∈ D :=
      ⟨⁅u, v⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v), rfl⟩
    rw [hDbot, Subgroup.mem_bot] at hcomm_mem
    have h1 : u * v * u⁻¹ * v⁻¹ = 1 := Subtype.ext hcomm_mem
    calc u * v = (u * v * u⁻¹ * v⁻¹) * (v * u) := by group
      _ = 1 * (v * u) := by rw [h1]
      _ = v * u := one_mul _
  let : CommGroup V := { (inferInstance : Group V) with mul_comm := hVcomm }
  have hVM_inf : V ⊓ M = ⊥ := by
    let VM : Subgroup G := V ⊓ M
    apply hMcorefree VM ?_ inf_le_right
    refine ⟨fun x hx g => ?_⟩
    have hg : g ∈ V ⊔ M := hVM_sup ▸ Subgroup.mem_top g
    have hnorm_mem : g ∈ Subgroup.normalizer (VM : Set G) := by
      have hVle : V ≤ Subgroup.normalizer (VM : Set G) := by
        intro v hv
        rw [Subgroup.mem_normalizer_iff]
        intro y
        constructor
        · rintro ⟨hyV, hyM⟩
          have hc' : v * y = y * v := congrArg Subtype.val (hVcomm ⟨v, hv⟩ ⟨y, hyV⟩)
          rw [hc', mul_inv_cancel_right]; exact ⟨hyV, hyM⟩
        · intro h
          have hyV : y ∈ V := by
            have := V.mul_mem (V.mul_mem (V.inv_mem hv) h.1) hv
            simpa [mul_assoc] using this
          have hc' : v * y = y * v := congrArg Subtype.val (hVcomm ⟨v, hv⟩ ⟨y, hyV⟩)
          rwa [hc', mul_inv_cancel_right] at h
      have hMle : M ≤ Subgroup.normalizer (VM : Set G) := by
        intro m hm
        rw [Subgroup.mem_normalizer_iff]
        intro y
        constructor
        · rintro ⟨hyV, hyM⟩
          exact ⟨hVnorm.conj_mem y hyV m, M.mul_mem (M.mul_mem hm hyM) (M.inv_mem hm)⟩
        · rintro ⟨hyV, hyM⟩
          refine ⟨?_, ?_⟩
          · have := hVnorm.conj_mem (m * y * m⁻¹) hyV m⁻¹
            simpa [mul_assoc] using this
          · have := M.mul_mem (M.mul_mem (M.inv_mem hm) hyM) hm
            simpa [mul_assoc] using this
      exact (sup_le hVle hMle) hg
    exact (Subgroup.mem_normalizer_iff.mp hnorm_mem x).mp hx
  have : Fintype V := Fintype.ofFinite V
  have : Fintype M := Fintype.ofFinite M
  have hVgt : 1 < Nat.card V := by
    by_contra hle
    have : Subsingleton V :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
    apply hVne
    ext x
    exact ⟨fun hx => by simpa using congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : V) 1),
      fun hx => hx ▸ V.one_mem⟩
  obtain ⟨p, hp, hpV⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card V ≠ 1)
  have : Fact p.Prime := ⟨hp⟩
  have hpV' : p ∣ Fintype.card V := by rwa [← Nat.card_eq_fintype_card]
  have hVexp : ∀ v : V, v ^ p = 1 := by
    let Vp : Subgroup G :=
      { carrier := {x | x ∈ V ∧ x ^ p = 1}
        mul_mem' := fun {a b} ha hb => by
          refine ⟨V.mul_mem ha.1 hb.1, ?_⟩
          have hcomm : a * b = b * a := congrArg Subtype.val (hVcomm ⟨a, ha.1⟩ ⟨b, hb.1⟩)
          rw [Commute.mul_pow hcomm, ha.2, hb.2, one_mul]
        one_mem' := ⟨V.one_mem, one_pow p⟩
        inv_mem' := fun {a} ha => ⟨V.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
    have hVp_le : Vp ≤ V := fun x hx => hx.1
    have hVp_norm : Vp.Normal := ⟨fun x hx g =>
      ⟨hVnorm.conj_mem x hx.1 g, by rw [conj_pow_eq, hx.2, mul_one, mul_inv_cancel]⟩⟩
    have hVp_ne : Vp ≠ ⊥ := by
      obtain ⟨v, hvord⟩ := exists_prime_orderOf_dvd_card p hpV'
      intro hbot
      have hvmem : (v : G) ∈ Vp := ⟨v.2, by
        have hvp : v ^ p = 1 := by rw [← hvord]; exact pow_orderOf_eq_one v
        exact congrArg Subtype.val hvp⟩
      rw [hbot, Subgroup.mem_bot] at hvmem
      have hv1 : v = 1 := Subtype.ext hvmem
      rw [hv1, orderOf_one] at hvord
      exact hp.ne_one hvord.symm
    have hVp_eq : Vp = V := by
      by_contra hne
      exact hVp_ne (hVatom Vp hVp_norm (lt_of_le_of_ne hVp_le hne))
    intro v
    have hv : (v : G) ∈ Vp := by rw [hVp_eq]; exact v.2
    exact Subtype.ext hv.2
  let φ : M →* MulAut V :=
    { toFun := fun m =>
        { toFun := fun v => ⟨m.1 * v.1 * m.1⁻¹, hVnorm.conj_mem v.1 v.2 m.1⟩
          invFun := fun v => ⟨m.1⁻¹ * v.1 * m.1, by
            have := hVnorm.conj_mem v.1 v.2 m.1⁻¹; simpa using this⟩
          left_inv := fun v => by apply Subtype.ext; change m.1⁻¹ * (m.1 * v.1 * m.1⁻¹) * m.1 = v.1; group
          right_inv := fun v => by apply Subtype.ext; change m.1 * (m.1⁻¹ * v.1 * m.1) * m.1⁻¹ = v.1; group
          map_mul' := fun u v => by
            apply Subtype.ext
            change m.1 * (u.1 * v.1) * m.1⁻¹ = (m.1 * u.1 * m.1⁻¹) * (m.1 * v.1 * m.1⁻¹)
            group }
      map_one' := by apply MulEquiv.ext; intro v; apply Subtype.ext; simp
      map_mul' := fun m₁ m₂ => by
        apply MulEquiv.ext; intro v; apply Subtype.ext
        change (m₁.1 * m₂.1) * v.1 * (m₁.1 * m₂.1)⁻¹ = m₁.1 * (m₂.1 * v.1 * m₂.1⁻¹) * m₁.1⁻¹
        group }
  have hφ_faith : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro m hm
    have hker_sub : φ.ker.map M.subtype ≤ M := Subgroup.map_subtype_le _
    have hker_norm : (φ.ker.map M.subtype).Normal := by
      refine ⟨fun x hx g => ?_⟩
      have hg : g ∈ V ⊔ M := hVM_sup ▸ Subgroup.mem_top g
      have hVle : V ≤ Subgroup.normalizer (φ.ker.map M.subtype : Set G) := by
        intro v hv
        rw [Subgroup.mem_normalizer_iff]
        intro y
        have hcomm_ker : ∀ z ∈ φ.ker.map M.subtype, v * z * v⁻¹ = z := by
          rintro z ⟨k, hk, rfl⟩
          have hkv : φ k ⟨v, hv⟩ = ⟨v, hv⟩ := by rw [hk]; rfl
          have hkv' : k.1 * v * k.1⁻¹ = v := congrArg Subtype.val hkv
          calc v * k.1 * v⁻¹ = (k.1 * v * k.1⁻¹) * k.1 * v⁻¹ := by rw [hkv']
            _ = k.1 := by group
        constructor
        · intro hy; rw [hcomm_ker y hy]; exact hy
        · intro hy
          have h1 : v⁻¹ * (v * y * v⁻¹) * v = y := by group
          have hcomm_inv : ∀ z ∈ φ.ker.map M.subtype, v⁻¹ * z * v = z := by
            rintro z ⟨k, hk, rfl⟩
            have hkv : φ k ⟨v⁻¹, V.inv_mem hv⟩ = ⟨v⁻¹, V.inv_mem hv⟩ := by rw [hk]; rfl
            have hkv' : k.1 * v⁻¹ * k.1⁻¹ = v⁻¹ := congrArg Subtype.val hkv
            calc v⁻¹ * k.1 * v = (k.1 * v⁻¹ * k.1⁻¹) * k.1 * v := by rw [hkv']
              _ = k.1 := by group
          rw [← h1, hcomm_inv _ hy]
          exact hy
      have hMle : M ≤ Subgroup.normalizer (φ.ker.map M.subtype : Set G) := by
        intro m' hm'
        rw [Subgroup.mem_normalizer_iff]
        intro y
        constructor
        · rintro ⟨k, hk, rfl⟩
          refine ⟨⟨m', hm'⟩ * k * ⟨m', hm'⟩⁻¹, ?_, by simp⟩
          exact (MonoidHom.normal_ker φ).conj_mem k hk ⟨m', hm'⟩
        · rintro ⟨k, hk, hky⟩
          refine ⟨⟨m', hm'⟩⁻¹ * k * ⟨m', hm'⟩, ?_, ?_⟩
          · have := (MonoidHom.normal_ker φ).conj_mem k hk ⟨m', hm'⟩⁻¹
            simpa using this
          · change m'⁻¹ * k.1 * m' = y
            have hky' : k.1 = m' * y * m'⁻¹ := hky
            rw [hky']; group
      exact (Subgroup.mem_normalizer_iff.mp ((sup_le hVle hMle) hg) x).mp hx
    have hker_bot : φ.ker.map M.subtype = ⊥ := hMcorefree _ hker_norm hker_sub
    have hm_mem : (m : G) ∈ φ.ker.map M.subtype := ⟨m, hm, rfl⟩
    rw [hker_bot, Subgroup.mem_bot] at hm_mem
    exact Subtype.ext hm_mem
  have hφ_irred : ∀ W : Subgroup V, (∀ m : M, W.map (φ m).toMonoidHom = W) → W = ⊥ ∨ W = ⊤ := by
    intro W hWinv
    let WG : Subgroup G := W.map V.subtype
    have hWG_le : WG ≤ V := Subgroup.map_subtype_le _
    have hWG_norm : WG.Normal := by
      refine ⟨fun x hx g => ?_⟩
      have hg : g ∈ V ⊔ M := hVM_sup ▸ Subgroup.mem_top g
      have hVle : V ≤ Subgroup.normalizer (WG : Set G) := by
        intro v hv
        rw [Subgroup.mem_normalizer_iff]
        intro y
        constructor
        · intro hy
          have hyV : y ∈ V := hWG_le hy
          have hc : v * y = y * v := congrArg Subtype.val (hVcomm ⟨v, hv⟩ ⟨y, hyV⟩)
          rw [hc, mul_inv_cancel_right]; exact hy
        · intro hy
          have hyV : y ∈ V := by
            have := V.mul_mem (V.mul_mem (V.inv_mem hv) (hWG_le hy)) hv
            simpa [mul_assoc] using this
          have hc : v * y = y * v := congrArg Subtype.val (hVcomm ⟨v, hv⟩ ⟨y, hyV⟩)
          rwa [hc, mul_inv_cancel_right] at hy
      have hMle : M ≤ Subgroup.normalizer (WG : Set G) := by
        intro m hm
        rw [Subgroup.mem_normalizer_iff]
        intro y
        constructor
        · rintro ⟨w, hw, rfl⟩
          have hmem : φ ⟨m, hm⟩ w ∈ W := by
            rw [← hWinv ⟨m, hm⟩]; exact ⟨w, hw, rfl⟩
          exact ⟨φ ⟨m, hm⟩ w, hmem, rfl⟩
        · rintro ⟨w, hw, hwy⟩
          have hmem : (φ ⟨m, hm⟩)⁻¹ w ∈ W := by
            have hinv := hWinv ⟨m, hm⟩⁻¹
            rw [map_inv] at hinv
            rw [← hinv]; exact ⟨w, hw, rfl⟩
          refine ⟨(φ ⟨m, hm⟩)⁻¹ w, hmem, ?_⟩
          change m⁻¹ * w.1 * m = y
          have hwy' : w.1 = m * y * m⁻¹ := hwy
          rw [hwy']; group
      exact (Subgroup.mem_normalizer_iff.mp ((sup_le hVle hMle) hg) x).mp hx
    by_cases hWGV : WG = V
    · right
      ext v
      refine ⟨fun _ => Subgroup.mem_top _, fun _ => ?_⟩
      have hv : (v : G) ∈ WG := by rw [hWGV]; exact v.2
      obtain ⟨w, hw, hwv⟩ := hv
      exact (Subtype.ext hwv) ▸ hw
    · left
      have hWGbot : WG = ⊥ := hVatom WG hWG_norm (lt_of_le_of_ne hWG_le hWGV)
      ext v
      refine ⟨fun hv => ?_, fun hv => hv ▸ W.one_mem⟩
      have : (v : G) ∈ WG := ⟨v, hv, rfl⟩
      rw [hWGbot, Subgroup.mem_bot] at this
      exact Subtype.ext this
  -- `fittingSubgroup G = V`.
  have hFit_eq_V : fittingSubgroup G = V := by
    have hVleF : V ≤ fittingSubgroup G := le_fittingSubgroup hVnorm inferInstance
    have hFnorm : (fittingSubgroup G).Normal := fittingSubgroup_normal
    have hFnilp : Group.IsNilpotent (fittingSubgroup G) := fittingSubgroup_isNilpotent
    let ZF : Subgroup G := (Subgroup.center (fittingSubgroup G)).map (fittingSubgroup G).subtype
    have hZFnorm : ZF.Normal :=
      normal_map_of_characteristic (fittingSubgroup G) (Subgroup.center (fittingSubgroup G))
    have hZinf_norm : (V ⊓ ZF).Normal := Subgroup.normal_inf_normal V ZF
    have hZinf_ne : V ⊓ ZF ≠ ⊥ := by
      let VF : Subgroup (fittingSubgroup G) := V.subgroupOf (fittingSubgroup G)
      have : VF.Normal := Subgroup.Normal.subgroupOf hVnorm (fittingSubgroup G)
      have hVFne : VF ≠ ⊥ := by
        intro hbot
        apply hVne
        ext x
        refine ⟨fun hx => ?_, fun hx => hx ▸ V.one_mem⟩
        have : (⟨x, hVleF hx⟩ : fittingSubgroup G) ∈ VF := hx
        rw [hbot, Subgroup.mem_bot] at this
        exact congrArg Subtype.val this
      obtain ⟨⟨z, hzmem⟩, hzne1⟩ :=
        Subgroup.ne_bot_iff_exists_ne_one.mp (inf_center_ne_bot_of_nilpotent hVFne)
      refine Subgroup.ne_bot_iff_exists_ne_one.mpr
        ⟨⟨z.1, hzmem.1, ⟨z, hzmem.2, rfl⟩⟩, fun h => ?_⟩
      apply hzne1
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun a : (V ⊓ ZF : Subgroup G) => a.1) h
    have hVleZF : V ≤ ZF := by
      by_contra hnot
      have hlt : V ⊓ ZF < V := lt_of_le_of_ne inf_le_left (fun h => hnot (inf_eq_left.mp h))
      exact hZinf_ne (hVatom (V ⊓ ZF) hZinf_norm hlt)
    refine le_antisymm ?_ hVleF
    intro x hxF
    have hxVM : x ∈ (M : Set G) * (V : Set G) := by
      have : ((M ⊔ V : Subgroup G) : Set G) = (M : Set G) * (V : Set G) := Subgroup.mul_normal M V
      rw [← this, sup_comm, hVM_sup]
      exact Subgroup.mem_top x
    obtain ⟨m, hm, v, hv, rfl⟩ := Set.mem_mul.mp hxVM
    have hmF : m ∈ fittingSubgroup G := by
      have : (m * v) * v⁻¹ ∈ fittingSubgroup G :=
        (fittingSubgroup G).mul_mem hxF ((fittingSubgroup G).inv_mem (hVleF hv))
      simpa using this
    have hm1 : (⟨m, hm⟩ : M) = 1 := by
      apply hφ_faith
      apply MulEquiv.ext
      intro u
      rw [map_one]
      apply Subtype.ext
      have huZF : (u : G) ∈ ZF := hVleZF u.2
      obtain ⟨z, hzcent, hzu⟩ := huZF
      have hcomm := (Subgroup.mem_center_iff.mp hzcent) ⟨m, hmF⟩
      have hcomm' : m * u.1 = u.1 * m := by
        have h1 : m * z.1 = z.1 * m := congrArg Subtype.val hcomm
        have hzu' : z.1 = u.1 := hzu
        rw [← hzu']
        exact h1
      show m * u.1 * m⁻¹ = u.1
      rw [hcomm', mul_inv_cancel_right]
    have hm_eq1 : m = 1 := congrArg Subtype.val hm1
    rw [hm_eq1, one_mul]
    exact hv
  have hMexp6 : ∀ m : M, m ^ 6 = 1 := by
    intro m
    have h6 : (m : G) ^ 6 ∈ fittingSubgroup G := hC.1.2.2.2.2 m.1
    rw [hFit_eq_V] at h6
    have hinf : (m : G) ^ 6 ∈ V ⊓ M := ⟨h6, M.pow_mem m.2 6⟩
    rw [hVM_inf, Subgroup.mem_bot] at hinf
    exact Subtype.ext hinf
  have hV_nontriv : Nontrivial V := by
    have : 1 < Fintype.card V := by rwa [← Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff_nontrivial.mp this
  -- Key fact: if `M` is an `ℓ`-group for some prime `ℓ`, then `IsCyclic M`.
  have hPGroup_cyclic : ∀ (ℓ : ℕ), ℓ.Prime → IsPGroup ℓ M → IsCyclic M := by
    intro ℓ hℓ hMp
    have hM_ab : ∀ x y : M, x * y = y * x := by
      by_cases hMtriv : Nat.card M ≤ 1
      · have : Subsingleton M :=
          Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; exact hMtriv)
        intro x y; exact Subsingleton.elim _ _
      · have hℓM : ℓ ∣ Nat.card M := by
          obtain ⟨q, hq, hqM⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card M ≠ 1)
          have hqℓ : q = ℓ := (isPGroup_iff_prime_dvd hℓ).mp hMp q hq hqM
          exact hqℓ ▸ hqM
        have : Fact ℓ.Prime := ⟨hℓ⟩
        have hℓM' : ℓ ∣ Fintype.card M := by rwa [← Nat.card_eq_fintype_card]
        obtain ⟨m₀, hm₀⟩ := exists_prime_orderOf_dvd_card ℓ hℓM'
        have hℓ6 : ℓ ∣ 6 := by
          rw [← hm₀]; exact orderOf_dvd_of_pow_eq_one (hMexp6 m₀)
        have hℓ23 : ℓ = 2 ∨ ℓ = 3 := by
          have hle : ℓ ≤ 6 := Nat.le_of_dvd (by norm_num) hℓ6
          have h2 := hℓ.two_le
          interval_cases ℓ
          · left; rfl
          · right; rfl
          · exfalso; exact absurd hℓ (by decide)
          · exfalso; exact absurd hℓ6 (by decide)
          · exfalso; exact absurd hℓ (by decide)
        rcases hℓ23 with rfl | rfl
        · have hM2 : ∀ m : M, m ^ 2 = 1 := by
            intro m
            obtain ⟨k, hk⟩ := hMp m
            have h6 : orderOf m ∣ 6 := orderOf_dvd_of_pow_eq_one (hMexp6 m)
            have h2k : orderOf m ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one hk
            have hdvd : orderOf m ∣ Nat.gcd 6 (2 ^ k) := Nat.dvd_gcd h6 h2k
            have hgcd : Nat.gcd 6 (2 ^ k) ∣ 2 := by
              have h3 : Nat.Coprime (Nat.gcd 6 (2 ^ k)) 3 :=
                Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right 6 (2 ^ k))
                  (Nat.Coprime.pow_left k (by decide : Nat.Coprime 2 3))
              exact h3.dvd_of_dvd_mul_left (Nat.gcd_dvd_left 6 (2 ^ k))
            exact orderOf_dvd_iff_pow_eq_one.mp (hdvd.trans hgcd)
          intro x y
          have hinv : ∀ m : M, m⁻¹ = m := fun m => by
            rw [inv_eq_iff_mul_eq_one, ← sq]; exact hM2 m
          calc x * y = (x * y)⁻¹ := (hinv (x * y)).symm
            _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
            _ = y * x := by rw [hinv y, hinv x]
        · have : Fact (Nat.Prime 3) := ⟨by decide⟩
          have hM3G : IsPGroup 3 M := hMp
          obtain ⟨P, hMP⟩ := hM3G.exists_le_sylow
          intro x y
          have hxP : (x : G) ∈ (P : Subgroup G) := hMP x.2
          have hyP : (y : G) ∈ (P : Subgroup G) := hMP y.2
          have hcommF : (x : G) * (y : G) * (x : G)⁻¹ * (y : G)⁻¹ ∈ fittingSubgroup G :=
            hC.2 P ⟨x.1, hxP⟩ ⟨y.1, hyP⟩
          rw [hFit_eq_V] at hcommF
          have hcommM : (x : G) * (y : G) * (x : G)⁻¹ * (y : G)⁻¹ ∈ M :=
            M.mul_mem (M.mul_mem (M.mul_mem x.2 y.2) (M.inv_mem x.2)) (M.inv_mem y.2)
          have hcomm1 : (x : G) * (y : G) * (x : G)⁻¹ * (y : G)⁻¹ = 1 := by
            have : (x : G) * (y : G) * (x : G)⁻¹ * (y : G)⁻¹ ∈ V ⊓ M := ⟨hcommF, hcommM⟩
            rwa [hVM_inf, Subgroup.mem_bot] at this
          apply Subtype.ext
          show (x : G) * (y : G) = (y : G) * (x : G)
          calc (x : G) * (y : G) = ((x : G) * (y : G) * (x : G)⁻¹ * (y : G)⁻¹) * ((y : G) * (x : G)) := by group
            _ = 1 * ((y : G) * (x : G)) := by rw [hcomm1]
            _ = (y : G) * (x : G) := one_mul _
    let : CommGroup M := { (inferInstance : Group M) with mul_comm := hM_ab }
    obtain ⟨k, hkpos, ⟨eV⟩⟩ := elemAbelian_mulEquiv_fin hp hVexp hV_nontriv
    let φ' : M →* MulAut (Multiplicative (Fin k → ZMod p)) :=
      (MulAut.congr eV).toMonoidHom.comp φ
    have hφ'_faith : Function.Injective φ' := (MulAut.congr eV).injective.comp hφ_faith
    have hφ'_irred : ∀ W : Subgroup (Multiplicative (Fin k → ZMod p)),
        (∀ m : M, W.map (φ' m).toMonoidHom = W) → W = ⊥ ∨ W = ⊤ := by
      intro W hWinv
      let W0 : Subgroup V := W.comap eV.toMonoidHom
      have hW0inv : ∀ m : M, W0.map (φ m).toMonoidHom = W0 := by
        intro m
        ext v
        constructor
        · rintro ⟨u, hu, rfl⟩
          change eV (φ m u) ∈ W
          have hmem : (φ' m) (eV u) ∈ W := by
            rw [← hWinv m]; exact ⟨eV u, hu, rfl⟩
          simpa [φ', MulAut.congr] using hmem
        · intro hv
          refine ⟨(φ m)⁻¹ v, ?_, by simp⟩
          change eV ((φ m)⁻¹ v) ∈ W
          have hinv := hWinv m⁻¹
          rw [map_inv] at hinv
          have hmem : (φ' m)⁻¹ (eV v) ∈ W := by
            rw [← hinv]; exact ⟨eV v, hv, rfl⟩
          simpa [φ', MulAut.congr] using hmem
      rcases hφ_irred W0 hW0inv with hbot | htop
      · left
        ext w
        refine ⟨fun hw => ?_, fun hw => hw ▸ W.one_mem⟩
        have : eV.symm w ∈ W0 := by change eV (eV.symm w) ∈ W; simpa using hw
        rw [hbot, Subgroup.mem_bot] at this
        have := congrArg eV this
        simpa using this
      · right
        ext w
        refine ⟨fun _ => Subgroup.mem_top _, fun _ => ?_⟩
        have : eV.symm w ∈ W0 := htop ▸ Subgroup.mem_top _
        change eV (eV.symm w) ∈ W at this
        simpa using this
    exact abelian_faithful_irred_isCyclic hp hkpos φ' hφ'_faith hφ'_irred
  -- `M.index = Nat.card V`.
  have hMidx_eq_V : M.index = Nat.card V := by
    have h1 := card_sup_mul_card_inf_of_normal M V
    rw [sup_comm, hVM_sup, inf_comm, hVM_inf, Subgroup.card_top, Subgroup.card_bot, mul_one] at h1
    have h2 := Subgroup.card_mul_index M
    have hpos : 0 < Nat.card M := Nat.card_pos
    have hmul : Nat.card M * M.index = Nat.card M * Nat.card V := by rw [h2, ← h1]
    exact Nat.eq_of_mul_eq_mul_left hpos hmul
  -- Split on `IsCyclic M` vs `¬ IsCyclic M`.
  by_cases hMcyc : IsCyclic M
  · by_cases hMbot : M = ⊥
    · have hMnorm : M.Normal := hMbot ▸ inferInstance
      obtain ⟨v, hvord⟩ := exists_prime_orderOf_dvd_card p hpV'
      let W : Subgroup V := Subgroup.zpowers v
      have hW_ne : W ≠ ⊥ := by
        intro h
        have : v ∈ (⊥ : Subgroup V) := h ▸ Subgroup.mem_zpowers v
        rw [Subgroup.mem_bot] at this
        rw [this, orderOf_one] at hvord
        exact hp.ne_one hvord.symm
      have hWinv : ∀ m : M, W.map (φ m).toMonoidHom = W := by
        intro m
        have hm1 : m = 1 := Subtype.ext (hMbot ▸ m.2)
        rw [hm1, map_one]
        exact Subgroup.map_id W
      have hWtop : W = ⊤ := (hφ_irred W hWinv).resolve_left hW_ne
      have hVcard : Nat.card V = p := by
        rw [← Subgroup.card_top (G := V), ← hWtop, Nat.card_zpowers, hvord]
      rw [hVcard] at hMidx_eq_V
      exact S.cyclic_prime G M hMnorm (hMidx_eq_V.symm ▸ hp)
    · -- `M ≠ ⊥` is nontrivial cyclic, acting faithfully and irreducibly on `V`.
      have hp_ndvd_M : ¬ (p ∣ Nat.card M) := by
        intro hpdvd
        let : CommGroup M := IsCyclic.commGroup
        let P : Sylow p M := Classical.arbitrary (Sylow p M)
        have hP_card : Nat.card P ≠ 1 := by
          have hP := P.card_eq_multiplicity
          intro h1
          rw [h1] at hP
          have h0 : (Nat.card M).factorization p = 0 := by
            have := congrArg (fun k => k.factorization p) hP.symm
            simp [hp.factorization_self] at this
            rwa [Nat.card_eq_fintype_card]
          have hne0 : (Nat.card M).factorization p ≠ 0 :=
            Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, Nat.card_pos.ne'⟩)
          exact hne0 h0
        have hVp : IsPGroup p V := by
          rw [isPGroup_iff_prime_dvd hp]
          intro q hq hqV
          have : Fact q.Prime := ⟨hq⟩
          have hqV' : q ∣ Fintype.card V := by rwa [← Nat.card_eq_fintype_card]
          obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card q hqV'
          have hq_dvd_p : q ∣ p := hv ▸ orderOf_dvd_of_pow_eq_one (hVexp v)
          exact (hp.eq_one_or_self_of_dvd q hq_dvd_p).resolve_left hq.ne_one
        obtain ⟨v₀, hv₀ne, hv₀fix⟩ :=
          pgroup_action_exists_fixed hp hVp P.isPGroup' hVgt (φ.comp (P : Subgroup M).subtype)
        let W : Subgroup V :=
          { carrier := {v | ∀ x : P, φ x.1 v = v}
            mul_mem' := fun {a b} ha hb x => by rw [map_mul, ha x, hb x]
            one_mem' := fun x => map_one _
            inv_mem' := fun {a} ha x => by rw [map_inv, ha x] }
        have hW_ne : W ≠ ⊥ := by
          intro hbot
          have : v₀ ∈ (⊥ : Subgroup V) := hbot ▸ hv₀fix
          exact hv₀ne this
        have hWinv : ∀ m : M, W.map (φ m).toMonoidHom = W := by
          intro m
          ext v
          constructor
          · rintro ⟨u, hu, rfl⟩ x
            have hcm : m * x.1 = x.1 * m := mul_comm m x.1
            calc φ x.1 (φ m u) = φ (x.1 * m) u := by rw [map_mul]; rfl
              _ = φ (m * x.1) u := by rw [hcm]
              _ = φ m (φ x.1 u) := by rw [map_mul]; rfl
              _ = φ m u := by rw [hu x]
          · intro hv
            refine ⟨(φ m)⁻¹ v, ?_, by simp⟩
            intro x
            have hcm : m⁻¹ * x.1 = x.1 * m⁻¹ := mul_comm m⁻¹ x.1
            calc φ x.1 ((φ m)⁻¹ v) = φ x.1 (φ m⁻¹ v) := by rw [map_inv]
              _ = φ (x.1 * m⁻¹) v := by rw [map_mul]; rfl
              _ = φ (m⁻¹ * x.1) v := by rw [hcm]
              _ = φ m⁻¹ (φ x.1 v) := by rw [map_mul]; rfl
              _ = (φ m)⁻¹ v := by rw [hv x, map_inv]
        have hWtop : W = ⊤ := (hφ_irred W hWinv).resolve_left hW_ne
        obtain ⟨x, hxne⟩ : ∃ x : P, x ≠ 1 := by
          by_contra hall; push Not at hall
          have : Subsingleton P := ⟨fun a b => by rw [hall a, hall b]⟩
          exact hP_card (Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩)
        have hx1 : (x : M) = 1 := by
          apply hφ_faith
          apply MulEquiv.ext
          intro v
          have hv : v ∈ W := hWtop ▸ Subgroup.mem_top v
          rw [map_one]
          exact hv x
        exact hxne (Subtype.ext hx1)
      have hp23 : p = 2 ∨ p = 3 := by
        by_contra hp5
        push Not at hp5
        have h5 : 5 ≤ p := by
          have h2 := hp.two_le
          by_contra hlt5
          have hp_le4 : p ≤ 4 := by omega
          interval_cases p
          · exact hp5.1 rfl
          · exact hp5.2 rfl
          · exact absurd hp (by decide)
        have hVleO5 : V ≤ coreOnPrimes {q | 5 ≤ q} G := by
          apply le_coreOnPrimes {q | 5 ≤ q} hVnorm
          intro q hq hqV
          have : Fact q.Prime := ⟨hq⟩
          have hqV' : q ∣ Fintype.card V := by rwa [← Nat.card_eq_fintype_card]
          obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card q hqV'
          have hqp : q ∣ p := hv ▸ orderOf_dvd_of_pow_eq_one (hVexp v)
          have hqeq : q = p := (hp.eq_one_or_self_of_dvd q hqp).resolve_left hq.ne_one
          exact hqeq ▸ h5
        have hO5_le_V : coreOnPrimes {q | 5 ≤ q} G ≤ V := by
          rw [← hFit_eq_V]
          exact le_fittingSubgroup (coreOnPrimes_normal _) hC.1.2.1
        have hO5_eq_V : coreOnPrimes {q | 5 ≤ q} G = V := le_antisymm hO5_le_V hVleO5
        have hV_central : ∀ g : G, ∀ v ∈ V, g * v = v * g := by
          intro g v hv
          have hsup := hC.1.2.2.1
          rw [hO5_eq_V] at hsup
          have hg : g ∈ coreOnPrimes {2, 3} G ⊔ V := hsup ▸ Subgroup.mem_top g
          have hcent : coreOnPrimes {2, 3} G ⊔ V ≤ Subgroup.centralizer (V : Set G) := by
            refine sup_le ?_ ?_
            · intro r hr u hu
              exact (hC.1.2.2.2.1 r hr u (hVleO5 hu)).symm
            · intro r hr u hu
              exact congrArg Subtype.val (hVcomm ⟨u, hu⟩ ⟨r, hr⟩)
          exact (hcent hg v hv).symm
        obtain ⟨m, hmne⟩ : ∃ m : M, m ≠ 1 := by
          by_contra hall; push Not at hall
          apply hMbot
          ext x
          exact ⟨fun hx => by simpa using congrArg Subtype.val (hall ⟨x, hx⟩),
            fun hx => hx ▸ M.one_mem⟩
        have hm1 : m = 1 := by
          apply hφ_faith
          apply MulEquiv.ext
          intro v
          rw [map_one]
          apply Subtype.ext
          show m.1 * v.1 * m.1⁻¹ = v.1
          rw [hV_central m.1 v.1 v.2, mul_inv_cancel_right]
        exact hmne hm1
      obtain ⟨m₀, hm₀gen⟩ := hMcyc.exists_generator
      have hm₀ord : orderOf m₀ = Nat.card M := orderOf_eq_card_of_forall_mem_zpowers hm₀gen
      have hMcard_dvd6 : Nat.card M ∣ 6 := by
        rw [← hm₀ord]; exact orderOf_dvd_of_pow_eq_one (hMexp6 m₀)
      have hMcard_gt1 : 1 < Nat.card M := by
        by_contra hle
        have : Subsingleton M :=
          Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
        apply hMbot
        ext x
        exact ⟨fun hx => by simpa using congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : M) 1),
          fun hx => hx ▸ M.one_mem⟩
      have hm₀_ne1 : m₀ ≠ 1 := by
        intro h1
        rw [h1, orderOf_one] at hm₀ord
        omega
      have hfix_triv : ∀ v : V, φ m₀ v = v → v = 1 := by
        let Fix : Subgroup V :=
          { carrier := {v | φ m₀ v = v}
            mul_mem' := fun {a b} ha hb => by show φ m₀ (a * b) = a * b; rw [map_mul, ha, hb]
            one_mem' := map_one _
            inv_mem' := fun {a} ha => by show φ m₀ a⁻¹ = a⁻¹; rw [map_inv, ha] }
        let : CommGroup M := IsCyclic.commGroup
        have hFix_inv : ∀ m : M, Fix.map (φ m).toMonoidHom = Fix := by
          intro m
          ext v
          constructor
          · rintro ⟨u, hu, rfl⟩
            change φ m₀ (φ m u) = φ m u
            calc φ m₀ (φ m u) = φ (m₀ * m) u := by rw [map_mul]; rfl
              _ = φ (m * m₀) u := by rw [mul_comm]
              _ = φ m (φ m₀ u) := by rw [map_mul]; rfl
              _ = φ m u := by rw [hu]
          · intro hv
            refine ⟨(φ m)⁻¹ v, ?_, by simp⟩
            change φ m₀ ((φ m)⁻¹ v) = (φ m)⁻¹ v
            calc φ m₀ ((φ m)⁻¹ v) = φ (m₀ * m⁻¹) v := by rw [map_mul, map_inv]; rfl
              _ = φ (m⁻¹ * m₀) v := by rw [mul_comm]
              _ = φ m⁻¹ (φ m₀ v) := by rw [map_mul]; rfl
              _ = (φ m)⁻¹ v := by rw [hv, map_inv]
        have hFix_bot : Fix = ⊥ := by
          rcases hφ_irred Fix hFix_inv with hbot | htop
          · exact hbot
          · exfalso
            apply hm₀_ne1
            apply hφ_faith
            apply MulEquiv.ext
            intro v
            rw [map_one]
            have hv : v ∈ Fix := htop ▸ Subgroup.mem_top v
            exact hv
        intro v hv
        have : v ∈ Fix := hv
        rwa [hFix_bot, Subgroup.mem_bot] at this
      obtain ⟨v₀, hv₀ne⟩ : ∃ v₀ : V, v₀ ≠ 1 := by
        obtain ⟨a, b, hab⟩ := hV_nontriv
        by_cases ha : a = 1
        · exact ⟨b, fun hb => hab (ha.trans hb.symm)⟩
        · exact ⟨a, ha⟩
      have hVle4 : Nat.card V ≤ 4 := by
        rcases hp23 with rfl | rfl
        · have hM3 : Nat.card M = 3 := by
            rcases hMcard_dvd6 with ⟨q, hq⟩
            have h2 : ¬ (2 ∣ Nat.card M) := hp_ndvd_M
            have hq_le : q ≤ 6 := by nlinarith
            interval_cases q <;> omega
          have hm₀3 : m₀ ^ 3 = 1 := by rw [← hM3, ← hm₀ord]; exact pow_orderOf_eq_one m₀
          have hsum0 : v₀ * φ m₀ v₀ * φ (m₀ ^ 2) v₀ = 1 := by
            apply hfix_triv
            rw [map_mul, map_mul]
            have h2 : φ m₀ (φ m₀ v₀) = φ (m₀ ^ 2) v₀ := by rw [sq, map_mul]; rfl
            have h3 : φ m₀ (φ (m₀ ^ 2) v₀) = v₀ := by
              have : φ m₀ (φ (m₀ ^ 2) v₀) = φ (m₀ * m₀ ^ 2) v₀ := by rw [map_mul]; rfl
              rw [this, show m₀ * m₀ ^ 2 = m₀ ^ 3 by group, hm₀3, map_one]; rfl
            rw [h2, h3]
            ac_rfl
          have hpow2 : φ (m₀ ^ 2) v₀ = v₀ * φ m₀ v₀ := by
            have hinv : ∀ u : V, u⁻¹ = u := fun u => by
              rw [inv_eq_iff_mul_eq_one, ← sq]; exact hVexp u
            calc φ (m₀ ^ 2) v₀ = (v₀ * φ m₀ v₀)⁻¹ * (v₀ * φ m₀ v₀ * φ (m₀ ^ 2) v₀) := by group
              _ = (v₀ * φ m₀ v₀)⁻¹ * 1 := by rw [hsum0]
              _ = v₀ * φ m₀ v₀ := by rw [mul_one, hinv]
          let W : Subgroup V := Subgroup.closure {v₀, φ m₀ v₀}
          have hW_ne : W ≠ ⊥ := by
            intro hbot
            have : v₀ ∈ (⊥ : Subgroup V) := hbot ▸ Subgroup.subset_closure (by simp)
            exact hv₀ne this
          have hW_m₀ : W.map (φ m₀).toMonoidHom ≤ W := by
            rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
            intro u hu
            rcases hu with rfl | rfl
            · exact Subgroup.subset_closure (by simp)
            · change φ m₀ (φ m₀ v₀) ∈ W
              have : φ m₀ (φ m₀ v₀) = φ (m₀ ^ 2) v₀ := by rw [sq, map_mul]; rfl
              rw [this, hpow2]
              exact W.mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
          have hW_m₀_eq : W.map (φ m₀).toMonoidHom = W := by
            have hcard : Nat.card (W.map (φ m₀).toMonoidHom) = Nat.card W :=
              Nat.card_congr
                { toFun := fun ⟨y, hy⟩ => ⟨(φ m₀)⁻¹ y, by obtain ⟨u, hu, rfl⟩ := hy; simpa using hu⟩
                  invFun := fun ⟨u, hu⟩ => ⟨φ m₀ u, ⟨u, hu, rfl⟩⟩
                  left_inv := fun ⟨y, hy⟩ => by ext; simp
                  right_inv := fun ⟨u, hu⟩ => by ext; simp }
            by_contra hne
            have hlt := card_lt_of_lt (lt_of_le_of_ne hW_m₀ hne)
            omega
          have hWinv : ∀ m : M, W.map (φ m).toMonoidHom = W := by
            intro m
            obtain ⟨k, rfl⟩ := hm₀gen m
            have hzpow : ∀ t : ℤ, W.map (φ (m₀ ^ t)).toMonoidHom = W := by
              intro t
              induction t using Int.induction_on with
              | zero => rw [zpow_zero, map_one]; exact Subgroup.map_id W
              | succ n ihn =>
                rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, map_mul]
                have hcomp : (φ m₀ * φ (m₀ ^ (n : ℤ))).toMonoidHom =
                    (φ m₀).toMonoidHom.comp (φ (m₀ ^ (n : ℤ))).toMonoidHom := rfl
                rw [hcomp, ← Subgroup.map_map, ihn, hW_m₀_eq]
              | pred n ihn =>
                have hinv_eq : W.map (φ m₀⁻¹).toMonoidHom = W := by
                  have h1 := congrArg (fun T : Subgroup V => T.map (φ m₀⁻¹).toMonoidHom) hW_m₀_eq
                  simp only [Subgroup.map_map] at h1
                  have hcomp : (φ m₀⁻¹).toMonoidHom.comp (φ m₀).toMonoidHom = MonoidHom.id V := by
                    ext x; simp
                  rw [hcomp, Subgroup.map_id] at h1
                  exact h1.symm
                rw [sub_eq_add_neg, add_comm (-(n : ℤ)), zpow_add, zpow_neg_one, map_mul]
                have hcomp : (φ m₀⁻¹ * φ (m₀ ^ (-(n : ℤ)))).toMonoidHom =
                    (φ m₀⁻¹).toMonoidHom.comp (φ (m₀ ^ (-(n : ℤ)))).toMonoidHom := rfl
                rw [hcomp, ← Subgroup.map_map, ihn, hinv_eq]
            exact hzpow k
          have hWtop : W = ⊤ := (hφ_irred W hWinv).resolve_left hW_ne
          let S4 : Finset V := {1, v₀, φ m₀ v₀, v₀ * φ m₀ v₀}
          have hWsub : ∀ w : V, w ∈ W → w ∈ S4 := by
            have hinv : ∀ u : V, u⁻¹ = u := fun u => by
              rw [inv_eq_iff_mul_eq_one, ← sq]; exact hVexp u
            have hS4_mul : ∀ a ∈ S4, ∀ b ∈ S4, a * b ∈ S4 := by
              intro a ha b hb
              have ha' : a = 1 ∨ a = v₀ ∨ a = φ m₀ v₀ ∨ a = v₀ * φ m₀ v₀ := by simpa [S4] using ha
              have hb' : b = 1 ∨ b = v₀ ∨ b = φ m₀ v₀ ∨ b = v₀ * φ m₀ v₀ := by simpa [S4] using hb
              have hv2 : v₀ * v₀ = 1 := by rw [← sq]; exact hVexp v₀
              have hfv2 : φ m₀ v₀ * φ m₀ v₀ = 1 := by rw [← sq]; exact hVexp (φ m₀ v₀)
              rcases ha' with hae | hae | hae | hae <;> rcases hb' with hbe | hbe | hbe | hbe <;>
                rw [hae, hbe] <;>
                simp only [S4, Finset.mem_insert, Finset.mem_singleton, one_mul, mul_one,
                  hv2, hfv2, true_or, or_true]
              · right; right; left; rw [← mul_assoc, hv2, one_mul]
              · right; right; right; exact mul_comm _ _
              · right; left; rw [mul_comm (φ m₀ v₀), mul_assoc, hfv2, mul_one]
              · right; right; left; rw [mul_comm (v₀ * _), ← mul_assoc, hv2, one_mul]
              · right; left; rw [mul_assoc, hfv2, mul_one]
              · left; calc v₀ * φ m₀ v₀ * (v₀ * φ m₀ v₀) = (v₀ * v₀) * (φ m₀ v₀ * φ m₀ v₀) := by ac_rfl
                  _ = 1 := by rw [hv2, hfv2, mul_one]
            intro w hw
            refine Subgroup.closure_induction (p := fun w _ => w ∈ S4) ?_ ?_ ?_ ?_ hw
            · intro x hx; rcases hx with rfl | rfl <;> simp [S4]
            · simp [S4]
            · intro a b _ _ ha hb; exact hS4_mul a ha b hb
            · intro a _ ha; rw [hinv a]; exact ha
          have hle : Fintype.card V ≤ S4.card := by
            calc Fintype.card V = Finset.univ.card := rfl
              _ ≤ S4.card := Finset.card_le_card (fun v _ => hWsub v (hWtop ▸ Subgroup.mem_top v))
          rw [Nat.card_eq_fintype_card]
          calc Fintype.card V ≤ S4.card := hle
            _ ≤ 4 := by
              refine (Finset.card_insert_le _ _).trans ?_
              have h1 := Finset.card_insert_le v₀ {φ m₀ v₀, v₀ * φ m₀ v₀}
              have h2 := Finset.card_insert_le (φ m₀ v₀) {v₀ * φ m₀ v₀}
              simp at h1 h2 ⊢; omega
        · have hM2 : Nat.card M = 2 := by
            rcases hMcard_dvd6 with ⟨q, hq⟩
            have h3 : ¬ (3 ∣ Nat.card M) := hp_ndvd_M
            have hq_le : q ≤ 6 := by nlinarith
            interval_cases q <;> omega
          have hm₀2 : m₀ ^ 2 = 1 := by rw [← hM2, ← hm₀ord]; exact pow_orderOf_eq_one m₀
          have hprod1 : v₀ * φ m₀ v₀ = 1 := by
            apply hfix_triv
            rw [map_mul]
            have h2 : φ m₀ (φ m₀ v₀) = v₀ := by
              have : φ m₀ (φ m₀ v₀) = φ (m₀ ^ 2) v₀ := by rw [sq, map_mul]; rfl
              rw [this, hm₀2, map_one]; rfl
            rw [h2, mul_comm]
          have hact : φ m₀ v₀ = v₀⁻¹ := eq_inv_of_mul_eq_one_right hprod1
          let W : Subgroup V := Subgroup.zpowers v₀
          have hW_ne : W ≠ ⊥ := by
            intro hbot
            have : v₀ ∈ (⊥ : Subgroup V) := hbot ▸ Subgroup.mem_zpowers v₀
            exact hv₀ne this
          have hWinv : ∀ m : M, W.map (φ m).toMonoidHom = W := by
            intro m
            have hm_cases : m = 1 ∨ m = m₀ := by
              obtain ⟨k, hk⟩ := hm₀gen m
              have hmk : m = m₀ ^ k := hk.symm
              rw [hmk]
              have hmod : m₀ ^ k = m₀ ^ (k % 2) := by
                have hk2 : k = k % 2 + 2 * (k / 2) := (Int.emod_add_mul_ediv k 2).symm
                conv_lhs => rw [hk2]
                rw [zpow_add, zpow_mul]
                have hm2z : m₀ ^ (2 : ℤ) = 1 := by exact_mod_cast hm₀2
                rw [hm2z, one_zpow, mul_one]
              rw [hmod]
              have h0 : 0 ≤ k % 2 := Int.emod_nonneg k (by norm_num)
              have h2 : k % 2 < 2 := Int.emod_lt_of_pos k (by norm_num)
              interval_cases (k % 2)
              · left; simp
              · right; simp
            rcases hm_cases with rfl | hme
            · rw [map_one]; exact Subgroup.map_id W
            · rw [hme]
              ext v
              constructor
              · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
                refine ⟨-t, ?_⟩
                show v₀ ^ (-t) = φ m₀ (v₀ ^ t)
                rw [map_zpow, hact, inv_zpow, zpow_neg]
              · rintro ⟨t, rfl⟩
                refine ⟨v₀ ^ (-t), ⟨-t, rfl⟩, ?_⟩
                show φ m₀ (v₀ ^ (-t)) = v₀ ^ t
                rw [map_zpow, hact, zpow_neg, inv_zpow, inv_inv]
          have hWtop : W = ⊤ := (hφ_irred W hWinv).resolve_left hW_ne
          have hVcard : Nat.card V = 3 := by
            rw [← Subgroup.card_top (G := V), ← hWtop, Nat.card_zpowers]
            have hdvd : orderOf v₀ ∣ 3 := orderOf_dvd_of_pow_eq_one (hVexp v₀)
            rcases (by decide : Nat.Prime 3).eq_one_or_self_of_dvd _ hdvd with h1 | h3
            · exact absurd (orderOf_eq_one_iff.mp h1) hv₀ne
            · exact h3
          omega
      exact S.deg_le_four G M (hMidx_eq_V.symm ▸ hVle4)
  · -- Subcase 2b: `M` is NONCYCLIC! Apply `S.noncyclic_descent G M`.
    refine S.noncyclic_descent G M ?_ hMcyc ?_
    · intro B hBlt
      let B' : Subgroup G := B.map M.subtype
      have hB'leM : B' ≤ M := Subgroup.map_subtype_le _
      have hB'ltM : B' < M := by
        refine lt_of_le_of_ne hB'leM ?_
        intro heq
        apply hBlt.ne
        ext x
        refine ⟨fun _ => Subgroup.mem_top _, fun _ => ?_⟩
        have hx : (x : G) ∈ B' := by rw [heq]; exact x.2
        obtain ⟨b, hb, hbx⟩ := hx
        exact (Subtype.ext hbx) ▸ hb
      let K : Subgroup G := V ⊔ B'
      have hKlt : K < ⊤ := by
        have hKcard : Nat.card K = Nat.card V * Nat.card B' := by
          have hinf : B' ⊓ V = ⊥ := eq_bot_iff.mpr ((inf_le_inf_right V hB'leM).trans (inf_comm M V ▸ hVM_inf).le)
          have hmul := card_sup_mul_card_inf_of_normal B' V
          rw [sup_comm, hinf, Subgroup.card_bot, mul_one] at hmul
          rw [mul_comm] at hmul
          exact hmul
        have hGcard : Nat.card G = Nat.card V * Nat.card M := by
          have hmul := card_sup_mul_card_inf_of_normal M V
          rw [sup_comm, hVM_sup, inf_comm, hVM_inf, Subgroup.card_top, Subgroup.card_bot, mul_one] at hmul
          rw [mul_comm] at hmul
          exact hmul
        have hB'card_lt : Nat.card B' < Nat.card M := card_lt_of_lt hB'ltM
        have hKlt_card : Nat.card K < Nat.card G := by
          rw [hKcard, hGcard]
          exact Nat.mul_lt_mul_of_pos_left hB'card_lt Nat.card_pos
        exact lt_top_iff_ne_top.mpr fun htop => by
          rw [htop, Subgroup.card_top] at hKlt_card
          exact lt_irrefl _ hKlt_card
      have hGK : S.StrongChange G K := by
        have : Fintype (G ⧸ V) := Fintype.ofFinite _
        have hQlt : Nat.card (G ⧸ V) < Nat.card G := by
          change V.index < Nat.card G
          have hmul := Subgroup.card_mul_index V
          have hpos : 0 < V.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
          nlinarith
        have hQ_inC : InClassC (G ⧸ V) := by
          refine inClassC_of_section ?_ hC
          refine ⟨⊤, V.subgroupOf ⊤, inferInstance, ?_⟩
          let f : (⊤ : Subgroup G) →* G ⧸ V := (QuotientGroup.mk' V).comp (⊤ : Subgroup G).subtype
          have hsurj : Function.Surjective f := fun y => by
            obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective V y
            exact ⟨⟨x, Subgroup.mem_top x⟩, rfl⟩
          have hker : f.ker = V.subgroupOf ⊤ := by
            ext ⟨x, _⟩
            simp [f, Subgroup.mem_subgroupOf, QuotientGroup.eq_one_iff]
          exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
            (QuotientGroup.quotientKerEquivOfSurjective f hsurj)⟩
        exact S.of_quotient G V K le_sup_left
          (ih (G ⧸ V) hQlt hQ_inC (K.map (QuotientGroup.mk' V)))
      have hKB : S.StrongChange K (B'.subgroupOf K) := by
        have : Fintype K := Fintype.ofFinite K
        have hKlt_n : Nat.card K < Nat.card G := by
          have hmul := Subgroup.card_mul_index K
          have hind : 1 < K.index := one_lt_index_of_ne_top (ne_of_lt hKlt)
          have hpos : 0 < Nat.card K := Nat.card_pos
          nlinarith
        have hK_inC : InClassC K :=
          inClassC_of_section ⟨K, ⊥, inferInstance, ⟨QuotientGroup.quotientBot⟩⟩ hC
        exact ih K hKlt_n hK_inC (B'.subgroupOf K)
      have hmap : (B'.subgroupOf K).map K.subtype = B' :=
        Subgroup.map_subgroupOf_eq_of_le le_sup_right
      change S.StrongChange G B'
      rw [← hmap]
      exact S.trans G K (B'.subgroupOf K) hGK hKB
    · intro J _ hJprime
      left
      have : Fact J.index.Prime := ⟨hJprime⟩
      let P : Sylow J.index M := Classical.arbitrary (Sylow J.index M)
      refine ⟨P, lt_top_iff_ne_top.mpr ?_⟩
      intro hPtop
      have hMp : IsPGroup J.index M := by
        intro m
        have hm : m ∈ (P : Subgroup M) := hPtop ▸ Subgroup.mem_top m
        obtain ⟨k, hk⟩ := P.isPGroup' ⟨m, hm⟩
        exact ⟨k, congrArg Subtype.val hk⟩
      exact hMcyc (hPGroup_cyclic J.index hJprime hMp)

/-- Theorem A inductive strong transfer assembly for finite groups in class `𝒞`. -/
private lemma theorem_a_strong_transfer_assembly
    (S : BaseChangeTransferSystem) (G : Type) [Group G] [Fintype G]
    (hC : InClassC G) :
    ∀ (H : Subgroup G), S.StrongChange G H := by
  classical
  suffices hmain : ∀ n : ℕ, ∀ (G : Type) [Group G] [Fintype G],
      Nat.card G = n → InClassC G → ∀ (H : Subgroup G), S.StrongChange G H by
    exact hmain (Nat.card G) G rfl hC
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hGn hC H
    by_cases hHtop : H = ⊤
    · subst hHtop; exact S.refl G
    let Ssub : Finset (Subgroup G) := Finset.univ.filter (fun M : Subgroup G => H ≤ M ∧ M < ⊤)
    have hSsub : Ssub.Nonempty := ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, lt_top_iff_ne_top.mpr hHtop⟩⟩
    obtain ⟨M, hMmem, hMmax⟩ := Ssub.exists_max_image (fun M : Subgroup G => Nat.card M) hSsub
    have hHM : H ≤ M := (Finset.mem_filter.mp hMmem).2.1
    have hMlt : M < ⊤ := (Finset.mem_filter.mp hMmem).2.2
    have hMcard_lt : Nat.card M < n := by
      rw [← hGn]
      have hmul := Subgroup.card_mul_index M
      have hind : 1 < M.index := one_lt_index_of_ne_top (ne_of_lt hMlt)
      have hpos : 0 < Nat.card M := Nat.card_pos
      nlinarith
    have : Fintype M := Fintype.ofFinite M
    have hM_inC : InClassC M :=
      inClassC_of_section ⟨M, ⊥, inferInstance, ⟨QuotientGroup.quotientBot⟩⟩ hC
    suffices hGM : S.StrongChange G M by
      have hMH : S.StrongChange M (H.subgroupOf M) := ih (Nat.card M) hMcard_lt M rfl hM_inC (H.subgroupOf M)
      have hmap : (H.subgroupOf M).map M.subtype = H :=
        Subgroup.map_subgroupOf_eq_of_le hHM
      rw [← hmap]
      exact S.trans G M (H.subgroupOf M) hGM hMH
    have hMcoat : ∀ M' : Subgroup G, M < M' → M' = ⊤ := by
      intro M' hMM'
      by_contra hM'ne
      have hM'mem : M' ∈ Ssub := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hHM.trans hMM'.le, lt_top_iff_ne_top.mpr hM'ne⟩
      have hle := hMmax M' hM'mem
      have hlt := card_lt_of_lt hMM'
      omega
    by_cases hcore : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≤ M
    · obtain ⟨N, hNnorm, hNne, hNM⟩ := hcore
      have : N.Normal := hNnorm
      have : Fintype (G ⧸ N) := Fintype.ofFinite _
      have hQlt : Nat.card (G ⧸ N) < n := by
        change N.index < n
        rw [← hGn]
        have hmul := Subgroup.card_mul_index N
        have : Fintype N := Fintype.ofFinite N
        have hNgt : 1 < Nat.card N := by
          by_contra hle
          have : Subsingleton N :=
            Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
          apply hNne
          ext x
          exact ⟨fun hx => by simpa using congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : N) 1),
            fun hx => hx ▸ N.one_mem⟩
        have hpos : 0 < N.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
        nlinarith
      have hQ_inC : InClassC (G ⧸ N) := by
        refine inClassC_of_section ?_ hC
        refine ⟨⊤, N.subgroupOf ⊤, inferInstance, ?_⟩
        let f : (⊤ : Subgroup G) →* G ⧸ N := (QuotientGroup.mk' N).comp (⊤ : Subgroup G).subtype
        have hsurj : Function.Surjective f := fun y => by
          obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
          exact ⟨⟨x, Subgroup.mem_top x⟩, rfl⟩
        have hker : f.ker = N.subgroupOf ⊤ := by
          ext ⟨x, _⟩
          simp [f, Subgroup.mem_subgroupOf, QuotientGroup.eq_one_iff]
        exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective f hsurj)⟩
      exact S.of_quotient G N M hNM
        (ih (Nat.card (G ⧸ N)) hQlt (G ⧸ N) rfl hQ_inC (M.map (QuotientGroup.mk' N)))
    · push Not at hcore
      have hMcorefree : ∀ N : Subgroup G, N.Normal → N ≤ M → N = ⊥ := by
        intro N hN hNM
        by_contra hne
        exact (hcore N hN hne) hNM
      exact strongChange_of_coreFree_maximal S G hC
        (fun G' _ _ hlt hC' K => ih (Nat.card G') (hGn ▸ hlt) G' rfl hC' K)
        M hMlt hMcoat hMcorefree

/-! ### Part 6: Target 03 Main Theorem -/

/-- Target 03 (Theorem A, Prop. 3.1, §§3.1–3.4): Exact opposite-determinant binary trace
identity Eq. (3.2) for all odd powers (covering both tempered and complementary-series
parameters), Eq. (3.4) Fourier orbit-induction fixed-point identity on `N ⋊ H`, adjoint trace
identity and essential self-duality normalization `μ = (χ ω)⁻¹`, and inductive Theorem A strong
transfer assembly across all nested subgroups in class `𝒞` (and `S_4`) over
`BaseChangeTransferSystem`. -/
theorem t03_strong_transfer_algebra_and_theorem_a_assembly :
    (∀ (a₁ a₂ t₁ t₂ : ℂ), a₁ ≠ 0 → a₂ ≠ 0 → t₁ ≠ 0 → t₂ ≠ 0 →
      ((t₁ ^ 2 = a₁ ^ 2 ∧ t₂ ^ 2 = a₂ ^ 2) ∨ (t₁ ^ 2 = a₂ ^ 2 ∧ t₂ ^ 2 = a₁ ^ 2)) →
      t₁ * t₂ = -(a₁ * a₂) →
      ∀ j : ℕ, Odd j →
        (t₁ ^ j + t₂ ^ j) * ((t₁ ^ j)⁻¹ + (t₂ ^ j)⁻¹) =
          4 - (a₁ ^ j + a₂ ^ j) * ((a₁ ^ j)⁻¹ + (a₂ ^ j)⁻¹)) ∧
    (∀ (N H : Type) [CommGroup N] [Fintype N] [DecidableEq N] [Fintype (N →* ℂˣ)]
      [Group H] [Fintype H] (φ : H →* MulAut N) (g : N ⋊[φ] H),
      ((Finset.univ.filter (fun n : N => g.1 * φ g.2 n = n)).card : ℂ) =
        ∑ lam : N →* ℂˣ,
          if (∀ n : N, lam (φ g.2 n) = lam n) then (lam g.1 : ℂ) else 0) ∧
    (∀ (M : Matrix (Fin 2) (Fin 2) ℂ), M.det ≠ 0 →
      M.trace ^ 2 / M.det - 1 = 1 + (M * M).trace / M.det) ∧
    (∀ (G : Type) [CommGroup G] (χ ω : G),
      χ ^ 3 = ω⁻¹ ^ 2 →
      let μ := (χ * ω)⁻¹
      μ ^ 2 = χ ∧ μ ^ 3 = ω⁻¹) ∧
    (∀ (S : BaseChangeTransferSystem) (G : Type) [Group G] [Fintype G],
      InClassC G → ∀ (H : Subgroup G), S.StrongChange G H) :=
  ⟨opposite_det_binary_trace_identity,
    fourier_orbit_induction_fixed_point,
    adjoint_trace_identity,
    self_duality_normalization,
    theorem_a_strong_transfer_assembly⟩

end ArtinHolomorphy
