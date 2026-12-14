-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ArtinHolomorphy.Core.Basic
import ArtinHolomorphy.Theorems.T01_GroupClassesAndSections
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace ArtinHolomorphy

open scoped BigOperators Pointwise

private instance semidirectProductFintypeT02 {N G : Type*} [Group N] [Group G]
    {φ : G →* MulAut N} [Fintype N] [Fintype G] : Fintype (N ⋊[φ] G) :=
  Fintype.ofEquiv (N × G)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun x => (x.left, x.right)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-! ### Part 1: Local Conjugate-Subgroup Covering Lemma (§3.1) -/

private lemma local_conjugate_cover
    (H : Type) [Group H] (ι : Type) (S : ι → Subgroup H) (α : Type) (f₁ f₂ : H → α)
    (hf₁ : ∀ h x : H, f₁ (h * x * h⁻¹) = f₁ x)
    (hf₂ : ∀ h x : H, f₂ (h * x * h⁻¹) = f₂ x)
    (hcov : ∀ x : H, ∃ (i : ι) (h : H), h * x * h⁻¹ ∈ S i)
    (heq : ∀ (i : ι) (x : H), x ∈ S i → f₁ x = f₂ x) :
    f₁ = f₂ := by
  funext x
  obtain ⟨i, h, hx⟩ := hcov x
  rw [← hf₁ h x, ← hf₂ h x, heq i _ hx]

/-! ### Part 2: Three Global Character-Correction Mechanisms for Eq. (3.1) (§3.2) -/

/-- Build a global character `χ : H →* ℂˣ` trivial on `J ⊴ H` (prime index `ℓ`) sending `h₀ ∉ J`
to any `ℓ`-th root of unity `ζ ∈ ℂˣ`. -/
private lemma exists_char_of_prime_index {H : Type} [Group H] [Fintype H]
    (J : Subgroup H) [J.Normal] (hℓ : J.index.Prime)
    (h₀ : H) (hh0 : h₀ ∉ J) (ζ : ℂˣ) (hζ : ζ ^ J.index = 1) :
    ∃ χ : H →* ℂˣ, (∀ j ∈ J, χ j = 1) ∧ χ h₀ = ζ ∧
      ∀ h : H, ∃ k : ℕ, h * (h₀ ^ k)⁻¹ ∈ J := by
  let ℓ := J.index
  have : Fact ℓ.Prime := ⟨hℓ⟩
  let q₀ : H ⧸ J := QuotientGroup.mk' J h₀
  have hq0_ne : q₀ ≠ 1 := fun h => hh0 ((QuotientGroup.eq_one_iff h₀).mp h)
  have hcardQ : Nat.card (H ⧸ J) = ℓ := rfl
  have hord_q0 : orderOf q₀ = ℓ := by
    have hdvd : orderOf q₀ ∣ ℓ := hcardQ ▸ orderOf_dvd_natCard q₀
    rcases hℓ.eq_one_or_self_of_dvd _ hdvd with h1 | hEq
    · exact absurd (orderOf_eq_one_iff.mp h1) hq0_ne
    · exact hEq
  have hgen : ∀ y : H ⧸ J, ∃ k : ℕ, q₀ ^ k = y := by
    have hsub : Subgroup.zpowers q₀ = ⊤ := by
      have hcard : Nat.card (Subgroup.zpowers q₀) = Nat.card (H ⧸ J) := by
        rw [Nat.card_zpowers, hord_q0, hcardQ]
      exact Subgroup.eq_top_of_card_eq _ hcard
    intro y
    have hy : y ∈ Subgroup.zpowers q₀ := by rw [hsub]; trivial
    rcases hy with ⟨z, hz⟩
    have hz_mod : q₀ ^ (z % (ℓ : ℤ)).toNat = y := by
      have hnonneg : 0 ≤ z % (ℓ : ℤ) := Int.emod_nonneg z (Int.ofNat_ne_zero.mpr hℓ.ne_zero)
      have hdiv : (ℓ : ℤ) * (z / (ℓ : ℤ)) + z % (ℓ : ℤ) = z := Int.mul_ediv_add_emod z (ℓ : ℤ)
      dsimp only at hz
      rw [← hz]
      conv_rhs => rw [← hdiv, zpow_add, zpow_mul]
      have hqℓ : q₀ ^ (ℓ : ℤ) = 1 := by
        rw [zpow_natCast, ← hord_q0, pow_orderOf_eq_one]
      rw [hqℓ, one_zpow, one_mul, ← zpow_natCast, Int.toNat_of_nonneg hnonneg]
    exact ⟨(z % (ℓ : ℤ)).toNat, hz_mod⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hq0_pow : q₀ ^ ℓ = 1 := hord_q0 ▸ pow_orderOf_eq_one q₀
  let eQ : Multiplicative (ZMod ℓ) →* (H ⧸ J) :=
    { toFun := fun c => q₀ ^ (Multiplicative.toAdd c).val
      map_one' := by change q₀ ^ (0 : ZMod ℓ).val = 1; simp
      map_mul' := fun a b => by
        change q₀ ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val =
          q₀ ^ (Multiplicative.toAdd a).val * q₀ ^ (Multiplicative.toAdd b).val
        rw [ZMod.val_add, ← pow_add]
        have hdiv := Nat.div_add_mod ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) ℓ
        conv_rhs => rw [← hdiv, pow_add, pow_mul, hq0_pow, one_pow, one_mul] }
  have heQ_surj : Function.Surjective eQ := by
    intro y
    obtain ⟨k, rfl⟩ := hgen y
    refine ⟨Multiplicative.ofAdd (k : ZMod ℓ), ?_⟩
    change q₀ ^ ((k : ZMod ℓ).val) = q₀ ^ k
    rw [ZMod.val_natCast]
    have hdiv := Nat.div_add_mod k ℓ
    conv_rhs => rw [← hdiv, pow_add, pow_mul, hq0_pow, one_pow, one_mul]
  have heQ_inj : Function.Injective eQ := by
    rw [injective_iff_map_eq_one]
    intro c hc
    have hdvd : ℓ ∣ (Multiplicative.toAdd c).val := by
      have h1 : orderOf q₀ ∣ (Multiplicative.toAdd c).val := orderOf_dvd_of_pow_eq_one hc
      rwa [hord_q0] at h1
    have hlt : (Multiplicative.toAdd c).val < ℓ := ZMod.val_lt _
    have h0 : (Multiplicative.toAdd c).val = 0 := by
      rcases hdvd with ⟨t, ht⟩
      cases t with
      | zero => simpa using ht
      | succ t => exfalso; nlinarith
    exact Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp h0)
  let e : (H ⧸ J) ≃* Multiplicative (ZMod ℓ) := (MulEquiv.ofBijective eQ ⟨heQ_inj, heQ_surj⟩).symm
  let fζ : Multiplicative (ZMod ℓ) →* ℂˣ :=
    { toFun := fun c => ζ ^ (Multiplicative.toAdd c).val
      map_one' := by change ζ ^ (0 : ZMod ℓ).val = 1; simp
      map_mul' := fun a b => by
        change ζ ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val =
          ζ ^ (Multiplicative.toAdd a).val * ζ ^ (Multiplicative.toAdd b).val
        rw [ZMod.val_add, ← pow_add]
        have hdiv := Nat.div_add_mod ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) ℓ
        conv_rhs => rw [← hdiv, pow_add, pow_mul, hζ, one_pow, one_mul] }
  let χ : H →* ℂˣ := (fζ.comp e.toMonoidHom).comp (QuotientGroup.mk' J)
  refine ⟨χ, ?_, ?_, ?_⟩
  · intro j hj
    change fζ (e (QuotientGroup.mk j)) = 1
    rw [(QuotientGroup.eq_one_iff j).mpr hj, map_one, map_one]
  · have heq0 : e q₀ = Multiplicative.ofAdd (1 : ZMod ℓ) := by
      apply e.symm.injective
      rw [e.symm_apply_apply]
      change q₀ = q₀ ^ (1 : ZMod ℓ).val
      rw [ZMod.val_one, pow_one]
    change fζ (e q₀) = ζ
    rw [heq0]
    change ζ ^ (1 : ZMod ℓ).val = ζ
    rw [ZMod.val_one, pow_one]
  · intro h
    obtain ⟨k, hk⟩ := hgen (QuotientGroup.mk' J h)
    refine ⟨k, (QuotientGroup.eq_one_iff (h * (h₀ ^ k)⁻¹)).mp ?_⟩
    change QuotientGroup.mk' J h * (QuotientGroup.mk' J h₀ ^ k)⁻¹ = 1
    rw [← hk, mul_inv_cancel]

/-- Helper: if `x, y ∈ ℂˣ` both have `ℓ`-th power `1`, `Nat.Coprime m ℓ`, and `x ^ m = y ^ m`,
then `x = y`. -/
private lemma eq_of_pow_eq_of_coprime_order {x y : ℂˣ} {m ℓ : ℕ} (hℓ : 0 < ℓ)
    (hcop : Nat.Coprime m ℓ) (hx : x ^ ℓ = 1) (hy : y ^ ℓ = 1) (hpow : x ^ m = y ^ m) :
    x = y := by
  have hgcd : Nat.gcd m ℓ = 1 := hcop.gcd_eq_one
  obtain ⟨u, hu⟩ : ∃ u : ℕ, m * u % ℓ = 1 % ℓ := by
    refine ⟨(Nat.gcdA m ℓ % ℓ).toNat, ?_⟩
    have hbez : (m : ℤ) * Nat.gcdA m ℓ + (ℓ : ℤ) * Nat.gcdB m ℓ = 1 := by
      have := Nat.gcd_eq_gcd_ab m ℓ; omega
    have hmod_nonneg : 0 ≤ Nat.gcdA m ℓ % (ℓ : ℤ) :=
      Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr hℓ.ne')
    have hcoe : ((Nat.gcdA m ℓ % (ℓ : ℤ)).toNat : ℤ) = Nat.gcdA m ℓ % (ℓ : ℤ) :=
      Int.toNat_of_nonneg hmod_nonneg
    have hcong : ((m * (Nat.gcdA m ℓ % (ℓ : ℤ)).toNat : ℕ) : ℤ) % (ℓ : ℤ) = (1 : ℤ) % (ℓ : ℤ) := by
      rw [Nat.cast_mul, hcoe, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      have h1 : (m : ℤ) * Nat.gcdA m ℓ = 1 - (ℓ : ℤ) * Nat.gcdB m ℓ := by linarith
      rw [h1, sub_eq_add_neg, ← mul_neg, Int.add_mul_emod_self_left]
    exact Int.ofNat.inj (by simpa [Int.natCast_emod] using hcong)
  by_cases hℓ1 : ℓ = 1
  · subst hℓ1; simp at hx hy; rw [hx, hy]
  · have hℓ2 : 1 < ℓ := by omega
    rw [Nat.mod_eq_of_lt hℓ2] at hu
    have hdiv : m * u = ℓ * (m * u / ℓ) + 1 := by
      have hdm := Nat.div_add_mod (m * u) ℓ
      omega
    have h1 : (x ^ m) ^ u = x := by
      rw [← pow_mul, hdiv, pow_add, pow_mul, hx, one_pow, one_mul, pow_one]
    have h2 : (y ^ m) ^ u = y := by
      rw [← pow_mul, hdiv, pow_add, pow_mul, hy, one_pow, one_mul, pow_one]
    rw [← h1, ← h2, hpow]

private lemma global_char_correction_mechanisms
    (H : Type) [Group H] [Fintype H] (J : Subgroup H)
    (hJn : J.Normal) (hℓ : J.index.Prime)
    (δ : ∀ (B : Subgroup H), B < ⊤ → (B →* ℂˣ))
    (hδJ : ∀ (B : Subgroup H) (hB : B < ⊤) (b : B), (b : H) ∈ J → δ B hB b = 1)
    (hδinc : ∀ (B₁ B₂ : Subgroup H) (hB₁ : B₁ < ⊤) (hB₂ : B₂ < ⊤) (hle : B₁ ≤ B₂) (b : B₁),
      δ B₁ hB₁ b = δ B₂ hB₂ ⟨b.1, hle b.2⟩)
    (hδconj : ∀ (B : Subgroup H) (hB : B < ⊤) (h : H) (b : B)
      (hB' : B.map (MulAut.conj h).toMonoidHom < ⊤),
        δ (B.map (MulAut.conj h).toMonoidHom) hB'
          ⟨h * b.1 * h⁻¹, ⟨b.1, b.2, rfl⟩⟩ = δ B hB b) :
    ((∃ P : Sylow J.index H, (P : Subgroup H) < ⊤) →
      ∃! χ : H →* ℂˣ, (∀ j ∈ J, χ j = 1) ∧
        ∀ (B : Subgroup H) (hB : B < ⊤) (b : B), χ b.1 = δ B hB b) ∧
    (∀ (r : ℕ) (χ_det : H →* ℂˣ), 1 ≤ r → ¬ (J.index ∣ r) →
      (∀ j ∈ J, χ_det j = 1) →
      (∀ (B : Subgroup H) (hB : B < ⊤) (b : B), (δ B hB b) ^ r = χ_det b.1) →
      ∃! χ : H →* ℂˣ, (∀ j ∈ J, χ j = 1) ∧ (∀ h : H, (χ h) ^ r = χ_det h) ∧
        ∀ (B : Subgroup H) (hB : B < ⊤) (b : B), χ b.1 = δ B hB b) ∧
    ((¬ ∃ a b : H, Subgroup.closure ({a, b} : Set H) = ⊤) →
      ∃! χ : H →* ℂˣ, (∀ j ∈ J, χ j = 1) ∧
        ∀ (B : Subgroup H) (hB : B < ⊤) (b : B), χ b.1 = δ B hB b) := by
  let ℓ := J.index
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hpowJ : ∀ h : H, h ^ ℓ ∈ J := fun h => by
    have hq : (QuotientGroup.mk' J h) ^ ℓ = 1 := pow_natCard_eq_one _
    rw [← map_pow] at hq
    exact (QuotientGroup.eq_one_iff (h ^ ℓ)).mp hq
  have hchar_pow : ∀ (χ : H →* ℂˣ), (∀ j ∈ J, χ j = 1) → ∀ h : H, χ h ^ ℓ = 1 :=
    fun χ hχJ h => by rw [← map_pow]; exact hχJ _ (hpowJ h)
  have hδ_pow : ∀ (B : Subgroup H) (hB : B < ⊤) (b : B), (δ B hB b) ^ ℓ = 1 :=
    fun B hB b => by rw [← map_pow]; exact hδJ B hB (b ^ ℓ) (hpowJ b.1)
  have huniq_from_elt : ∀ (h₀ : H) (_ : h₀ ∉ J) (χ₁ χ₂ : H →* ℂˣ),
      (∀ j ∈ J, χ₁ j = 1) → (∀ j ∈ J, χ₂ j = 1) → χ₁ h₀ = χ₂ h₀ → χ₁ = χ₂ := by
    intro h₀ hh0 χ₁ χ₂ h1J h2J h12
    obtain ⟨_, _, _, hcov⟩ := exists_char_of_prime_index J hℓ h₀ hh0 1 (one_pow ℓ)
    apply MonoidHom.ext; intro h
    obtain ⟨k, hk⟩ := hcov h
    have h1 : χ₁ (h * (h₀ ^ k)⁻¹) = 1 := h1J _ hk
    have h2 : χ₂ (h * (h₀ ^ k)⁻¹) = 1 := h2J _ hk
    rw [map_mul, map_inv, map_pow] at h1 h2
    have e1 : χ₁ h = χ₁ h₀ ^ k := mul_inv_eq_one.mp h1
    have e2 : χ₂ h = χ₂ h₀ ^ k := mul_inv_eq_one.mp h2
    rw [e1, e2, h12]
  refine ⟨?_, ?_, ?_⟩
  · -- Mechanism 1: Proper Sylow ℓ-subgroup P < ⊤
    rintro ⟨P, hP⟩
    have hP_not_le : ¬ ((P : Subgroup H) ≤ J) := by
      intro hle
      have hcard_mul : Nat.card J * ℓ = Nat.card H := J.card_mul_index
      have hPcard : Nat.card (P : Subgroup H) * (P : Subgroup H).index = Nat.card H :=
        (P : Subgroup H).card_mul_index
      have hP_dvd_J : Nat.card (P : Subgroup H) ∣ Nat.card J := Subgroup.card_dvd_of_le hle
      rcases hP_dvd_J with ⟨t, ht⟩
      have hmul : Nat.card (P : Subgroup H) * (t * ℓ) =
          Nat.card (P : Subgroup H) * (P : Subgroup H).index := by
        rw [← mul_assoc, ← ht, hcard_mul, hPcard]
      have hidx : (P : Subgroup H).index = t * ℓ :=
        (Nat.eq_of_mul_eq_mul_left Nat.card_pos hmul).symm
      exact P.not_dvd_index (hidx ▸ dvd_mul_left ℓ t)
    obtain ⟨h₀, hh0P, hh0J⟩ : ∃ h₀ : H, h₀ ∈ (P : Subgroup H) ∧ h₀ ∉ J := by
      by_contra h; push Not at h; exact hP_not_le h
    let ζ := δ P hP ⟨h₀, hh0P⟩
    obtain ⟨χ, hχJ, hχh0, hcov⟩ := exists_char_of_prime_index J hℓ h₀ hh0J ζ (hδ_pow P hP ⟨h₀, hh0P⟩)
    have hχ_on_P : ∀ x : P, χ x.1 = δ P hP x := by
      intro x
      obtain ⟨k, hk⟩ := hcov x.1
      have h1 : δ P hP (x * (⟨h₀, hh0P⟩ ^ k)⁻¹) = 1 := hδJ P hP _ hk
      rw [map_mul, map_inv, map_pow] at h1
      have h2 : χ (x.1 * (h₀ ^ k)⁻¹) = 1 := hχJ _ hk
      rw [map_mul, map_inv, map_pow] at h2
      rw [mul_inv_eq_one.mp h2, mul_inv_eq_one.mp h1, hχh0]
    refine ⟨χ, ⟨hχJ, ?_⟩, ?_⟩
    · intro B hB b
      -- Split orderOf b = ℓ^s * m with Coprime m ℓ
      let s := (orderOf b).factorization ℓ
      have hs_dvd : ℓ ^ s ∣ orderOf b := Nat.ordProj_dvd (orderOf b) ℓ
      obtain ⟨m, hm⟩ := hs_dvd
      have hcop : Nat.Coprime m ℓ := by
        rw [Nat.coprime_comm, hℓ.coprime_iff_not_dvd]
        intro hℓm
        have h1 : ℓ ^ (s + 1) ∣ orderOf b := by
          rcases hℓm with ⟨t, rfl⟩; exact ⟨t, by rw [hm, pow_succ]; ring⟩
        have h2 : s + 1 ≤ s := (hℓ.pow_dvd_iff_le_factorization (orderOf_pos b).ne').mp h1
        omega
      let b₁ : B := b ^ m
      have hb1_pow : b₁.1 ^ (ℓ ^ s) = 1 := by
        have : b₁ ^ (ℓ ^ s) = 1 := by
          change (b ^ m) ^ (ℓ ^ s) = 1
          rw [← pow_mul, mul_comm, ← hm, pow_orderOf_eq_one]
        exact congrArg Subtype.val this
      have hzp_p : IsPGroup ℓ (Subgroup.zpowers b₁.1) := by
        rw [IsPGroup.iff_card]
        obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hℓ).mp (orderOf_dvd_of_pow_eq_one hb1_pow)
        exact ⟨j, by rw [Nat.card_zpowers, hj]⟩
      obtain ⟨Q, hQle⟩ := hzp_p.exists_le_sylow
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H P Q
      have hQmap : (Q : Subgroup H) = (P : Subgroup H).map (MulAut.conj g).toMonoidHom := by
        rw [← hg]; ext x
        change x ∈ ((g • P : Sylow ℓ H) : Set H) ↔ x ∈ (P : Subgroup H).map (MulAut.conj g).toMonoidHom
        rw [Sylow.coe_smul]
        rfl
      have hQlt : (Q : Subgroup H) < ⊤ := by
        rw [hQmap, lt_top_iff_ne_top]
        intro htop
        apply hP.ne
        rw [eq_top_iff]; intro x _
        have hx : g * x * g⁻¹ ∈ (P : Subgroup H).map (MulAut.conj g).toMonoidHom := by
          rw [htop]; trivial
        rcases hx with ⟨y, hy, hyx⟩
        have hyeq : y = x := (MulAut.conj g).injective hyx
        rwa [← hyeq]
      have hzp_lt : Subgroup.zpowers b₁.1 < ⊤ := lt_of_le_of_lt (Subgroup.zpowers_le.mpr b₁.2) hB
      have h1 : δ B hB b₁ = δ (Subgroup.zpowers b₁.1) hzp_lt ⟨b₁.1, Subgroup.mem_zpowers b₁.1⟩ :=
        (hδinc (Subgroup.zpowers b₁.1) B hzp_lt hB (Subgroup.zpowers_le.mpr b₁.2)
          ⟨b₁.1, Subgroup.mem_zpowers b₁.1⟩).symm
      have h2 : δ (Subgroup.zpowers b₁.1) hzp_lt ⟨b₁.1, Subgroup.mem_zpowers b₁.1⟩ =
          δ Q hQlt ⟨b₁.1, hQle (Subgroup.mem_zpowers b₁.1)⟩ :=
        hδinc (Subgroup.zpowers b₁.1) Q hzp_lt hQlt hQle ⟨b₁.1, Subgroup.mem_zpowers b₁.1⟩
      have hb1_conjP : g⁻¹ * b₁.1 * g ∈ (P : Subgroup H) := by
        have hb1_map : b₁.1 ∈ (P : Subgroup H).map (MulAut.conj g).toMonoidHom :=
          hQmap ▸ hQle (Subgroup.mem_zpowers b₁.1)
        rcases hb1_map with ⟨y, hy, hyb⟩
        have : g⁻¹ * b₁.1 * g = y := by
          rw [← hyb]; change g⁻¹ * (g * y * g⁻¹) * g = y; group
        rwa [this]
      have h3 : δ Q hQlt ⟨b₁.1, hQle (Subgroup.mem_zpowers b₁.1)⟩ =
          δ P hP ⟨g⁻¹ * b₁.1 * g, hb1_conjP⟩ := by
        have hB' : (P : Subgroup H).map (MulAut.conj g).toMonoidHom < ⊤ := hQmap ▸ hQlt
        have hconj := hδconj P hP g ⟨g⁻¹ * b₁.1 * g, hb1_conjP⟩ hB'
        have hinc : δ ((P : Subgroup H).map (MulAut.conj g).toMonoidHom) hB'
            ⟨g * (g⁻¹ * b₁.1 * g) * g⁻¹, ⟨g⁻¹ * b₁.1 * g, hb1_conjP, rfl⟩⟩ =
            δ Q hQlt ⟨b₁.1, hQle (Subgroup.mem_zpowers b₁.1)⟩ := by
          have heq : g * (g⁻¹ * b₁.1 * g) * g⁻¹ = b₁.1 := by group
          have hinc' := hδinc ((P : Subgroup H).map (MulAut.conj g).toMonoidHom) Q hB' hQlt
            (le_of_eq hQmap.symm)
            ⟨g * (g⁻¹ * b₁.1 * g) * g⁻¹, ⟨g⁻¹ * b₁.1 * g, hb1_conjP, rfl⟩⟩
          convert hinc' using 2
          exact Subtype.ext heq.symm
        rw [← hinc, hconj]
      have h4 : δ B hB b₁ = χ b₁.1 := by
        rw [h1, h2, h3, ← hχ_on_P ⟨g⁻¹ * b₁.1 * g, hb1_conjP⟩]
        rw [map_mul, map_mul, map_inv, mul_comm (χ g)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
      have hpow_eq : (χ b.1) ^ m = (δ B hB b) ^ m := by
        rw [← map_pow, ← map_pow]
        exact h4.symm
      exact eq_of_pow_eq_of_coprime_order hℓ.pos hcop (hchar_pow χ hχJ b.1) (hδ_pow B hB b) hpow_eq
    · rintro χ' ⟨hχ'J, hχ'δ⟩
      exact huniq_from_elt h₀ hh0J χ' χ hχ'J hχJ (by rw [hχh0]; exact hχ'δ P hP ⟨h₀, hh0P⟩)
  · -- Mechanism 2: Prime-to-rank determinant χ_det
    intro r χ_det hr hℓr hdetJ hdetδ
    have hcop : Nat.Coprime r ℓ := (hℓ.coprime_iff_not_dvd.mpr hℓr).symm
    obtain ⟨u, hu⟩ : ∃ u : ℕ, r * u % ℓ = 1 % ℓ := by
      refine ⟨(Nat.gcdA r ℓ % ℓ).toNat, ?_⟩
      have hbez : (r : ℤ) * Nat.gcdA r ℓ + (ℓ : ℤ) * Nat.gcdB r ℓ = 1 := by
        have := Nat.gcd_eq_gcd_ab r ℓ; rw [hcop.gcd_eq_one] at this; omega
      have hmod_nonneg : 0 ≤ Nat.gcdA r ℓ % (ℓ : ℤ) :=
        Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr hℓ.ne_zero)
      have hcoe : ((Nat.gcdA r ℓ % (ℓ : ℤ)).toNat : ℤ) = Nat.gcdA r ℓ % (ℓ : ℤ) :=
        Int.toNat_of_nonneg hmod_nonneg
      have hcong : ((r * (Nat.gcdA r ℓ % (ℓ : ℤ)).toNat : ℕ) : ℤ) % (ℓ : ℤ) = (1 : ℤ) % (ℓ : ℤ) := by
        rw [Nat.cast_mul, hcoe, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
        have h1 : (r : ℤ) * Nat.gcdA r ℓ = 1 - (ℓ : ℤ) * Nat.gcdB r ℓ := by linarith
        rw [h1, sub_eq_add_neg, ← mul_neg, Int.add_mul_emod_self_left]
      exact Int.ofNat.inj (by simpa [Int.natCast_emod] using hcong)
    rw [Nat.mod_eq_of_lt hℓ.one_lt] at hu
    have hdiv : r * u = ℓ * (r * u / ℓ) + 1 := by have := Nat.div_add_mod (r * u) ℓ; omega
    let χ : H →* ℂˣ :=
      { toFun := fun h => χ_det h ^ u
        map_one' := by simp
        map_mul' := fun a b => by rw [map_mul, mul_pow] }
    have hχJ : ∀ j ∈ J, χ j = 1 := fun j hj => by change χ_det j ^ u = 1; rw [hdetJ j hj, one_pow]
    have hχr : ∀ h : H, χ h ^ r = χ_det h := fun h => by
      change (χ_det h ^ u) ^ r = χ_det h
      rw [← pow_mul, mul_comm u r, hdiv, pow_add, pow_mul, hchar_pow χ_det hdetJ h,
        one_pow, one_mul, pow_one]
    refine ⟨χ, ⟨hχJ, hχr, ?_⟩, ?_⟩
    · intro B hB b
      exact eq_of_pow_eq_of_coprime_order hℓ.pos hcop (hchar_pow χ hχJ b.1) (hδ_pow B hB b)
        (by rw [hχr b.1, hdetδ B hB b])
    · rintro χ' ⟨hχ'J, hχ'r, _⟩
      apply MonoidHom.ext; intro h
      exact eq_of_pow_eq_of_coprime_order hℓ.pos hcop (hchar_pow χ' hχ'J h) (hchar_pow χ hχJ h)
        (by rw [hχ'r h, hχr h])
  · -- Mechanism 3: Non-2-generated stabilizer H
    intro hnot2
    have hJlt : J < ⊤ := lt_top_iff_ne_top.mpr fun htop => by
      have : ℓ = 1 := by change J.index = 1; rw [htop, Subgroup.index_top]
      exact hℓ.ne_one this
    obtain ⟨h₀, hh0⟩ : ∃ h₀ : H, h₀ ∉ J := by
      by_contra h; push Not at h; exact hJlt.ne (eq_top_iff.mpr fun x _ => h x)
    have hzp_lt : Subgroup.zpowers h₀ < ⊤ := lt_top_iff_ne_top.mpr fun htop =>
      hnot2 ⟨h₀, h₀, by rw [Set.pair_eq_singleton, ← Subgroup.zpowers_eq_closure]; exact htop⟩
    let ζ := δ (Subgroup.zpowers h₀) hzp_lt ⟨h₀, Subgroup.mem_zpowers h₀⟩
    obtain ⟨χ, hχJ, hχh0, hcov⟩ := exists_char_of_prime_index J hℓ h₀ hh0 ζ
      (hδ_pow (Subgroup.zpowers h₀) hzp_lt ⟨h₀, Subgroup.mem_zpowers h₀⟩)
    refine ⟨χ, ⟨hχJ, ?_⟩, ?_⟩
    · intro B hB b
      let K : Subgroup H := Subgroup.closure ({h₀, b.1} : Set H)
      have hKlt : K < ⊤ := lt_top_iff_ne_top.mpr fun htop => hnot2 ⟨h₀, b.1, htop⟩
      have hh0K : h₀ ∈ K := Subgroup.subset_closure (by simp)
      have hbK : b.1 ∈ K := Subgroup.subset_closure (by simp)
      have hzp_le_K : Subgroup.zpowers h₀ ≤ K := Subgroup.zpowers_le.mpr hh0K
      have hzb_le_K : Subgroup.zpowers b.1 ≤ K := Subgroup.zpowers_le.mpr hbK
      have hzb_le_B : Subgroup.zpowers b.1 ≤ B := Subgroup.zpowers_le.mpr b.2
      have hzb_lt : Subgroup.zpowers b.1 < ⊤ := lt_of_le_of_lt hzb_le_B hB
      have h1 : δ K hKlt ⟨h₀, hh0K⟩ = ζ :=
        (hδinc (Subgroup.zpowers h₀) K hzp_lt hKlt hzp_le_K ⟨h₀, Subgroup.mem_zpowers h₀⟩).symm
      have h2 : δ B hB b = δ K hKlt ⟨b.1, hbK⟩ := by
        rw [← hδinc (Subgroup.zpowers b.1) B hzb_lt hB hzb_le_B ⟨b.1, Subgroup.mem_zpowers b.1⟩,
          hδinc (Subgroup.zpowers b.1) K hzb_lt hKlt hzb_le_K ⟨b.1, Subgroup.mem_zpowers b.1⟩]
      obtain ⟨k, hk⟩ := hcov b.1
      have hK1 : δ K hKlt (⟨b.1, hbK⟩ * (⟨h₀, hh0K⟩ ^ k)⁻¹) = 1 := hδJ K hKlt _ hk
      rw [map_mul, map_inv, map_pow] at hK1
      have hχ1 : χ (b.1 * (h₀ ^ k)⁻¹) = 1 := hχJ _ hk
      rw [map_mul, map_inv, map_pow] at hχ1
      rw [h2, mul_inv_eq_one.mp hχ1, mul_inv_eq_one.mp hK1, h1, hχh0]
    · rintro χ' ⟨hχ'J, hχ'δ⟩
      exact huniq_from_elt h₀ hh0 χ' χ hχ'J hχJ
        (by rw [hχh0]; exact hχ'δ (Subgroup.zpowers h₀) hzp_lt ⟨h₀, Subgroup.mem_zpowers h₀⟩)

/-! ### Part 3: §3.5 Group-Theoretic Auxiliary-Tower Limit (`HasClassBFiltration → InClassO`) -/

/-- Core coprime-action lemma along a filtration: if `σ ∈ MulAut N` (`N` finite abelian) has order
dividing `n` coprime to prime `p`, preserves a filtration `⊥ = K 0 ≤ ... ≤ K m = ⊤`, and acts
trivially on every `p`-element of each quotient `K_{i+1} ⧸ K_i`, then `σ` acts trivially on every
`p`-element of `N`. -/
private lemma filtration_coprime_action_trivial {N : Type*} [CommGroup N] [Finite N]
    {m : ℕ} (K : Fin (m + 1) → Subgroup N)
    (hK0 : K 0 = ⊥) (hKm : K (Fin.last m) = ⊤)
    (σ : MulAut N)
    {p n : ℕ} (hσn : σ ^ n = 1) (hcop : Nat.Coprime p n)
    (htriv : ∀ (i : Fin m) (x : K i.succ), (∃ k, x.1 ^ (p ^ k) = 1) →
      x.1⁻¹ * σ x.1 ∈ K i.castSucc) :
    ∀ x : N, (∃ k, x ^ (p ^ k) = 1) → σ x = x := by
  have hind : ∀ j : ℕ, (hj : j ≤ m) → ∀ x ∈ K ⟨j, Nat.lt_succ_of_le hj⟩,
      (∃ k, x ^ (p ^ k) = 1) → σ x = x := by
    intro j
    induction j with
    | zero =>
      intro _ x hx _
      have hx1 : x = 1 := Subgroup.mem_bot.mp (hK0 ▸ hx)
      rw [hx1, map_one]
    | succ j ih =>
      intro hj x hx ⟨k, hxk⟩
      let i : Fin m := ⟨j, hj⟩
      have hx_succ : x ∈ K i.succ := hx
      let u : N := x⁻¹ * σ x
      have huK : u ∈ K i.castSucc := htriv i ⟨x, hx_succ⟩ ⟨k, hxk⟩
      have huk : u ^ (p ^ k) = 1 := by
        change (x⁻¹ * σ x) ^ (p ^ k) = 1
        rw [mul_pow, inv_pow, ← map_pow, hxk, inv_one, map_one, one_mul]
      have hσu : σ u = u := ih (Nat.le_of_succ_le hj) u huK ⟨k, huk⟩
      have hσx : σ x = x * u := by simp [u]
      have hpow : ∀ t : ℕ, (σ ^ t) x = x * u ^ t := by
        intro t; induction t with
        | zero => simp
        | succ t iht =>
          rw [pow_succ', MulAut.mul_apply, iht, map_mul, hσx, map_pow, hσu, mul_assoc, ← pow_succ']
      have hun : u ^ n = 1 := by
        have h1 : x * u ^ n = x * 1 := by
          have := hpow n; rw [hσn, MulAut.one_apply] at this; simpa using this.symm
        exact mul_left_cancel h1
      have hcop_pk : Nat.Coprime (p ^ k) n := Nat.Coprime.pow_left k hcop
      have hu1 : u = 1 := orderOf_eq_one_iff.mp
        (Nat.eq_one_of_dvd_one (hcop_pk.gcd_eq_one ▸
          Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one huk) (orderOf_dvd_of_pow_eq_one hun)))
      rw [hσx, hu1, mul_one]
  intro x hx
  exact hind m le_rfl x (hKm.symm ▸ trivial) hx

/-- In any finite `InClassB` group `A`, every `{2, 3}`-element lies in `coreOnPrimes {2, 3} A` and
every `{≥ 5}`-element lies in `coreOnPrimes {p | 5 ≤ p} A`. -/
private lemma inClassB_mem_core23_of_pow {A : Type} [Group A] [Fintype A] (hB : InClassB A)
    {x : A} {n : ℕ} (hn : ∀ p : ℕ, p.Prime → p ∣ n → p = 2 ∨ p = 3) (hxn : x ^ n = 1) :
    x ∈ coreOnPrimes {2, 3} A := by
  let R := coreOnPrimes {2, 3} A
  let P5 := coreOnPrimes {p | 5 ≤ p} A
  have hRn : R.Normal := coreOnPrimes_normal {2, 3}
  have hP5n : P5.Normal := coreOnPrimes_normal {p | 5 ≤ p}
  have hcop : Nat.Coprime (Nat.card R) (Nat.card P5) :=
    coreOnPrimes_coprime_of_disjoint (Set.disjoint_left.mpr fun p hp1 hp2 => by
      rcases hp1 with rfl | rfl <;> change 5 ≤ _ at hp2 <;> omega)
  have hcard : Nat.card A = Nat.card R * Nat.card P5 := by
    have := card_sup_mul_card_inf_of_normal R P5
    rw [hB.2.2.1, inf_eq_bot_of_coprime_card hcop, Subgroup.card_top, Subgroup.card_bot, mul_one] at this
    exact this
  have hRidx : R.index = Nat.card P5 := by
    have := R.card_mul_index; rw [hcard] at this
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos this
  have hcop_n : Nat.Coprime n (Nat.card P5) := by
    by_contra hnc
    obtain ⟨p, hp, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hge5 : 5 ≤ p := coreOnPrimes_prime_mem {p | 5 ≤ p} hp h2
    rcases hn p hp h1 with rfl | rfl <;> omega
  have hq1 : QuotientGroup.mk' R x = 1 := by
    have h1 : orderOf (QuotientGroup.mk' R x) ∣ n :=
      orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hxn, map_one])
    have h2 : orderOf (QuotientGroup.mk' R x) ∣ Nat.card P5 := by
      have hord := orderOf_dvd_natCard (QuotientGroup.mk' R x)
      change orderOf (QuotientGroup.mk' R x) ∣ R.index at hord
      rwa [hRidx] at hord
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop_n.gcd_eq_one ▸ Nat.dvd_gcd h1 h2))
  exact (QuotientGroup.eq_one_iff x).mp hq1

private lemma inClassB_mem_core5p_of_pow {A : Type} [Group A] [Fintype A] (hB : InClassB A)
    {x : A} {n : ℕ} (hn : ∀ p : ℕ, p.Prime → p ∣ n → 5 ≤ p) (hxn : x ^ n = 1) :
    x ∈ coreOnPrimes {p | 5 ≤ p} A := by
  let R := coreOnPrimes {2, 3} A
  let P5 := coreOnPrimes {p | 5 ≤ p} A
  have hRn : R.Normal := coreOnPrimes_normal {2, 3}
  have hP5n : P5.Normal := coreOnPrimes_normal {p | 5 ≤ p}
  have hcop : Nat.Coprime (Nat.card R) (Nat.card P5) :=
    coreOnPrimes_coprime_of_disjoint (Set.disjoint_left.mpr fun p hp1 hp2 => by
      rcases hp1 with rfl | rfl <;> change 5 ≤ _ at hp2 <;> omega)
  have hcard : Nat.card A = Nat.card R * Nat.card P5 := by
    have := card_sup_mul_card_inf_of_normal R P5
    rw [hB.2.2.1, inf_eq_bot_of_coprime_card hcop, Subgroup.card_top, Subgroup.card_bot, mul_one] at this
    exact this
  have hP5idx : P5.index = Nat.card R := by
    have := P5.card_mul_index; rw [hcard, mul_comm (Nat.card R)] at this
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos this
  have hcop_n : Nat.Coprime n (Nat.card R) := by
    by_contra hnc
    obtain ⟨p, hp, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hge5 : 5 ≤ p := hn p hp h1
    rcases coreOnPrimes_prime_mem {2, 3} hp h2 with rfl | rfl <;> omega
  have hq1 : QuotientGroup.mk' P5 x = 1 := by
    have h1 : orderOf (QuotientGroup.mk' P5 x) ∣ n :=
      orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hxn, map_one])
    have h2 : orderOf (QuotientGroup.mk' P5 x) ∣ Nat.card R := by
      have hord := orderOf_dvd_natCard (QuotientGroup.mk' P5 x)
      change orderOf (QuotientGroup.mk' P5 x) ∣ P5.index at hord
      rwa [hP5idx] at hord
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop_n.gcd_eq_one ▸ Nat.dvd_gcd h1 h2))
  exact (QuotientGroup.eq_one_iff x).mp hq1

/-- Reusable nilpotency criterion for a sub-semidirect product `Nsub ⋊ K ≤ N ⋊[act] Hbar`:
if `act` is faithful and every `q`-element of `K` fixes every `p`-element of `N` for `p ≠ q`,
then the subgroup `{g : N ⋊[act] Hbar | g.left ∈ Nsub ∧ g.right ∈ K}` is nilpotent. -/
private lemma semidirect_sub_nilpotent_of_coprime_action
    {N Hbar : Type} [CommGroup N] [Fintype N] [Group Hbar] [Fintype Hbar]
    (act : Hbar →* MulAut N) (hact_inj : Function.Injective act)
    (Nsub : Subgroup N) (hNsub_inv : ∀ h : Hbar, ∀ x ∈ Nsub, act h x ∈ Nsub)
    (K : Subgroup Hbar)
    (hcop_act : ∀ (y : K) {q s p : ℕ}, q.Prime → p.Prime → p ≠ q → y ^ (q ^ s) = 1 →
      ∀ x : N, (∃ k, x ^ (p ^ k) = 1) → act y.1 x = x) :
    Group.IsNilpotent
      ({ carrier := {g : N ⋊[act] Hbar | g.left ∈ Nsub ∧ g.right ∈ K}
         mul_mem' := fun {a b} ⟨haL, haR⟩ ⟨hbL, hbR⟩ =>
           ⟨Nsub.mul_mem haL (hNsub_inv a.right b.left hbL), K.mul_mem haR hbR⟩
         one_mem' := ⟨Nsub.one_mem, K.one_mem⟩
         inv_mem' := fun {a} ⟨haL, haR⟩ =>
           ⟨hNsub_inv a.right⁻¹ a.left⁻¹ (Nsub.inv_mem haL), K.inv_mem haR⟩ } :
        Subgroup (N ⋊[act] Hbar)) := by
  classical
  let G := N ⋊[act] Hbar
  let S : Subgroup G :=
    { carrier := {g : G | g.left ∈ Nsub ∧ g.right ∈ K}
      mul_mem' := fun {a b} ⟨haL, haR⟩ ⟨hbL, hbR⟩ =>
        ⟨Nsub.mul_mem haL (hNsub_inv a.right b.left hbL), K.mul_mem haR hbR⟩
      one_mem' := ⟨Nsub.one_mem, K.one_mem⟩
      inv_mem' := fun {a} ⟨haL, haR⟩ =>
        ⟨hNsub_inv a.right⁻¹ a.left⁻¹ (Nsub.inv_mem haL), K.inv_mem haR⟩ }
  change Group.IsNilpotent S
  have hN_inv : ∀ (Pset : Set ℕ) (h : Hbar) (x : N), x ∈ coreOnPrimes Pset N →
      act h x ∈ coreOnPrimes Pset N := by
    intro Pset h x hx
    have hchar : (coreOnPrimes Pset N).Characteristic := by
      refine Subgroup.characteristic_iff_comap_le.mpr fun e => ?_
      refine le_coreOnPrimes Pset inferInstance fun p hp hdvd => ?_
      have eSub : ((coreOnPrimes Pset N).comap e.toMonoidHom) ≃* coreOnPrimes Pset N :=
        { toFun := fun z => ⟨e z.1, z.2⟩
          invFun := fun z => ⟨e.symm z.1, by simp [z.2]⟩
          left_inv := fun z => by ext; simp
          right_inv := fun z => by ext; simp
          map_mul' := fun a b => by ext; exact map_mul e a.1 b.1 }
      rw [Nat.card_congr eSub.toEquiv] at hdvd
      exact coreOnPrimes_prime_mem Pset hp hdvd
    have hfix := hchar.fixed (act h⁻¹)
    rw [← hfix]; change act h⁻¹ (act h x) ∈ coreOnPrimes Pset N
    rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; exact hx
  have hact_eq : ∀ (h : Hbar),
      (∀ (p : ℕ), p.Prime → ∀ x : N, (∃ k, x ^ (p ^ k) = 1) → act h x = x) → h = 1 := by
    intro h hall
    apply hact_inj; rw [map_one]; apply MulEquiv.ext
    let Fix : Subgroup N :=
      { carrier := {x : N | act h x = x}
        mul_mem' := fun {a b} ha hb => by change act h (a * b) = a * b; rw [map_mul, ha, hb]
        one_mem' := map_one _
        inv_mem' := fun {a} ha => by change act h a⁻¹ = a⁻¹; rw [map_inv, ha] }
    have hFix_top : Fix = ⊤ := by
      have hidx1 : Fix.index = 1 := by
        by_contra hne
        obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
        have : Fact p.Prime := ⟨hp⟩
        let Sp : Sylow p N := Classical.arbitrary _
        have hle : (Sp : Subgroup N) ≤ Fix := fun x hx => by
          obtain ⟨k, hk⟩ := Sp.isPGroup' ⟨x, hx⟩
          exact hall p hp x ⟨k, congrArg Subtype.val hk⟩
        exact Sp.not_dvd_index (dvd_trans hdvd (Subgroup.index_dvd_of_le hle))
      exact Subgroup.eq_top_of_card_eq _ (by have := Fix.card_mul_index; rw [hidx1, mul_one] at this; exact this)
    intro x; exact (hFix_top.symm ▸ trivial : x ∈ Fix)
  have hTFAE : Group.IsNilpotent S ↔
      ∀ (q : ℕ) (_ : Fact q.Prime) (Q : Sylow q S), (↑Q : Subgroup S).Normal :=
    (Group.isNilpotent_of_finite_tfae (G := S)).out 1 4
  rw [hTFAE]
  intro q hq Q
  let Nq := coreOnPrimes {q} N
  let Nq' := coreOnPrimes {p | p ≠ q} N
  have hNq_sup : Nq ⊔ Nq' = ⊤ := by
    have hidx1 : (Nq ⊔ Nq').index = 1 := by
      by_contra hne
      obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
      have : Fact p.Prime := ⟨hp⟩
      let Sp : Sylow p N := Classical.arbitrary _
      have hle : (Sp : Subgroup N) ≤ Nq ⊔ Nq' := by
        by_cases hpq : p = q
        · exact le_trans (le_coreOnPrimes {q} inferInstance fun r hr hrd => by
            have := (isPGroup_iff_prime_dvd hp).mp Sp.isPGroup' r hr hrd; simpa [hpq] using this) le_sup_left
        · exact le_trans (le_coreOnPrimes {r | r ≠ q} inferInstance fun r hr hrd => by
            have := (isPGroup_iff_prime_dvd hp).mp Sp.isPGroup' r hr hrd; simpa [this] using hpq) le_sup_right
      exact Sp.not_dvd_index (dvd_trans hdvd (Subgroup.index_dvd_of_le hle))
    exact Subgroup.eq_top_of_card_eq _ (by have := (Nq ⊔ Nq').card_mul_index; rw [hidx1, mul_one] at this; exact this)
  have hdecomp_N : ∀ x : N, ∃ u ∈ Nq, ∃ v ∈ Nq', x = u * v := by
    intro x
    have hmem : x ∈ Nq ⊔ Nq' := hNq_sup.symm ▸ trivial
    rw [Subgroup.sup_eq_closure] at hmem
    refine Subgroup.closure_induction ?_ ⟨1, Nq.one_mem, 1, Nq'.one_mem, by simp⟩ ?_ ?_ hmem
    · rintro z (hz1 | hz2)
      · exact ⟨z, hz1, 1, Nq'.one_mem, by simp⟩
      · exact ⟨1, Nq.one_mem, z, hz2, by simp⟩
    · rintro _ _ _ _ ⟨u1, hu1, v1, hv1, rfl⟩ ⟨u2, hu2, v2, hv2, rfl⟩
      exact ⟨u1 * u2, Nq.mul_mem hu1 hu2, v1 * v2, Nq'.mul_mem hv1 hv2, by ac_rfl⟩
    · rintro _ _ ⟨u, hu, v, hv, rfl⟩
      exact ⟨u⁻¹, Nq.inv_mem hu, v⁻¹, Nq'.inv_mem hv, by rw [mul_inv_rev, mul_comm]⟩
  have hfix_Nq' : ∀ (h : Hbar),
      (∀ (p : ℕ), p.Prime → p ≠ q → ∀ x : N, (∃ k, x ^ (p ^ k) = 1) → act h x = x) →
      ∀ v ∈ Nq', act h v = v := by
    intro h hR v hv
    let FixV : Subgroup Nq' :=
      { carrier := {z : Nq' | act h z.1 = z.1}
        mul_mem' := fun {x y} hx hy => by change act h (x.1 * y.1) = x.1 * y.1; rw [map_mul, hx, hy]
        one_mem' := map_one _
        inv_mem' := fun {x} hx => by change act h x.1⁻¹ = x.1⁻¹; rw [map_inv, hx] }
    have htop : FixV = ⊤ := by
      have hidx' : FixV.index = 1 := by
        by_contra hne'
        obtain ⟨p, hp, hdvd'⟩ := Nat.exists_prime_and_dvd hne'
        have : Fact p.Prime := ⟨hp⟩
        have hpq : p ≠ q := coreOnPrimes_prime_mem {r | r ≠ q} hp
          (dvd_trans hdvd' (Subgroup.index_dvd_card _))
        let Sp : Sylow p Nq' := Classical.arbitrary _
        have hle' : (Sp : Subgroup Nq') ≤ FixV := fun z hz => by
          obtain ⟨k, hk⟩ := Sp.isPGroup' ⟨z, hz⟩
          exact hR p hp hpq z.1 ⟨k, congrArg (fun w : Nq' => w.1) (congrArg Subtype.val hk)⟩
        exact Sp.not_dvd_index (dvd_trans hdvd' (Subgroup.index_dvd_of_le hle'))
      exact Subgroup.eq_top_of_card_eq _ (by have := FixV.card_mul_index; rw [hidx', mul_one] at this; exact this)
    exact (htop.symm ▸ trivial : (⟨v, hv⟩ : Nq') ∈ FixV)
  let Q_cand : Subgroup S :=
    { carrier := {g : S | g.1.left ∈ Nq ∧
        ∀ (p : ℕ), p.Prime → p ≠ q → ∀ x : N, (∃ k, x ^ (p ^ k) = 1) → act g.1.right x = x}
      mul_mem' := fun {a b} ⟨haL, haR⟩ ⟨hbL, hbR⟩ =>
        ⟨Nq.mul_mem haL (hN_inv {q} a.1.right b.1.left hbL),
         fun p hp hpq x hx => by
           change act (a.1.right * b.1.right) x = x
           rw [map_mul, MulAut.mul_apply, hbR p hp hpq x hx, haR p hp hpq x hx]⟩
      one_mem' := ⟨Nq.one_mem, fun _ _ _ _ _ => by simp⟩
      inv_mem' := fun {a} ⟨haL, haR⟩ =>
        ⟨hN_inv {q} a.1.right⁻¹ a.1.left⁻¹ (Nq.inv_mem haL),
         fun p hp hpq x hx => by
           change act a.1.right⁻¹ x = x
           have := congrArg (act a.1.right⁻¹) (haR p hp hpq x hx)
           rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one] at this
           exact this.symm⟩ }
  have hQcand_norm : Q_cand.Normal := by
    constructor
    rintro a ⟨haL, haR⟩ g
    have hR : ∀ (p : ℕ), p.Prime → p ≠ q → ∀ x : N, (∃ k, x ^ (p ^ k) = 1) →
        act (g.1.right * a.1.right * g.1.right⁻¹) x = x := by
      intro p hp hpq x ⟨k, hxk⟩
      have hx' : (act g.1.right⁻¹ x) ^ (p ^ k) = 1 := by rw [← map_pow, hxk, map_one]
      rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply,
        haR p hp hpq _ ⟨k, hx'⟩, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
    refine ⟨?_, hR⟩
    obtain ⟨u, hu, v, hv, hgl⟩ := hdecomp_N g.1.left
    have hfix_v : act (g.1.right * a.1.right * g.1.right⁻¹) v⁻¹ = v⁻¹ :=
      hfix_Nq' _ hR v⁻¹ (Nq'.inv_mem hv)
    have hleft_eq : (g * a * g⁻¹).1.left =
        g.1.left * act g.1.right a.1.left *
          act (g.1.right * a.1.right * g.1.right⁻¹) g.1.left⁻¹ := by
      change (g.1.left * act g.1.right a.1.left) *
          act (g.1.right * a.1.right) (act g.1.right⁻¹ g.1.left⁻¹) = _
      rw [← MulAut.mul_apply, ← map_mul, mul_assoc]
    rw [hleft_eq, hgl, mul_inv_rev, map_mul, hfix_v]
    have hcancel : u * v * act g.1.right a.1.left *
        (v⁻¹ * act (g.1.right * a.1.right * g.1.right⁻¹) u⁻¹) =
        u * act g.1.right a.1.left *
          act (g.1.right * a.1.right * g.1.right⁻¹) u⁻¹ := by
      calc u * v * act g.1.right a.1.left *
            (v⁻¹ * act (g.1.right * a.1.right * g.1.right⁻¹) u⁻¹)
          = (v * v⁻¹) * (u * act g.1.right a.1.left *
            act (g.1.right * a.1.right * g.1.right⁻¹) u⁻¹) := by ac_rfl
        _ = u * act g.1.right a.1.left *
            act (g.1.right * a.1.right * g.1.right⁻¹) u⁻¹ := by rw [mul_inv_cancel, one_mul]
    rw [hcancel]
    exact Nq.mul_mem (Nq.mul_mem hu (hN_inv {q} g.1.right a.1.left haL))
      (hN_inv {q} (g.1.right * a.1.right * g.1.right⁻¹) u⁻¹ (Nq.inv_mem hu))
  have hQcand_p : IsPGroup q Q_cand := by
    rw [isPGroup_iff_prime_dvd hq.out]
    intro p hp hdvd
    by_contra hpq
    have : Fact p.Prime := ⟨hp⟩
    have : Fintype Q_cand := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card] at hdvd
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p hdvd
    have hg_pow : g.1 ^ p = 1 := by rw [← hg]; exact congrArg Subtype.val (pow_orderOf_eq_one g)
    have hgR_pow : (⟨g.1.1.right, g.1.2.2⟩ : K) ^ (p ^ 1) = 1 := Subtype.ext (by
      change g.1.1.right ^ (p ^ 1) = 1
      rw [pow_one]
      have h1 : (g.1.1 ^ p).right = g.1.1.right ^ p :=
        map_pow (SemidirectProduct.rightHom (N := N) (G := Hbar) (φ := act)) g.1.1 p
      rw [← h1]; exact congrArg (fun z : S => z.1.right) hg_pow)
    have hgR1 : g.1.1.right = 1 := by
      apply hact_eq g.1.1.right
      intro r hr x hx
      by_cases hrq : r = q
      · exact hcop_act ⟨g.1.1.right, g.1.2.2⟩ hp hr (by omega) hgR_pow x hx
      · exact g.2.2 r hr hrq x hx
    have hgL_pow : g.1.1.left ^ p = 1 := by
      have hpowL : ∀ t : ℕ, (g.1.1 ^ t).left = g.1.1.left ^ t := by
        intro t; induction t with
        | zero => simp
        | succ t iht =>
          rw [pow_succ, pow_succ]
          change (g.1.1 ^ t).left * act (g.1.1 ^ t).right g.1.1.left = _
          have hrt : (g.1.1 ^ t).right = 1 := by
            have h1 : (g.1.1 ^ t).right = g.1.1.right ^ t :=
              map_pow (SemidirectProduct.rightHom (N := N) (G := Hbar) (φ := act)) g.1.1 t
            rw [h1, hgR1, one_pow]
          rw [hrt, map_one, MulAut.one_apply, iht]
      rw [← hpowL p]; exact congrArg (fun z : S => z.1.left) hg_pow
    obtain ⟨k, hgk⟩ := coreOnPrimes_singleton_isPGroup hq.out ⟨g.1.1.left, g.2.1⟩
    have hcop_pq : Nat.Coprime p (q ^ k) :=
      Nat.Coprime.pow_right k ((Nat.coprime_primes hp hq.out).mpr hpq)
    have hgL1 : g.1.1.left = 1 := orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_one (hcop_pq.gcd_eq_one ▸
        Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hgL_pow)
          (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hgk))))
    have hg1 : g = 1 := Subtype.ext (Subtype.ext (SemidirectProduct.ext hgL1 hgR1))
    rw [hg1, orderOf_one] at hg
    exact hp.ne_one hg.symm
  have hQle : (Q : Subgroup S) ≤ Q_cand := by
    intro g hg
    obtain ⟨s, hs⟩ := Q.isPGroup' ⟨g, hg⟩
    have hg_pow : g ^ (q ^ s) = 1 := congrArg Subtype.val hs
    have hgR_pow : (⟨g.1.right, g.2.2⟩ : K) ^ (q ^ s) = 1 := Subtype.ext (by
      change g.1.right ^ (q ^ s) = 1
      have h1 : (g.1 ^ (q ^ s)).right = g.1.right ^ (q ^ s) :=
        map_pow (SemidirectProduct.rightHom (N := N) (G := Hbar) (φ := act)) g.1 (q ^ s)
      rw [← h1]; exact congrArg (fun z : S => z.1.right) hg_pow)
    have hR : ∀ (p : ℕ), p.Prime → p ≠ q → ∀ x : N, (∃ k, x ^ (p ^ k) = 1) → act g.1.right x = x :=
      fun p hp hpq x hx => hcop_act ⟨g.1.right, g.2.2⟩ hq.out hp hpq hgR_pow x hx
    refine ⟨?_, hR⟩
    obtain ⟨u, hu, v, hv, hgl⟩ := hdecomp_N g.1.left
    have hfix_v : act g.1.right v = v := hfix_Nq' g.1.right hR v hv
    have hpow_mod : ∀ t : ℕ, ∃ u' ∈ Nq, (g.1 ^ t).left = u' * v ^ t := by
      intro t; induction t with
      | zero => exact ⟨1, Nq.one_mem, by simp⟩
      | succ t iht =>
        rcases iht with ⟨u', hu', htu⟩
        refine ⟨u * act g.1.right u', Nq.mul_mem hu (hN_inv {q} g.1.right u' hu'), ?_⟩
        rw [pow_succ', pow_succ']
        change g.1.left * act g.1.right (g.1 ^ t).left = _
        rw [hgl, htu, map_mul, map_pow, hfix_v]
        ac_rfl
    obtain ⟨u', hu', hqs⟩ := hpow_mod (q ^ s)
    have h1 : u' * v ^ (q ^ s) = 1 := by rw [← hqs]; exact congrArg (fun z : S => z.1.left) hg_pow
    have hvqs_in : v ^ (q ^ s) ∈ Nq ⊓ Nq' :=
      ⟨by have : v ^ (q ^ s) = u'⁻¹ := eq_inv_of_mul_eq_one_right h1; rw [this]; exact Nq.inv_mem hu',
       Nq'.pow_mem hv (q ^ s)⟩
    have hinf_bot : Nq ⊓ Nq' = ⊥ :=
      inf_eq_bot_of_coprime_card (coreOnPrimes_coprime_of_disjoint
        (Set.disjoint_left.mpr fun r hr1 hr2 => hr2 hr1))
    have hvqs1 : v ^ (q ^ s) = 1 := Subgroup.mem_bot.mp (hinf_bot ▸ hvqs_in)
    have hcop_v : Nat.Coprime (q ^ s) (Nat.card Nq') := by
      apply Nat.Coprime.pow_left s
      rw [hq.out.coprime_iff_not_dvd]; intro hdvd
      exact (coreOnPrimes_prime_mem {r | r ≠ q} hq.out hdvd) rfl
    have hv1 : v = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop_v.gcd_eq_one ▸
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hvqs1)
        (by simpa using orderOf_dvd_natCard (⟨v, hv⟩ : Nq'))))
    rw [hgl, hv1, mul_one]; exact hu
  rw [(Q.is_maximal' hQcand_p hQle).symm]
  exact hQcand_norm

private lemma auxiliary_tower_limit_inClassO
    (N H : Type) [CommGroup N] [Fintype N] [Group H] [Fintype H]
    (φ : H →* MulAut N) (J : Subgroup H)
    (hJn : J.Normal) (hJidx : J.index ≤ 2) (hfilt : HasClassBFiltration φ J) :
    InClassO (N ⋊[effectiveAction φ] (H ⧸ φ.ker)) := by
  classical
  rcases hfilt with ⟨m, K, hK0, hKm, hKmono, hKinv, hstep⟩
  let Hbar := H ⧸ φ.ker
  let G := N ⋊[effectiveAction φ] Hbar
  let Jbar : Subgroup Hbar := J.map (QuotientGroup.mk' φ.ker)
  have hJbarn : Jbar.Normal := Subgroup.Normal.map hJn _ (QuotientGroup.mk'_surjective φ.ker)
  have hJbar_idx : Jbar.index ≤ 2 := by
    have hle : J ≤ Jbar.comap (QuotientGroup.mk' φ.ker) := Subgroup.le_comap_map _ J
    have heq : Jbar.index = (Jbar.comap (QuotientGroup.mk' φ.ker)).index :=
      (Subgroup.index_comap_of_surjective Jbar (QuotientGroup.mk'_surjective φ.ker)).symm
    rw [heq]
    have hpos : 0 < J.index := by
      by_contra h0; have hz : J.index = 0 := by omega
      have hcm := J.card_mul_index; rw [hz, mul_zero] at hcm
      exact (Nat.card_pos (α := H)).ne' hcm.symm
    exact le_trans (Nat.le_of_dvd hpos (Subgroup.index_dvd_of_le hle)) hJidx
  -- Faithfulness of effectiveAction φ : Hbar →* MulAut N
  have heff_inj : Function.Injective (effectiveAction φ) := by
    rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective φ.ker x
    exact (QuotientGroup.eq_one_iff h).mpr hx
  -- Choose the filtration step data (Q_i, ψ_i, α_i) for each i : Fin m
  choose Q hQg hQf ψ α hψ_surj hα_inj hα_compat hBi using hstep
  -- Step 1: Every ψ i factors through Jbar because φ.ker ≤ (ψ i).ker (since α i is injective)
  have hψ_ker : ∀ (i : Fin m) (j : J), j.1 ∈ φ.ker → ψ i j = 1 := by
    intro i j hj
    apply hα_inj i
    rw [map_one]
    apply MulEquiv.ext; intro v
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective ((K i.castSucc).subgroupOf (K i.succ)) v
    have hφj : φ j.1 = 1 := hj
    have hcompat := hα_compat i j x (by rw [hφj]; exact x.2)
    change (α i (ψ i j)) (QuotientGroup.mk x) = QuotientGroup.mk x
    rw [hcompat]
    congr 1; apply Subtype.ext
    change φ j.1 x.1 = x.1
    rw [hφj]; rfl
  -- Pull any element of Jbar to J
  have hJbar_mem : ∀ y ∈ Jbar, ∃ j : J, QuotientGroup.mk' φ.ker j.1 = y := by
    rintro y ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, rfl⟩
  -- Define well-defined ψbar i : Jbar →* Q i
  let ψbar : ∀ i : Fin m, Jbar →* Q i := fun i =>
    { toFun := fun y => ψ i (Classical.choose (hJbar_mem y.1 y.2))
      map_one' := by
        have h1 := Classical.choose_spec (hJbar_mem (1 : Jbar).1 (1 : Jbar).2)
        exact hψ_ker i _ ((QuotientGroup.eq_one_iff _).mp h1)
      map_mul' := fun y₁ y₂ => by
        let j₁ := Classical.choose (hJbar_mem y₁.1 y₁.2)
        let j₂ := Classical.choose (hJbar_mem y₂.1 y₂.2)
        let j₁₂ := Classical.choose (hJbar_mem (y₁ * y₂).1 (y₁ * y₂).2)
        have h1 : QuotientGroup.mk' φ.ker j₁.1 = y₁.1 := Classical.choose_spec (hJbar_mem y₁.1 y₁.2)
        have h2 : QuotientGroup.mk' φ.ker j₂.1 = y₂.1 := Classical.choose_spec (hJbar_mem y₂.1 y₂.2)
        have h12 : QuotientGroup.mk' φ.ker j₁₂.1 = y₁.1 * y₂.1 :=
          Classical.choose_spec (hJbar_mem (y₁ * y₂).1 (y₁ * y₂).2)
        have hdiff : (j₁₂ * (j₁ * j₂)⁻¹).1 ∈ φ.ker := by
          apply (QuotientGroup.eq_one_iff _).mp
          change QuotientGroup.mk' φ.ker (j₁₂.1 * (j₁.1 * j₂.1)⁻¹) = 1
          rw [map_mul, map_inv, map_mul, h12, h1, h2, mul_inv_cancel]
        have hker := hψ_ker i (j₁₂ * (j₁ * j₂)⁻¹) hdiff
        rw [map_mul, map_inv, map_mul] at hker
        exact mul_inv_eq_one.mp hker }
  have hψbar_eq : ∀ (i : Fin m) (j : J),
      ψbar i ⟨QuotientGroup.mk' φ.ker j.1, Subgroup.mem_map_of_mem _ j.2⟩ = ψ i j := by
    intro i j
    let j' := Classical.choose (hJbar_mem (QuotientGroup.mk' φ.ker j.1) (Subgroup.mem_map_of_mem _ j.2))
    have hj' : QuotientGroup.mk' φ.ker j'.1 = QuotientGroup.mk' φ.ker j.1 :=
      Classical.choose_spec (hJbar_mem (QuotientGroup.mk' φ.ker j.1) (Subgroup.mem_map_of_mem _ j.2))
    have hdiff : (j' * j⁻¹).1 ∈ φ.ker := by
      apply (QuotientGroup.eq_one_iff _).mp
      change QuotientGroup.mk' φ.ker (j'.1 * j.1⁻¹) = 1
      rw [map_mul, map_inv, hj', mul_inv_cancel]
    have hker := hψ_ker i (j' * j⁻¹) hdiff
    rw [map_mul, map_inv] at hker
    exact mul_inv_eq_one.mp hker
  have hψbar_compat : ∀ (i : Fin m) (y : Jbar) (x : K i.succ)
      (hx : effectiveAction φ y.1 x.1 ∈ K i.succ),
      α i (ψbar i y) (QuotientGroup.mk x) = QuotientGroup.mk ⟨effectiveAction φ y.1 x.1, hx⟩ := by
    intro i y x hx
    obtain ⟨j, hj⟩ := hJbar_mem y.1 y.2
    have hy : y = ⟨QuotientGroup.mk' φ.ker j.1, Subgroup.mem_map_of_mem _ j.2⟩ := Subtype.ext hj.symm
    cases hy
    rw [hψbar_eq i j]
    exact hα_compat i j x hx
  -- Step 2: Claim 1 (every {2, 3}-element of Jbar acts trivially on every p-element of N with p ≥ 5)
  have hClaim1 : ∀ (y : Jbar) {n : ℕ}, (∀ r : ℕ, r.Prime → r ∣ n → r = 2 ∨ r = 3) →
      y ^ n = 1 → ∀ (p : ℕ), p.Prime → 5 ≤ p →
        ∀ x : N, (∃ k, x ^ (p ^ k) = 1) → effectiveAction φ y.1 x = x := by
    intro y n hn hyn p hp hp5
    obtain ⟨j, hj⟩ := hJbar_mem y.1 y.2
    have hKinv_y : ∀ i (x : N), x ∈ K i → effectiveAction φ y.1 x ∈ K i := fun i x hx => by
      rw [← hj]; exact hKinv i j x hx
    have hσn : (effectiveAction φ y.1) ^ n = 1 := by
      rw [← map_pow, show y.1 ^ n = 1 from congrArg Subtype.val hyn, map_one]
    have hcop : Nat.Coprime p n := by
      rw [hp.coprime_iff_not_dvd]; intro hdvd
      rcases hn p hp hdvd with rfl | rfl <;> omega
    refine filtration_coprime_action_trivial K hK0 hKm (effectiveAction φ y.1)
      hσn hcop ?_
    intro i x ⟨k, hxk⟩
    -- In A_i = V_i ⋊[α i] Q i ∈ ℬ, inr (ψbar i y) ∈ R_i and inl (mk x) ∈ P5_i, so they commute!
    let V_i := K i.succ ⧸ (K i.castSucc).subgroupOf (K i.succ)
    let A_i := V_i ⋊[α i] Q i
    have hR : (SemidirectProduct.inr (ψbar i y) : A_i) ∈ coreOnPrimes {2, 3} A_i := by
      refine inClassB_mem_core23_of_pow (hBi i) hn ?_
      rw [← map_pow, ← map_pow, hyn, map_one, map_one]
    have hP5 : (SemidirectProduct.inl (QuotientGroup.mk x) : A_i) ∈ coreOnPrimes {r | 5 ≤ r} A_i := by
      refine inClassB_mem_core5p_of_pow (hBi i) (n := p ^ k) (fun r hr hdvd => ?_) ?_
      · have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hdvd)
        omega
      · rw [← map_pow]
        have hx1 : (QuotientGroup.mk x : V_i) ^ (p ^ k) = 1 := by
          change (QuotientGroup.mk (x ^ (p ^ k)) : V_i) = 1
          have : x ^ (p ^ k) = 1 := Subtype.ext hxk
          rw [this, QuotientGroup.mk_one]
        rw [hx1, map_one]
    have hcomm := (hBi i).2.2.2.1 _ hR _ hP5
    have hleft := congrArg SemidirectProduct.left hcomm
    change 1 * α i (ψbar i y) (QuotientGroup.mk x) = QuotientGroup.mk x * α i 1 1 at hleft
    simp only [one_mul, map_one, mul_one] at hleft
    have hx_in : effectiveAction φ y.1 x.1 ∈ K i.succ := hKinv_y i.succ x.1 x.2
    rw [hψbar_compat i y x hx_in] at hleft
    have hq1 : (QuotientGroup.mk (x⁻¹ * ⟨effectiveAction φ y.1 x.1, hx_in⟩) : V_i) = 1 := by
      change (QuotientGroup.mk x : V_i)⁻¹ * QuotientGroup.mk ⟨effectiveAction φ y.1 x.1, hx_in⟩ = 1
      rw [hleft, inv_mul_cancel]
    exact (QuotientGroup.eq_one_iff (N := (K i.castSucc).subgroupOf (K i.succ)) _).mp hq1
  -- Step 3: Claim 2 (every q-element of Jbar with q ≥ 5 acts trivially on every p-element of N with p ≠ q)
  have hClaim2 : ∀ (y : Jbar) {q s : ℕ}, q.Prime → 5 ≤ q → y ^ (q ^ s) = 1 →
      ∀ (p : ℕ), p.Prime → p ≠ q →
        ∀ x : N, (∃ k, x ^ (p ^ k) = 1) → effectiveAction φ y.1 x = x := by
    intro y q s hq hq5 hyq p hp hpq
    obtain ⟨j, hj⟩ := hJbar_mem y.1 y.2
    have hKinv_y : ∀ i (x : N), x ∈ K i → effectiveAction φ y.1 x ∈ K i := fun i x hx => by
      rw [← hj]; exact hKinv i j x hx
    have hσn : (effectiveAction φ y.1) ^ (q ^ s) = 1 := by
      rw [← map_pow, show y.1 ^ (q ^ s) = 1 from congrArg Subtype.val hyq, map_one]
    have hcop : Nat.Coprime p (q ^ s) :=
      Nat.Coprime.pow_right s ((Nat.coprime_primes hp hq).mpr hpq)
    refine filtration_coprime_action_trivial K hK0 hKm (effectiveAction φ y.1)
      hσn hcop ?_
    intro i x ⟨k, hxk⟩
    let V_i := K i.succ ⧸ (K i.castSucc).subgroupOf (K i.succ)
    let A_i := V_i ⋊[α i] Q i
    have hP5_y : (SemidirectProduct.inr (ψbar i y) : A_i) ∈ coreOnPrimes {r | 5 ≤ r} A_i := by
      refine inClassB_mem_core5p_of_pow (hBi i) (n := q ^ s) (fun r hr hdvd => ?_) ?_
      · have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hdvd)
        omega
      · rw [← map_pow, ← map_pow, hyq, map_one, map_one]
    have hcomm : (SemidirectProduct.inr (ψbar i y) : A_i) * SemidirectProduct.inl (QuotientGroup.mk x) =
        SemidirectProduct.inl (QuotientGroup.mk x) * SemidirectProduct.inr (ψbar i y) := by
      have hx_pow : (SemidirectProduct.inl (QuotientGroup.mk x) : A_i) ^ (p ^ k) = 1 := by
        rw [← map_pow]
        have hx1 : (QuotientGroup.mk x : V_i) ^ (p ^ k) = 1 := by
          change (QuotientGroup.mk (x ^ (p ^ k)) : V_i) = 1
          have : x ^ (p ^ k) = 1 := Subtype.ext hxk
          rw [this, QuotientGroup.mk_one]
        rw [hx1, map_one]
      by_cases hp5 : 5 ≤ p
      · have hP5_x : (SemidirectProduct.inl (QuotientGroup.mk x) : A_i) ∈ coreOnPrimes {r | 5 ≤ r} A_i :=
          inClassB_mem_core5p_of_pow (hBi i) (fun r hr hdvd => by
            have := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hdvd); omega) hx_pow
        have hnil : Group.IsNilpotent (coreOnPrimes {r | 5 ≤ r} A_i) := (hBi i).2.1
        let y5 : coreOnPrimes {r | 5 ≤ r} A_i := ⟨_, hP5_y⟩
        let x5 : coreOnPrimes {r | 5 ≤ r} A_i := ⟨_, hP5_x⟩
        have hy_ord : orderOf y5 ∣ q ^ s := orderOf_dvd_of_pow_eq_one (Subtype.ext (by
          change (SemidirectProduct.inr (ψbar i y) : A_i) ^ (q ^ s) = 1
          rw [← map_pow, ← map_pow, hyq, map_one, map_one]))
        have hx_ord : orderOf x5 ∣ p ^ k := orderOf_dvd_of_pow_eq_one (Subtype.ext hx_pow)
        have hcop_ord : Nat.Coprime (orderOf y5) (orderOf x5) :=
          Nat.Coprime.coprime_dvd_left hy_ord (Nat.Coprime.coprime_dvd_right hx_ord
            (Nat.Coprime.pow s k ((Nat.coprime_primes hq hp).mpr hpq.symm)))
        exact congrArg Subtype.val (isNilpotent_commute_of_coprime_order hcop_ord)
      · have hp23 : p = 2 ∨ p = 3 := by
          have h2 : 2 ≤ p := hp.two_le
          have hne4 : p ≠ 4 := fun h4 => by rw [h4] at hp; exact absurd hp (by decide)
          omega
        have hR_x : (SemidirectProduct.inl (QuotientGroup.mk x) : A_i) ∈ coreOnPrimes {2, 3} A_i :=
          inClassB_mem_core23_of_pow (hBi i) (fun r hr hdvd => by
            have := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hdvd); rwa [this]) hx_pow
        exact ((hBi i).2.2.2.1 _ hR_x _ hP5_y).symm
    have hleft := congrArg SemidirectProduct.left hcomm
    change 1 * α i (ψbar i y) (QuotientGroup.mk x) = QuotientGroup.mk x * α i 1 1 at hleft
    simp only [one_mul, map_one, mul_one] at hleft
    have hx_in : effectiveAction φ y.1 x.1 ∈ K i.succ := hKinv_y i.succ x.1 x.2
    rw [hψbar_compat i y x hx_in] at hleft
    have hq1 : (QuotientGroup.mk (x⁻¹ * ⟨effectiveAction φ y.1 x.1, hx_in⟩) : V_i) = 1 := by
      change (QuotientGroup.mk x : V_i)⁻¹ * QuotientGroup.mk ⟨effectiveAction φ y.1 x.1, hx_in⟩ = 1
      rw [hleft, inv_mul_cancel]
    exact (QuotientGroup.eq_one_iff (N := (K i.castSucc).subgroupOf (K i.succ)) _).mp hq1
  -- Step 4: Split N = N23 × N5p and Jbar = J23 × P5H (using prime-power components of N!)
  let N23 : Subgroup N := coreOnPrimes {2, 3} N
  let N5p : Subgroup N := coreOnPrimes {p | 5 ≤ p} N
  have hN_sup : N23 ⊔ N5p = ⊤ := by
    have hidx1 : (N23 ⊔ N5p).index = 1 := by
      by_contra hne
      obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
      have : Fact p.Prime := ⟨hp⟩
      let Sp : Sylow p N := Classical.arbitrary _
      have hSpn : (Sp : Subgroup N).Normal := inferInstance
      have hle : (Sp : Subgroup N) ≤ N23 ⊔ N5p := by
        by_cases hp5 : 5 ≤ p
        · exact le_trans (le_coreOnPrimes {r | 5 ≤ r} hSpn fun q hq hqd => by
            have := (isPGroup_iff_prime_dvd hp).mp Sp.isPGroup' q hq hqd; change 5 ≤ q; omega) le_sup_right
        · have hp23 : p = 2 ∨ p = 3 := by
            have h2 := hp.two_le; have hne4 : p ≠ 4 := fun h => by rw [h] at hp; exact absurd hp (by decide)
            omega
          exact le_trans (le_coreOnPrimes {2, 3} hSpn fun q hq hqd => by
            have := (isPGroup_iff_prime_dvd hp).mp Sp.isPGroup' q hq hqd; simpa [this] using hp23) le_sup_left
      exact Sp.not_dvd_index (dvd_trans hdvd (Subgroup.index_dvd_of_le hle))
    exact Subgroup.eq_top_of_card_eq _ (by have := (N23 ⊔ N5p).card_mul_index; rw [hidx1, mul_one] at this; exact this)
  have hN_cop : Nat.Coprime (Nat.card N23) (Nat.card N5p) :=
    coreOnPrimes_coprime_of_disjoint (Set.disjoint_left.mpr fun p hp1 hp2 => by
      rcases hp1 with rfl | rfl <;> change 5 ≤ _ at hp2 <;> omega)
  have hN_inv : ∀ (Pset : Set ℕ) (h : Hbar) (x : N), x ∈ coreOnPrimes Pset N →
      effectiveAction φ h x ∈ coreOnPrimes Pset N := by
    intro Pset h x hx
    have hchar : (coreOnPrimes Pset N).Characteristic := by
      refine Subgroup.characteristic_iff_comap_le.mpr fun e => ?_
      refine le_coreOnPrimes Pset inferInstance fun p hp hdvd => ?_
      have eSub : ((coreOnPrimes Pset N).comap e.toMonoidHom) ≃* coreOnPrimes Pset N :=
        { toFun := fun z => ⟨e z.1, z.2⟩
          invFun := fun z => ⟨e.symm z.1, by simp [z.2]⟩
          left_inv := fun z => by ext; simp
          right_inv := fun z => by ext; simp
          map_mul' := fun a b => by ext; exact map_mul e a.1 b.1 }
      rw [Nat.card_congr eSub.toEquiv] at hdvd
      exact coreOnPrimes_prime_mem Pset hp hdvd
    have hfix := hchar.fixed (effectiveAction φ h⁻¹)
    rw [← hfix]; change effectiveAction φ h⁻¹ (effectiveAction φ h x) ∈ coreOnPrimes Pset N
    rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; exact hx
  -- Helper: any element of N decomposes into products of prime-power elements (in coreOnPrimes {p} N)
  have hact_eq_of_prime_pows : ∀ (h : Hbar),
      (∀ (p : ℕ), p.Prime → ∀ x : N, (∃ k, x ^ (p ^ k) = 1) → effectiveAction φ h x = x) →
      h = 1 := by
    intro h hall
    apply heff_inj; rw [map_one]; apply MulEquiv.ext
    let Fix : Subgroup N :=
      { carrier := {x : N | effectiveAction φ h x = x}
        mul_mem' := fun {a b} ha hb => by change effectiveAction φ h (a * b) = a * b; rw [map_mul, ha, hb]
        one_mem' := map_one _
        inv_mem' := fun {a} ha => by change effectiveAction φ h a⁻¹ = a⁻¹; rw [map_inv, ha] }
    have hFix_top : Fix = ⊤ := by
      have hidx1 : Fix.index = 1 := by
        by_contra hne
        obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
        have : Fact p.Prime := ⟨hp⟩
        let Sp : Sylow p N := Classical.arbitrary _
        have hle : (Sp : Subgroup N) ≤ Fix := fun x hx => by
          obtain ⟨k, hk⟩ := Sp.isPGroup' ⟨x, hx⟩
          exact hall p hp x ⟨k, congrArg Subtype.val hk⟩
        exact Sp.not_dvd_index (dvd_trans hdvd (Subgroup.index_dvd_of_le hle))
      exact Subgroup.eq_top_of_card_eq _ (by have := Fix.card_mul_index; rw [hidx1, mul_one] at this; exact this)
    intro x
    exact (hFix_top.symm ▸ trivial : x ∈ Fix)
  -- Define J23 := {y ∈ Jbar | ∀ x ∈ N5p, effectiveAction φ y x = x}
  let J23 : Subgroup Hbar :=
    { carrier := {y : Hbar | y ∈ Jbar ∧ ∀ x ∈ N5p, effectiveAction φ y x = x}
      mul_mem' := fun {a b} ⟨haJ, ha⟩ ⟨hbJ, hb⟩ =>
        ⟨Jbar.mul_mem haJ hbJ, fun x hx => by
          rw [map_mul, MulAut.mul_apply, hb x hx, ha x hx]⟩
      one_mem' := ⟨Jbar.one_mem, fun _ _ => by simp⟩
      inv_mem' := fun {a} ⟨haJ, ha⟩ =>
        ⟨Jbar.inv_mem haJ, fun x hx => by
          have h1 := ha x hx
          have := congrArg (effectiveAction φ a⁻¹) h1
          rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one] at this
          exact this.symm⟩ }
  have hJ23n : J23.Normal := by
    constructor
    rintro y ⟨hyJ, hy⟩ h
    refine ⟨hJbarn.conj_mem y hyJ h, fun x hx => ?_⟩
    have hx' : effectiveAction φ h⁻¹ x ∈ N5p := hN_inv {p | 5 ≤ p} h⁻¹ x hx
    rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, hy _ hx',
      ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have hJ23_small : IsSmallGroup J23 := by
    intro q hq hdvd
    by_contra hnot23
    have hq5 : 5 ≤ q := by
      have h2 := hq.two_le; have hne4 : q ≠ 4 := fun h => by rw [h] at hq; exact absurd hq (by decide)
      push Not at hnot23; omega
    have : Fact q.Prime := ⟨hq⟩
    have : Fintype J23 := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card] at hdvd
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card q hdvd
    have hyq : (⟨y.1, y.2.1⟩ : Jbar) ^ (q ^ 1) = 1 := Subtype.ext (by
      rw [pow_one, ← hy]; exact congrArg (fun z : J23 => z.1) (pow_orderOf_eq_one y))
    have hy1 : y.1 = 1 := by
      apply hact_eq_of_prime_pows y.1
      intro p hp x ⟨k, hxk⟩
      by_cases hp5 : 5 ≤ p
      · -- x ∈ N5p!
        have hxN5p : x ∈ N5p := by
          have hzp : Subgroup.zpowers x ≤ N5p := by
            refine le_coreOnPrimes {r | 5 ≤ r} inferInstance fun r hr hrd => ?_
            rw [Nat.card_zpowers] at hrd
            have h1 : r ∣ p ^ k := dvd_trans hrd (orderOf_dvd_of_pow_eq_one hxk)
            have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h1)
            change 5 ≤ r; omega
          exact hzp (Subgroup.mem_zpowers x)
        exact y.2.2 x hxN5p
      · have hpq : p ≠ q := by omega
        exact hClaim2 ⟨y.1, y.2.1⟩ hq hq5 hyq p hp hpq x ⟨k, hxk⟩
    have : y = 1 := Subtype.ext hy1
    rw [this, orderOf_one] at hy
    exact hq.ne_one hy.symm
  -- For each prime q ≥ 5, define P_q(Jbar) := {y ∈ Jbar | ∀ p, p.Prime → p ≠ q → ∀ x ∈ coreOnPrimes {p} N, effectiveAction φ y x = x}
  let P5H : Subgroup Hbar :=
    { carrier := {y : Hbar | y ∈ Jbar ∧ ∀ x ∈ N23, effectiveAction φ y x = x}
      mul_mem' := fun {a b} ⟨haJ, ha⟩ ⟨hbJ, hb⟩ =>
        ⟨Jbar.mul_mem haJ hbJ, fun x hx => by rw [map_mul, MulAut.mul_apply, hb x hx, ha x hx]⟩
      one_mem' := ⟨Jbar.one_mem, fun _ _ => by simp⟩
      inv_mem' := fun {a} ⟨haJ, ha⟩ =>
        ⟨Jbar.inv_mem haJ, fun x hx => by
          have := congrArg (effectiveAction φ a⁻¹) (ha x hx)
          rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one] at this
          exact this.symm⟩ }
  have hP5Hn : P5H.Normal := by
    constructor
    rintro y ⟨hyJ, hy⟩ h
    refine ⟨hJbarn.conj_mem y hyJ h, fun x hx => ?_⟩
    have hx' : effectiveAction φ h⁻¹ x ∈ N23 := hN_inv {2, 3} h⁻¹ x hx
    rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, hy _ hx',
      ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have hP5H_ge5 : ∀ p : ℕ, p.Prime → p ∣ Nat.card P5H → 5 ≤ p := by
    intro q hq hdvd
    by_contra hlt5
    have hq23 : q = 2 ∨ q = 3 := by
      have h2 := hq.two_le; have hne4 : q ≠ 4 := fun h => by rw [h] at hq; exact absurd hq (by decide)
      omega
    have : Fact q.Prime := ⟨hq⟩
    have : Fintype P5H := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card] at hdvd
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card q hdvd
    have hyq : (⟨y.1, y.2.1⟩ : Jbar) ^ q = 1 := Subtype.ext (by
      rw [← hy]; exact congrArg (fun z : P5H => z.1) (pow_orderOf_eq_one y))
    have hy1 : y.1 = 1 := by
      apply hact_eq_of_prime_pows y.1
      intro p hp x ⟨k, hxk⟩
      by_cases hp5 : 5 ≤ p
      · exact hClaim1 ⟨y.1, y.2.1⟩ (fun r hr hrd => by
          have := (Nat.prime_dvd_prime_iff_eq hr hq).mp hrd; rwa [this]) hyq p hp hp5 x ⟨k, hxk⟩
      · have hp23 : p = 2 ∨ p = 3 := by
          have h2 := hp.two_le; have hne4 : p ≠ 4 := fun h => by rw [h] at hp; exact absurd hp (by decide)
          omega
        have hxN23 : x ∈ N23 := by
          have hzp : Subgroup.zpowers x ≤ N23 := by
            refine le_coreOnPrimes {2, 3} inferInstance fun r hr hrd => ?_
            rw [Nat.card_zpowers] at hrd
            have h1 : r ∣ p ^ k := dvd_trans hrd (orderOf_dvd_of_pow_eq_one hxk)
            have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h1)
            simpa [hrp] using hp23
          exact hzp (Subgroup.mem_zpowers x)
        exact y.2.2 x hxN23
    have : y = 1 := Subtype.ext hy1
    rw [this, orderOf_one] at hy
    exact hq.ne_one hy.symm
  have hJbar_sup : J23 ⊔ P5H = Jbar := by
    apply le_antisymm (sup_le (fun _ h => h.1) (fun _ h => h.1))
    -- Show every Sylow p-subgroup of Jbar lies in J23 (if p ∈ {2,3}) or P5H (if p ≥ 5)
    let M : Subgroup Jbar := (J23 ⊔ P5H).subgroupOf Jbar
    have hMtop : M = ⊤ := by
      have hidx1 : M.index = 1 := by
        by_contra hne
        obtain ⟨q, hq, hdvd⟩ := Nat.exists_prime_and_dvd hne
        have : Fact q.Prime := ⟨hq⟩
        let Sq : Sylow q Jbar := Classical.arbitrary _
        have hle : (Sq : Subgroup Jbar) ≤ M := by
          intro y hy
          obtain ⟨s, hs⟩ := Sq.isPGroup' ⟨y, hy⟩
          have hys : y ^ (q ^ s) = 1 := congrArg Subtype.val hs
          by_cases hq5 : 5 ≤ q
          · refine Subgroup.mem_sup_right ⟨y.2, fun x hx => ?_⟩
            -- x ∈ N23: decompose x into 2-part and 3-part (or prime powers)
            let N23_fix : Subgroup N23 :=
              { carrier := {z : N23 | effectiveAction φ y.1 z.1 = z.1}
                mul_mem' := fun {a b} ha hb => by change effectiveAction φ y.1 (a.1 * b.1) = a.1 * b.1; rw [map_mul, ha, hb]
                one_mem' := map_one _
                inv_mem' := fun {a} ha => by change effectiveAction φ y.1 a.1⁻¹ = a.1⁻¹; rw [map_inv, ha] }
            have htop : N23_fix = ⊤ := by
              have hidx' : N23_fix.index = 1 := by
                by_contra hne'
                obtain ⟨p, hp, hdvd'⟩ := Nat.exists_prime_and_dvd hne'
                have : Fact p.Prime := ⟨hp⟩
                have hp23 : p = 2 ∨ p = 3 := by
                  simpa using coreOnPrimes_prime_mem {2, 3} hp (dvd_trans hdvd' (Subgroup.index_dvd_card _))
                let Sp : Sylow p N23 := Classical.arbitrary _
                have hle' : (Sp : Subgroup N23) ≤ N23_fix := fun z hz => by
                  obtain ⟨k, hk⟩ := Sp.isPGroup' ⟨z, hz⟩
                  exact hClaim2 y hq hq5 hys p hp (by rcases hp23 with rfl | rfl <;> omega)
                    z.1 ⟨k, congrArg (fun u : N23 => u.1) (congrArg Subtype.val hk)⟩
                exact Sp.not_dvd_index (dvd_trans hdvd' (Subgroup.index_dvd_of_le hle'))
              exact Subgroup.eq_top_of_card_eq _ (by have := N23_fix.card_mul_index; rw [hidx', mul_one] at this; exact this)
            exact (htop.symm ▸ trivial : (⟨x, hx⟩ : N23) ∈ N23_fix)
          · have hq23 : q = 2 ∨ q = 3 := by
              have h2 := hq.two_le; have hne4 : q ≠ 4 := fun h => by rw [h] at hq; exact absurd hq (by decide)
              omega
            refine Subgroup.mem_sup_left ⟨y.2, fun x hx => ?_⟩
            let N5p_fix : Subgroup N5p :=
              { carrier := {z : N5p | effectiveAction φ y.1 z.1 = z.1}
                mul_mem' := fun {a b} ha hb => by change effectiveAction φ y.1 (a.1 * b.1) = a.1 * b.1; rw [map_mul, ha, hb]
                one_mem' := map_one _
                inv_mem' := fun {a} ha => by change effectiveAction φ y.1 a.1⁻¹ = a.1⁻¹; rw [map_inv, ha] }
            have htop : N5p_fix = ⊤ := by
              have hidx' : N5p_fix.index = 1 := by
                by_contra hne'
                obtain ⟨p, hp, hdvd'⟩ := Nat.exists_prime_and_dvd hne'
                have : Fact p.Prime := ⟨hp⟩
                have hp5 : 5 ≤ p := coreOnPrimes_prime_mem {r | 5 ≤ r} hp
                  (dvd_trans hdvd' (Subgroup.index_dvd_card _))
                let Sp : Sylow p N5p := Classical.arbitrary _
                have hle' : (Sp : Subgroup N5p) ≤ N5p_fix := fun z hz => by
                  obtain ⟨k, hk⟩ := Sp.isPGroup' ⟨z, hz⟩
                  exact hClaim1 y (fun r hr hrd => by
                    have := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hrd)
                    rwa [this]) hys p hp hp5
                    z.1 ⟨k, congrArg (fun u : N5p => u.1) (congrArg Subtype.val hk)⟩
                exact Sp.not_dvd_index (dvd_trans hdvd' (Subgroup.index_dvd_of_le hle'))
              exact Subgroup.eq_top_of_card_eq _ (by have := N5p_fix.card_mul_index; rw [hidx', mul_one] at this; exact this)
            exact (htop.symm ▸ trivial : (⟨x, hx⟩ : N5p) ∈ N5p_fix)
        exact Sq.not_dvd_index (dvd_trans hdvd (Subgroup.index_dvd_of_le hle))
      exact Subgroup.eq_top_of_card_eq _ (by have := M.card_mul_index; rw [hidx1, mul_one] at this; exact this)
    intro y hy
    exact (hMtop.symm ▸ trivial : (⟨y, hy⟩ : Jbar) ∈ M)
  have hJ23_P5H_comm : ∀ a ∈ J23, ∀ b ∈ P5H, a * b = b * a := by
    have hcop : Nat.Coprime (Nat.card J23) (Nat.card P5H) := by
      by_contra hnc
      obtain ⟨p, hp, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
      have hge5 : 5 ≤ p := hP5H_ge5 p hp h2
      rcases hJ23_small p hp h1 with rfl | rfl <;> omega
    exact commute_of_normal_inf_bot (inf_eq_bot_of_coprime_card hcop)
  -- Step 5: Build P5G = N5p ⋊ P5H ≤ G, show it is normal, nilpotent, and equals coreOnPrimes {p | 5 ≤ p} G!
  let P5G : Subgroup G :=
    { carrier := {g : G | g.left ∈ N5p ∧ g.right ∈ P5H}
      mul_mem' := fun {a b} ⟨haL, haR⟩ ⟨hbL, hbR⟩ =>
        ⟨N5p.mul_mem haL (hN_inv {p | 5 ≤ p} a.right b.left hbL), P5H.mul_mem haR hbR⟩
      one_mem' := ⟨N5p.one_mem, P5H.one_mem⟩
      inv_mem' := fun {a} ⟨haL, haR⟩ =>
        ⟨hN_inv {p | 5 ≤ p} a.right⁻¹ a.left⁻¹ (N5p.inv_mem haL), P5H.inv_mem haR⟩ }
  have hP5Gn : P5G.Normal := by
    constructor
    rintro g ⟨hgL, hgR⟩ x
    -- x * g * x⁻¹: right component is x.right * g.right * x.right⁻¹ ∈ P5H (since P5H ⊴ Hbar)
    have hR : (x * g * x⁻¹).right ∈ P5H := hP5Hn.conj_mem g.right hgR x.right
    -- left component: split x.left = n23 * n5 with n23 ∈ N23, n5 ∈ N5p; since g.right ∈ P5H fixes N23, n23 cancels!
    have hL : (x * g * x⁻¹).left ∈ N5p := by
      have hdecomp : ∃ n23 ∈ N23, ∃ n5 ∈ N5p, x.left = n23 * n5 := by
        have hmem : x.left ∈ N23 ⊔ N5p := hN_sup.symm ▸ trivial
        rw [Subgroup.sup_eq_closure] at hmem
        refine Subgroup.closure_induction ?_ ⟨1, N23.one_mem, 1, N5p.one_mem, by simp⟩ ?_ ?_ hmem
        · rintro u (hu23 | hu5)
          · exact ⟨u, hu23, 1, N5p.one_mem, by simp⟩
          · exact ⟨1, N23.one_mem, u, hu5, by simp⟩
        · rintro _ _ _ _ ⟨a1, ha1, b1, hb1, rfl⟩ ⟨a2, ha2, b2, hb2, rfl⟩
          exact ⟨a1 * a2, N23.mul_mem ha1 ha2, b1 * b2, N5p.mul_mem hb1 hb2, by ac_rfl⟩
        · rintro _ _ ⟨a, ha, b, hb, rfl⟩
          exact ⟨a⁻¹, N23.inv_mem ha, b⁻¹, N5p.inv_mem hb, by rw [mul_inv_rev, mul_comm]⟩
      obtain ⟨n23, hn23, n5, hn5, hxl⟩ := hdecomp
      have hleft_eq : (x * g * x⁻¹).left =
          x.left * effectiveAction φ x.right g.left *
            effectiveAction φ (x.right * g.right * x.right⁻¹) x.left⁻¹ := by
        change (x.left * effectiveAction φ x.right g.left) *
            effectiveAction φ (x.right * g.right) (effectiveAction φ x.right⁻¹ x.left⁻¹) = _
        rw [← MulAut.mul_apply, ← map_mul, mul_assoc]
      have hR' : x.right * g.right * x.right⁻¹ ∈ P5H := hR
      rw [hleft_eq, hxl, mul_inv_rev, map_mul, hR'.2 n23⁻¹ (N23.inv_mem hn23)]
      have hcancel : n23 * n5 * effectiveAction φ x.right g.left *
          (effectiveAction φ (x.right * g.right * x.right⁻¹) n5⁻¹ * n23⁻¹) =
          n5 * effectiveAction φ x.right g.left *
            effectiveAction φ (x.right * g.right * x.right⁻¹) n5⁻¹ := by
        -- N is CommGroup!
        rw [mul_comm (effectiveAction φ (x.right * g.right * x.right⁻¹) n5⁻¹) n23⁻¹]
        calc n23 * n5 * effectiveAction φ x.right g.left *
              (n23⁻¹ * effectiveAction φ (x.right * g.right * x.right⁻¹) n5⁻¹)
            = (n23 * n23⁻¹) * (n5 * effectiveAction φ x.right g.left *
              effectiveAction φ (x.right * g.right * x.right⁻¹) n5⁻¹) := by
                ac_rfl
          _ = n5 * effectiveAction φ x.right g.left *
              effectiveAction φ (x.right * g.right * x.right⁻¹) n5⁻¹ := by rw [mul_inv_cancel, one_mul]
      rw [hcancel]
      exact N5p.mul_mem (N5p.mul_mem hn5 (hN_inv {p | 5 ≤ p} x.right g.left hgL))
        (hN_inv {p | 5 ≤ p} (x.right * g.right * x.right⁻¹) n5⁻¹ (N5p.inv_mem hn5))
    exact ⟨hL, hR⟩
  have hP5G_card : Nat.card P5G = Nat.card N5p * Nat.card P5H := by
    let e : P5G ≃ N5p × P5H :=
      { toFun := fun g => (⟨g.1.left, g.2.1⟩, ⟨g.1.right, g.2.2⟩)
        invFun := fun p => ⟨⟨p.1.1, p.2.1⟩, p.1.2, p.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_prod]
  have hP5G_ge5 : ∀ p : ℕ, p.Prime → p ∣ Nat.card P5G → 5 ≤ p := by
    intro p hp hdvd
    rw [hP5G_card] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact coreOnPrimes_prime_mem {r | 5 ≤ r} hp h1
    · exact hP5H_ge5 p hp h2
  -- Show P5G is nilpotent: every Sylow q-subgroup of P5G is normal (since q ≥ 5, its elements act trivially on N_p for p ≠ q and commute with all p-elements!)
  have hP5G_nil : Group.IsNilpotent P5G := by
    refine semidirect_sub_nilpotent_of_coprime_action (effectiveAction φ) heff_inj
      N5p (hN_inv {p | 5 ≤ p}) P5H ?_
    intro y q s p hq hp hpq hyq x hx
    by_cases hq5 : 5 ≤ q
    · exact hClaim2 ⟨y.1, y.2.1⟩ hq hq5 (Subtype.ext (congrArg (fun z : P5H => z.1) hyq)) p hp hpq x hx
    · have hy1 : y = 1 := by
        have hord : orderOf y ∣ q ^ s := orderOf_dvd_of_pow_eq_one hyq
        obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hq).mp hord
        cases j with
        | zero => exact orderOf_eq_one_iff.mp (by simpa using hj)
        | succ j =>
          exfalso
          have hqdvd : q ∣ Nat.card P5H :=
            dvd_trans (hj ▸ dvd_pow_self q (Nat.succ_ne_zero j)) (orderOf_dvd_natCard y)
          exact hq5 (hP5H_ge5 q hq hqdvd)
      rw [hy1]; simp
  -- Step 6: Build B₀_H ≤ Hbar (small) and B₀ = N23 ⋊ B₀_H ≤ G, and prove coreOnPrimes {p | 5 ≤ p} G = P5G!
  have hB0H : ∃ B₀H : Subgroup Hbar, IsSmallGroup B₀H ∧ P5H ⊔ B₀H = ⊤ ∧
      J23 ≤ B₀H ∧ (∀ b ∈ B₀H, b ^ 2 ∈ J23) := by
    by_cases hJtop : Jbar = ⊤
    · exact ⟨J23, hJ23_small, by rw [sup_comm, hJbar_sup, hJtop], le_rfl,
        fun b hb => J23.pow_mem hb 2⟩
    · have hJidx2 : Jbar.index = 2 := by
        have hpos : 0 < Jbar.index := by
          by_contra h0; have hz : Jbar.index = 0 := by omega
          have := Jbar.card_mul_index; rw [hz, mul_zero] at this
          exact (Nat.card_pos (α := Hbar)).ne' this.symm
        have hne1 : Jbar.index ≠ 1 := fun h1 => hJtop (Subgroup.eq_top_of_card_eq _
          (by have := Jbar.card_mul_index; rw [h1, mul_one] at this; exact this))
        omega
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let S2 : Sylow 2 Hbar := Classical.arbitrary _
      have hS2_not_le : ¬ ((S2 : Subgroup Hbar) ≤ Jbar) := by
        intro hle
        rcases Subgroup.card_dvd_of_le hle with ⟨k, hk⟩
        have hJmul : Nat.card Jbar * 2 = Nat.card Hbar := by rw [← hJidx2, Jbar.card_mul_index]
        have hmul : Nat.card (S2 : Subgroup Hbar) * (k * 2) =
            Nat.card (S2 : Subgroup Hbar) * (S2 : Subgroup Hbar).index := by
          rw [← mul_assoc, ← hk, hJmul, (S2 : Subgroup Hbar).card_mul_index]
        have hidx : (S2 : Subgroup Hbar).index = k * 2 :=
          (Nat.eq_of_mul_eq_mul_left Nat.card_pos hmul).symm
        exact S2.not_dvd_index (hidx ▸ dvd_mul_left 2 k)
      obtain ⟨t, htS2, htJ⟩ : ∃ t : Hbar, t ∈ (S2 : Subgroup Hbar) ∧ t ∉ Jbar := by
        by_contra h; push Not at h; exact hS2_not_le h
      have ht2_Jbar : t ^ 2 ∈ Jbar := by
        have hq : (QuotientGroup.mk' Jbar t) ^ 2 = 1 := by
          have : Nat.card (Hbar ⧸ Jbar) = 2 := hJidx2
          rw [← this]; exact pow_natCard_eq_one _
        rw [← map_pow] at hq
        exact (QuotientGroup.eq_one_iff (t ^ 2)).mp hq
      have ht2_J23 : t ^ 2 ∈ J23 := by
        obtain ⟨k, hk⟩ := S2.isPGroup' ⟨t, htS2⟩
        have ht2_pow : (⟨t ^ 2, ht2_Jbar⟩ : Jbar) ^ (2 ^ k) = 1 := Subtype.ext (by
          change (t ^ 2) ^ (2 ^ k) = 1
          have htk : t ^ (2 ^ k) = 1 := congrArg (fun z : S2 => z.1) hk
          rw [← pow_mul, mul_comm, pow_mul, htk, one_pow])
        refine ⟨ht2_Jbar, fun x hx => ?_⟩
        let N5p_fix : Subgroup N5p :=
          { carrier := {z : N5p | effectiveAction φ (t ^ 2) z.1 = z.1}
            mul_mem' := fun {a b} ha hb => by change effectiveAction φ _ (a.1 * b.1) = a.1 * b.1; rw [map_mul, ha, hb]
            one_mem' := map_one _
            inv_mem' := fun {a} ha => by change effectiveAction φ _ a.1⁻¹ = a.1⁻¹; rw [map_inv, ha] }
        have htop : N5p_fix = ⊤ := by
          have hidx' : N5p_fix.index = 1 := by
            by_contra hne'
            obtain ⟨p, hp, hdvd'⟩ := Nat.exists_prime_and_dvd hne'
            have : Fact p.Prime := ⟨hp⟩
            have hp5 : 5 ≤ p := coreOnPrimes_prime_mem {r | 5 ≤ r} hp
              (dvd_trans hdvd' (Subgroup.index_dvd_card _))
            let Sp : Sylow p N5p := Classical.arbitrary _
            have hle' : (Sp : Subgroup N5p) ≤ N5p_fix := fun z hz => by
              obtain ⟨j, hj⟩ := Sp.isPGroup' ⟨z, hz⟩
              exact hClaim1 ⟨t ^ 2, ht2_Jbar⟩ (fun r hr hrd => by
                left; exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hrd))
                ht2_pow p hp hp5 z.1 ⟨j, congrArg (fun w : N5p => w.1) (congrArg Subtype.val hj)⟩
            exact Sp.not_dvd_index (dvd_trans hdvd' (Subgroup.index_dvd_of_le hle'))
          exact Subgroup.eq_top_of_card_eq _ (by have := N5p_fix.card_mul_index; rw [hidx', mul_one] at this; exact this)
        exact (htop.symm ▸ trivial : (⟨x, hx⟩ : N5p) ∈ N5p_fix)
      let B₀H : Subgroup Hbar := J23 ⊔ Subgroup.zpowers t
      have hB0H_sq : ∀ b ∈ B₀H, b ^ 2 ∈ J23 := by
        intro b hb
        -- Every element of B₀H / J23 is a power of t mod J23, and t ^ 2 ∈ J23!
        let qt : B₀H ⧸ J23.subgroupOf B₀H := QuotientGroup.mk' (J23.subgroupOf B₀H) ⟨t, Subgroup.mem_sup_right (Subgroup.mem_zpowers t)⟩
        have hqt2 : qt ^ 2 = 1 := (QuotientGroup.eq_one_iff (N := J23.subgroupOf B₀H) _).mpr ht2_J23
        have hgen : ∀ y : B₀H, (QuotientGroup.mk' (J23.subgroupOf B₀H) y) ^ 2 = 1 := by
          intro y
          have hy : y.1 ∈ J23 ⊔ Subgroup.zpowers t := y.2
          rw [Subgroup.sup_eq_closure] at hy
          have hmem : ∀ z : Hbar, (hz : z ∈ J23 ⊔ Subgroup.zpowers t) →
              QuotientGroup.mk' (J23.subgroupOf B₀H) ⟨z, hz⟩ = 1 ∨
              QuotientGroup.mk' (J23.subgroupOf B₀H) ⟨z, hz⟩ = qt := by
            intro z hz
            rw [Subgroup.sup_eq_closure] at hz
            refine Subgroup.closure_induction
              (p := fun z hz =>
                QuotientGroup.mk' (J23.subgroupOf B₀H) ⟨z, by change z ∈ J23 ⊔ Subgroup.zpowers t; rwa [Subgroup.sup_eq_closure]⟩ = 1 ∨
                QuotientGroup.mk' (J23.subgroupOf B₀H) ⟨z, by change z ∈ J23 ⊔ Subgroup.zpowers t; rwa [Subgroup.sup_eq_closure]⟩ = qt)
              ?_ (Or.inl rfl) ?_ ?_ hz
            · rintro u (huJ | ⟨k, rfl⟩)
              · left; exact (QuotientGroup.eq_one_iff (N := J23.subgroupOf B₀H) _).mpr huJ
              · have hzk : (QuotientGroup.mk' (J23.subgroupOf B₀H)
                    ⟨t ^ k, Subgroup.mem_sup_right ⟨k, rfl⟩⟩) = qt ^ k := by
                  change QuotientGroup.mk (⟨t, Subgroup.mem_sup_right (Subgroup.mem_zpowers t)⟩ ^ k : B₀H) = _
                  rw [QuotientGroup.mk_zpow]; rfl
                rw [hzk]
                have hmod : qt ^ k = qt ^ (k % 2) := by
                  have hdiv : (2 : ℤ) * (k / 2) + k % 2 = k := Int.mul_ediv_add_emod k 2
                  conv_lhs => rw [← hdiv, zpow_add, zpow_mul, show qt ^ (2 : ℤ) = 1 from by simpa using hqt2, one_zpow, one_mul]
                rw [hmod]
                have hcases : k % 2 = 0 ∨ k % 2 = 1 := by omega
                rcases hcases with h0 | h1
                · left; rw [h0, zpow_zero]
                · right; rw [h1, zpow_one]
            · rintro u v huM hvM (hu | hu) (hv | hv)
              · left
                rw [show (⟨u * v, _⟩ : B₀H) = ⟨u, by change u ∈ J23 ⊔ Subgroup.zpowers t; rwa [Subgroup.sup_eq_closure]⟩ *
                    ⟨v, by change v ∈ J23 ⊔ Subgroup.zpowers t; rwa [Subgroup.sup_eq_closure]⟩ from rfl,
                  map_mul, hu, hv, one_mul]
              · right
                rw [show (⟨u * v, _⟩ : B₀H) = ⟨u, by change u ∈ J23 ⊔ Subgroup.zpowers t; rwa [Subgroup.sup_eq_closure]⟩ *
                    ⟨v, by change v ∈ J23 ⊔ Subgroup.zpowers t; rwa [Subgroup.sup_eq_closure]⟩ from rfl,
                  map_mul, hu, hv, one_mul]
              · right
                rw [show (⟨u * v, _⟩ : B₀H) = ⟨u, by change u ∈ J23 ⊔ Subgroup.zpowers t; rwa [Subgroup.sup_eq_closure]⟩ *
                    ⟨v, by change v ∈ J23 ⊔ Subgroup.zpowers t; rwa [Subgroup.sup_eq_closure]⟩ from rfl,
                  map_mul, hu, hv, mul_one]
              · left
                rw [show (⟨u * v, _⟩ : B₀H) = ⟨u, by change u ∈ J23 ⊔ Subgroup.zpowers t; rwa [Subgroup.sup_eq_closure]⟩ *
                    ⟨v, by change v ∈ J23 ⊔ Subgroup.zpowers t; rwa [Subgroup.sup_eq_closure]⟩ from rfl,
                  map_mul, hu, hv, ← sq, hqt2]
            · rintro u huM (hu | hu)
              · left
                rw [show (⟨u⁻¹, _⟩ : B₀H) = (⟨u, by change u ∈ J23 ⊔ Subgroup.zpowers t; rwa [Subgroup.sup_eq_closure]⟩)⁻¹ from rfl,
                  map_inv, hu, inv_one]
              · right
                rw [show (⟨u⁻¹, _⟩ : B₀H) = (⟨u, by change u ∈ J23 ⊔ Subgroup.zpowers t; rwa [Subgroup.sup_eq_closure]⟩)⁻¹ from rfl,
                  map_inv, hu]
                exact inv_eq_of_mul_eq_one_right (by rw [← sq, hqt2])
          rcases hmem y.1 y.2 with h1 | hqt
          · rw [h1, one_pow]
          · rw [hqt, hqt2]
        have hq := hgen ⟨b, hb⟩
        rw [← map_pow] at hq
        exact (QuotientGroup.eq_one_iff (N := J23.subgroupOf B₀H) _).mp hq
      have hB0H_small : IsSmallGroup B₀H := by
        intro p hp hdvd
        have h1 : Nat.card (J23.subgroupOf B₀H) * Nat.card (B₀H ⧸ J23.subgroupOf B₀H) = Nat.card B₀H := by
          simpa [Subgroup.index] using (J23.subgroupOf B₀H).card_mul_index
        rw [card_subgroupOf_eq_card_inf, inf_eq_right.mpr le_sup_left] at h1
        rw [← h1] at hdvd
        rcases hp.dvd_mul.mp hdvd with hJ | hQ
        · exact hJ23_small p hp hJ
        · have : Fact p.Prime := ⟨hp⟩
          have : Fintype (B₀H ⧸ J23.subgroupOf B₀H) := Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card] at hQ
          obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card p hQ
          obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (J23.subgroupOf B₀H) y
          have hy2 : (QuotientGroup.mk' (J23.subgroupOf B₀H) b) ^ 2 = 1 := by
            rw [← map_pow]; exact (QuotientGroup.eq_one_iff (N := J23.subgroupOf B₀H) _).mpr (hB0H_sq b.1 b.2)
          have hp2 : p ∣ 2 := hy ▸ orderOf_dvd_of_pow_eq_one hy2
          left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
      have hP5H_B0H_sup : P5H ⊔ B₀H = ⊤ := by
        have hJle : Jbar ≤ P5H ⊔ B₀H := by
          rw [← hJbar_sup]
          exact sup_le (le_trans le_sup_left le_sup_right) le_sup_left
        have hlt : Jbar < P5H ⊔ B₀H := lt_of_le_of_ne hJle fun heq =>
          htJ (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.mem_zpowers t)))
        have hdvd : (P5H ⊔ B₀H).index ∣ 2 := hJidx2 ▸ Subgroup.index_dvd_of_le hJle
        have hne2 : (P5H ⊔ B₀H).index ≠ 2 := fun h2 => by
          have hcardEq : Nat.card Jbar = Nat.card (P5H ⊔ B₀H : Subgroup Hbar) := by
            have h1 := Jbar.card_mul_index
            have h2' := (P5H ⊔ B₀H).card_mul_index
            rw [hJidx2] at h1; rw [h2] at h2'
            exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) (h1.trans h2'.symm)
          exact hlt.ne (Subgroup.eq_of_le_of_card_ge hJle (le_of_eq hcardEq.symm))
        rcases Nat.prime_two.eq_one_or_self_of_dvd _ hdvd with h1 | h2
        · exact Subgroup.eq_top_of_card_eq _ (by have := (P5H ⊔ B₀H).card_mul_index; rw [h1, mul_one] at this; exact this)
        · exact absurd h2 hne2
      exact ⟨B₀H, hB0H_small, hP5H_B0H_sup, le_sup_left, hB0H_sq⟩
  rcases hB0H with ⟨B₀H, hB0H_small, hP5H_B0H_sup, hJ23_le_B0H, hB0H_sq⟩
  let B₀ : Subgroup G :=
    { carrier := {g : G | g.left ∈ N23 ∧ g.right ∈ B₀H}
      mul_mem' := fun {a b} ⟨haL, haR⟩ ⟨hbL, hbR⟩ =>
        ⟨N23.mul_mem haL (hN_inv {2, 3} a.right b.left hbL), B₀H.mul_mem haR hbR⟩
      one_mem' := ⟨N23.one_mem, B₀H.one_mem⟩
      inv_mem' := fun {a} ⟨haL, haR⟩ =>
        ⟨hN_inv {2, 3} a.right⁻¹ a.left⁻¹ (N23.inv_mem haL), B₀H.inv_mem haR⟩ }
  have hB0_small : IsSmallGroup B₀ := by
    let e : B₀ ≃ N23 × B₀H :=
      { toFun := fun g => (⟨g.1.left, g.2.1⟩, ⟨g.1.right, g.2.2⟩)
        invFun := fun p => ⟨⟨p.1.1, p.2.1⟩, p.1.2, p.2.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    intro p hp hdvd
    rw [Nat.card_congr e, Nat.card_prod] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · simpa using coreOnPrimes_prime_mem {2, 3} hp h1
    · exact hB0H_small p hp h2
  have hP5G_B0_sup : P5G ⊔ B₀ = ⊤ := by
    rw [eq_top_iff]; intro g _
    -- Decompose g = inl g.left * inr g.right
    have hL : SemidirectProduct.inl g.left ∈ P5G ⊔ B₀ := by
      have hm : g.left ∈ N23 ⊔ N5p := hN_sup.symm ▸ trivial
      rw [Subgroup.sup_eq_closure] at hm
      refine Subgroup.closure_induction
        (p := fun x _ => (SemidirectProduct.inl x : G) ∈ P5G ⊔ B₀)
        ?_ (by rw [map_one]; exact Subgroup.one_mem _)
        (fun _ _ _ _ ha hb => by rw [map_mul]; exact Subgroup.mul_mem _ ha hb)
        (fun _ _ ha => by rw [map_inv]; exact Subgroup.inv_mem _ ha) hm
      rintro u (hu23 | hu5)
      · exact Subgroup.mem_sup_right ⟨hu23, B₀H.one_mem⟩
      · exact Subgroup.mem_sup_left ⟨hu5, P5H.one_mem⟩
    have hR : SemidirectProduct.inr g.right ∈ P5G ⊔ B₀ := by
      have hm : g.right ∈ P5H ⊔ B₀H := hP5H_B0H_sup.symm ▸ trivial
      rw [Subgroup.sup_eq_closure] at hm
      refine Subgroup.closure_induction
        (p := fun y _ => (SemidirectProduct.inr y : G) ∈ P5G ⊔ B₀)
        ?_ (by rw [map_one]; exact Subgroup.one_mem _)
        (fun _ _ _ _ ha hb => by rw [map_mul]; exact Subgroup.mul_mem _ ha hb)
        (fun _ _ ha => by rw [map_inv]; exact Subgroup.inv_mem _ ha) hm
      rintro u (hu5 | huB)
      · exact Subgroup.mem_sup_left ⟨N5p.one_mem, hu5⟩
      · exact Subgroup.mem_sup_right ⟨N23.one_mem, huB⟩
    have hmul : (SemidirectProduct.inl g.left : G) * SemidirectProduct.inr g.right = g :=
      SemidirectProduct.ext (by change g.left * effectiveAction φ 1 1 = g.left; simp)
        (by change 1 * g.right = g.right; simp)
    rw [← hmul]; exact Subgroup.mul_mem _ hL hR
  have hP5G_eq : coreOnPrimes {p | 5 ≤ p} G = P5G := by
    have hle : P5G ≤ coreOnPrimes {p | 5 ≤ p} G := le_coreOnPrimes {p | 5 ≤ p} hP5Gn hP5G_ge5
    apply le_antisymm _ hle
    intro g hg
    have hcop_GB : Nat.Coprime (Nat.card (coreOnPrimes {p | 5 ≤ p} G)) (Nat.card B₀) := by
      by_contra hnc
      obtain ⟨p, hp, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
      have hge5 : 5 ≤ p := coreOnPrimes_prime_mem {r | 5 ≤ r} hp h1
      rcases hB0_small p hp h2 with rfl | rfl <;> omega
    have hP5G_idx_dvd : P5G.index ∣ Nat.card B₀ := by
      have h1 := card_sup_mul_card_inf_of_normal B₀ P5G
      rw [sup_comm, hP5G_B0_sup, Subgroup.card_top] at h1
      have h2 := P5G.card_mul_index
      have h3 : Nat.card P5G * (P5G.index * Nat.card (B₀ ⊓ P5G : Subgroup G)) = Nat.card P5G * Nat.card B₀ := by
        rw [← mul_assoc, h2, mul_comm (Nat.card P5G), h1]
      exact ⟨Nat.card (B₀ ⊓ P5G : Subgroup G), (Nat.eq_of_mul_eq_mul_left Nat.card_pos h3).symm⟩
    have hq1 : QuotientGroup.mk' P5G g = 1 := by
      have h1 : orderOf (QuotientGroup.mk' P5G g) ∣ Nat.card (coreOnPrimes {p | 5 ≤ p} G) :=
        dvd_trans (orderOf_map_dvd _ g) (by simpa using orderOf_dvd_natCard (⟨g, hg⟩ : coreOnPrimes {p | 5 ≤ p} G))
      have h2 : orderOf (QuotientGroup.mk' P5G g) ∣ Nat.card B₀ := by
        have hord := orderOf_dvd_natCard (QuotientGroup.mk' P5G g)
        change orderOf (QuotientGroup.mk' P5G g) ∣ P5G.index at hord
        exact dvd_trans hord hP5G_idx_dvd
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop_GB.gcd_eq_one ▸ Nat.dvd_gcd h1 h2))
    exact (QuotientGroup.eq_one_iff g).mp hq1
  -- Step 7: Show b ^ 2 commutes with P5G for all b ∈ B₀!
  have hsq_comm : ∀ b ∈ B₀, ∀ x ∈ P5G, b ^ 2 * x * (b ^ 2)⁻¹ = x := by
    intro b hb x hx
    have hb2L : (b ^ 2).left ∈ N23 := (B₀.pow_mem hb 2).1
    have hb2R : (b ^ 2).right ∈ J23 := by
      have : (b ^ 2).right = b.right ^ 2 :=
        map_pow (SemidirectProduct.rightHom (N := N) (G := Hbar) (φ := effectiveAction φ)) b 2
      rw [this]; exact hB0H_sq b.right hb.2
    have hcomm_bx : b ^ 2 * x = x * b ^ 2 := by
      apply SemidirectProduct.ext
      · change (b ^ 2).left * effectiveAction φ (b ^ 2).right x.left =
          x.left * effectiveAction φ x.right (b ^ 2).left
        rw [hb2R.2 x.left hx.1, hx.2.2 (b ^ 2).left hb2L, mul_comm]
      · exact hJ23_P5H_comm (b ^ 2).right hb2R x.right hx.2
    rw [hcomm_bx, mul_inv_cancel_right]
  -- Step 8: Show FitQuotExpDivides B₀ 12!
  -- Let M = N23 ⋊ J23 ≤ B₀ (normal in B₀, every b ^ 2 ∈ M), and U = {j ∈ J23 | ∀ i, inr (ψbar i j) ∈ Fit(A_i)}!
  let M : Subgroup B₀ :=
    { carrier := {b : B₀ | b.1.right ∈ J23}
      mul_mem' := fun {a b} ha hb => J23.mul_mem ha hb
      one_mem' := J23.one_mem
      inv_mem' := fun {a} ha => J23.inv_mem ha }
  have hMn : M.Normal := by
    constructor; intro a ha g; exact hJ23n.conj_mem a.1.right ha g.1.right
  let U : Subgroup J23 :=
    { carrier := {y : J23 | ∀ i : Fin m,
        (SemidirectProduct.inr (ψbar i ⟨y.1, y.2.1⟩) :
          (K i.succ ⧸ (K i.castSucc).subgroupOf (K i.succ)) ⋊[α i] Q i) ∈
          fittingSubgroup ((K i.succ ⧸ (K i.castSucc).subgroupOf (K i.succ)) ⋊[α i] Q i)}
      mul_mem' := fun {a b} ha hb i => by
        rw [show (⟨(a * b).1, (a * b).2.1⟩ : Jbar) = ⟨a.1, a.2.1⟩ * ⟨b.1, b.2.1⟩ from rfl,
          map_mul, map_mul]
        exact (fittingSubgroup _).mul_mem (ha i) (hb i)
      one_mem' := fun i => by
        rw [show (⟨(1 : J23).1, (1 : J23).2.1⟩ : Jbar) = 1 from rfl, map_one, map_one]
        exact (fittingSubgroup _).one_mem
      inv_mem' := fun {a} ha i => by
        rw [show (⟨a⁻¹.1, a⁻¹.2.1⟩ : Jbar) = (⟨a.1, a.2.1⟩ : Jbar)⁻¹ from rfl, map_inv, map_inv]
        exact (fittingSubgroup _).inv_mem (ha i) }
  have hUn : U.Normal := by
    constructor
    intro a ha g i
    have hFn := fittingSubgroup_normal (G := (K i.succ ⧸ (K i.castSucc).subgroupOf (K i.succ)) ⋊[α i] Q i)
    have h1 := hFn.conj_mem _ (ha i) (SemidirectProduct.inr (ψbar i ⟨g.1, g.2.1⟩))
    have heq : (⟨(g * a * g⁻¹).1, (g * a * g⁻¹).2.1⟩ : Jbar) =
        ⟨g.1, g.2.1⟩ * ⟨a.1, a.2.1⟩ * (⟨g.1, g.2.1⟩)⁻¹ := rfl
    change (SemidirectProduct.inr (ψbar i ⟨(g * a * g⁻¹).1, (g * a * g⁻¹).2.1⟩) :
      (K i.succ ⧸ (K i.castSucc).subgroupOf (K i.succ)) ⋊[α i] Q i) ∈ fittingSubgroup _
    rw [heq, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
    exact h1
  -- Show any 2-element of U acts trivially on N_3, and any 3-element of U acts trivially on N_2!
  have hU_coprime_act : ∀ (u : U) {q s p : ℕ}, q.Prime → p.Prime → p ≠ q →
      u ^ (q ^ s) = 1 → ∀ x : N, (∃ k, x ^ (p ^ k) = 1) →
        effectiveAction φ u.1.1 x = x := by
    intro u q s p hq hp hpq huq
    have huJ : u.1.1 ∈ Jbar := u.1.2.1
    obtain ⟨j, hj⟩ := hJbar_mem u.1.1 huJ
    have hKinv_u : ∀ i (x : N), x ∈ K i → effectiveAction φ u.1.1 x ∈ K i := fun i x hx => by
      rw [← hj]; exact hKinv i j x hx
    have hσn : (effectiveAction φ u.1.1) ^ (q ^ s) = 1 := by
      rw [← map_pow, show u.1.1 ^ (q ^ s) = 1 from congrArg (fun z : J23 => z.1) (congrArg Subtype.val huq), map_one]
    have hcop : Nat.Coprime p (q ^ s) := Nat.Coprime.pow_right s ((Nat.coprime_primes hp hq).mpr hpq)
    refine filtration_coprime_action_trivial K hK0 hKm (effectiveAction φ u.1.1)
      hσn hcop ?_
    intro i x ⟨k, hxk⟩
    let V_i := K i.succ ⧸ (K i.castSucc).subgroupOf (K i.succ)
    let A_i := V_i ⋊[α i] Q i
    have hVin : (SemidirectProduct.inl.range : Subgroup A_i) ≤ fittingSubgroup A_i := by
      have hN : (SemidirectProduct.inl.range : Subgroup A_i).Normal := by
        rw [← semidirectProduct_ker_rightHom]; exact MonoidHom.normal_ker _
      have hNil : Group.IsNilpotent (SemidirectProduct.inl.range : Subgroup A_i) := by
        have e : V_i ≃* (SemidirectProduct.inl.range : Subgroup A_i) :=
          MulEquiv.ofBijective SemidirectProduct.inl.rangeRestrict
            ⟨fun a b h => SemidirectProduct.inl_injective (congrArg Subtype.val h),
             SemidirectProduct.inl.rangeRestrict_surjective⟩
        exact (Group.isNilpotent_congr e.symm).mpr inferInstance
      exact le_fittingSubgroup hN hNil
    have hFnil : Group.IsNilpotent (fittingSubgroup A_i) := fittingSubgroup_isNilpotent
    let uF : fittingSubgroup A_i := ⟨SemidirectProduct.inr (ψbar i ⟨u.1.1, huJ⟩), u.2 i⟩
    let xF : fittingSubgroup A_i := ⟨SemidirectProduct.inl (QuotientGroup.mk x), hVin ⟨_, rfl⟩⟩
    have hu_ord : orderOf uF ∣ q ^ s := orderOf_dvd_of_pow_eq_one (Subtype.ext (by
      change (SemidirectProduct.inr (ψbar i ⟨u.1.1, huJ⟩) : A_i) ^ (q ^ s) = 1
      rw [← map_pow, ← map_pow]
      have : (⟨u.1.1, huJ⟩ : Jbar) ^ (q ^ s) = 1 :=
        Subtype.ext (congrArg (fun z : J23 => z.1) (congrArg Subtype.val huq))
      rw [this, map_one, map_one]))
    have hx_ord : orderOf xF ∣ p ^ k := orderOf_dvd_of_pow_eq_one (Subtype.ext (by
      change (SemidirectProduct.inl (QuotientGroup.mk x) : A_i) ^ (p ^ k) = 1
      rw [← map_pow]
      have hx1 : (QuotientGroup.mk x : V_i) ^ (p ^ k) = 1 := by
        change (QuotientGroup.mk (x ^ (p ^ k)) : V_i) = 1
        have : x ^ (p ^ k) = 1 := Subtype.ext hxk
        rw [this, QuotientGroup.mk_one]
      rw [hx1, map_one]))
    have hcop_ord : Nat.Coprime (orderOf uF) (orderOf xF) :=
      Nat.Coprime.coprime_dvd_left hu_ord (Nat.Coprime.coprime_dvd_right hx_ord
        (Nat.Coprime.pow s k ((Nat.coprime_primes hq hp).mpr hpq.symm)))
    have hcomm := congrArg Subtype.val (isNilpotent_commute_of_coprime_order hcop_ord)
    have hleft := congrArg SemidirectProduct.left hcomm
    change 1 * α i (ψbar i ⟨u.1.1, huJ⟩) (QuotientGroup.mk x) = QuotientGroup.mk x * α i 1 1 at hleft
    simp only [one_mul, map_one, mul_one] at hleft
    have hx_in : effectiveAction φ u.1.1 x.1 ∈ K i.succ := hKinv_u i.succ x.1 x.2
    rw [hψbar_compat i ⟨u.1.1, huJ⟩ x hx_in] at hleft
    have hq1 : (QuotientGroup.mk (x⁻¹ * ⟨effectiveAction φ u.1.1 x.1, hx_in⟩) : V_i) = 1 := by
      change (QuotientGroup.mk x : V_i)⁻¹ * QuotientGroup.mk ⟨effectiveAction φ u.1.1 x.1, hx_in⟩ = 1
      rw [hleft, inv_mul_cancel]
    exact (QuotientGroup.eq_one_iff (N := (K i.castSucc).subgroupOf (K i.succ)) _).mp hq1
  -- Build L = N23 ⋊ U ≤ M, show L is normal in M, nilpotent, and ∀ x : M, x ^ 6 ∈ L!
  let L : Subgroup M :=
    { carrier := {x : M | (⟨x.1.1.right, x.2⟩ : J23) ∈ U}
      mul_mem' := fun {a b} ha hb => U.mul_mem ha hb
      one_mem' := U.one_mem
      inv_mem' := fun {a} ha => U.inv_mem ha }
  have hLn : L.Normal := by
    constructor; intro a ha g; exact hUn.conj_mem ⟨a.1.1.right, a.2⟩ ha ⟨g.1.1.right, g.2⟩
  have hL_nil : Group.IsNilpotent L := by
    let Ubar : Subgroup Hbar := U.map J23.subtype
    let Lbar : Subgroup G :=
      { carrier := {g : G | g.left ∈ N23 ∧ g.right ∈ Ubar}
        mul_mem' := fun {a b} ⟨haL, haR⟩ ⟨hbL, hbR⟩ =>
          ⟨N23.mul_mem haL (hN_inv {2, 3} a.right b.left hbL), Ubar.mul_mem haR hbR⟩
        one_mem' := ⟨N23.one_mem, Ubar.one_mem⟩
        inv_mem' := fun {a} ⟨haL, haR⟩ =>
          ⟨hN_inv {2, 3} a.right⁻¹ a.left⁻¹ (N23.inv_mem haL), Ubar.inv_mem haR⟩ }
    have hLbar_nil : Group.IsNilpotent Lbar := by
      refine semidirect_sub_nilpotent_of_coprime_action (effectiveAction φ) heff_inj
        N23 (hN_inv {2, 3}) Ubar ?_
      intro y q s p hq hp hpq hyq x hx
      rcases y.2 with ⟨u, hu, huy⟩
      have huq : (⟨u, hu⟩ : U) ^ (q ^ s) = 1 := by
        apply Subtype.ext; apply Subtype.ext
        have : y.1 ^ (q ^ s) = 1 := congrArg Subtype.val hyq
        rwa [← huy] at this
      have hact := hU_coprime_act ⟨u, hu⟩ hq hp hpq huq x hx
      change effectiveAction φ u.1 x = x at hact
      rwa [show y.1 = u.1 from huy.symm]
    let eL : L ≃* Lbar :=
      { toFun := fun x => ⟨x.1.1.1, x.1.1.2.1, ⟨⟨x.1.1.1.right, x.1.2⟩, x.2, rfl⟩⟩
        invFun := fun x =>
          have hxJ : x.1.right ∈ J23 := by rcases x.2.2 with ⟨u, _, hu⟩; rw [← hu]; exact u.2
          ⟨⟨⟨x.1, x.2.1, hJ23_le_B0H hxJ⟩, hxJ⟩,
           by
            rcases x.2.2 with ⟨u, hu, hux⟩
            have heq : (⟨x.1.right, hxJ⟩ : J23) = u := Subtype.ext hux.symm
            change (⟨x.1.right, hxJ⟩ : J23) ∈ U
            rw [heq]; exact hu⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    exact (Group.isNilpotent_congr eL).mpr hLbar_nil
  have hfitB0 : FitQuotExpDivides B₀ 12 := by
    have hL_le_FitM : L ≤ fittingSubgroup M := le_fittingSubgroup hLn hL_nil
    have hFitM_le_FitB0 : (fittingSubgroup M).map M.subtype ≤ fittingSubgroup B₀ :=
      fittingSubgroup_normal_le M
    intro b
    have hb2M : b ^ 2 ∈ M := by
      change (b ^ 2).1.right ∈ J23
      have : (b ^ 2).1.right = b.1.right ^ 2 :=
        map_pow (SemidirectProduct.rightHom (N := N) (G := Hbar) (φ := effectiveAction φ)) b.1 2
      rw [this]; exact hB0H_sq b.1.right b.2.2
    have hb12_L : (⟨b ^ 2, hb2M⟩ : M) ^ 6 ∈ L := by
      intro i
      have h6 : (SemidirectProduct.inr (ψbar i ⟨(b ^ 2).1.right, hb2M.1⟩) :
          (K i.succ ⧸ (K i.castSucc).subgroupOf (K i.succ)) ⋊[α i] Q i) ^ 6 ∈
          fittingSubgroup _ := (hBi i).2.2.2.2 _
      have hR6 : (((⟨b ^ 2, hb2M⟩ : M) ^ 6).1.1.right) = (b ^ 2).1.right ^ 6 :=
        map_pow (SemidirectProduct.rightHom (N := N) (G := Hbar) (φ := effectiveAction φ)) (b ^ 2).1 6
      have heq_J : (⟨((⟨b ^ 2, hb2M⟩ : M) ^ 6).1.1.right, ((⟨b ^ 2, hb2M⟩ : M) ^ 6).2.1⟩ : Jbar) =
          (⟨(b ^ 2).1.right, hb2M.1⟩ : Jbar) ^ 6 := Subtype.ext hR6
      rw [heq_J, map_pow, map_pow]
      exact h6
    have hb12_FitM : (⟨b ^ 2, hb2M⟩ : M) ^ 6 ∈ fittingSubgroup M := hL_le_FitM hb12_L
    have hb12_eq : b ^ 12 = ((⟨b ^ 2, hb2M⟩ : M) ^ 6).1 := by
      have : b ^ 12 = (b ^ 2) ^ 6 := by rw [← pow_mul]
      exact this
    rw [hb12_eq]
    exact hFitM_le_FitB0 ⟨_, hb12_FitM, rfl⟩
  -- Step 9: Solvability of G: P5G is nilpotent (hence solvable), and G / P5G ≃* quotient of B₀,
  -- while B₀ has M ⊴ B₀ of index ≤ 2, L ⊴ M nilpotent, and M / L embeds into ∏ Q_i (solvable)!
  have hsolB0 : Group.IsSolvable B₀ := by
    have hLsol : Group.IsSolvable L := by
      have : Group.IsNilpotent L := hL_nil
      exact IsNilpotent.to_isSolvable
    have hM_L_sol : Group.IsSolvable (M ⧸ L) := by
      let f : M →* (∀ i : Fin m, Q i) :=
        { toFun := fun x i => ψbar i ⟨x.1.1.right, x.2.1⟩
          map_one' := by funext i; change ψbar i 1 = 1; exact map_one _
          map_mul' := fun a b => by
            funext i
            change ψbar i (⟨a.1.1.right, a.2.1⟩ * ⟨b.1.1.right, b.2.1⟩) = _
            exact map_mul (ψbar i) _ _ }
      have hf_ker_le : f.ker ≤ L := by
        intro x hx i
        have hxi : ψbar i ⟨x.1.1.right, x.2.1⟩ = 1 := congrFun hx i
        change (SemidirectProduct.inr (ψbar i ⟨x.1.1.right, x.2.1⟩) :
          (K i.succ ⧸ (K i.castSucc).subgroupOf (K i.succ)) ⋊[α i] Q i) ∈ fittingSubgroup _
        rw [hxi, map_one]; exact (fittingSubgroup _).one_mem
      have hQsol : ∀ i : Fin m, Group.IsSolvable (Q i) := fun i => by
        have : Group.IsSolvable ((K i.succ ⧸ (K i.castSucc).subgroupOf (K i.succ)) ⋊[α i] Q i) := (hBi i).1
        exact Group.isSolvable_of_surjective
          (f := SemidirectProduct.rightHom (N := K i.succ ⧸ (K i.castSucc).subgroupOf (K i.succ))
            (G := Q i) (φ := α i))
          (fun q => ⟨SemidirectProduct.inr q, rfl⟩)
      have hprod_sol : Group.IsSolvable (∀ i : Fin m, Q i) := by
        have hpi : ∀ (k : ℕ) (F : Fin k → Type) [∀ i, Group (F i)],
            (∀ i, Group.IsSolvable (F i)) → Group.IsSolvable (∀ i : Fin k, F i) := by
          intro k; induction k with
          | zero =>
            intro F _ _; exact Group.isSolvable_of_comm (fun a b => funext fun i => i.elim0)
          | succ k ih =>
            intro F _ hF
            let e : (∀ i : Fin (k + 1), F i) ≃* (F 0 × (∀ i : Fin k, F i.succ)) :=
              { toFun := fun f => (f 0, fun i => f i.succ)
                invFun := fun p => Fin.cons p.1 p.2
                left_inv := fun f => by funext i; refine Fin.cases rfl (fun _ => rfl) i
                right_inv := fun p => by cases p; rfl
                map_mul' := fun _ _ => rfl }
            have h1 : Group.IsSolvable (F 0) := hF 0
            have h2 : Group.IsSolvable (∀ i : Fin k, F i.succ) := ih (fun i => F i.succ) (fun i => hF i.succ)
            have hprod : Group.IsSolvable (F 0 × (∀ i : Fin k, F i.succ)) := by
              let fst := MonoidHom.fst (F 0) (∀ i : Fin k, F i.succ)
              have hker : Group.IsSolvable fst.ker := by
                let eK : (∀ i : Fin k, F i.succ) ≃* fst.ker :=
                  { toFun := fun g => ⟨(1, g), rfl⟩
                    invFun := fun x => x.1.2
                    left_inv := fun _ => rfl
                    right_inv := fun x => Subtype.ext (Prod.ext x.2.symm rfl)
                    map_mul' := fun _ _ => Subtype.ext (Prod.ext (one_mul 1).symm rfl) }
                exact Group.isSolvable_of_surjective (f := eK.toMonoidHom) eK.surjective
              have hquot : Group.IsSolvable ((F 0 × (∀ i : Fin k, F i.succ)) ⧸ fst.ker) := by
                have eQ := QuotientGroup.quotientKerEquivOfSurjective fst (fun a => ⟨(a, 1), rfl⟩)
                exact Group.isSolvable_of_surjective (f := eQ.symm.toMonoidHom) eQ.symm.surjective
              exact Group.isSolvable_of_subgroup_quotient fst.ker
            exact Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
        exact hpi m Q hQsol
      have hrange_sol : Group.IsSolvable f.range := inferInstance
      let g : (M ⧸ f.ker) →* (M ⧸ L) := QuotientGroup.map f.ker L (MonoidHom.id M) hf_ker_le
      have hg_surj : Function.Surjective g := fun y => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective L y
        exact ⟨QuotientGroup.mk' f.ker x, rfl⟩
      have hMK_sol : Group.IsSolvable (M ⧸ f.ker) :=
        Group.isSolvable_of_surjective (f := (QuotientGroup.quotientKerEquivRange f).symm.toMonoidHom)
          (QuotientGroup.quotientKerEquivRange f).symm.surjective
      exact Group.isSolvable_of_surjective (f := g) hg_surj
    have hMsol : Group.IsSolvable M := Group.isSolvable_of_subgroup_quotient L
    have hB0M_sol : Group.IsSolvable (B₀ ⧸ M) := by
      have hcomm : ∀ a b : B₀ ⧸ M, a * b = b * a := by
        have hsq1 : ∀ y : B₀ ⧸ M, y ^ 2 = 1 := by
          intro y; obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective M y
          rw [← map_pow]
          apply (QuotientGroup.eq_one_iff (N := M) (b ^ 2)).mpr
          change (b ^ 2).1.right ∈ J23
          have : (b ^ 2).1.right = b.1.right ^ 2 :=
            map_pow (SemidirectProduct.rightHom (N := N) (G := Hbar) (φ := effectiveAction φ)) b.1 2
          rw [this]; exact hB0H_sq b.1.right b.2.2
        intro a b
        have h1 : a * b = (a * b)⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [sq] using hsq1 (a * b))
        have ha : a = a⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [sq] using hsq1 a)
        have hb : b = b⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [sq] using hsq1 b)
        calc a * b = (a * b)⁻¹ := h1
          _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
          _ = b * a := by rw [← ha, ← hb]
      exact Group.isSolvable_of_comm hcomm
    exact Group.isSolvable_of_subgroup_quotient M
  have hsolG : Group.IsSolvable G := by
    have hP5G_sol : Group.IsSolvable P5G := by
      have : Group.IsNilpotent P5G := hP5G_nil
      exact IsNilpotent.to_isSolvable
    have hGP5_sol : Group.IsSolvable (G ⧸ P5G) := by
      let f : B₀ →* (G ⧸ P5G) := (QuotientGroup.mk' P5G).comp B₀.subtype
      have hf : Function.Surjective f := by
        intro y
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective P5G y
        have hmem : g ∈ P5G ⊔ B₀ := hP5G_B0_sup.symm ▸ trivial
        rw [Subgroup.sup_eq_closure] at hmem
        refine Subgroup.closure_induction
          (p := fun x _ => QuotientGroup.mk' P5G x ∈ f.range)
          ?_ (by rw [map_one]; exact f.range.one_mem)
          (fun _ _ _ _ ha hb => by rw [map_mul]; exact f.range.mul_mem ha hb)
          (fun _ _ ha => by rw [map_inv]; exact f.range.inv_mem ha) hmem
        rintro u (hu5 | huB)
        · refine ⟨1, ?_⟩
          change (QuotientGroup.mk (1 : G) : G ⧸ P5G) = QuotientGroup.mk u
          rw [(QuotientGroup.eq_one_iff u).mpr hu5]; rfl
        · exact ⟨⟨u, huB⟩, rfl⟩
      exact Group.isSolvable_of_surjective (f := f) hf
    exact Group.isSolvable_of_subgroup_quotient P5G
  refine ⟨hsolG, hP5G_eq.symm ▸ hP5G_nil, B₀, hB0_small, hP5G_eq.symm ▸ hP5G_B0_sup, ?_, hfitB0⟩
  intro b hb x hx
  rw [hP5G_eq] at hx
  exact hsq_comm b hb x hx

/-! ### Main Target 02 Theorem -/

/-- Target 02 (§§3.1, 3.2, 3.5): Local conjugate-subgroup covering lemma, the three global
character-correction mechanisms for Eq. (3.1) (proper Sylow `ℓ`-subgroup, prime-to-rank
determinant, and non-2-generated stabilizer `H`), and the §3.5 group-theoretic auxiliary-tower
limit showing that any `ℬ`-filtration on `N ⋊ J` (`[H : J] ≤ 2`, `N` abelian) forces the
effective closure `N ⋊ (H / ker φ)` into `𝒪`. -/
theorem t02_stabilizer_comparison_and_auxiliary_tower_limit :
    (∀ (H : Type) [Group H] (ι : Type) (S : ι → Subgroup H) (α : Type) (f₁ f₂ : H → α),
      (∀ h x : H, f₁ (h * x * h⁻¹) = f₁ x) →
      (∀ h x : H, f₂ (h * x * h⁻¹) = f₂ x) →
      (∀ x : H, ∃ (i : ι) (h : H), h * x * h⁻¹ ∈ S i) →
      (∀ (i : ι) (x : H), x ∈ S i → f₁ x = f₂ x) →
      f₁ = f₂) ∧
    (∀ (H : Type) [Group H] [Fintype H] (J : Subgroup H),
      J.Normal → J.index.Prime →
      ∀ (δ : ∀ (B : Subgroup H), B < ⊤ → (B →* ℂˣ)),
        (∀ (B : Subgroup H) (hB : B < ⊤) (b : B), (b : H) ∈ J → δ B hB b = 1) →
        (∀ (B₁ B₂ : Subgroup H) (hB₁ : B₁ < ⊤) (hB₂ : B₂ < ⊤) (hle : B₁ ≤ B₂) (b : B₁),
          δ B₁ hB₁ b = δ B₂ hB₂ ⟨b.1, hle b.2⟩) →
        (∀ (B : Subgroup H) (hB : B < ⊤) (h : H) (b : B)
          (hB' : B.map (MulAut.conj h).toMonoidHom < ⊤),
            δ (B.map (MulAut.conj h).toMonoidHom) hB'
              ⟨h * b.1 * h⁻¹, ⟨b.1, b.2, rfl⟩⟩ = δ B hB b) →
        ((∃ P : Sylow J.index H, (P : Subgroup H) < ⊤) →
          ∃! χ : H →* ℂˣ, (∀ j ∈ J, χ j = 1) ∧
            ∀ (B : Subgroup H) (hB : B < ⊤) (b : B), χ b.1 = δ B hB b) ∧
        (∀ (r : ℕ) (χ_det : H →* ℂˣ), 1 ≤ r → ¬ (J.index ∣ r) →
          (∀ j ∈ J, χ_det j = 1) →
          (∀ (B : Subgroup H) (hB : B < ⊤) (b : B), (δ B hB b) ^ r = χ_det b.1) →
          ∃! χ : H →* ℂˣ, (∀ j ∈ J, χ j = 1) ∧ (∀ h : H, (χ h) ^ r = χ_det h) ∧
            ∀ (B : Subgroup H) (hB : B < ⊤) (b : B), χ b.1 = δ B hB b) ∧
        ((¬ ∃ a b : H, Subgroup.closure ({a, b} : Set H) = ⊤) →
          ∃! χ : H →* ℂˣ, (∀ j ∈ J, χ j = 1) ∧
            ∀ (B : Subgroup H) (hB : B < ⊤) (b : B), χ b.1 = δ B hB b)) ∧
    (∀ (N H : Type) [CommGroup N] [Fintype N] [Group H] [Fintype H]
      (φ : H →* MulAut N) (J : Subgroup H),
      J.Normal → J.index ≤ 2 → HasClassBFiltration φ J →
      InClassO (N ⋊[effectiveAction φ] (H ⧸ φ.ker))) := by
  refine ⟨local_conjugate_cover, ?_, ?_⟩
  · intro H _ _ J hJn hℓ δ hδJ hδinc hδconj
    exact global_char_correction_mechanisms H J hJn hℓ δ hδJ hδinc hδconj
  · intro N H _ _ _ _ φ J hJn hJidx hfilt
    exact auxiliary_tower_limit_inClassO N H φ J hJn hJidx hfilt

end ArtinHolomorphy
