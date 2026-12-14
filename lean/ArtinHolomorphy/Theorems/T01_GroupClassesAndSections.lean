-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ArtinHolomorphy.Core.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace ArtinHolomorphy

open scoped BigOperators commutatorElement Pointwise

/-! ### Part 1: General Finite Group, `coreOnPrimes`, and `fittingSubgroup` Machinery -/

lemma sSup_mem_of_finite_sup_closed {α : Type*} [CompleteLattice α] [Finite α]
    (S : Set α) (hbot : ⊥ ∈ S) (hsup : ∀ a ∈ S, ∀ b ∈ S, a ⊔ b ∈ S) :
    sSup S ∈ S := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hfin : ∀ t : Finset α, (∀ x ∈ t, x ∈ S) → t.sup id ∈ S := by
    intro t ht
    induction t using Finset.induction with
    | empty => simpa using hbot
    | insert a s _ ih =>
      rw [Finset.sup_insert]
      exact hsup a (ht a (Finset.mem_insert_self a s)) _
        (ih fun x hx => ht x (Finset.mem_insert_of_mem hx))
  have hEq : sSup S = (Finset.univ.filter (· ∈ S)).sup id := by
    apply le_antisymm
    · apply sSup_le
      intro x hx
      exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
    · apply Finset.sup_le
      intro x hx
      exact le_sSup (Finset.mem_filter.mp hx).2
  rw [hEq]
  exact hfin _ (fun x hx => (Finset.mem_filter.mp hx).2)

lemma card_subgroupOf_eq_card_inf {G : Type*} [Group G] (H K : Subgroup G) :
    Nat.card (K.subgroupOf H) = Nat.card (H ⊓ K : Subgroup G) := by
  refine Nat.card_congr
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma card_sup_mul_card_inf_of_normal {G : Type*} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] :
    Nat.card (H ⊔ N : Subgroup G) * Nat.card (H ⊓ N : Subgroup G) = Nat.card H * Nat.card N := by
  have e := QuotientGroup.quotientInfEquivProdNormalQuotient H N
  have hcard : Nat.card (H ⧸ N.subgroupOf H) =
      Nat.card ((H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N)) :=
    Nat.card_congr e.toEquiv
  have h1 : Nat.card (N.subgroupOf H) * Nat.card (H ⧸ N.subgroupOf H) = Nat.card H := by
    simpa [Subgroup.index] using Subgroup.card_mul_index (N.subgroupOf H)
  have h2 : Nat.card (N.subgroupOf (H ⊔ N)) *
      Nat.card ((H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N)) =
      Nat.card (H ⊔ N : Subgroup G) := by
    simpa [Subgroup.index] using Subgroup.card_mul_index (N.subgroupOf (H ⊔ N))
  have hHN : Nat.card (N.subgroupOf H) = Nat.card (H ⊓ N : Subgroup G) :=
    card_subgroupOf_eq_card_inf H N
  have hN : Nat.card (N.subgroupOf (H ⊔ N)) = Nat.card N := by
    rw [card_subgroupOf_eq_card_inf]
    have : (H ⊔ N) ⊓ N = N := inf_eq_right.mpr le_sup_right
    rw [this]
  rw [hHN] at h1
  rw [hN, ← hcard] at h2
  nlinarith

lemma card_sup_dvd_mul_of_normal {G : Type*} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] :
    Nat.card (H ⊔ N : Subgroup G) ∣ Nat.card H * Nat.card N :=
  ⟨Nat.card (H ⊓ N : Subgroup G), (card_sup_mul_card_inf_of_normal H N).symm⟩

lemma commute_of_normal_inf_bot {G : Type*} [Group G]
    {A B : Subgroup G} [A.Normal] [B.Normal] (hinf : A ⊓ B = ⊥) :
    ∀ a ∈ A, ∀ b ∈ B, a * b = b * a := by
  intro a ha b hb
  have h1 : a * b * a⁻¹ * b⁻¹ ∈ A := by
    have : b * a⁻¹ * b⁻¹ ∈ A := Subgroup.Normal.conj_mem ‹A.Normal› a⁻¹ (A.inv_mem ha) b
    simpa [mul_assoc] using A.mul_mem ha this
  have h2 : a * b * a⁻¹ * b⁻¹ ∈ B := by
    have : a * b * a⁻¹ ∈ B := Subgroup.Normal.conj_mem ‹B.Normal› b hb a
    exact B.mul_mem this (B.inv_mem hb)
  have hmem : a * b * a⁻¹ * b⁻¹ ∈ (⊥ : Subgroup G) := hinf ▸ ⟨h1, h2⟩
  have hcomm : a * b * a⁻¹ * b⁻¹ = 1 := Subgroup.mem_bot.mp hmem
  have := mul_eq_one_iff_eq_inv.mp (by simpa [mul_assoc] using hcomm : (a * b) * (b * a)⁻¹ = 1)
  simpa using this

lemma inf_eq_bot_of_coprime_card {G : Type*} [Group G] [Finite G]
    {A B : Subgroup G} (hcop : Nat.Coprime (Nat.card A) (Nat.card B)) :
    A ⊓ B = ⊥ := by
  have h1 : Nat.card (A ⊓ B : Subgroup G) ∣ Nat.card A := Subgroup.card_dvd_of_le inf_le_left
  have h2 : Nat.card (A ⊓ B : Subgroup G) ∣ Nat.card B := Subgroup.card_dvd_of_le inf_le_right
  have hcard : Nat.card (A ⊓ B : Subgroup G) = 1 :=
    Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)
  exact (Subgroup.eq_bot_iff_card (G := G) (H := A ⊓ B)).mpr hcard

lemma coreOnPrimes_mem_set {G : Type*} [Group G] [Finite G] (P : Set ℕ) :
    (coreOnPrimes P G).Normal ∧
    ∀ p : ℕ, p.Prime → p ∣ Nat.card (coreOnPrimes P G) → p ∈ P := by
  unfold coreOnPrimes
  refine sSup_mem_of_finite_sup_closed
    {N : Subgroup G | N.Normal ∧ ∀ p : ℕ, p.Prime → p ∣ Nat.card N → p ∈ P} ?_ ?_
  · refine ⟨Subgroup.normal_bot, fun p hp hdvd => ?_⟩
    rw [Subgroup.card_bot] at hdvd
    exact absurd (Nat.dvd_one.mp hdvd) hp.ne_one
  · rintro A ⟨hAn, hAp⟩ B ⟨hBn, hBp⟩
    refine ⟨Subgroup.sup_normal A B, fun p hp hdvd => ?_⟩
    have hdvd' : p ∣ Nat.card A * Nat.card B := dvd_trans hdvd (card_sup_dvd_mul_of_normal A B)
    rcases hp.dvd_mul.mp hdvd' with hA | hB
    · exact hAp p hp hA
    · exact hBp p hp hB

lemma coreOnPrimes_normal {G : Type*} [Group G] [Finite G] (P : Set ℕ) :
    (coreOnPrimes P G).Normal :=
  (coreOnPrimes_mem_set P).1

lemma coreOnPrimes_prime_mem {G : Type*} [Group G] [Finite G] (P : Set ℕ)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card (coreOnPrimes P G)) : p ∈ P :=
  (coreOnPrimes_mem_set P).2 p hp hdvd

lemma le_coreOnPrimes {G : Type*} [Group G] (P : Set ℕ) {N : Subgroup G}
    (hN : N.Normal) (hP : ∀ p : ℕ, p.Prime → p ∣ Nat.card N → p ∈ P) :
    N ≤ coreOnPrimes P G :=
  le_sSup ⟨hN, hP⟩

lemma isPGroup_iff_prime_dvd {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) :
    IsPGroup p G ↔ ∀ q : ℕ, q.Prime → q ∣ Nat.card G → q = p := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hP q hq hdvd
    rcases hP.exists_card_eq with ⟨k, hk⟩
    rw [hk] at hdvd
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd)
  · intro h
    rw [IsPGroup.iff_card]
    have hpos : 0 < Nat.card G := Nat.card_pos
    refine ⟨(Nat.card G).factorization p, ?_⟩
    have hfac := Nat.prod_primeFactors_pow_factorization hpos.ne'
    have hsub : (Nat.card G).primeFactors ⊆ {p} := by
      intro q hq
      rw [Finset.mem_singleton]
      exact h q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
    by_cases hp_mem : p ∈ (Nat.card G).primeFactors
    · have heq : (Nat.card G).primeFactors = {p} :=
        Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hp_mem)
      conv_lhs => rw [hfac, heq, Finset.prod_singleton]
    · have heq : (Nat.card G).primeFactors = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq
        have := Finset.mem_singleton.mp (hsub hq)
        exact hp_mem (this ▸ hq)
      have hcard1 : Nat.card G = 1 := by
        rw [hfac, heq, Finset.prod_empty]
      simp [hcard1]

lemma coreOnPrimes_singleton_isPGroup {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) :
    IsPGroup p (coreOnPrimes {p} G) := by
  rw [isPGroup_iff_prime_dvd hp]
  intro q hq hdvd
  exact Set.mem_singleton_iff.mp (coreOnPrimes_prime_mem {p} hq hdvd)

lemma coreOnPrimes_coprime_of_disjoint {G : Type*} [Group G] [Finite G]
    {P₁ P₂ : Set ℕ} (hdisj : Disjoint P₁ P₂) :
    Nat.Coprime (Nat.card (coreOnPrimes P₁ G)) (Nat.card (coreOnPrimes P₂ G)) := by
  by_contra h
  obtain ⟨p, hp, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact Set.disjoint_left.mp hdisj
    (coreOnPrimes_prime_mem P₁ hp h1)
    (coreOnPrimes_prime_mem P₂ hp h2)

lemma normal_sylow_unique {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (Q : Subgroup G) [Q.Normal] (hQp : IsPGroup p Q) (hidx : ¬ p ∣ Q.index) :
    ∀ P : Sylow p G, (P : Subgroup G) = Q := by
  intro P
  have hle : (P : Subgroup G) ≤ Q := by
    intro x hx
    have hmap : IsPGroup p ((P : Subgroup G).map (QuotientGroup.mk' Q)) :=
      P.isPGroup'.map (QuotientGroup.mk' Q)
    have hbot : (P : Subgroup G).map (QuotientGroup.mk' Q) = ⊥ := by
      rw [Subgroup.eq_bot_iff_card]
      obtain ⟨k, hk⟩ := hmap.exists_card_eq
      have hdvd : p ^ k ∣ Nat.card (G ⧸ Q) := hk ▸ Subgroup.card_subgroup_dvd_card _
      cases k with
      | zero => simpa using hk
      | succ k =>
        exfalso
        apply hidx
        have h1 : p ∣ p ^ (k + 1) := dvd_pow_self p (Nat.succ_ne_zero k)
        exact dvd_trans h1 hdvd
    have hmem : QuotientGroup.mk' Q x ∈ (⊥ : Subgroup (G ⧸ Q)) :=
      hbot ▸ Subgroup.mem_map_of_mem _ hx
    exact (QuotientGroup.eq_one_iff x).mp (Subgroup.mem_bot.mp hmem)
  obtain ⟨P', hQP'⟩ := hQp.exists_le_sylow
  have hcard : Nat.card (P : Subgroup G) = Nat.card (P' : Subgroup G) := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P P'
    rw [← hg]
    refine Nat.card_congr ((MulAut.conj g).toEquiv.subtypeEquiv (by
      intro x
      change x ∈ (P : Set G) ↔ (MulAut.conj g) x ∈ ((g • P : Sylow p G) : Set G)
      rw [Sylow.coe_smul]
      exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => by
        have := (MulAut.conj g).injective hyx
        rwa [← this]⟩))
  have hcard_le : Nat.card Q ≤ Nat.card (P : Subgroup G) := by
    rw [hcard]
    exact Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hQP')
  exact Subgroup.eq_of_le_of_card_ge hle hcard_le

lemma normal_map_of_characteristic {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (K : Subgroup N) [hK : K.Characteristic] :
    (K.map N.subtype).Normal := by
  constructor
  intro x hx g
  rcases hx with ⟨y, hy, rfl⟩
  let φ : MulAut N :=
    { toFun := fun z => ⟨g * z.1 * g⁻¹, Subgroup.Normal.conj_mem ‹N.Normal› z.1 z.2 g⟩
      invFun := fun z => ⟨g⁻¹ * z.1 * g, by
        simpa using Subgroup.Normal.conj_mem ‹N.Normal› z.1 z.2 g⁻¹⟩
      left_inv := fun z => by ext; simp [mul_assoc]
      right_inv := fun z => by ext; simp [mul_assoc]
      map_mul' := fun a b => by ext; simp [mul_assoc] }
  have hmem : φ y ∈ K := by
    have hfix : K.comap φ.symm.toMonoidHom = K := hK.fixed φ.symm
    have hmem' : φ y ∈ K.comap φ.symm.toMonoidHom := by
      change φ.symm (φ y) ∈ K
      simpa using hy
    rwa [hfix] at hmem'
  exact ⟨φ y, hmem, rfl⟩

lemma isNilpotent_sup_of_normal {G : Type*} [Group G] [Finite G]
    (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal]
    [Group.IsNilpotent N₁] [Group.IsNilpotent N₂] :
    Group.IsNilpotent (N₁ ⊔ N₂ : Subgroup G) := by
  let M : Subgroup G := N₁ ⊔ N₂
  have hTFAE : Group.IsNilpotent M ↔
      ∀ (p : ℕ) (_hp : Fact p.Prime) (P : Sylow p M), (↑P : Subgroup M).Normal :=
    (Group.isNilpotent_of_finite_tfae (G := M)).out 1 4
  rw [hTFAE]
  intro p hp P
  have : Fact p.Prime := hp
  let P₁ : Sylow p N₁ := Classical.arbitrary _
  let P₂ : Sylow p N₂ := Classical.arbitrary _
  have hP₁n : (P₁ : Subgroup N₁).Normal := inferInstance
  have hP₂n : (P₂ : Subgroup N₂).Normal := inferInstance
  have : Subsingleton (Sylow p N₁) := by
    constructor; intro A B
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq N₁ P₁ A
    obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq N₁ P₁ B
    ext x
    change x ∈ ((g • P₁ : Sylow p N₁) : Set N₁) ↔ x ∈ ((h • P₁ : Sylow p N₁) : Set N₁)
    rw [Sylow.coe_smul, Sylow.coe_smul]
    have hconj : ∀ (u : N₁), x ∈ (MulAut.conj u • (P₁ : Set N₁)) ↔ x ∈ (P₁ : Subgroup N₁) := by
      intro u
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact Subgroup.Normal.conj_mem hP₁n y hy u
      · intro hx
        refine ⟨u⁻¹ * x * u, ?_, by simp [MulAut.conj_apply, mul_assoc]⟩
        change u⁻¹ * x * u ∈ (P₁ : Subgroup N₁)
        simpa [mul_assoc] using Subgroup.Normal.conj_mem hP₁n x hx u⁻¹
    rw [hconj g, hconj h]
  have : Subsingleton (Sylow p N₂) := by
    constructor; intro A B
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq N₂ P₂ A
    obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq N₂ P₂ B
    ext x
    change x ∈ ((g • P₂ : Sylow p N₂) : Set N₂) ↔ x ∈ ((h • P₂ : Sylow p N₂) : Set N₂)
    rw [Sylow.coe_smul, Sylow.coe_smul]
    have hconj : ∀ (u : N₂), x ∈ (MulAut.conj u • (P₂ : Set N₂)) ↔ x ∈ (P₂ : Subgroup N₂) := by
      intro u
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact Subgroup.Normal.conj_mem hP₂n y hy u
      · intro hx
        refine ⟨u⁻¹ * x * u, ?_, by simp [MulAut.conj_apply, mul_assoc]⟩
        change u⁻¹ * x * u ∈ (P₂ : Subgroup N₂)
        simpa [mul_assoc] using Subgroup.Normal.conj_mem hP₂n x hx u⁻¹
    rw [hconj g, hconj h]
  have : (P₁ : Subgroup N₁).Characteristic := Sylow.characteristic_of_subsingleton P₁
  have : (P₂ : Subgroup N₂).Characteristic := Sylow.characteristic_of_subsingleton P₂
  let Q₁ : Subgroup G := (P₁ : Subgroup N₁).map N₁.subtype
  let Q₂ : Subgroup G := (P₂ : Subgroup N₂).map N₂.subtype
  have hQ₁n : Q₁.Normal := normal_map_of_characteristic N₁ P₁
  have hQ₂n : Q₂.Normal := normal_map_of_characteristic N₂ P₂
  let Q : Subgroup G := Q₁ ⊔ Q₂
  have hQn : Q.Normal := Subgroup.sup_normal Q₁ Q₂
  have hQle : Q ≤ M := sup_le (le_trans (Subgroup.map_subtype_le _) le_sup_left)
    (le_trans (Subgroup.map_subtype_le _) le_sup_right)
  let Q' : Subgroup M := Q.subgroupOf M
  have hQ'n : Q'.Normal := Subgroup.normal_subgroupOf
  have hQ'p : IsPGroup p Q' := by
    rw [isPGroup_iff_prime_dvd hp.out]
    intro q hq hdvd
    have hcardQ' : Nat.card Q' = Nat.card Q := by
      rw [card_subgroupOf_eq_card_inf, inf_eq_right.mpr hQle]
    rw [hcardQ'] at hdvd
    have hdvd' : q ∣ Nat.card Q₁ * Nat.card Q₂ := dvd_trans hdvd (card_sup_dvd_mul_of_normal Q₁ Q₂)
    have hQ₁p : IsPGroup p Q₁ := P₁.isPGroup'.map N₁.subtype
    have hQ₂p : IsPGroup p Q₂ := P₂.isPGroup'.map N₂.subtype
    rcases hq.dvd_mul.mp hdvd' with h1 | h2
    · exact (isPGroup_iff_prime_dvd hp.out).mp hQ₁p q hq h1
    · exact (isPGroup_iff_prime_dvd hp.out).mp hQ₂p q hq h2
  have hQ'idx : ¬ p ∣ Q'.index := by
    let A₁ : Subgroup (M ⧸ Q') := (N₁.subgroupOf M).map (QuotientGroup.mk' Q')
    let A₂ : Subgroup (M ⧸ Q') := (N₂.subgroupOf M).map (QuotientGroup.mk' Q')
    have hN₁n : (N₁.subgroupOf M).Normal := Subgroup.normal_subgroupOf
    have hN₂n : (N₂.subgroupOf M).Normal := Subgroup.normal_subgroupOf
    have hA₁n : A₁.Normal :=
      Subgroup.Normal.map hN₁n (QuotientGroup.mk' Q') (QuotientGroup.mk'_surjective Q')
    have hA₂n : A₂.Normal :=
      Subgroup.Normal.map hN₂n (QuotientGroup.mk' Q') (QuotientGroup.mk'_surjective Q')
    have hsup : A₁ ⊔ A₂ = ⊤ := by
      rw [eq_top_iff]
      intro y _
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Q' y
      have hx : x.1 ∈ N₁ ⊔ N₂ := x.2
      have hmem : ∀ z : G, (hz : z ∈ N₁ ⊔ N₂) → QuotientGroup.mk' Q' ⟨z, hz⟩ ∈ A₁ ⊔ A₂ := by
        intro z hz
        rw [Subgroup.sup_eq_closure] at hz
        refine Subgroup.closure_induction
          (p := fun z hz => QuotientGroup.mk' Q' ⟨z, by
            change z ∈ N₁ ⊔ N₂; rwa [Subgroup.sup_eq_closure]⟩ ∈ A₁ ⊔ A₂)
          ?_ ?_ ?_ ?_ hz
        · intro u hu
          rcases hu with hu1 | hu2
          · exact Subgroup.mem_sup_left (Subgroup.mem_map_of_mem _ hu1)
          · exact Subgroup.mem_sup_right (Subgroup.mem_map_of_mem _ hu2)
        · exact Subgroup.one_mem _
        · intro u v hu hv ihu ihv
          exact Subgroup.mul_mem _ ihu ihv
        · intro u hu ihu
          exact Subgroup.inv_mem _ ihu
      exact hmem x.1 x.2
    have hcard_dvd : Nat.card (M ⧸ Q') ∣ Nat.card A₁ * Nat.card A₂ := by
      have htop : Nat.card (A₁ ⊔ A₂ : Subgroup (M ⧸ Q')) = Nat.card (M ⧸ Q') := by
        rw [hsup, Subgroup.card_top]
      rw [← htop]
      exact card_sup_dvd_mul_of_normal A₁ A₂
    have h1 : ¬ p ∣ Nat.card A₁ := by
      intro hp1
      let f : N₁ →* A₁ :=
        ((QuotientGroup.mk' Q').comp (Subgroup.inclusion le_sup_left)).codRestrict A₁
          (fun a => Subgroup.mem_map_of_mem _ a.2)
      have hf_surj : Function.Surjective f := by
        rintro ⟨y, hy⟩
        rcases hy with ⟨⟨z, hz⟩, hzN, rfl⟩
        exact ⟨⟨z, hzN⟩, rfl⟩
      have hP₁_ker : (P₁ : Subgroup N₁) ≤ f.ker := by
        intro a ha
        rw [MonoidHom.mem_ker]
        apply Subtype.ext
        change (QuotientGroup.mk ⟨a.1, (le_sup_left : N₁ ≤ M) a.2⟩ : M ⧸ Q') = 1
        rw [QuotientGroup.eq_one_iff]
        exact (le_sup_left : Q₁ ≤ Q) (Subgroup.mem_map_of_mem N₁.subtype ha)
      have hcardA1 : Nat.card A₁ ∣ (P₁ : Subgroup N₁).index := by
        have hker : Nat.card (N₁ ⧸ f.ker) = Nat.card A₁ :=
          Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
        rw [← hker]
        exact Subgroup.index_dvd_of_le hP₁_ker
      exact P₁.not_dvd_index (dvd_trans hp1 hcardA1)
    have h2 : ¬ p ∣ Nat.card A₂ := by
      intro hp2
      let f : N₂ →* A₂ :=
        ((QuotientGroup.mk' Q').comp (Subgroup.inclusion le_sup_right)).codRestrict A₂
          (fun a => Subgroup.mem_map_of_mem _ a.2)
      have hf_surj : Function.Surjective f := by
        rintro ⟨y, hy⟩
        rcases hy with ⟨⟨z, hz⟩, hzN, rfl⟩
        exact ⟨⟨z, hzN⟩, rfl⟩
      have hP₂_ker : (P₂ : Subgroup N₂) ≤ f.ker := by
        intro a ha
        rw [MonoidHom.mem_ker]
        apply Subtype.ext
        change (QuotientGroup.mk ⟨a.1, (le_sup_right : N₂ ≤ M) a.2⟩ : M ⧸ Q') = 1
        rw [QuotientGroup.eq_one_iff]
        exact (le_sup_right : Q₂ ≤ Q) (Subgroup.mem_map_of_mem N₂.subtype ha)
      have hcardA2 : Nat.card A₂ ∣ (P₂ : Subgroup N₂).index := by
        have hker : Nat.card (N₂ ⧸ f.ker) = Nat.card A₂ :=
          Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
        rw [← hker]
        exact Subgroup.index_dvd_of_le hP₂_ker
      exact P₂.not_dvd_index (dvd_trans hp2 hcardA2)
    intro hpidx
    have hdvd := dvd_trans hpidx hcard_dvd
    rcases hp.out.dvd_mul.mp hdvd with h | h
    · exact h1 h
    · exact h2 h
  have hPeq : (P : Subgroup M) = Q' := normal_sylow_unique Q' hQ'p hQ'idx P
  rw [hPeq]
  exact hQ'n

lemma fittingSubgroup_mem_set {G : Type*} [Group G] [Finite G] :
    (fittingSubgroup G).Normal ∧ Group.IsNilpotent (fittingSubgroup G) := by
  unfold fittingSubgroup
  refine sSup_mem_of_finite_sup_closed
    {N : Subgroup G | N.Normal ∧ Group.IsNilpotent N} ?_ ?_
  · exact ⟨Subgroup.normal_bot, inferInstance⟩
  · rintro A ⟨hAn, hAnil⟩ B ⟨hBn, hBnil⟩
    exact ⟨Subgroup.sup_normal A B, isNilpotent_sup_of_normal A B⟩

lemma fittingSubgroup_normal {G : Type*} [Group G] [Finite G] :
    (fittingSubgroup G).Normal :=
  fittingSubgroup_mem_set.1

lemma fittingSubgroup_isNilpotent {G : Type*} [Group G] [Finite G] :
    Group.IsNilpotent (fittingSubgroup G) :=
  fittingSubgroup_mem_set.2

lemma le_fittingSubgroup {G : Type*} [Group G] {N : Subgroup G}
    (hN : N.Normal) (hNil : Group.IsNilpotent N) :
    N ≤ fittingSubgroup G :=
  le_sSup ⟨hN, hNil⟩

lemma centralizer_fittingSubgroup_le {G : Type*} [Group G] [Finite G]
    (hsol : Group.IsSolvable G) :
    Subgroup.centralizer (fittingSubgroup G : Set G) ≤ fittingSubgroup G := by
  classical
  let F := fittingSubgroup G
  have hFn : F.Normal := fittingSubgroup_normal
  let C : Subgroup G := Subgroup.centralizer (F : Set G)
  have hCn : C.Normal := inferInstance
  by_contra hnotle
  let q := QuotientGroup.mk' F
  let Cbar : Subgroup (G ⧸ F) := C.map q
  have hCbarn : Cbar.Normal := Subgroup.Normal.map hCn q (QuotientGroup.mk'_surjective F)
  have hCbar_ne : Cbar ≠ ⊥ := by
    intro hbot
    apply hnotle
    intro c hc
    have hmem : q c ∈ (⊥ : Subgroup (G ⧸ F)) := hbot ▸ Subgroup.mem_map_of_mem q hc
    exact (QuotientGroup.eq_one_iff c).mp (Subgroup.mem_bot.mp hmem)
  have : Group.IsSolvable G := hsol
  have : Group.IsSolvable Cbar := inferInstance
  obtain ⟨n, hn⟩ := (Group.isSolvable_def Cbar).mp inferInstance
  have hex_sol : ∃ m : ℕ, derivedSeries Cbar m = ⊥ := ⟨n, hn⟩
  have hex : ∃ k : ℕ, derivedSeries Cbar k ≠ ⊥ ∧ derivedSeries Cbar (k + 1) = ⊥ := by
    have h0 : derivedSeries Cbar 0 ≠ ⊥ := by
      rw [derivedSeries_zero]
      intro htop
      apply hCbar_ne
      rw [eq_bot_iff]
      intro x hx
      have : (⟨x, hx⟩ : Cbar) = 1 := by
        have hmem : (⟨x, hx⟩ : Cbar) ∈ (⊥ : Subgroup Cbar) := htop ▸ trivial
        exact Subgroup.mem_bot.mp hmem
      exact congrArg Subtype.val this
    let m := Nat.find hex_sol
    have hm : derivedSeries Cbar m = ⊥ := Nat.find_spec hex_sol
    have hm_pos : 0 < m := by
      by_contra hle
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos hle
      rw [hm0] at hm
      exact h0 hm
    refine ⟨m - 1, ?_, ?_⟩
    · exact Nat.find_min hex_sol (Nat.sub_lt hm_pos Nat.one_pos)
    · rwa [Nat.sub_add_cancel hm_pos]
  rcases hex with ⟨k, hk_ne, hk_succ⟩
  let A0 : Subgroup Cbar := derivedSeries Cbar k
  have : A0.Characteristic := inferInstance
  let Abar : Subgroup (G ⧸ F) := A0.map Cbar.subtype
  have hAbarn : Abar.Normal := normal_map_of_characteristic Cbar A0
  have hAbar_ne : Abar ≠ ⊥ := by
    intro hbot
    apply hk_ne
    rw [eq_bot_iff]
    intro x hx
    have : x.1 ∈ (⊥ : Subgroup (G ⧸ F)) := hbot ▸ Subgroup.mem_map_of_mem Cbar.subtype hx
    exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp this))
  have hAbar_comm : ∀ a b : Abar, a * b = b * a := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    rcases ha with ⟨a', ha', rfl⟩
    rcases hb with ⟨b', hb', rfl⟩
    apply Subtype.ext
    have hcomm : ⁅a', b'⁆ ∈ derivedSeries Cbar (k + 1) := by
      rw [derivedSeries_succ]
      exact Subgroup.commutator_mem_commutator ha' hb'
    rw [hk_succ, Subgroup.mem_bot] at hcomm
    have hmul : a' * b' = b' * a' := commutatorElement_eq_one_iff_mul_comm.mp hcomm
    simpa using congrArg Cbar.subtype hmul
  let K : Subgroup G := Abar.comap q ⊓ C
  have hKn : K.Normal := Subgroup.normal_inf_normal (H := Abar.comap q) (K := C)
  let f : K →* Abar :=
    (q.comp K.subtype).codRestrict Abar (fun x => x.2.1)
  have hf_ker_le : f.ker ≤ Subgroup.center K := by
    intro x hx
    rw [Subgroup.mem_center_iff]
    intro y
    have hxq : q x.1 = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
    have hxF : x.1 ∈ F := (QuotientGroup.eq_one_iff x.1).mp hxq
    have hyC : y.1 ∈ C := y.2.2
    apply Subtype.ext
    exact (hyC x.1 hxF).symm
  have hAbar_nil : Group.IsNilpotent Abar := by
    let _ : CommGroup Abar := { mul_comm := hAbar_comm }
    infer_instance
  have hK_nil : Group.IsNilpotent K := Subgroup.isNilpotent_of_ker_le_center f hf_ker_le
  have hKleF : K ≤ F := le_fittingSubgroup hKn hK_nil
  apply hAbar_ne
  rw [eq_bot_iff]
  intro y hy
  have hyCbar : y ∈ Cbar := by
    rcases hy with ⟨a', _, rfl⟩
    exact a'.2
  rcases hyCbar with ⟨c, hcC, rfl⟩
  have hcK : c ∈ K := ⟨hy, hcC⟩
  have hcF : c ∈ F := hKleF hcK
  exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff c).mpr hcF)

lemma coreOnPrimes_single_le_fittingSubgroup {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) :
    coreOnPrimes {p} G ≤ fittingSubgroup G := by
  have : Fact p.Prime := ⟨hp⟩
  exact le_fittingSubgroup (coreOnPrimes_normal {p})
    (coreOnPrimes_singleton_isPGroup hp).isNilpotent

lemma fittingSubgroup_characteristic {G : Type*} [Group G] [Finite G] :
    (fittingSubgroup G).Characteristic := by
  have hFn : (fittingSubgroup G).Normal := fittingSubgroup_normal
  have hFnil : Group.IsNilpotent (fittingSubgroup G) := fittingSubgroup_isNilpotent
  refine Subgroup.characteristic_iff_comap_le.mpr fun e => ?_
  apply le_fittingSubgroup inferInstance
  have eSub : ((fittingSubgroup G).comap e.toMonoidHom) ≃* fittingSubgroup G :=
    { toFun := fun x => ⟨e x.1, x.2⟩
      invFun := fun y => ⟨e.symm y.1, by simp [y.2]⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp
      map_mul' := fun x y => by ext; exact map_mul e x.1 y.1 }
  exact (Group.isNilpotent_congr eSub).mpr hFnil

/-! ### Part 2: Functoriality, Sylow Helpers, and Five Class Inclusions -/

private instance semidirectProductFintype {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N}
    [Fintype N] [Fintype G] : Fintype (N ⋊[φ] G) :=
  Fintype.ofEquiv (N × G)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun x => (x.left, x.right)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma conj_pow_eq {G : Type*} [Group G] (g x : G) (n : ℕ) :
    (g * x * g⁻¹) ^ n = g * x ^ n * g⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, ih]
    group

lemma isNilpotent_of_surjective {G H : Type*} [Group G] [Group H] [Group.IsNilpotent G]
    (f : G →* H) (hf : Function.Surjective f) : Group.IsNilpotent H := by
  have e := QuotientGroup.quotientKerEquivOfSurjective f hf
  exact (Group.isNilpotent_congr e).mp inferInstance

lemma orderOf_dvd_natCard {G : Type*} [Group G] [Finite G] (x : G) :
    orderOf x ∣ Nat.card G := by
  have : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  exact orderOf_dvd_card

lemma pow_natCard_eq_one {G : Type*} [Group G] [Finite G] (x : G) :
    x ^ Nat.card G = 1 := by
  have : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  exact pow_card_eq_one

lemma subsingleton_sylow_of_normal {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (hPn : (P : Subgroup G).Normal) : Subsingleton (Sylow p G) := by
  constructor; intro A B
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P A
  obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq G P B
  ext x
  change x ∈ ((g • P : Sylow p G) : Set G) ↔ x ∈ ((h • P : Sylow p G) : Set G)
  rw [Sylow.coe_smul, Sylow.coe_smul]
  have hconj : ∀ (u : G), x ∈ (MulAut.conj u • (P : Set G)) ↔ x ∈ (P : Subgroup G) := by
    intro u; constructor
    · rintro ⟨y, hy, rfl⟩; exact Subgroup.Normal.conj_mem hPn y hy u
    · intro hx
      refine ⟨u⁻¹ * x * u, ?_, by simp [MulAut.conj_apply, mul_assoc]⟩
      change u⁻¹ * x * u ∈ (P : Subgroup G)
      simpa [mul_assoc] using Subgroup.Normal.conj_mem hPn x hx u⁻¹
  rw [hconj g, hconj h]

lemma semidirectProduct_ker_rightHom {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N} :
    (SemidirectProduct.rightHom (N := N) (G := G) (φ := φ)).ker = SemidirectProduct.inl.range := by
  ext x
  rw [MonoidHom.mem_ker, MonoidHom.mem_range]
  constructor
  · intro hx
    refine ⟨x.left, ?_⟩
    apply SemidirectProduct.ext
    · rfl
    · exact hx.symm
  · rintro ⟨v, rfl⟩
    rfl

lemma pow_mem_of_coprime_order {G : Type*} [Group G] (K : Subgroup G)
    {x : G} {m k n : ℕ} (hn : 0 < n) (hcop : Nat.Coprime m n)
    (hxk : x ^ (m * k) ∈ K) (hxn : x ^ n = 1) : x ^ k ∈ K := by
  have hgcd : Nat.gcd m n = 1 := hcop.gcd_eq_one
  obtain ⟨u, hu⟩ : ∃ u : ℕ, m * u % n = 1 % n := by
    refine ⟨(Nat.gcdA m n % n).toNat, ?_⟩
    have hbez : (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n = 1 := by
      have := Nat.gcd_eq_gcd_ab m n
      omega
    have hmod_nonneg : 0 ≤ Nat.gcdA m n % (n : ℤ) :=
      Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr hn.ne')
    have hcoe : ((Nat.gcdA m n % (n : ℤ)).toNat : ℤ) = Nat.gcdA m n % (n : ℤ) :=
      Int.toNat_of_nonneg hmod_nonneg
    have hcong : ((m * (Nat.gcdA m n % (n : ℤ)).toNat : ℕ) : ℤ) % (n : ℤ) = (1 : ℤ) % (n : ℤ) := by
      rw [Nat.cast_mul, hcoe, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      have h1 : (m : ℤ) * Nat.gcdA m n = 1 - (n : ℤ) * Nat.gcdB m n := by linarith
      rw [h1]
      have : (1 - (n : ℤ) * Nat.gcdB m n) % (n : ℤ) = 1 % (n : ℤ) := by
        rw [sub_eq_add_neg, ← mul_neg, Int.add_mul_emod_self_left]
      exact this
    exact Int.ofNat.inj (by simpa [Int.natCast_emod] using hcong)
  by_cases hn1 : n = 1
  · subst hn1
    have hx1 : x = 1 := by simpa using hxn
    simp [hx1, K.one_mem]
  · have h1mod : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1mod] at hu
    have hdiv : m * u = n * (m * u / n) + 1 := by
      have := Nat.div_add_mod (m * u) n
      omega
    have hpow : (x ^ (m * k)) ^ u = x ^ k := by
      rw [← pow_mul, show m * k * u = k * (m * u) by ring, hdiv, mul_add, mul_one, pow_add,
        show k * (n * (m * u / n)) = n * (k * (m * u / n)) by ring, pow_mul, hxn, one_pow,
        one_mul]
    rw [← hpow]
    exact K.pow_mem hxk u

lemma isNilpotent_commute_of_coprime_order {F : Type*} [Group F] [Finite F]
    [Group.IsNilpotent F] {x y : F} (hcop : Nat.Coprime (orderOf x) (orderOf y)) :
    x * y = y * x := by
  have hTFAE := (Group.isNilpotent_of_finite_tfae (G := F)).out 1 5
  obtain ⟨e⟩ := hTFAE.mp inferInstance
  apply e.symm.injective
  rw [map_mul, map_mul]
  ext p P
  have : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  have hfx_dvd : orderOf (e.symm x p P) ∣ orderOf x := by
    have h1 : orderOf (e.symm x) = orderOf x := MulEquiv.orderOf_eq e.symm x
    rw [← h1]
    have hp : (e.symm x p P) ^ orderOf (e.symm x) = 1 := by
      have hpow := congrFun (congrFun (pow_orderOf_eq_one (e.symm x)) p) P
      simpa using hpow
    exact orderOf_dvd_of_pow_eq_one hp
  have hfy_dvd : orderOf (e.symm y p P) ∣ orderOf y := by
    have h1 : orderOf (e.symm y) = orderOf y := MulEquiv.orderOf_eq e.symm y
    rw [← h1]
    have hp : (e.symm y p P) ^ orderOf (e.symm y) = 1 := by
      have hpow := congrFun (congrFun (pow_orderOf_eq_one (e.symm y)) p) P
      simpa using hpow
    exact orderOf_dvd_of_pow_eq_one hp
  obtain ⟨a', ha'⟩ := P.isPGroup' (e.symm x p P)
  obtain ⟨b', hb'⟩ := P.isPGroup' (e.symm y p P)
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow (Nat.prime_of_mem_primeFactors p.2)).mp
    (orderOf_dvd_of_pow_eq_one ha')
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow (Nat.prime_of_mem_primeFactors p.2)).mp
    (orderOf_dvd_of_pow_eq_one hb')
  cases a with
  | zero =>
    have hx1 : e.symm x p P = 1 := orderOf_eq_one_iff.mp (by simpa using ha)
    simp [hx1]
  | succ a =>
    cases b with
    | zero =>
      have hy1 : e.symm y p P = 1 := orderOf_eq_one_iff.mp (by simpa using hb)
      simp [hy1]
    | succ b =>
      exfalso
      have h1 : p.1 ∣ orderOf x := dvd_trans (ha ▸ dvd_pow_self p.1 (Nat.succ_ne_zero a)) hfx_dvd
      have h2 : p.1 ∣ orderOf y := dvd_trans (hb ▸ dvd_pow_self p.1 (Nat.succ_ne_zero b)) hfy_dvd
      exact Nat.Prime.not_dvd_one (Nat.prime_of_mem_primeFactors p.2)
        (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)

lemma fittingSubgroup_subgroup_le {G : Type*} [Group G] [Finite G] (K : Subgroup G) :
    (fittingSubgroup G).subgroupOf K ≤ fittingSubgroup K := by
  have hFn : (fittingSubgroup G).Normal := fittingSubgroup_normal
  have hFnil : Group.IsNilpotent (fittingSubgroup G) := fittingSubgroup_isNilpotent
  refine le_fittingSubgroup Subgroup.normal_subgroupOf ?_
  let f : ((fittingSubgroup G).subgroupOf K) →* fittingSubgroup G :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hf : Function.Injective f := fun a b h => by
    apply Subtype.ext; apply Subtype.ext
    exact congrArg (fun z : fittingSubgroup G => z.1) h
  have e : ((fittingSubgroup G).subgroupOf K) ≃* f.range := MulEquiv.ofBijective
    (f.rangeRestrict) ⟨fun a b h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  exact (Group.isNilpotent_congr e).mpr inferInstance

lemma fittingSubgroup_normal_le {G : Type*} [Group G] [Finite G] (K : Subgroup G) [K.Normal] :
    (fittingSubgroup K).map K.subtype ≤ fittingSubgroup G := by
  have : (fittingSubgroup K).Characteristic := fittingSubgroup_characteristic
  have hNil : Group.IsNilpotent (fittingSubgroup K) := fittingSubgroup_isNilpotent
  refine le_fittingSubgroup (normal_map_of_characteristic K (fittingSubgroup K)) ?_
  have e : fittingSubgroup K ≃* ((fittingSubgroup K).map K.subtype) :=
    (fittingSubgroup K).equivMapOfInjective K.subtype K.subtype_injective
  exact (Group.isNilpotent_congr e.symm).mpr hNil

lemma fittingSubgroup_map_le {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    (f : G →* H) (hf : Function.Surjective f) :
    (fittingSubgroup G).map f ≤ fittingSubgroup H := by
  have hFn : (fittingSubgroup G).Normal := fittingSubgroup_normal
  have hFnil : Group.IsNilpotent (fittingSubgroup G) := fittingSubgroup_isNilpotent
  refine le_fittingSubgroup (Subgroup.Normal.map hFn f hf) ?_
  let g : fittingSubgroup G →* (fittingSubgroup G).map f :=
    (f.comp (fittingSubgroup G).subtype).codRestrict _ (fun x => Subgroup.mem_map_of_mem f x.2)
  have hg : Function.Surjective g := by
    rintro ⟨y, ⟨x, hx, rfl⟩⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  exact isNilpotent_of_surjective g hg

lemma coreOnPrimes_subgroup_le {G : Type*} [Group G] [Finite G] (P : Set ℕ) (K : Subgroup G) :
    (coreOnPrimes P G).subgroupOf K ≤ coreOnPrimes P K := by
  have hPn : (coreOnPrimes P G).Normal := coreOnPrimes_normal P
  refine le_coreOnPrimes P Subgroup.normal_subgroupOf fun p hp hdvd => ?_
  have hdvd' : Nat.card ((coreOnPrimes P G).subgroupOf K) ∣ Nat.card (coreOnPrimes P G) := by
    rw [card_subgroupOf_eq_card_inf]
    exact Subgroup.card_dvd_of_le inf_le_right
  exact coreOnPrimes_prime_mem P hp (dvd_trans hdvd hdvd')

lemma coreOnPrimes_map_le {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    (P : Set ℕ) (f : G →* H) (hf : Function.Surjective f) :
    (coreOnPrimes P G).map f ≤ coreOnPrimes P H := by
  have hPn : (coreOnPrimes P G).Normal := coreOnPrimes_normal P
  refine le_coreOnPrimes P (Subgroup.Normal.map hPn f hf) fun p hp hdvd => ?_
  let g : coreOnPrimes P G →* (coreOnPrimes P G).map f :=
    (f.comp (coreOnPrimes P G).subtype).codRestrict _ (fun x => Subgroup.mem_map_of_mem f x.2)
  have hg : Function.Surjective g := by
    rintro ⟨y, ⟨x, hx, rfl⟩⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hcard_dvd : Nat.card ((coreOnPrimes P G).map f) ∣ Nat.card (coreOnPrimes P G) := by
    have heq : Nat.card (coreOnPrimes P G ⧸ g.ker) = Nat.card ((coreOnPrimes P G).map f) :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective g hg).toEquiv
    rw [← heq]
    exact ⟨Nat.card g.ker, by simpa [Subgroup.index, mul_comm] using g.ker.card_mul_index.symm⟩
  exact coreOnPrimes_prime_mem P hp (dvd_trans hdvd hcard_dvd)

lemma fitQuotExpDivides_subgroup {G : Type*} [Group G] [Finite G] {m : ℕ}
    (hfit : FitQuotExpDivides G m) (K : Subgroup G) :
    FitQuotExpDivides K m := by
  intro x
  exact fittingSubgroup_subgroup_le K (hfit x.1)

lemma fitQuotExpDivides_quotient {G H : Type*} [Group G] [Finite G] [Group H] [Finite H] {m : ℕ}
    (f : G →* H) (hf : Function.Surjective f) (hfit : FitQuotExpDivides G m) :
    FitQuotExpDivides H m := by
  intro y
  obtain ⟨x, rfl⟩ := hf y
  rw [← map_pow]
  exact fittingSubgroup_map_le f hf (Subgroup.mem_map_of_mem f (hfit x))

lemma exists_conj_sylow_le {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (K : Subgroup G) (hidx : ¬ p ∣ K.index) (P : Sylow p G) :
    ∃ g : G, ((g • P : Sylow p G) : Subgroup G) ≤ K := by
  let PK : Sylow p K := Classical.arbitrary _
  let Q : Subgroup G := (PK : Subgroup K).map K.subtype
  have hQp : IsPGroup p Q := PK.isPGroup'.map K.subtype
  have hQcard : Nat.card Q = Nat.card PK :=
    Nat.card_congr ((PK : Subgroup K).equivMapOfInjective K.subtype K.subtype_injective).toEquiv.symm
  have hQidx : ¬ p ∣ Q.index := by
    have h1 : Nat.card Q * Q.index = Nat.card G := Q.card_mul_index
    have h2 : Nat.card K * K.index = Nat.card G := K.card_mul_index
    have h3 : Nat.card PK * (PK : Subgroup K).index = Nat.card K := Subgroup.card_mul_index _
    have hmul : Nat.card Q * Q.index = Nat.card Q * ((PK : Subgroup K).index * K.index) := by
      rw [h1, ← h2, ← h3, hQcard, mul_assoc]
    have hidxEq : Q.index = (PK : Subgroup K).index * K.index :=
      Nat.eq_of_mul_eq_mul_left Nat.card_pos hmul
    rw [hidxEq]
    intro hdvd
    rcases (Fact.out : p.Prime).dvd_mul.mp hdvd with h | h
    · exact PK.not_dvd_index h
    · exact hidx h
  obtain ⟨P', hQP'⟩ := hQp.exists_le_sylow
  have hcardEq : Nat.card (P' : Subgroup G) = Nat.card Q := by
    obtain ⟨j, hj⟩ := hQp.exists_card_eq
    obtain ⟨k, hk⟩ := P'.isPGroup'.exists_card_eq
    have hdvd : p ^ j ∣ p ^ k := hj ▸ hk ▸ Subgroup.card_dvd_of_le hQP'
    have hjk : j ≤ k := (Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt).mp hdvd
    have hmul : p ^ j * Q.index = p ^ k * (P' : Subgroup G).index := by
      rw [← hj, ← hk, Q.card_mul_index, Subgroup.card_mul_index]
    have hsub : Q.index = p ^ (k - j) * (P' : Subgroup G).index := by
      have hpow : p ^ k = p ^ j * p ^ (k - j) := by rw [← pow_add, Nat.add_sub_of_le hjk]
      rw [hpow, mul_assoc] at hmul
      exact Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos j) hmul
    have hkj : k - j = 0 := by
      by_contra hne
      apply hQidx
      rw [hsub]
      exact dvd_mul_of_dvd_left (dvd_pow_self p hne) _
    have hjeq : j = k := by omega
    rw [hk, hj, hjeq]
  have hP'eq : (P' : Subgroup G) = Q :=
    (Subgroup.eq_of_le_of_card_ge hQP' (le_of_eq hcardEq)).symm
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P P'
  refine ⟨g, ?_⟩
  rw [hg, hP'eq]
  exact Subgroup.map_subtype_le _

lemma sylow_le_normal_of_coprime_index {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (K : Subgroup G) [K.Normal] (hidx : ¬ p ∣ K.index) (P : Sylow p G) :
    (P : Subgroup G) ≤ K := by
  obtain ⟨g, hg⟩ := exists_conj_sylow_le K hidx P
  intro x hx
  have hgx : g * x * g⁻¹ ∈ ((g • P : Sylow p G) : Subgroup G) := by
    change (MulAut.conj g) x ∈ ((g • P : Sylow p G) : Set G)
    rw [Sylow.coe_smul]
    exact ⟨x, hx, rfl⟩
  have hmem : g * x * g⁻¹ ∈ K := hg hgx
  simpa [mul_assoc] using Subgroup.Normal.conj_mem ‹K.Normal› (g * x * g⁻¹) hmem g⁻¹

lemma sylow_quotient_lift {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    {p : ℕ} [Fact p.Prime] (Pbar : Sylow p (G ⧸ N)) :
    ∃ P : Sylow p G, (P : Subgroup G).map (QuotientGroup.mk' N) = Pbar := by
  let P₀ : Sylow p G := Classical.arbitrary _
  let q := QuotientGroup.mk' N
  let Q : Subgroup (G ⧸ N) := (P₀ : Subgroup G).map q
  have hQp : IsPGroup p Q := P₀.isPGroup'.map q
  have hQidx : ¬ p ∣ Q.index := by
    have hle : (P₀ : Subgroup G) ≤ Q.comap q := Subgroup.le_comap_map q P₀
    have hidx_eq : Q.index = (Q.comap q).index :=
      (Subgroup.index_comap_of_surjective Q (QuotientGroup.mk'_surjective N)).symm
    rw [hidx_eq]
    intro hdvd
    exact P₀.not_dvd_index (dvd_trans hdvd (Subgroup.index_dvd_of_le hle))
  obtain ⟨P', hQP'⟩ := hQp.exists_le_sylow
  have hcardEq : Nat.card (P' : Subgroup (G ⧸ N)) = Nat.card Q := by
    obtain ⟨j, hj⟩ := hQp.exists_card_eq
    obtain ⟨k, hk⟩ := P'.isPGroup'.exists_card_eq
    have hdvd : p ^ j ∣ p ^ k := hj ▸ hk ▸ Subgroup.card_dvd_of_le hQP'
    have hjk : j ≤ k := (Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt).mp hdvd
    have hmul : p ^ j * Q.index = p ^ k * (P' : Subgroup (G ⧸ N)).index := by
      rw [← hj, ← hk, Q.card_mul_index, Subgroup.card_mul_index]
    have hsub : Q.index = p ^ (k - j) * (P' : Subgroup (G ⧸ N)).index := by
      have hpow : p ^ k = p ^ j * p ^ (k - j) := by rw [← pow_add, Nat.add_sub_of_le hjk]
      rw [hpow, mul_assoc] at hmul
      exact Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos j) hmul
    have hkj : k - j = 0 := by
      by_contra hne
      apply hQidx
      rw [hsub]
      exact dvd_mul_of_dvd_left (dvd_pow_self p hne) _
    rw [hk, hj, show j = k by omega]
  have hP'eq : (P' : Subgroup (G ⧸ N)) = Q :=
    (Subgroup.eq_of_le_of_card_ge hQP' (le_of_eq hcardEq)).symm
  obtain ⟨gbar, hgbar⟩ := MulAction.exists_smul_eq (G ⧸ N) P' Pbar
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N gbar
  refine ⟨g • P₀, ?_⟩
  rw [← hgbar]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change x ∈ ((g • P₀ : Sylow p G) : Set G) at hx
    rw [Sylow.coe_smul] at hx
    rcases hx with ⟨z, hz, rfl⟩
    change q (g * z * g⁻¹) ∈ ((q g • P' : Sylow p (G ⧸ N)) : Set (G ⧸ N))
    rw [Sylow.coe_smul]
    refine ⟨q z, ?_, by simp [MulAut.conj_apply]⟩
    rw [show (P' : Set (G ⧸ N)) = (Q : Set (G ⧸ N)) from congrArg SetLike.coe hP'eq]
    exact Subgroup.mem_map_of_mem q hz
  · intro hy
    change y ∈ ((q g • P' : Sylow p (G ⧸ N)) : Set (G ⧸ N)) at hy
    rw [Sylow.coe_smul] at hy
    rcases hy with ⟨w, hw, rfl⟩
    rw [show (P' : Set (G ⧸ N)) = (Q : Set (G ⧸ N)) from congrArg SetLike.coe hP'eq] at hw
    rcases hw with ⟨z, hz, rfl⟩
    refine ⟨g * z * g⁻¹, ?_, by simp [q, MulAut.conj_apply]⟩
    change g * z * g⁻¹ ∈ ((g • P₀ : Sylow p G) : Set G)
    rw [Sylow.coe_smul]
    exact ⟨z, hz, rfl⟩

lemma inClassC_imp_inClassB {G : Type} [Group G] (h : InClassC G) : InClassB G := h.1

lemma inClassB_imp_inClassO {G : Type} [Group G] [Fintype G] (h : InClassB G) : InClassO G := by
  rcases h with ⟨hsol, hnil, hsup, hcomm, hfit⟩
  refine ⟨hsol, hnil, coreOnPrimes {2, 3} G, ?_, ?_, ?_, ?_⟩
  · intro p hp hdvd
    have hmem := coreOnPrimes_prime_mem {2, 3} hp hdvd
    simpa using hmem
  · rwa [sup_comm]
  · intro b hb x hx
    have h1 := hcomm b hb x hx
    rw [pow_two]
    calc b * b * x * (b * b)⁻¹ = b * (b * x) * (b * b)⁻¹ := by group
      _ = b * (x * b) * (b * b)⁻¹ := by rw [h1]
      _ = (b * x) * b * (b * b)⁻¹ := by group
      _ = (x * b) * b * (b * b)⁻¹ := by rw [h1]
      _ = x := by group
  · intro b
    have h6 : b ^ 6 ∈ fittingSubgroup (coreOnPrimes {2, 3} G) :=
      fitQuotExpDivides_subgroup hfit (coreOnPrimes {2, 3} G) b
    have h12 : b ^ 12 = (b ^ 6) ^ 2 := by rw [← pow_mul]
    rw [h12]
    exact (fittingSubgroup (coreOnPrimes {2, 3} G)).pow_mem h6 2

lemma inClassO_imp_inClassI {G : Type} [Group G] [Fintype G] (h : InClassO G) : InClassI G := by
  rcases h with ⟨hsol, hnil5, B₀, hB0small, hsup, hsqcomm, hfitB0⟩
  let P5 := coreOnPrimes {p | 5 ≤ p} G
  have hP5n : P5.Normal := coreOnPrimes_normal {p | 5 ≤ p}
  have hcop : Nat.Coprime (Nat.card P5) (Nat.card B₀) := by
    by_contra hnc
    obtain ⟨p, hp, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hge5 : 5 ≤ p := coreOnPrimes_prime_mem {p | 5 ≤ p} hp h1
    rcases hB0small p hp h2 with rfl | rfl <;> omega
  have hinf : P5 ⊓ B₀ = ⊥ := inf_eq_bot_of_coprime_card hcop
  have hcardG : Nat.card G = Nat.card P5 * Nat.card B₀ := by
    have := card_sup_mul_card_inf_of_normal B₀ P5
    rw [sup_comm, hsup, inf_comm, hinf, Subgroup.card_top, Subgroup.card_bot, mul_one, mul_comm] at this
    exact this
  have hP5idx : P5.index = Nat.card B₀ := by
    have := P5.card_mul_index
    rw [hcardG] at this
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos this
  have hB0idx : B₀.index = Nat.card P5 := by
    have := B₀.card_mul_index
    rw [hcardG, mul_comm (Nat.card P5)] at this
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos this
  -- K = B₀ ⊓ centralizer P5 is normal in G and contained in coreOnPrimes {2, 3} G
  let K : Subgroup G := B₀ ⊓ Subgroup.centralizer (P5 : Set G)
  have hCnorm : (Subgroup.centralizer (P5 : Set G)).Normal := inferInstance
  have hKn : K.Normal := by
    constructor
    intro x hx g
    have hmem : g ∈ P5 ⊔ B₀ := hsup.symm ▸ trivial
    rw [Subgroup.sup_eq_closure] at hmem
    refine Subgroup.closure_induction
      (p := fun g _ => ∀ y ∈ K, g * y * g⁻¹ ∈ K)
      ?_ ?_ ?_ ?_ hmem x hx
    · intro u hu y hy
      rcases hu with huP5 | huB0
      · have hcomm : u * y = y * u := hy.2 u huP5
        have : u * y * u⁻¹ = y := by rw [hcomm, mul_inv_cancel_right]
        rwa [this]
      · exact ⟨B₀.mul_mem (B₀.mul_mem huB0 hy.1) (B₀.inv_mem huB0),
          Subgroup.Normal.conj_mem hCnorm y hy.2 u⟩
    · intro y hy; simpa using hy
    · intro u v _ _ ihu ihv y hy
      simpa [mul_assoc] using ihu (v * y * v⁻¹) (ihv y hy)
    · intro u hu ihu y hy
      have hord : 0 < orderOf u := orderOf_pos u
      have hpow : ∀ k : ℕ, ∀ z ∈ K, u ^ k * z * (u ^ k)⁻¹ ∈ K := by
        intro k
        induction k with
        | zero => intro z hz; simpa using hz
        | succ k ih =>
          intro z hz
          have := ihu (u ^ k * z * (u ^ k)⁻¹) (ih z hz)
          simpa [pow_succ', mul_assoc] using this
      have hinv : u ^ (orderOf u - 1) = u⁻¹ := by
        apply eq_inv_of_mul_eq_one_right
        rw [← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one]
      have := hpow (orderOf u - 1) y hy
      rwa [hinv] at this
  have hKleR : K ≤ coreOnPrimes {2, 3} G := by
    refine le_coreOnPrimes {2, 3} hKn fun p hp hdvd => ?_
    have hdvd' : p ∣ Nat.card B₀ := dvd_trans hdvd (Subgroup.card_dvd_of_le inf_le_left)
    simpa using hB0small p hp hdvd'
  have hsqK : ∀ b ∈ B₀, b ^ 2 ∈ K := by
    intro b hb
    refine ⟨B₀.pow_mem hb 2, ?_⟩
    intro x hx
    have h1 := hsqcomm b hb x hx
    have : b ^ 2 * x = x * b ^ 2 := by
      have := congrArg (· * b ^ 2) h1
      simpa [mul_assoc] using this
    exact this.symm
  have hKB0_2group : IsPGroup 2 (B₀ ⧸ K.subgroupOf B₀) := by
    rw [isPGroup_iff_prime_dvd Nat.prime_two]
    intro q hq hdvd
    -- Every element of B₀ / K has order dividing 2
    have hsq : ∀ y : B₀ ⧸ K.subgroupOf B₀, y ^ 2 = 1 := by
      intro y
      obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (K.subgroupOf B₀) y
      rw [← map_pow]
      change (QuotientGroup.mk (b ^ 2) : B₀ ⧸ K.subgroupOf B₀) = 1
      rw [QuotientGroup.eq_one_iff]
      exact hsqK b.1 b.2
    have : Fact q.Prime := ⟨hq⟩
    have : Fintype (B₀ ⧸ K.subgroupOf B₀) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card] at hdvd
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card q hdvd
    have hdvd2 : q ∣ 2 := hy ▸ orderOf_dvd_of_pow_eq_one (hsq y)
    exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hdvd2
  have hFKle : (fittingSubgroup K).map K.subtype ≤ fittingSubgroup G :=
    fittingSubgroup_normal_le K
  refine ⟨hsol, ?_, ?_, ?_, ?_, ?_⟩
  · -- Normal Sylow 5
    intro P
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have h5idx : ¬ 5 ∣ P5.index := by
      rw [hP5idx]
      intro hdvd
      rcases hB0small 5 (by decide) hdvd with h | h <;> omega
    have hPle : (P : Subgroup G) ≤ P5 := sylow_le_normal_of_coprime_index P5 h5idx P
    let P' : Sylow 5 P5 :=
      { toSubgroup := (P : Subgroup G).subgroupOf P5
        isPGroup' := by
          rw [isPGroup_iff_prime_dvd (by decide)]
          intro q hq hdvd
          rw [card_subgroupOf_eq_card_inf, inf_eq_right.mpr hPle] at hdvd
          exact (isPGroup_iff_prime_dvd (by decide)).mp P.isPGroup' q hq hdvd
        is_maximal' := by
          intro Q hQp hle
          have hQmap : IsPGroup 5 (Q.map P5.subtype) := hQp.map P5.subtype
          have hPleQ : (P : Subgroup G) ≤ Q.map P5.subtype := by
            intro x hx
            exact ⟨⟨x, hPle hx⟩, hle hx, rfl⟩
          have heq := P.is_maximal' hQmap hPleQ
          apply le_antisymm _ hle
          intro y hy
          have : y.1 ∈ (P : Subgroup G) := heq ▸ Subgroup.mem_map_of_mem P5.subtype hy
          exact this }
    have hTFAE : Group.IsNilpotent P5 ↔
        ∀ (q : ℕ) (_ : Fact q.Prime) (Q : Sylow q P5), (↑Q : Subgroup P5).Normal :=
      (Group.isNilpotent_of_finite_tfae (G := P5)).out 1 4
    have hP'n : (P' : Subgroup P5).Normal := hTFAE.mp hnil5 5 inferInstance P'
    have : Subsingleton (Sylow 5 P5) := subsingleton_sylow_of_normal P' hP'n
    have : (P' : Subgroup P5).Characteristic := Sylow.characteristic_of_subsingleton P'
    have hmap : (P' : Subgroup P5).map P5.subtype = P := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx; exact ⟨⟨x, hPle hx⟩, hx, rfl⟩
    rw [← hmap]
    exact normal_map_of_characteristic P5 P'
  · -- ¬ 3 ∣ (coreOnPrimes {2, 3} G).index
    intro h3
    have hKidx : K.index = Nat.card P5 * (K.subgroupOf B₀).index := by
      have h1 : Nat.card K * K.index = Nat.card P5 * Nat.card B₀ := by
        rw [K.card_mul_index, hcardG]
      have h2 : Nat.card (K.subgroupOf B₀) = Nat.card K := by
        rw [card_subgroupOf_eq_card_inf, inf_eq_right.mpr inf_le_left]
      have h3' : Nat.card K * (K.subgroupOf B₀).index = Nat.card B₀ := by
        rw [← h2]; exact Subgroup.card_mul_index _
      have h4 : Nat.card K * K.index = Nat.card K * (Nat.card P5 * (K.subgroupOf B₀).index) := by
        rw [h1, ← h3']; ring
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h4
    have h3K : 3 ∣ K.index := dvd_trans h3 (Subgroup.index_dvd_of_le hKleR)
    rw [hKidx] at h3K
    rcases Nat.prime_three.dvd_mul.mp h3K with h3P5 | h3Q
    · have hge5 : 5 ≤ 3 := coreOnPrimes_prime_mem {p | 5 ≤ p} Nat.prime_three h3P5
      omega
    · have := (isPGroup_iff_prime_dvd Nat.prime_two).mp hKB0_2group 3 Nat.prime_three h3Q
      omega
  · -- ∀ (P : Sylow 2 G) (x : P), x ^ 2 ∈ coreOnPrimes {2, 3} G
    intro P x
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h2idx : ¬ 2 ∣ B₀.index := by
      rw [hB0idx]
      intro hdvd
      have hge5 : 5 ≤ 2 := coreOnPrimes_prime_mem {p | 5 ≤ p} Nat.prime_two hdvd
      omega
    obtain ⟨g, hg⟩ := exists_conj_sylow_le B₀ h2idx P
    have hgx : g * x.1 * g⁻¹ ∈ B₀ := by
      apply hg
      change (MulAut.conj g) x.1 ∈ ((g • P : Sylow 2 G) : Set G)
      rw [Sylow.coe_smul]
      exact ⟨x.1, x.2, rfl⟩
    have hsq : (g * x.1 * g⁻¹) ^ 2 ∈ coreOnPrimes {2, 3} G := hKleR (hsqK _ hgx)
    have hconj : (g * x.1 * g⁻¹) ^ 2 = g * x.1 ^ 2 * g⁻¹ := conj_pow_eq g x.1 2
    rw [hconj] at hsq
    simpa [mul_assoc] using Subgroup.Normal.conj_mem (coreOnPrimes_normal {2, 3}) _ hsq g⁻¹
  · -- ∀ (P : Sylow 2 G) (x : P), x ^ 4 ∈ fittingSubgroup G
    intro P x
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h2idx : ¬ 2 ∣ B₀.index := by
      rw [hB0idx]
      intro hdvd
      have hge5 : 5 ≤ 2 := coreOnPrimes_prime_mem {p | 5 ≤ p} Nat.prime_two hdvd
      omega
    obtain ⟨g, hg⟩ := exists_conj_sylow_le B₀ h2idx P
    let y : G := g * x.1 * g⁻¹
    have hyB0 : y ∈ B₀ := by
      apply hg
      change (MulAut.conj g) x.1 ∈ ((g • P : Sylow 2 G) : Set G)
      rw [Sylow.coe_smul]
      exact ⟨x.1, x.2, rfl⟩
    obtain ⟨k, hk⟩ := P.isPGroup' x
    have hy_pow : (⟨y, hyB0⟩ : B₀) ^ (2 ^ k) = 1 := by
      apply Subtype.ext
      change y ^ (2 ^ k) = 1
      have : y ^ (2 ^ k) = g * x.1 ^ (2 ^ k) * g⁻¹ := conj_pow_eq g x.1 (2 ^ k)
      rw [this, show x.1 ^ (2 ^ k) = 1 from congrArg Subtype.val hk]
      group
    have hy12 : (⟨y, hyB0⟩ : B₀) ^ (3 * 4) ∈ fittingSubgroup B₀ := by
      simpa using hfitB0 ⟨y, hyB0⟩
    have hcop3 : Nat.Coprime 3 (2 ^ k) :=
      Nat.Coprime.pow_right k (by decide)
    have hy4_B0 : (⟨y, hyB0⟩ : B₀) ^ 4 ∈ fittingSubgroup B₀ :=
      pow_mem_of_coprime_order (fittingSubgroup B₀) (pow_pos (by decide) k) hcop3 hy12 hy_pow
    have hy4_K : y ^ 4 ∈ K := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
      exact K.pow_mem (hsqK y hyB0) 2
    have hy4_FK : (⟨y ^ 4, hy4_K⟩ : K) ∈ fittingSubgroup K := by
      have hle : (fittingSubgroup B₀).subgroupOf (K.subgroupOf B₀) ≤ fittingSubgroup (K.subgroupOf B₀) :=
        fittingSubgroup_subgroup_le (K.subgroupOf B₀)
      let e : K.subgroupOf B₀ ≃* K :=
        { toFun := fun z => ⟨z.1.1, z.2⟩
          invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
      have hmem1 : (⟨⟨y ^ 4, B₀.pow_mem hyB0 4⟩, hy4_K⟩ : K.subgroupOf B₀) ∈
          fittingSubgroup (K.subgroupOf B₀) := hle hy4_B0
      have hmap := fittingSubgroup_map_le e.toMonoidHom e.surjective
      exact hmap ⟨⟨⟨y ^ 4, B₀.pow_mem hyB0 4⟩, hy4_K⟩, hmem1, rfl⟩
    have hy4_FG : y ^ 4 ∈ fittingSubgroup G :=
      hFKle (Subgroup.mem_map_of_mem K.subtype hy4_FK)
    have hconj : y ^ 4 = g * x.1 ^ 4 * g⁻¹ := conj_pow_eq g x.1 4
    rw [hconj] at hy4_FG
    simpa [mul_assoc] using Subgroup.Normal.conj_mem fittingSubgroup_normal _ hy4_FG g⁻¹
  · -- ∀ (P : Sylow 3 G) (x : P), x ^ 3 ∈ fittingSubgroup G
    intro P x
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h3idx : ¬ 3 ∣ B₀.index := by
      rw [hB0idx]
      intro hdvd
      have hge5 : 5 ≤ 3 := coreOnPrimes_prime_mem {p | 5 ≤ p} Nat.prime_three hdvd
      omega
    obtain ⟨g, hg⟩ := exists_conj_sylow_le B₀ h3idx P
    let y : G := g * x.1 * g⁻¹
    have hyB0 : y ∈ B₀ := by
      apply hg
      change (MulAut.conj g) x.1 ∈ ((g • P : Sylow 3 G) : Set G)
      rw [Sylow.coe_smul]
      exact ⟨x.1, x.2, rfl⟩
    obtain ⟨k, hk⟩ := P.isPGroup' x
    have hy_pow : (⟨y, hyB0⟩ : B₀) ^ (3 ^ k) = 1 := by
      apply Subtype.ext
      change y ^ (3 ^ k) = 1
      have : y ^ (3 ^ k) = g * x.1 ^ (3 ^ k) * g⁻¹ := conj_pow_eq g x.1 (3 ^ k)
      rw [this, show x.1 ^ (3 ^ k) = 1 from congrArg Subtype.val hk]
      group
    have hy12 : (⟨y, hyB0⟩ : B₀) ^ (4 * 3) ∈ fittingSubgroup B₀ := by
      simpa using hfitB0 ⟨y, hyB0⟩
    have hcop4 : Nat.Coprime 4 (3 ^ k) :=
      Nat.Coprime.pow_right k (by decide)
    have hy3_B0 : (⟨y, hyB0⟩ : B₀) ^ 3 ∈ fittingSubgroup B₀ :=
      pow_mem_of_coprime_order (fittingSubgroup B₀) (pow_pos (by decide) k) hcop4 hy12 hy_pow
    have hy_K : y ∈ K := by
      have hcop2 : Nat.Coprime 2 (3 ^ k) := Nat.Coprime.pow_right k (by decide)
      have hy_powG : y ^ (3 ^ k) = 1 := congrArg Subtype.val hy_pow
      simpa using pow_mem_of_coprime_order K (pow_pos (by decide) k) hcop2
        (by simpa using hsqK y hyB0 : y ^ (2 * 1) ∈ K) hy_powG
    have hy3_K : y ^ 3 ∈ K := K.pow_mem hy_K 3
    have hy3_FK : (⟨y ^ 3, hy3_K⟩ : K) ∈ fittingSubgroup K := by
      have hle : (fittingSubgroup B₀).subgroupOf (K.subgroupOf B₀) ≤ fittingSubgroup (K.subgroupOf B₀) :=
        fittingSubgroup_subgroup_le (K.subgroupOf B₀)
      let e : K.subgroupOf B₀ ≃* K :=
        { toFun := fun z => ⟨z.1.1, z.2⟩
          invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
      have hmem1 : (⟨⟨y ^ 3, B₀.pow_mem hyB0 3⟩, hy3_K⟩ : K.subgroupOf B₀) ∈
          fittingSubgroup (K.subgroupOf B₀) := hle hy3_B0
      have hmap := fittingSubgroup_map_le e.toMonoidHom e.surjective
      exact hmap ⟨⟨⟨y ^ 3, B₀.pow_mem hyB0 3⟩, hy3_K⟩, hmem1, rfl⟩
    have hy3_FG : y ^ 3 ∈ fittingSubgroup G :=
      hFKle (Subgroup.mem_map_of_mem K.subtype hy3_FK)
    have hconj : y ^ 3 = g * x.1 ^ 3 * g⁻¹ := conj_pow_eq g x.1 3
    rw [hconj] at hy3_FG
    simpa [mul_assoc] using Subgroup.Normal.conj_mem fittingSubgroup_normal _ hy3_FG g⁻¹

lemma inClassB_imp_inClassJ {G : Type} [Group G] [Fintype G] (h : InClassB G) : InClassJ G := by
  rcases h with ⟨hsol, hnil5, hsup, hcomm, hfit⟩
  let B₀ := coreOnPrimes {2, 3} G
  let P₅ := coreOnPrimes {5} G
  let Q := coreOnPrimes {p | 7 ≤ p} G
  let P5p := coreOnPrimes {p | 5 ≤ p} G
  have hB0n : B₀.Normal := coreOnPrimes_normal {2, 3}
  have hP5n : P₅.Normal := coreOnPrimes_normal {5}
  have hQn : Q.Normal := coreOnPrimes_normal {p | 7 ≤ p}
  have hP5pn : P5p.Normal := coreOnPrimes_normal {p | 5 ≤ p}
  have hP5le : P₅ ≤ P5p := by
    refine le_coreOnPrimes {p | 5 ≤ p} hP5n fun p hp hdvd => ?_
    have : p = 5 := Set.mem_singleton_iff.mp (coreOnPrimes_prime_mem {5} hp hdvd)
    change 5 ≤ p; omega
  have hQle : Q ≤ P5p := by
    refine le_coreOnPrimes {p | 5 ≤ p} hQn fun p hp hdvd => ?_
    have : 7 ≤ p := coreOnPrimes_prime_mem {p | 7 ≤ p} hp hdvd
    change 5 ≤ p; omega
  have hP5Q_eq : P₅ ⊔ Q = P5p := by
    apply le_antisymm (sup_le hP5le hQle)
    -- P5p is nilpotent, so every Sylow p-subgroup of P5p is characteristic in P5p (normal in G)
    -- and either p = 5 (so ≤ P₅) or p ≥ 7 (so ≤ Q)
    have hTFAE := (Group.isNilpotent_of_finite_tfae (G := P5p)).out 1 5
    obtain ⟨e⟩ := hTFAE.mp hnil5
    intro x hx
    let x' : P5p := ⟨x, hx⟩
    -- Express x' as product of its Sylow components via e
    have hmem_sylow : ∀ (p : (Nat.card P5p).primeFactors) (P : Sylow p.1 P5p),
        (P : Subgroup P5p).map P5p.subtype ≤ P₅ ⊔ Q := by
      intro p P
      have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
      have : Fact p.1.Prime := ⟨hp⟩
      have hTFAE : Group.IsNilpotent P5p ↔
          ∀ (q : ℕ) (_ : Fact q.Prime) (Q : Sylow q P5p), (↑Q : Subgroup P5p).Normal :=
        (Group.isNilpotent_of_finite_tfae (G := P5p)).out 1 4
      have hPn : (P : Subgroup P5p).Normal := hTFAE.mp hnil5 p.1 inferInstance P
      have : Subsingleton (Sylow p.1 P5p) := subsingleton_sylow_of_normal P hPn
      have : (P : Subgroup P5p).Characteristic := Sylow.characteristic_of_subsingleton P
      have hmapN : ((P : Subgroup P5p).map P5p.subtype).Normal := normal_map_of_characteristic P5p P
      have hp5 : 5 ≤ p.1 := coreOnPrimes_prime_mem {p | 5 ≤ p} hp
        (Nat.dvd_of_mem_primeFactors p.2)
      have hQp : IsPGroup p.1 ((P : Subgroup P5p).map P5p.subtype) := P.isPGroup'.map P5p.subtype
      by_cases h5 : p.1 = 5
      · refine le_trans (le_coreOnPrimes {5} hmapN fun q hq hdvd => ?_) le_sup_left
        have := (isPGroup_iff_prime_dvd hp).mp hQp q hq hdvd
        simpa [h5] using this
      · have h7 : 7 ≤ p.1 := by
          have hne6 : p.1 ≠ 6 := fun h6 => by rw [h6] at hp; exact absurd hp (by decide)
          omega
        refine le_trans (le_coreOnPrimes {p | 7 ≤ p} hmapN fun q hq hdvd => ?_) le_sup_right
        have := (isPGroup_iff_prime_dvd hp).mp hQp q hq hdvd
        simpa [this] using h7
    -- Since P₅ ⊔ Q ≤ P5p and every Sylow p-subgroup of P5p lies in (P₅ ⊔ Q).subgroupOf P5p,
    -- the index of (P₅ ⊔ Q).subgroupOf P5p in P5p is coprime to every prime dividing |P5p|, hence 1!
    let H : Subgroup P5p := (P₅ ⊔ Q).subgroupOf P5p
    have hHtop : H = ⊤ := by
      rw [Subgroup.eq_top_iff']
      have hidx1 : H.index = 1 := by
        by_contra hne
        obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
        have : Fact p.Prime := ⟨hp⟩
        have hp_card : p ∣ Nat.card P5p := dvd_trans hdvd (Subgroup.index_dvd_card H)
        let P : Sylow p P5p := Classical.arbitrary _
        have hPleH : (P : Subgroup P5p) ≤ H := by
          intro z hz
          exact hmem_sylow ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hp_card, Nat.card_pos.ne'⟩⟩ P
            (Subgroup.mem_map_of_mem P5p.subtype hz)
        exact P.not_dvd_index (dvd_trans hdvd (Subgroup.index_dvd_of_le hPleH))
      have hcardEq : Nat.card H = Nat.card P5p := by
        have := H.card_mul_index
        rw [hidx1, mul_one] at this
        exact this
      intro z
      have hEq : H = ⊤ := Subgroup.eq_top_of_card_eq H hcardEq
      rw [hEq]; trivial
    have : x' ∈ H := by rw [hHtop]; trivial
    exact this
  refine ⟨hsol, B₀, P₅, Q, ?_, coreOnPrimes_singleton_isPGroup (by decide), ?_,
    Subgroup.sup_normal B₀ P₅, ?_, ?_, fitQuotExpDivides_subgroup hfit B₀⟩
  · intro p hp hdvd; simpa using coreOnPrimes_prime_mem {2, 3} hp hdvd
  · intro p hp hdvd; exact coreOnPrimes_prime_mem {p | 7 ≤ p} hp hdvd
  · intro b hb x hx; exact hcomm b hb x (hP5le hx)
  · rw [sup_assoc, hP5Q_eq, hsup]

lemma inClassJ_normal_parts {G : Type} [Group G] [Fintype G]
    {B₀ P₅ Q : Subgroup G}
    (hB0small : IsSmallGroup B₀) (hP5 : IsPGroup 5 P₅)
    (hQ : ∀ p : ℕ, p.Prime → p ∣ Nat.card Q → 7 ≤ p)
    (hMn : (B₀ ⊔ P₅).Normal)
    (hcomm : ∀ b ∈ B₀, ∀ x ∈ P₅, b * x = x * b)
    (hsup : (B₀ ⊔ P₅) ⊔ Q = ⊤) :
    B₀.Normal ∧ P₅.Normal ∧
    (∀ p : ℕ, p.Prime → p ∣ B₀.index → 5 ≤ p) ∧
    (∀ p : ℕ, p.Prime → p ∣ (B₀ ⊔ P₅).index → 7 ≤ p) := by
  let M := B₀ ⊔ P₅
  have hB0_nM : (B₀.subgroupOf M).Normal := by
    constructor
    rintro ⟨x, hxM⟩ hxB ⟨g, hgM⟩
    change g * x * g⁻¹ ∈ B₀
    change g ∈ B₀ ⊔ P₅ at hgM
    rw [Subgroup.sup_eq_closure] at hgM
    refine Subgroup.closure_induction
      (p := fun g _ => ∀ y ∈ B₀, g * y * g⁻¹ ∈ B₀)
      ?_ ?_ ?_ ?_ hgM x hxB
    · intro u hu y hy
      rcases hu with huB | huP
      · exact B₀.mul_mem (B₀.mul_mem huB hy) (B₀.inv_mem huB)
      · have := hcomm y hy u huP
        have h1 : u * y * u⁻¹ = y := by rw [← this, mul_inv_cancel_right]
        rwa [h1]
    · intro y hy; simpa using hy
    · intro u v _ _ ihu ihv y hy
      simpa [mul_assoc] using ihu (v * y * v⁻¹) (ihv y hy)
    · intro u _ ihu y hy
      have hord : 0 < orderOf u := orderOf_pos u
      have hpow : ∀ k : ℕ, ∀ z ∈ B₀, u ^ k * z * (u ^ k)⁻¹ ∈ B₀ := by
        intro k; induction k with
        | zero => intro z hz; simpa using hz
        | succ k ih =>
          intro z hz
          simpa [pow_succ', mul_assoc] using ihu (u ^ k * z * (u ^ k)⁻¹) (ih z hz)
      have hinv : u ^ (orderOf u - 1) = u⁻¹ := by
        apply eq_inv_of_mul_eq_one_right
        rw [← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one]
      have := hpow (orderOf u - 1) y hy
      rwa [hinv] at this
  have hP5_nM : (P₅.subgroupOf M).Normal := by
    constructor
    rintro ⟨x, hxM⟩ hxP ⟨g, hgM⟩
    change g * x * g⁻¹ ∈ P₅
    change g ∈ B₀ ⊔ P₅ at hgM
    rw [Subgroup.sup_eq_closure] at hgM
    refine Subgroup.closure_induction
      (p := fun g _ => ∀ y ∈ P₅, g * y * g⁻¹ ∈ P₅)
      ?_ ?_ ?_ ?_ hgM x hxP
    · intro u hu y hy
      rcases hu with huB | huP
      · have := hcomm u huB y hy
        have h1 : u * y * u⁻¹ = y := by rw [this, mul_inv_cancel_right]
        rwa [h1]
      · exact P₅.mul_mem (P₅.mul_mem huP hy) (P₅.inv_mem huP)
    · intro y hy; simpa using hy
    · intro u v _ _ ihu ihv y hy
      simpa [mul_assoc] using ihu (v * y * v⁻¹) (ihv y hy)
    · intro u _ ihu y hy
      have hord : 0 < orderOf u := orderOf_pos u
      have hpow : ∀ k : ℕ, ∀ z ∈ P₅, u ^ k * z * (u ^ k)⁻¹ ∈ P₅ := by
        intro k; induction k with
        | zero => intro z hz; simpa using hz
        | succ k ih =>
          intro z hz
          simpa [pow_succ', mul_assoc] using ihu (u ^ k * z * (u ^ k)⁻¹) (ih z hz)
      have hinv : u ^ (orderOf u - 1) = u⁻¹ := by
        apply eq_inv_of_mul_eq_one_right
        rw [← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one]
      have := hpow (orderOf u - 1) y hy
      rwa [hinv] at this
  have hcopBP : Nat.Coprime (Nat.card B₀) (Nat.card P₅) := by
    by_contra hnc
    obtain ⟨p, hp, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have h5 : p = 5 := (isPGroup_iff_prime_dvd (by decide)).mp hP5 p hp h2
    rcases hB0small p hp h1 with rfl | rfl <;> omega
  have hcardM : Nat.card M = Nat.card B₀ * Nat.card P₅ := by
    have h1 := card_sup_mul_card_inf_of_normal (B₀.subgroupOf M) (P₅.subgroupOf M)
    have hsupM : B₀.subgroupOf M ⊔ P₅.subgroupOf M = ⊤ := by
      rw [eq_top_iff]; rintro ⟨x, hx⟩ _
      change x ∈ B₀ ⊔ P₅ at hx
      rw [Subgroup.sup_eq_closure] at hx
      refine Subgroup.closure_induction
        (p := fun z hz => (⟨z, by change z ∈ B₀ ⊔ P₅; rwa [Subgroup.sup_eq_closure]⟩ : M) ∈
          B₀.subgroupOf M ⊔ P₅.subgroupOf M)
        ?_ ?_ ?_ ?_ hx
      · intro u hu
        rcases hu with hB | hP
        · exact Subgroup.mem_sup_left hB
        · exact Subgroup.mem_sup_right hP
      · exact Subgroup.one_mem _
      · intro u v _ _ ihu ihv; exact Subgroup.mul_mem _ ihu ihv
      · intro u _ ihu; exact Subgroup.inv_mem _ ihu
    have hinfM : B₀.subgroupOf M ⊓ P₅.subgroupOf M = ⊥ := by
      rw [eq_bot_iff]; rintro ⟨x, hx⟩ ⟨hxB, hxP⟩
      have hmem : x ∈ B₀ ⊓ P₅ := ⟨hxB, hxP⟩
      rw [inf_eq_bot_of_coprime_card hcopBP, Subgroup.mem_bot] at hmem
      exact Subgroup.mem_bot.mpr (Subtype.ext hmem)
    rw [hsupM, hinfM, Subgroup.card_top, Subgroup.card_bot, mul_one,
      card_subgroupOf_eq_card_inf, card_subgroupOf_eq_card_inf,
      inf_eq_right.mpr le_sup_left, inf_eq_right.mpr le_sup_right] at h1
    exact h1
  have hB0_char : (B₀.subgroupOf M).Characteristic := by
    refine Subgroup.characteristic_iff_comap_le.mpr fun e x hx => ?_
    have hord_dvd : orderOf x ∣ Nat.card B₀ := by
      have : orderOf (e x) = orderOf x := MulEquiv.orderOf_eq e x
      rw [← this]
      have hmem : e x ∈ B₀.subgroupOf M := hx
      have hdvd : orderOf (⟨e x, hmem⟩ : B₀.subgroupOf M) ∣ Nat.card (B₀.subgroupOf M) :=
        orderOf_dvd_natCard _
      rw [card_subgroupOf_eq_card_inf, inf_eq_right.mpr le_sup_left] at hdvd
      simpa using hdvd
    have hidxB : (B₀.subgroupOf M).index = Nat.card P₅ := by
      have := (B₀.subgroupOf M).card_mul_index
      rw [card_subgroupOf_eq_card_inf, inf_eq_right.mpr le_sup_left, hcardM] at this
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos this
    have hq1 : QuotientGroup.mk' (B₀.subgroupOf M) x = 1 := by
      have h1 : orderOf (QuotientGroup.mk' (B₀.subgroupOf M) x) ∣ orderOf x :=
        orderOf_map_dvd _ x
      have h2 : orderOf (QuotientGroup.mk' (B₀.subgroupOf M) x) ∣ Nat.card P₅ := by
        have hord := orderOf_dvd_natCard (QuotientGroup.mk' (B₀.subgroupOf M) x)
        change orderOf (QuotientGroup.mk' (B₀.subgroupOf M) x) ∣ (B₀.subgroupOf M).index at hord
        rwa [hidxB] at hord
      have h3 : orderOf (QuotientGroup.mk' (B₀.subgroupOf M) x) = 1 :=
        Nat.eq_one_of_dvd_one (hcopBP.gcd_eq_one ▸ Nat.dvd_gcd (dvd_trans h1 hord_dvd) h2)
      exact orderOf_eq_one_iff.mp h3
    exact (QuotientGroup.eq_one_iff x).mp hq1
  have hP5_char : (P₅.subgroupOf M).Characteristic := by
    refine Subgroup.characteristic_iff_comap_le.mpr fun e x hx => ?_
    have hord_dvd : orderOf x ∣ Nat.card P₅ := by
      have : orderOf (e x) = orderOf x := MulEquiv.orderOf_eq e x
      rw [← this]
      have hmem : e x ∈ P₅.subgroupOf M := hx
      have hdvd : orderOf (⟨e x, hmem⟩ : P₅.subgroupOf M) ∣ Nat.card (P₅.subgroupOf M) :=
        orderOf_dvd_natCard _
      rw [card_subgroupOf_eq_card_inf, inf_eq_right.mpr le_sup_right] at hdvd
      simpa using hdvd
    have hidxP : (P₅.subgroupOf M).index = Nat.card B₀ := by
      have := (P₅.subgroupOf M).card_mul_index
      rw [card_subgroupOf_eq_card_inf, inf_eq_right.mpr le_sup_right, hcardM,
        mul_comm (Nat.card B₀)] at this
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos this
    have hq1 : QuotientGroup.mk' (P₅.subgroupOf M) x = 1 := by
      have h1 : orderOf (QuotientGroup.mk' (P₅.subgroupOf M) x) ∣ orderOf x :=
        orderOf_map_dvd _ x
      have h2 : orderOf (QuotientGroup.mk' (P₅.subgroupOf M) x) ∣ Nat.card B₀ := by
        have hord := orderOf_dvd_natCard (QuotientGroup.mk' (P₅.subgroupOf M) x)
        change orderOf (QuotientGroup.mk' (P₅.subgroupOf M) x) ∣ (P₅.subgroupOf M).index at hord
        rwa [hidxP] at hord
      have h3 : orderOf (QuotientGroup.mk' (P₅.subgroupOf M) x) = 1 :=
        Nat.eq_one_of_dvd_one (hcopBP.gcd_eq_one ▸ Nat.dvd_gcd h2 (dvd_trans h1 hord_dvd))
      exact orderOf_eq_one_iff.mp h3
    exact (QuotientGroup.eq_one_iff x).mp hq1
  have hB0n : B₀.Normal := by
    have hmap : (B₀.subgroupOf M).map M.subtype = B₀ := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx; exact ⟨⟨x, (le_sup_left : B₀ ≤ M) hx⟩, hx, rfl⟩
    rw [← hmap]; exact normal_map_of_characteristic M (B₀.subgroupOf M)
  have hP5n : P₅.Normal := by
    have hmap : (P₅.subgroupOf M).map M.subtype = P₅ := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx; exact ⟨⟨x, (le_sup_right : P₅ ≤ M) hx⟩, hx, rfl⟩
    rw [← hmap]; exact normal_map_of_characteristic M (P₅.subgroupOf M)
  have hMidx_dvd : M.index ∣ Nat.card Q := by
    have h1 := card_sup_mul_card_inf_of_normal Q M
    rw [sup_comm, hsup, Subgroup.card_top] at h1
    have h2 : Nat.card M * M.index = Nat.card G := M.card_mul_index
    have h3 : Nat.card M * (M.index * Nat.card (Q ⊓ M : Subgroup G)) = Nat.card M * Nat.card Q := by
      rw [← mul_assoc, h2, mul_comm (Nat.card M), h1]
    exact ⟨Nat.card (Q ⊓ M : Subgroup G),
      (Nat.eq_of_mul_eq_mul_left Nat.card_pos h3).symm⟩
  have hMidx_7 : ∀ p : ℕ, p.Prime → p ∣ M.index → 7 ≤ p :=
    fun p hp hdvd => hQ p hp (dvd_trans hdvd hMidx_dvd)
  have hB0idx_5 : ∀ p : ℕ, p.Prime → p ∣ B₀.index → 5 ≤ p := by
    intro p hp hdvd
    have hmul : B₀.index = Nat.card P₅ * M.index := by
      have h1 : Nat.card B₀ * B₀.index = Nat.card G := B₀.card_mul_index
      have h2 : Nat.card M * M.index = Nat.card G := M.card_mul_index
      rw [hcardM, mul_assoc] at h2
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h1.trans h2.symm)
    rw [hmul] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · have := (isPGroup_iff_prime_dvd (by decide)).mp hP5 p hp h1; omega
    · have := hMidx_7 p hp h2; omega
  exact ⟨hB0n, hP5n, hB0idx_5, hMidx_7⟩

lemma inClassJ_imp_inClassI {G : Type} [Group G] [Fintype G] (h : InClassJ G) : InClassI G := by
  rcases h with ⟨hsol, B₀, P₅, Q, hB0small, hP5, hQ, hMn, hcomm, hsup, hfitB0⟩
  obtain ⟨hB0n, hP5n, hB0idx_5, hMidx_7⟩ :=
    inClassJ_normal_parts hB0small hP5 hQ hMn hcomm hsup
  have hB0leR : B₀ ≤ coreOnPrimes {2, 3} G := by
    refine le_coreOnPrimes {2, 3} hB0n fun p hp hdvd => ?_
    simpa using hB0small p hp hdvd
  have hFB0le : (fittingSubgroup B₀).map B₀.subtype ≤ fittingSubgroup G :=
    fittingSubgroup_normal_le B₀
  refine ⟨hsol, ?_, ?_, ?_, ?_, ?_⟩
  · -- Normal Sylow 5
    intro P
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hP5idx : ¬ 5 ∣ P₅.index := by
      intro hdvd
      have hM : Nat.card (B₀ ⊔ P₅ : Subgroup G) = Nat.card B₀ * Nat.card P₅ := by
        have hcop : Nat.Coprime (Nat.card B₀) (Nat.card P₅) := by
          by_contra hnc
          obtain ⟨p, hp, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
          have h5 : p = 5 := (isPGroup_iff_prime_dvd (by decide)).mp hP5 p hp h2
          rcases hB0small p hp h1 with rfl | rfl <;> omega
        have := card_sup_mul_card_inf_of_normal B₀ P₅
        rw [inf_eq_bot_of_coprime_card hcop, Subgroup.card_bot, mul_one] at this
        exact this
      have hmul : P₅.index = Nat.card B₀ * (B₀ ⊔ P₅).index := by
        have h1 := P₅.card_mul_index
        have h2 := (B₀ ⊔ P₅).card_mul_index
        rw [hM, mul_comm (Nat.card B₀), mul_assoc] at h2
        exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h1.trans h2.symm)
      rw [hmul] at hdvd
      rcases (by decide : Nat.Prime 5).dvd_mul.mp hdvd with h1 | h2
      · rcases hB0small 5 (by decide) h1 with h | h <;> omega
      · have := hMidx_7 5 (by decide) h2; omega
    have hPeq : (P : Subgroup G) = P₅ := normal_sylow_unique P₅ hP5 hP5idx P
    rw [hPeq]; exact hP5n
  · -- ¬ 3 ∣ R.index
    intro h3
    have := hB0idx_5 3 Nat.prime_three (dvd_trans h3 (Subgroup.index_dvd_of_le hB0leR))
    omega
  · -- Sylow 2: x ^ 2 ∈ R
    intro P x
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h2idx : ¬ 2 ∣ B₀.index := fun hdvd => by have := hB0idx_5 2 Nat.prime_two hdvd; omega
    have hxB : x.1 ∈ B₀ := sylow_le_normal_of_coprime_index B₀ h2idx P x.2
    exact hB0leR (B₀.pow_mem hxB 2)
  · -- Sylow 2: x ^ 4 ∈ Fit(G)
    intro P x
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h2idx : ¬ 2 ∣ B₀.index := fun hdvd => by have := hB0idx_5 2 Nat.prime_two hdvd; omega
    have hxB : x.1 ∈ B₀ := sylow_le_normal_of_coprime_index B₀ h2idx P x.2
    obtain ⟨k, hk⟩ := P.isPGroup' x
    have hx_pow : (⟨x.1, hxB⟩ : B₀) ^ (2 ^ k) = 1 :=
      Subtype.ext (congrArg (fun z : P => z.1) hk)
    have hx6 : (⟨x.1, hxB⟩ : B₀) ^ (3 * 2) ∈ fittingSubgroup B₀ := by
      simpa using hfitB0 ⟨x.1, hxB⟩
    have hx2 : (⟨x.1, hxB⟩ : B₀) ^ 2 ∈ fittingSubgroup B₀ :=
      pow_mem_of_coprime_order (fittingSubgroup B₀) (pow_pos (by decide) k)
        (Nat.Coprime.pow_right k (by decide)) hx6 hx_pow
    have hx4 : (⟨x.1, hxB⟩ : B₀) ^ 4 ∈ fittingSubgroup B₀ := by
      have h4 : (⟨x.1, hxB⟩ : B₀) ^ 4 = ((⟨x.1, hxB⟩ : B₀) ^ 2) ^ 2 := by rw [← pow_mul]
      rw [h4]
      exact (fittingSubgroup B₀).pow_mem hx2 2
    exact hFB0le ⟨⟨x.1, hxB⟩ ^ 4, hx4, rfl⟩
  · -- Sylow 3: x ^ 3 ∈ Fit(G)
    intro P x
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h3idx : ¬ 3 ∣ B₀.index := fun hdvd => by have := hB0idx_5 3 Nat.prime_three hdvd; omega
    have hxB : x.1 ∈ B₀ := sylow_le_normal_of_coprime_index B₀ h3idx P x.2
    obtain ⟨k, hk⟩ := P.isPGroup' x
    have hx_pow : (⟨x.1, hxB⟩ : B₀) ^ (3 ^ k) = 1 :=
      Subtype.ext (congrArg (fun z : P => z.1) hk)
    have hx6 : (⟨x.1, hxB⟩ : B₀) ^ (2 * 3) ∈ fittingSubgroup B₀ := by
      simpa using hfitB0 ⟨x.1, hxB⟩
    have hx3 : (⟨x.1, hxB⟩ : B₀) ^ 3 ∈ fittingSubgroup B₀ :=
      pow_mem_of_coprime_order (fittingSubgroup B₀) (pow_pos (by decide) k)
        (Nat.Coprime.pow_right k (by decide)) hx6 hx_pow
    exact hFB0le ⟨⟨x.1, hxB⟩ ^ 3, hx3, rfl⟩

/-! ### Part 3: Concrete `ExtraSpecialT` and `F26SemidirectT` -/

lemma card_extraSpecialT : Nat.card ExtraSpecialT = 27 := by
  rw [Nat.card_eq_fintype_card]
  decide

lemma pow_three_extraSpecialT (g : ExtraSpecialT) : g ^ 3 = 1 := by
  rcases g with ⟨a, b, c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

lemma nonabelian_extraSpecialT : ∃ x y : ExtraSpecialT, x * y ≠ y * x :=
  ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, by decide⟩

lemma f26Action_injective : Function.Injective f26Action := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have hact : ∀ v : ZMod 3 → F4, f26ActFun g v = v := by
    intro v
    have h1 := congrArg (fun f => Multiplicative.toAdd (f (Multiplicative.ofAdd v))) hg
    simpa [f26Action] using h1
  let v0 : ZMod 3 → F4 := fun i => if i = 0 then 1 else 0
  have hv0 := congrFun (hact v0) (-g.b)
  simp only [f26ActFun, neg_add_cancel, v0, ↓reduceIte, mul_one] at hv0
  have hf4ne : ∀ k : ZMod 3, f4OmegaPow k ≠ 0 := by decide
  have hb0 : g.b = 0 := by
    by_contra hne
    have hneg : -g.b ≠ 0 := neg_ne_zero.mpr hne
    rw [ite_eq_right_iff.mpr (fun h => absurd h hneg)] at hv0
    exact hf4ne _ hv0
  have h1 := hact (fun _ => 1)
  have hf4one : ∀ k : ZMod 3, f4OmegaPow k = 1 → k = 0 := by decide
  have hc0 : g.c = 0 := by
    have := congrFun h1 0
    simp only [f26ActFun, hb0, add_zero, mul_zero, sub_zero, mul_one] at this
    exact hf4one g.c this
  have ha0 : g.a = 0 := by
    have := congrFun h1 1
    simp only [f26ActFun, hb0, hc0, add_zero, zero_sub, mul_one] at this
    exact neg_eq_zero.mp (hf4one (-g.a) this)
  exact ExtraSpecialT.ext ha0 hb0 hc0

lemma card_f26SemidirectT : Nat.card F26SemidirectT = 1728 := by
  have e : F26SemidirectT ≃ (ZMod 3 → F4) × ExtraSpecialT :=
    { toFun := fun x => (Multiplicative.toAdd x.left, x.right)
      invFun := fun p => ⟨Multiplicative.ofAdd p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, card_extraSpecialT, Nat.card_eq_fintype_card]
  have h64 : Fintype.card (ZMod 3 → F4) = 64 := by decide
  rw [h64]

lemma inClassB_f26SemidirectT : InClassB F26SemidirectT := by
  have hsolT : Group.IsSolvable ExtraSpecialT := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hP3 : IsPGroup 3 ExtraSpecialT := by
      rw [IsPGroup.iff_card, card_extraSpecialT]; exact ⟨3, by norm_num⟩
    have : Group.IsNilpotent ExtraSpecialT := hP3.isNilpotent
    infer_instance
  have hsolG : Group.IsSolvable F26SemidirectT := by
    let rH := SemidirectProduct.rightHom (N := Multiplicative (ZMod 3 → F4))
      (G := ExtraSpecialT) (φ := f26Action)
    have hker : rH.ker = SemidirectProduct.inl.range := semidirectProduct_ker_rightHom
    have hNsol : Group.IsSolvable rH.ker := by
      have e : Multiplicative (ZMod 3 → F4) ≃* rH.ker :=
        (MulEquiv.ofBijective SemidirectProduct.inl.rangeRestrict
          ⟨fun a b h => SemidirectProduct.inl_injective (congrArg Subtype.val h),
           SemidirectProduct.inl.rangeRestrict_surjective⟩).trans (MulEquiv.subgroupCongr hker.symm)
      exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
    have hQsol : Group.IsSolvable (F26SemidirectT ⧸ rH.ker) := by
      have e := QuotientGroup.quotientKerEquivOfSurjective rH (fun t => ⟨SemidirectProduct.inr t, rfl⟩)
      exact Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
    exact Group.isSolvable_of_subgroup_quotient rH.ker
  have hP5bot : coreOnPrimes {p | 5 ≤ p} F26SemidirectT = ⊥ := by
    rw [Subgroup.eq_bot_iff_card (G := F26SemidirectT)]
    by_contra hne
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
    have hge5 : 5 ≤ p := coreOnPrimes_prime_mem {p | 5 ≤ p} hp hdvd
    have h1728 : p ∣ 1728 := card_f26SemidirectT ▸ dvd_trans hdvd (Subgroup.card_subgroup_dvd_card _)
    have : p = 2 ∨ p = 3 := by
      have hfac : 1728 = 2 ^ 6 * 3 ^ 3 := by norm_num
      rw [hfac] at h1728
      rcases hp.dvd_mul.mp h1728 with h2 | h3
      · left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
      · right; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)
    rcases this with rfl | rfl <;> omega
  have hRtop : coreOnPrimes {2, 3} F26SemidirectT = ⊤ := by
    rw [eq_top_iff]
    refine le_coreOnPrimes {2, 3} Subgroup.normal_top fun p hp hdvd => ?_
    rw [Subgroup.card_top, card_f26SemidirectT] at hdvd
    have hfac : 1728 = 2 ^ 6 * 3 ^ 3 := by norm_num
    rw [hfac] at hdvd
    rcases hp.dvd_mul.mp hdvd with h2 | h3
    · left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
    · right; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)
  have hInl_le_Fit : (SemidirectProduct.inl.range : Subgroup F26SemidirectT) ≤
      fittingSubgroup F26SemidirectT := by
    have hN : (SemidirectProduct.inl.range : Subgroup F26SemidirectT).Normal := by
      rw [← semidirectProduct_ker_rightHom]; exact MonoidHom.normal_ker _
    have hNil : Group.IsNilpotent (SemidirectProduct.inl.range : Subgroup F26SemidirectT) := by
      have e : Multiplicative (ZMod 3 → F4) ≃* (SemidirectProduct.inl.range : Subgroup F26SemidirectT) :=
        MulEquiv.ofBijective SemidirectProduct.inl.rangeRestrict
          ⟨fun a b h => SemidirectProduct.inl_injective (congrArg Subtype.val h),
           SemidirectProduct.inl.rangeRestrict_surjective⟩
      exact (Group.isNilpotent_congr e.symm).mpr inferInstance
    exact le_fittingSubgroup hN hNil
  refine ⟨hsolG, ?_, ?_, ?_, ?_⟩
  · rw [hP5bot]; infer_instance
  · rw [hRtop, top_sup_eq]
  · intro r _ s hs
    rw [hP5bot, Subgroup.mem_bot] at hs
    simp [hs]
  · intro g
    have hg3 : g ^ 3 ∈ (SemidirectProduct.inl.range : Subgroup F26SemidirectT) := by
      refine ⟨(g ^ 3).left, SemidirectProduct.ext rfl ?_⟩
      change 1 = (g ^ 3).right
      have : (g ^ 3).right = g.right ^ 3 := by
        simpa using map_pow (SemidirectProduct.rightHom (N := Multiplicative (ZMod 3 → F4))
          (G := ExtraSpecialT) (φ := f26Action)) g 3
      rw [this, pow_three_extraSpecialT]
    have hg6 : g ^ 6 = (g ^ 3) ^ 2 := by group
    rw [hg6]
    exact (fittingSubgroup F26SemidirectT).pow_mem (hInl_le_Fit hg3) 2

private lemma extraSpecialT_comm_witness :
    (⟨1, 0, 0⟩ : ExtraSpecialT) * ⟨0, 1, 0⟩ * (⟨1, 0, 0⟩ : ExtraSpecialT)⁻¹ *
      (⟨0, 1, 0⟩ : ExtraSpecialT)⁻¹ = ⟨0, 0, 1⟩ := by decide

private lemma f4OmegaPow_one_ne_one : f4OmegaPow (1 - 0 * (0 + 0)) * (1 : F4) ≠ 1 := by decide

lemma not_inClassC_f26SemidirectT : ¬ InClassC F26SemidirectT := by
  rintro ⟨_, hC⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hInl_le_Fit : (SemidirectProduct.inl.range : Subgroup F26SemidirectT) ≤
      fittingSubgroup F26SemidirectT := by
    have hN : (SemidirectProduct.inl.range : Subgroup F26SemidirectT).Normal := by
      rw [← semidirectProduct_ker_rightHom]; exact MonoidHom.normal_ker _
    have hNil : Group.IsNilpotent (SemidirectProduct.inl.range : Subgroup F26SemidirectT) := by
      have e : Multiplicative (ZMod 3 → F4) ≃* (SemidirectProduct.inl.range : Subgroup F26SemidirectT) :=
        MulEquiv.ofBijective SemidirectProduct.inl.rangeRestrict
          ⟨fun a b h => SemidirectProduct.inl_injective (congrArg Subtype.val h),
           SemidirectProduct.inl.rangeRestrict_surjective⟩
      exact (Group.isNilpotent_congr e.symm).mpr inferInstance
    exact le_fittingSubgroup hN hNil
  have hInr3 : IsPGroup 3 (SemidirectProduct.inr.range : Subgroup F26SemidirectT) := by
    rw [IsPGroup.iff_card]
    have e : ExtraSpecialT ≃* (SemidirectProduct.inr.range : Subgroup F26SemidirectT) :=
      MulEquiv.ofBijective SemidirectProduct.inr.rangeRestrict
        ⟨fun a b h => SemidirectProduct.inr_injective (congrArg Subtype.val h),
         SemidirectProduct.inr.rangeRestrict_surjective⟩
    rw [← Nat.card_congr e.toEquiv, card_extraSpecialT]
    exact ⟨3, by norm_num⟩
  obtain ⟨P, hPle⟩ := hInr3.exists_le_sylow
  let x : P := ⟨SemidirectProduct.inr ⟨1, 0, 0⟩, hPle ⟨⟨1, 0, 0⟩, rfl⟩⟩
  let y : P := ⟨SemidirectProduct.inr ⟨0, 1, 0⟩, hPle ⟨⟨0, 1, 0⟩, rfl⟩⟩
  have hcomm_mem : (x : F26SemidirectT) * (y : F26SemidirectT) *
      (x : F26SemidirectT)⁻¹ * (y : F26SemidirectT)⁻¹ ∈ fittingSubgroup F26SemidirectT := hC P x y
  have hcomm_eq : (x : F26SemidirectT) * (y : F26SemidirectT) *
      (x : F26SemidirectT)⁻¹ * (y : F26SemidirectT)⁻¹ = SemidirectProduct.inr ⟨0, 0, 1⟩ := by
    simp only [x, y, ← map_inv, ← map_mul, extraSpecialT_comm_witness]
  rw [hcomm_eq] at hcomm_mem
  let zF : fittingSubgroup F26SemidirectT := ⟨SemidirectProduct.inr ⟨0, 0, 1⟩, hcomm_mem⟩
  have hz3 : orderOf zF ∣ 3 := by
    apply orderOf_dvd_of_pow_eq_one
    apply Subtype.ext
    change (SemidirectProduct.inr ⟨0, 0, 1⟩ : F26SemidirectT) ^ 3 = 1
    rw [← map_pow, pow_three_extraSpecialT, map_one]
  let v : Multiplicative (ZMod 3 → F4) := Multiplicative.ofAdd (fun _ => 1)
  let vF : fittingSubgroup F26SemidirectT := ⟨SemidirectProduct.inl v, hInl_le_Fit ⟨v, rfl⟩⟩
  have hv2 : orderOf vF ∣ 2 := by
    apply orderOf_dvd_of_pow_eq_one
    apply Subtype.ext
    change (SemidirectProduct.inl v : F26SemidirectT) ^ 2 = 1
    rw [← map_pow]
    have hvsq : v ^ 2 = 1 := by
      apply Multiplicative.toAdd.injective
      funext i
      change (1 : F4) + 1 = 0
      decide
    rw [hvsq, map_one]
  have hcop : Nat.Coprime (orderOf zF) (orderOf vF) :=
    Nat.Coprime.coprime_dvd_left hz3 (Nat.Coprime.coprime_dvd_right hv2 (by decide))
  have hFnil : Group.IsNilpotent (fittingSubgroup F26SemidirectT) := fittingSubgroup_isNilpotent
  have hcommF : zF * vF = vF * zF := isNilpotent_commute_of_coprime_order hcop
  have hval : (SemidirectProduct.inr ⟨0, 0, 1⟩ : F26SemidirectT) * SemidirectProduct.inl v =
      SemidirectProduct.inl v * SemidirectProduct.inr ⟨0, 0, 1⟩ := congrArg Subtype.val hcommF
  have hleft := congrArg SemidirectProduct.left hval
  have hact : f26Action ⟨0, 0, 1⟩ v = v := by
    change 1 * f26Action ⟨0, 0, 1⟩ v = v * f26Action 1 1 at hleft
    simpa using hleft
  have h0 := congrFun (congrArg Multiplicative.toAdd hact) 0
  change f4OmegaPow (1 - 0 * (0 + 0)) * (1 : F4) = 1 at h0
  exact f4OmegaPow_one_ne_one h0

/-! ### Part 4: Hereditary Properties, Affine Sections, and Class Exclusions -/

lemma isSectionOf_trans {H K G : Type*} [Group H] [Group K] [Group G]
    (h1 : IsSectionOf H K) (h2 : IsSectionOf K G) : IsSectionOf H G := by
  rcases h1 with ⟨A, B, hBn, ⟨e1⟩⟩
  rcases h2 with ⟨C, D, hDn, ⟨e2⟩⟩
  let q : C →* K := e2.toMonoidHom.comp (QuotientGroup.mk' D)
  have hq_surj : Function.Surjective q := e2.surjective.comp (QuotientGroup.mk'_surjective D)
  let A' : Subgroup C := A.comap q
  let B' : Subgroup A' := (B.map A.subtype).comap (q.comp A'.subtype)
  have hB'n : B'.Normal := by
    constructor
    rintro ⟨x, hx⟩ hxB ⟨g, hg⟩
    change q (g * x * g⁻¹) ∈ B.map A.subtype
    rw [map_mul, map_mul, map_inv]
    rcases hxB with ⟨b, hb, hbq⟩
    refine ⟨⟨q g, hg⟩ * b * ⟨q g, hg⟩⁻¹, Subgroup.Normal.conj_mem hBn b hb ⟨q g, hg⟩, ?_⟩
    change q g * b.1 * (q g)⁻¹ = q g * q x * (q g)⁻¹
    rw [show b.1 = q x from hbq]
  let φ : A' →* (A ⧸ B) :=
    (QuotientGroup.mk' B).comp
      ((q.comp A'.subtype).codRestrict A (fun x => x.2))
  have hφ_surj : Function.Surjective φ := by
    intro y
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective B y
    obtain ⟨c, hc⟩ := hq_surj a.1
    refine ⟨⟨c, show q c ∈ A from hc.symm ▸ a.2⟩, ?_⟩
    change QuotientGroup.mk' B ⟨q c, _⟩ = QuotientGroup.mk' B a
    congr 1; exact Subtype.ext hc
  have hφ_ker : φ.ker = B' := by
    ext x
    rw [MonoidHom.mem_ker]
    change (QuotientGroup.mk ⟨q x.1, x.2⟩ : A ⧸ B) = 1 ↔ q x.1 ∈ B.map A.subtype
    rw [QuotientGroup.eq_one_iff]
    constructor
    · intro hx; exact ⟨⟨q x.1, x.2⟩, hx, rfl⟩
    · rintro ⟨b, hb, hbq⟩
      have : (⟨q x.1, x.2⟩ : A) = b := Subtype.ext hbq.symm
      rwa [this]
  let e3 : (A' ⧸ B') ≃* (A ⧸ B) :=
    (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
  let K' : Subgroup G := A'.map C.subtype
  have eKA' : A' ≃* K' :=
    A'.equivMapOfInjective C.subtype C.subtype_injective
  let N' : Subgroup K' := B'.map eKA'.toMonoidHom
  have hN'n : N'.Normal := Subgroup.Normal.map hB'n eKA'.toMonoidHom eKA'.surjective
  let f4 : K' →* (A' ⧸ B') := (QuotientGroup.mk' B').comp eKA'.symm.toMonoidHom
  have hf4_surj : Function.Surjective f4 :=
    (QuotientGroup.mk'_surjective B').comp eKA'.symm.surjective
  have hf4_ker : f4.ker = N' := by
    ext x
    rw [MonoidHom.mem_ker]
    change (QuotientGroup.mk (eKA'.symm x) : A' ⧸ B') = 1 ↔ x ∈ B'.map eKA'.toMonoidHom
    rw [QuotientGroup.eq_one_iff]
    constructor
    · intro hx; exact ⟨eKA'.symm x, hx, eKA'.apply_symm_apply x⟩
    · rintro ⟨y, hy, rfl⟩; simpa using hy
  let e4 : (K' ⧸ N') ≃* (A' ⧸ B') :=
    (QuotientGroup.quotientMulEquivOfEq hf4_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f4 hf4_surj)
  exact ⟨K', N', hN'n, ⟨(e4.trans e3).trans e1⟩⟩

lemma isNormal_sylow_of_section {H G : Type*} [Group H] [Finite H] [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hsec : IsSectionOf H G)
    (hG : ∀ P : Sylow p G, (P : Subgroup G).Normal) :
    ∀ Q : Sylow p H, (Q : Subgroup H).Normal := by
  rcases hsec with ⟨K, N, hNn, ⟨e⟩⟩
  let P₀ : Sylow p G := Classical.arbitrary _
  have hP0n : (P₀ : Subgroup G).Normal := hG P₀
  -- Step 1: Normal Sylow p in K
  let PK : Subgroup K := (P₀ : Subgroup G).subgroupOf K
  have hPKn : PK.Normal := Subgroup.normal_subgroupOf
  have hPKp : IsPGroup p PK := by
    rw [isPGroup_iff_prime_dvd (Fact.out : p.Prime)]
    intro q hq hdvd
    rw [card_subgroupOf_eq_card_inf] at hdvd
    exact (isPGroup_iff_prime_dvd (Fact.out : p.Prime)).mp P₀.isPGroup' q hq
      (dvd_trans hdvd (Subgroup.card_dvd_of_le inf_le_right))
  have hPKidx : ¬ p ∣ PK.index := by
    have hdvd : PK.index ∣ (P₀ : Subgroup G).index := by
      have e1 := QuotientGroup.quotientInfEquivProdNormalQuotient K (P₀ : Subgroup G)
      have hcard : Nat.card (K ⧸ PK) = Nat.card ((K ⊔ P₀ : Subgroup G) ⧸ (P₀ : Subgroup G).subgroupOf (K ⊔ P₀)) :=
        Nat.card_congr e1.toEquiv
      have hle : Nat.card ((K ⊔ P₀ : Subgroup G) ⧸ (P₀ : Subgroup G).subgroupOf (K ⊔ P₀)) ∣
          (P₀ : Subgroup G).index := by
        have h1 : Nat.card ((P₀ : Subgroup G).subgroupOf (K ⊔ P₀)) *
            Nat.card ((K ⊔ P₀ : Subgroup G) ⧸ (P₀ : Subgroup G).subgroupOf (K ⊔ P₀)) =
            Nat.card (K ⊔ P₀ : Subgroup G) := by
          simpa [Subgroup.index] using Subgroup.card_mul_index _
        rw [card_subgroupOf_eq_card_inf, inf_eq_right.mpr le_sup_right] at h1
        have h2 : Nat.card (K ⊔ P₀ : Subgroup G) ∣ Nat.card G := Subgroup.card_subgroup_dvd_card _
        rw [← (P₀ : Subgroup G).card_mul_index, ← h1] at h2
        exact (Nat.mul_dvd_mul_iff_left Nat.card_pos).mp h2
      simpa [Subgroup.index, hcard] using hle
    exact fun hp => P₀.not_dvd_index (dvd_trans hp hdvd)
  -- Step 2: Normal Sylow p in K / N
  let PKN : Subgroup (K ⧸ N) := PK.map (QuotientGroup.mk' N)
  have hPKNn : PKN.Normal := Subgroup.Normal.map hPKn _ (QuotientGroup.mk'_surjective N)
  have hPKNp : IsPGroup p PKN := hPKp.map _
  have hPKNidx : ¬ p ∣ PKN.index := by
    have hle : PK ≤ PKN.comap (QuotientGroup.mk' N) := Subgroup.le_comap_map _ PK
    have hidx : PKN.index = (PKN.comap (QuotientGroup.mk' N)).index :=
      (Subgroup.index_comap_of_surjective PKN (QuotientGroup.mk'_surjective N)).symm
    rw [hidx]
    exact fun hp => hPKidx (dvd_trans hp (Subgroup.index_dvd_of_le hle))
  -- Step 3: Transport via e : K / N ≃* H
  let PH : Subgroup H := PKN.map e.toMonoidHom
  have hPHn : PH.Normal := Subgroup.Normal.map hPKNn e.toMonoidHom e.surjective
  have hPHp : IsPGroup p PH := hPKNp.map e.toMonoidHom
  have hPHidx : ¬ p ∣ PH.index := by
    have hcard : Nat.card PH = Nat.card PKN :=
      Nat.card_congr (PKN.equivMapOfInjective e.toMonoidHom e.injective).toEquiv.symm
    have hcardH : Nat.card H = Nat.card (K ⧸ N) := Nat.card_congr e.toEquiv.symm
    have hidxEq : PH.index = PKN.index := by
      have h1 := PH.card_mul_index
      have h2 := PKN.card_mul_index
      rw [hcard, hcardH, ← h2] at h1
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h1
    rwa [hidxEq]
  intro Q
  rw [normal_sylow_unique PH hPHp hPHidx Q]
  exact hPHn

lemma not_dvd_coreOnPrimes_index_of_section {H G : Type*} [Group H] [Finite H] [Group G] [Finite G]
    (P : Set ℕ) {q : ℕ} (hsec : IsSectionOf H G)
    (hG : ¬ q ∣ (coreOnPrimes P G).index) :
    ¬ q ∣ (coreOnPrimes P H).index := by
  rcases hsec with ⟨K, N, hNn, ⟨e⟩⟩
  let R := coreOnPrimes P G
  have hRn : R.Normal := coreOnPrimes_normal P
  have hRK_idx : ¬ q ∣ (R.subgroupOf K).index := by
    have hdvd : (R.subgroupOf K).index ∣ R.index := by
      have e1 := QuotientGroup.quotientInfEquivProdNormalQuotient K R
      have hcard : Nat.card (K ⧸ R.subgroupOf K) =
          Nat.card ((K ⊔ R : Subgroup G) ⧸ R.subgroupOf (K ⊔ R)) := Nat.card_congr e1.toEquiv
      have h1 : Nat.card (R.subgroupOf (K ⊔ R)) *
          Nat.card ((K ⊔ R : Subgroup G) ⧸ R.subgroupOf (K ⊔ R)) =
          Nat.card (K ⊔ R : Subgroup G) := by
        simpa [Subgroup.index] using Subgroup.card_mul_index _
      rw [card_subgroupOf_eq_card_inf, inf_eq_right.mpr le_sup_right] at h1
      have h2 : Nat.card (K ⊔ R : Subgroup G) ∣ Nat.card G := Subgroup.card_subgroup_dvd_card _
      rw [← R.card_mul_index, ← h1] at h2
      simpa [Subgroup.index, hcard] using (Nat.mul_dvd_mul_iff_left Nat.card_pos).mp h2
    exact fun hq => hG (dvd_trans hq hdvd)
  have hK_idx : ¬ q ∣ (coreOnPrimes P K).index := fun hq =>
    hRK_idx (dvd_trans hq (Subgroup.index_dvd_of_le (coreOnPrimes_subgroup_le P K)))
  let f : K →* H := e.toMonoidHom.comp (QuotientGroup.mk' N)
  have hf : Function.Surjective f := e.surjective.comp (QuotientGroup.mk'_surjective N)
  have hmap_le : (coreOnPrimes P K).map f ≤ coreOnPrimes P H := coreOnPrimes_map_le P f hf
  have hmap_idx : ¬ q ∣ ((coreOnPrimes P K).map f).index := by
    have hle : coreOnPrimes P K ≤ ((coreOnPrimes P K).map f).comap f := Subgroup.le_comap_map f _
    have hidx : ((coreOnPrimes P K).map f).index = (((coreOnPrimes P K).map f).comap f).index :=
      (Subgroup.index_comap_of_surjective _ hf).symm
    rw [hidx]
    exact fun hq => hK_idx (dvd_trans hq (Subgroup.index_dvd_of_le hle))
  exact fun hq => hmap_idx (dvd_trans hq (Subgroup.index_dvd_of_le hmap_le))

lemma sylow_pow_mem_fitting_of_section {H G : Type*} [Group H] [Finite H] [Group G] [Finite G]
    {p m : ℕ} [Fact p.Prime] (hsec : IsSectionOf H G)
    (hG : ∀ (P : Sylow p G) (x : P), (x : G) ^ m ∈ fittingSubgroup G) :
    ∀ (Q : Sylow p H) (y : Q), (y : H) ^ m ∈ fittingSubgroup H := by
  rcases hsec with ⟨K, N, hNn, ⟨e⟩⟩
  intro Q y
  -- Pull Q back through e : K / N ≃* H
  let Q' : Sylow p (K ⧸ N) :=
    { toSubgroup := (Q : Subgroup H).comap e.toMonoidHom
      isPGroup' := Q.isPGroup'.comap_of_injective e.toMonoidHom e.injective
      is_maximal' := by
        intro R hRp hle
        have hmap : IsPGroup p (R.map e.toMonoidHom) := hRp.map e.toMonoidHom
        have hQle : (Q : Subgroup H) ≤ R.map e.toMonoidHom := by
          intro h hh
          exact ⟨e.symm h, hle (by simpa using hh), by simp⟩
        have heq := Q.is_maximal' hmap hQle
        apply le_antisymm _ hle
        intro z hz
        exact heq ▸ Subgroup.mem_map_of_mem e.toMonoidHom hz }
  obtain ⟨PK, hPK⟩ := sylow_quotient_lift N Q'
  have hyQ' : e.symm y.1 ∈ (Q' : Subgroup (K ⧸ N)) := by
    change e (e.symm y.1) ∈ (Q : Subgroup H)
    simp
  rw [← hPK] at hyQ'
  rcases hyQ' with ⟨k, hkPK, hk_eq⟩
  -- Embed PK into a Sylow p-subgroup of G
  have hPKp : IsPGroup p ((PK : Subgroup K).map K.subtype) := PK.isPGroup'.map K.subtype
  obtain ⟨PG, hPG⟩ := hPKp.exists_le_sylow
  have hkPG : k.1 ∈ (PG : Subgroup G) := hPG (Subgroup.mem_map_of_mem K.subtype hkPK)
  have hkm : k.1 ^ m ∈ fittingSubgroup G := hG PG ⟨k.1, hkPG⟩
  have hkmK : k ^ m ∈ fittingSubgroup K := fittingSubgroup_subgroup_le K hkm
  let f : K →* H := e.toMonoidHom.comp (QuotientGroup.mk' N)
  have hf : Function.Surjective f := e.surjective.comp (QuotientGroup.mk'_surjective N)
  have hfk : f k = y.1 := by
    change e (QuotientGroup.mk' N k) = y.1
    rw [hk_eq, e.apply_symm_apply]
  have := fittingSubgroup_map_le f hf (Subgroup.mem_map_of_mem f hkmK)
  rwa [map_pow, hfk] at this

lemma sylow_pow_mem_coreOnPrimes_of_section {H G : Type*} [Group H] [Finite H] [Group G] [Finite G]
    (Pset : Set ℕ) {p m : ℕ} [Fact p.Prime] (hsec : IsSectionOf H G)
    (hG : ∀ (P : Sylow p G) (x : P), (x : G) ^ m ∈ coreOnPrimes Pset G) :
    ∀ (Q : Sylow p H) (y : Q), (y : H) ^ m ∈ coreOnPrimes Pset H := by
  rcases hsec with ⟨K, N, hNn, ⟨e⟩⟩
  intro Q y
  let Q' : Sylow p (K ⧸ N) :=
    { toSubgroup := (Q : Subgroup H).comap e.toMonoidHom
      isPGroup' := Q.isPGroup'.comap_of_injective e.toMonoidHom e.injective
      is_maximal' := by
        intro R hRp hle
        have hmap : IsPGroup p (R.map e.toMonoidHom) := hRp.map e.toMonoidHom
        have hQle : (Q : Subgroup H) ≤ R.map e.toMonoidHom := by
          intro h hh
          exact ⟨e.symm h, hle (by simpa using hh), by simp⟩
        have heq := Q.is_maximal' hmap hQle
        apply le_antisymm _ hle
        intro z hz
        exact heq ▸ Subgroup.mem_map_of_mem e.toMonoidHom hz }
  obtain ⟨PK, hPK⟩ := sylow_quotient_lift N Q'
  have hyQ' : e.symm y.1 ∈ (Q' : Subgroup (K ⧸ N)) := by
    change e (e.symm y.1) ∈ (Q : Subgroup H)
    simp
  rw [← hPK] at hyQ'
  rcases hyQ' with ⟨k, hkPK, hk_eq⟩
  have hPKp : IsPGroup p ((PK : Subgroup K).map K.subtype) := PK.isPGroup'.map K.subtype
  obtain ⟨PG, hPG⟩ := hPKp.exists_le_sylow
  have hkPG : k.1 ∈ (PG : Subgroup G) := hPG (Subgroup.mem_map_of_mem K.subtype hkPK)
  have hkm : k.1 ^ m ∈ coreOnPrimes Pset G := hG PG ⟨k.1, hkPG⟩
  have hkmK : k ^ m ∈ coreOnPrimes Pset K := coreOnPrimes_subgroup_le Pset K hkm
  let f : K →* H := e.toMonoidHom.comp (QuotientGroup.mk' N)
  have hf : Function.Surjective f := e.surjective.comp (QuotientGroup.mk'_surjective N)
  have hfk : f k = y.1 := by
    change e (QuotientGroup.mk' N k) = y.1
    rw [hk_eq, e.apply_symm_apply]
  have := coreOnPrimes_map_le Pset f hf (Subgroup.mem_map_of_mem f hkmK)
  rwa [map_pow, hfk] at this

lemma inClassB_of_section {H G : Type} [Group H] [Fintype H] [Group G] [Fintype G]
    (hsec : IsSectionOf H G) (hB : InClassB G) : InClassB H := by
  rcases hsec with ⟨K, N, hNn, ⟨e⟩⟩
  rcases hB with ⟨hsol, hnil5, hsup, hcomm, hfit⟩
  let R := coreOnPrimes {2, 3} G
  let P5 := coreOnPrimes {p | 5 ≤ p} G
  have hRn : R.Normal := coreOnPrimes_normal {2, 3}
  have hP5n : P5.Normal := coreOnPrimes_normal {p | 5 ≤ p}
  have hcop : Nat.Coprime (Nat.card R) (Nat.card P5) :=
    coreOnPrimes_coprime_of_disjoint (Set.disjoint_left.mpr fun p hp1 hp2 => by
      rcases hp1 with rfl | rfl <;> change 5 ≤ _ at hp2 <;> omega)
  -- Step 1: Every element k ∈ K decomposes as r * s with r ∈ R ⊓ K and s ∈ P5 ⊓ K
  have hKsup : R.subgroupOf K ⊔ P5.subgroupOf K = ⊤ := by
    rw [eq_top_iff]; intro k _
    have hk : k.1 ∈ R ⊔ P5 := hsup.symm ▸ trivial
    have hmul : (R ⊔ P5 : Subgroup G) = Subgroup.closure ((R : Set G) ∪ (P5 : Set G)) :=
      Subgroup.sup_eq_closure R P5
    -- Since R and P5 commute, every element of R ⊔ P5 is r * s with r ∈ R, s ∈ P5
    have hprod : ∀ x ∈ R ⊔ P5, ∃ r ∈ R, ∃ s ∈ P5, x = r * s := by
      intro x hx
      rw [hmul] at hx
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
      · intro u hu
        rcases hu with huR | huP
        · exact ⟨u, huR, 1, P5.one_mem, by simp⟩
        · exact ⟨1, R.one_mem, u, huP, by simp⟩
      · exact ⟨1, R.one_mem, 1, P5.one_mem, by simp⟩
      · rintro _ _ _ _ ⟨r1, hr1, s1, hs1, rfl⟩ ⟨r2, hr2, s2, hs2, rfl⟩
        refine ⟨r1 * r2, R.mul_mem hr1 hr2, s1 * s2, P5.mul_mem hs1 hs2, ?_⟩
        calc r1 * s1 * (r2 * s2) = r1 * (s1 * r2) * s2 := by group
          _ = r1 * (r2 * s1) * s2 := by rw [(hcomm r2 hr2 s1 hs1).symm]
          _ = r1 * r2 * (s1 * s2) := by group
      · rintro _ _ ⟨r, hr, s, hs, rfl⟩
        refine ⟨r⁻¹, R.inv_mem hr, s⁻¹, P5.inv_mem hs, ?_⟩
        rw [mul_inv_rev, (hcomm r⁻¹ (R.inv_mem hr) s⁻¹ (P5.inv_mem hs)).symm]
    obtain ⟨r, hr, s, hs, hkrs⟩ := hprod k.1 hk
    -- Since gcd(|R|, |P5|) = 1 and r, s commute, k^(|P5|) = r^(|P5|) ∈ K, so r ∈ K!
    have hpow_comm : ∀ m : ℕ, (r * s) ^ m = r ^ m * s ^ m := fun m =>
      Commute.mul_pow (hcomm r hr s hs) m
    have hs_pow : s ^ Nat.card P5 = 1 := by
      have : (⟨s, hs⟩ : P5) ^ Nat.card P5 = 1 := pow_natCard_eq_one _
      exact congrArg Subtype.val this
    have hr_pow : r ^ Nat.card R = 1 := by
      have : (⟨r, hr⟩ : R) ^ Nat.card R = 1 := pow_natCard_eq_one _
      exact congrArg Subtype.val this
    have hr_powP5_K : r ^ (Nat.card P5 * 1) ∈ K := by
      have h1 : k.1 ^ Nat.card P5 ∈ K := K.pow_mem k.2 (Nat.card P5)
      rw [hkrs, hpow_comm, hs_pow, mul_one] at h1
      simpa using h1
    have hrK : r ∈ K := by
      simpa using pow_mem_of_coprime_order K Nat.card_pos hcop.symm hr_powP5_K hr_pow
    have hsK : s ∈ K := by
      have : s = r⁻¹ * k.1 := by rw [hkrs, inv_mul_cancel_left]
      rw [this]; exact K.mul_mem (K.inv_mem hrK) k.2
    have hkeq : k = ⟨r, hrK⟩ * ⟨s, hsK⟩ := Subtype.ext hkrs
    rw [hkeq]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hr) (Subgroup.mem_sup_right hs)
  -- Step 2: Push forward via surjection f : K →* H
  let f : K →* H := e.toMonoidHom.comp (QuotientGroup.mk' N)
  have hf : Function.Surjective f := e.surjective.comp (QuotientGroup.mk'_surjective N)
  let RH := (R.subgroupOf K).map f
  let P5H := (P5.subgroupOf K).map f
  have hRH_le : RH ≤ coreOnPrimes {2, 3} H :=
    le_trans (Subgroup.map_mono (coreOnPrimes_subgroup_le {2, 3} K)) (coreOnPrimes_map_le {2, 3} f hf)
  have hP5H_le : P5H ≤ coreOnPrimes {p | 5 ≤ p} H :=
    le_trans (Subgroup.map_mono (coreOnPrimes_subgroup_le {p | 5 ≤ p} K)) (coreOnPrimes_map_le {p | 5 ≤ p} f hf)
  have hsupH : RH ⊔ P5H = ⊤ := by
    rw [← Subgroup.map_sup, hKsup, Subgroup.map_top_of_surjective f hf]
  -- Since RH ≤ coreOnPrimes {2, 3} H and P5H ≤ coreOnPrimes {p | 5 ≤ p} H have coprime orders and join to ⊤,
  -- they EQUAL coreOnPrimes {2, 3} H and coreOnPrimes {p | 5 ≤ p} H!
  have hcopH : Nat.Coprime (Nat.card (coreOnPrimes {2, 3} H)) (Nat.card (coreOnPrimes {p | 5 ≤ p} H)) :=
    coreOnPrimes_coprime_of_disjoint (Set.disjoint_left.mpr fun p hp1 hp2 => by
      rcases hp1 with rfl | rfl <;> change 5 ≤ _ at hp2 <;> omega)
  have hRH_eq : RH = coreOnPrimes {2, 3} H := by
    apply le_antisymm hRH_le
    intro x hx
    have hRHn : RH.Normal := Subgroup.Normal.map Subgroup.normal_subgroupOf f hf
    have hP5Hn : P5H.Normal := Subgroup.Normal.map Subgroup.normal_subgroupOf f hf
    have hinf_bot : RH ⊓ P5H = ⊥ :=
      inf_eq_bot_of_coprime_card
        (hcopH.coprime_dvd_left (Subgroup.card_dvd_of_le hRH_le)
          |>.coprime_dvd_right (Subgroup.card_dvd_of_le hP5H_le))
    have hcardH : Nat.card H = Nat.card RH * Nat.card P5H := by
      have := card_sup_mul_card_inf_of_normal RH P5H
      rw [hsupH, hinf_bot, Subgroup.card_top, Subgroup.card_bot, mul_one] at this
      exact this
    have hidx : RH.index = Nat.card P5H := by
      have := RH.card_mul_index
      rw [hcardH] at this
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos this
    have hq1 : QuotientGroup.mk' RH x = 1 := by
      have h1 : orderOf (QuotientGroup.mk' RH x) ∣ Nat.card (coreOnPrimes {2, 3} H) :=
        dvd_trans (orderOf_map_dvd _ x)
          (by simpa using orderOf_dvd_natCard (⟨x, hx⟩ : coreOnPrimes {2, 3} H))
      have h2 : orderOf (QuotientGroup.mk' RH x) ∣ Nat.card (coreOnPrimes {p | 5 ≤ p} H) := by
        have hord := orderOf_dvd_natCard (QuotientGroup.mk' RH x)
        change orderOf (QuotientGroup.mk' RH x) ∣ RH.index at hord
        rw [hidx] at hord
        exact dvd_trans hord (Subgroup.card_dvd_of_le hP5H_le)
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcopH.gcd_eq_one ▸ Nat.dvd_gcd h1 h2))
    exact (QuotientGroup.eq_one_iff x).mp hq1
  have hP5H_eq : P5H = coreOnPrimes {p | 5 ≤ p} H := by
    apply le_antisymm hP5H_le
    intro x hx
    have hRHn : RH.Normal := Subgroup.Normal.map Subgroup.normal_subgroupOf f hf
    have hP5Hn : P5H.Normal := Subgroup.Normal.map Subgroup.normal_subgroupOf f hf
    have hinf_bot : RH ⊓ P5H = ⊥ :=
      inf_eq_bot_of_coprime_card
        (hcopH.coprime_dvd_left (Subgroup.card_dvd_of_le hRH_le)
          |>.coprime_dvd_right (Subgroup.card_dvd_of_le hP5H_le))
    have hcardH : Nat.card H = Nat.card RH * Nat.card P5H := by
      have := card_sup_mul_card_inf_of_normal RH P5H
      rw [hsupH, hinf_bot, Subgroup.card_top, Subgroup.card_bot, mul_one] at this
      exact this
    have hidx : P5H.index = Nat.card RH := by
      have := P5H.card_mul_index
      rw [hcardH, mul_comm (Nat.card RH)] at this
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos this
    have hq1 : QuotientGroup.mk' P5H x = 1 := by
      have h1 : orderOf (QuotientGroup.mk' P5H x) ∣ Nat.card (coreOnPrimes {p | 5 ≤ p} H) :=
        dvd_trans (orderOf_map_dvd _ x)
          (by simpa using orderOf_dvd_natCard (⟨x, hx⟩ : coreOnPrimes {p | 5 ≤ p} H))
      have h2 : orderOf (QuotientGroup.mk' P5H x) ∣ Nat.card (coreOnPrimes {2, 3} H) := by
        have hord := orderOf_dvd_natCard (QuotientGroup.mk' P5H x)
        change orderOf (QuotientGroup.mk' P5H x) ∣ P5H.index at hord
        rw [hidx] at hord
        exact dvd_trans hord (Subgroup.card_dvd_of_le hRH_le)
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcopH.gcd_eq_one ▸ Nat.dvd_gcd h2 h1))
    exact (QuotientGroup.eq_one_iff x).mp hq1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : Group.IsSolvable G := hsol
    have : Group.IsSolvable K := inferInstance
    exact Group.isSolvable_of_surjective (f := f) hf
  · rw [← hP5H_eq]
    have hP5K_nil : Group.IsNilpotent (P5.subgroupOf K) := by
      let g : P5.subgroupOf K →* P5 :=
        { toFun := fun x => ⟨x.1.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
      have hg : Function.Injective g := fun a b h =>
        Subtype.ext (Subtype.ext (congrArg (fun z : P5 => z.1) h))
      have eg : P5.subgroupOf K ≃* g.range := MulEquiv.ofBijective g.rangeRestrict
        ⟨fun a b h => hg (congrArg Subtype.val h), g.rangeRestrict_surjective⟩
      exact (Group.isNilpotent_congr eg).mpr inferInstance
    let g2 : P5.subgroupOf K →* P5H :=
      (f.comp (P5.subgroupOf K).subtype).codRestrict P5H (fun x => Subgroup.mem_map_of_mem f x.2)
    have hg2 : Function.Surjective g2 := by
      rintro ⟨y, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩
    exact isNilpotent_of_surjective g2 hg2
  · rw [← hRH_eq, ← hP5H_eq, hsupH]
  · intro r hr s hs
    rw [← hRH_eq] at hr; rw [← hP5H_eq] at hs
    rcases hr with ⟨rk, hrk, rfl⟩
    rcases hs with ⟨sk, hsk, rfl⟩
    rw [← map_mul, ← map_mul]
    congr 1; apply Subtype.ext
    exact hcomm rk.1 hrk sk.1 hsk
  · exact fitQuotExpDivides_quotient f hf (fitQuotExpDivides_subgroup hfit K)

lemma inClassC_of_section {H G : Type} [Group H] [Fintype H] [Group G] [Fintype G]
    (hsec : IsSectionOf H G) (hC : InClassC G) : InClassC H := by
  refine ⟨inClassB_of_section hsec hC.1, ?_⟩
  rcases hsec with ⟨K, N, hNn, ⟨e⟩⟩
  intro Q x y
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let Q' : Sylow 3 (K ⧸ N) :=
    { toSubgroup := (Q : Subgroup H).comap e.toMonoidHom
      isPGroup' := Q.isPGroup'.comap_of_injective e.toMonoidHom e.injective
      is_maximal' := by
        intro R hRp hle
        have hmap : IsPGroup 3 (R.map e.toMonoidHom) := hRp.map e.toMonoidHom
        have hQle : (Q : Subgroup H) ≤ R.map e.toMonoidHom := by
          intro h hh; exact ⟨e.symm h, hle (by simpa using hh), by simp⟩
        have heq := Q.is_maximal' hmap hQle
        apply le_antisymm _ hle
        intro z hz; exact heq ▸ Subgroup.mem_map_of_mem e.toMonoidHom hz }
  obtain ⟨PK, hPK⟩ := sylow_quotient_lift N Q'
  have hxQ' : e.symm x.1 ∈ (Q' : Subgroup (K ⧸ N)) := by
    change e (e.symm x.1) ∈ (Q : Subgroup H); simp
  have hyQ' : e.symm y.1 ∈ (Q' : Subgroup (K ⧸ N)) := by
    change e (e.symm y.1) ∈ (Q : Subgroup H); simp
  rw [← hPK] at hxQ' hyQ'
  rcases hxQ' with ⟨kx, hkxPK, hkx_eq⟩
  rcases hyQ' with ⟨ky, hkyPK, hky_eq⟩
  have hPKp : IsPGroup 3 ((PK : Subgroup K).map K.subtype) := PK.isPGroup'.map K.subtype
  obtain ⟨PG, hPG⟩ := hPKp.exists_le_sylow
  have hcommG := hC.2 PG ⟨kx.1, hPG (Subgroup.mem_map_of_mem K.subtype hkxPK)⟩
    ⟨ky.1, hPG (Subgroup.mem_map_of_mem K.subtype hkyPK)⟩
  have hcommK : kx * ky * kx⁻¹ * ky⁻¹ ∈ fittingSubgroup K :=
    fittingSubgroup_subgroup_le K hcommG
  let f : K →* H := e.toMonoidHom.comp (QuotientGroup.mk' N)
  have hf : Function.Surjective f := e.surjective.comp (QuotientGroup.mk'_surjective N)
  have hfx : f kx = x.1 := by
    change e (QuotientGroup.mk' N kx) = x.1; rw [hkx_eq, e.apply_symm_apply]
  have hfy : f ky = y.1 := by
    change e (QuotientGroup.mk' N ky) = y.1; rw [hky_eq, e.apply_symm_apply]
  have := fittingSubgroup_map_le f hf (Subgroup.mem_map_of_mem f hcommK)
  simpa [map_mul, map_inv, hfx, hfy] using this

/-! ### Affine Section Structure and Exclusion Rules -/

lemma affine_fittingSubgroup_eq_inl {p d n : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    (hcop : Nat.Coprime p d)
    (φ : Multiplicative (ZMod d) →* MulAut (Multiplicative (Fin n → ZMod p)))
    (hinj : Function.Injective φ) :
    fittingSubgroup ((Multiplicative (Fin n → ZMod p)) ⋊[φ] (Multiplicative (ZMod d))) =
      SemidirectProduct.inl.range := by
  have : NeZero d := ⟨by omega⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let A := (Multiplicative (Fin n → ZMod p)) ⋊[φ] (Multiplicative (ZMod d))
  have hV_norm : (SemidirectProduct.inl.range : Subgroup A).Normal := by
    rw [← semidirectProduct_ker_rightHom]; exact MonoidHom.normal_ker _
  have hV_nil : Group.IsNilpotent (SemidirectProduct.inl.range : Subgroup A) := by
    have e : Multiplicative (Fin n → ZMod p) ≃* (SemidirectProduct.inl.range : Subgroup A) :=
      MulEquiv.ofBijective SemidirectProduct.inl.rangeRestrict
        ⟨fun a b h => SemidirectProduct.inl_injective (congrArg Subtype.val h),
         SemidirectProduct.inl.rangeRestrict_surjective⟩
    exact (Group.isNilpotent_congr e.symm).mpr inferInstance
  have hV_le : (SemidirectProduct.inl.range : Subgroup A) ≤ fittingSubgroup A :=
    le_fittingSubgroup hV_norm hV_nil
  apply le_antisymm _ hV_le
  intro g hg
  have hleft_mem : SemidirectProduct.inl g.left ∈ fittingSubgroup A := hV_le ⟨g.left, rfl⟩
  have hright_mem : SemidirectProduct.inr g.right ∈ fittingSubgroup A := by
    have hmul : (SemidirectProduct.inl g.left : A) * SemidirectProduct.inr g.right = g := by
      apply SemidirectProduct.ext
      · change g.left * φ 1 1 = g.left; simp
      · change 1 * g.right = g.right; simp
    have hmul' : (SemidirectProduct.inl g.left : A)⁻¹ * g = SemidirectProduct.inr g.right :=
      inv_mul_eq_iff_eq_mul.mpr hmul.symm
    rw [← hmul']
    exact (fittingSubgroup A).mul_mem ((fittingSubgroup A).inv_mem hleft_mem) hg
  have hFnil : Group.IsNilpotent (fittingSubgroup A) := fittingSubgroup_isNilpotent
  have hgr_eq : g.right = 1 := by
    apply hinj
    apply MulEquiv.ext; intro v
    let cF : fittingSubgroup A := ⟨SemidirectProduct.inr g.right, hright_mem⟩
    let vF : fittingSubgroup A := ⟨SemidirectProduct.inl v, hV_le ⟨v, rfl⟩⟩
    have hc_ord : orderOf cF ∣ d := by
      apply orderOf_dvd_of_pow_eq_one
      apply Subtype.ext
      change (SemidirectProduct.inr g.right : A) ^ d = 1
      rw [← map_pow]
      have hd1 : g.right ^ d = 1 := by
        apply Multiplicative.toAdd.injective
        change d • Multiplicative.toAdd g.right = 0
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      rw [hd1, map_one]
    have hv_ord : orderOf vF ∣ p := by
      apply orderOf_dvd_of_pow_eq_one
      apply Subtype.ext
      change (SemidirectProduct.inl v : A) ^ p = 1
      rw [← map_pow]
      have hp1 : v ^ p = 1 := by
        apply Multiplicative.toAdd.injective
        funext i
        change p • Multiplicative.toAdd v i = 0
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      rw [hp1, map_one]
    have hcop_ord : Nat.Coprime (orderOf cF) (orderOf vF) :=
      Nat.Coprime.coprime_dvd_left hc_ord (Nat.Coprime.coprime_dvd_right hv_ord hcop.symm)
    have hcomm := congrArg Subtype.val (isNilpotent_commute_of_coprime_order hcop_ord)
    have hleft := congrArg SemidirectProduct.left hcomm
    change 1 * φ g.right v = v * φ 1 1 at hleft
    simpa using hleft
  exact ⟨g.left, SemidirectProduct.ext rfl hgr_eq.symm⟩

lemma affine_coreOnPrimes_eq_bot_of_not_mem {p d n : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    (P : Set ℕ) (hpnot : p ∉ P)
    (φ : Multiplicative (ZMod d) →* MulAut (Multiplicative (Fin n → ZMod p)))
    (hinj : Function.Injective φ) :
    coreOnPrimes P ((Multiplicative (Fin n → ZMod p)) ⋊[φ] (Multiplicative (ZMod d))) = ⊥ := by
  have : NeZero d := ⟨by omega⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let A := (Multiplicative (Fin n → ZMod p)) ⋊[φ] (Multiplicative (ZMod d))
  let M := coreOnPrimes P A
  let V : Subgroup A := SemidirectProduct.inl.range
  have hMn : M.Normal := coreOnPrimes_normal P
  have hVn : V.Normal := by
    change (SemidirectProduct.inl.range : Subgroup A).Normal
    rw [← semidirectProduct_ker_rightHom]; exact MonoidHom.normal_ker _
  have hVcard : Nat.card V = p ^ n := by
    have e : Multiplicative (Fin n → ZMod p) ≃* V :=
      MulEquiv.ofBijective SemidirectProduct.inl.rangeRestrict
        ⟨fun a b h => SemidirectProduct.inl_injective (congrArg Subtype.val h),
         SemidirectProduct.inl.rangeRestrict_surjective⟩
    rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
    simp [Fintype.card_pi, ZMod.card]
  have hcop : Nat.Coprime (Nat.card M) (Nat.card V) := by
    rw [hVcard]
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hdvd
    exact hpnot (coreOnPrimes_prime_mem P hp hdvd)
  have hinf : M ⊓ V = ⊥ := inf_eq_bot_of_coprime_card hcop
  have hcomm := commute_of_normal_inf_bot hinf
  rw [eq_bot_iff]
  intro g hg
  have hgr : g.right = 1 := by
    apply hinj; apply MulEquiv.ext; intro v
    have h1 := congrArg SemidirectProduct.left (hcomm g hg (SemidirectProduct.inl v) ⟨v, rfl⟩)
    change g.left * φ g.right v = v * φ 1 g.left at h1
    simp only [map_one, MulAut.one_apply] at h1
    rw [mul_comm v g.left] at h1
    simpa using mul_left_cancel h1
  have hgV : g ∈ V := ⟨g.left, SemidirectProduct.ext rfl hgr.symm⟩
  have : g ∈ M ⊓ V := ⟨hg, hgV⟩
  rwa [hinf] at this

lemma affine_not_normal_sylow {p d n q : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    (hcop : Nat.Coprime p d) (hq : q.Prime) (hqd : q ∣ d)
    (φ : Multiplicative (ZMod d) →* MulAut (Multiplicative (Fin n → ZMod p)))
    (hinj : Function.Injective φ) :
    ¬ (∀ Q : Sylow q ((Multiplicative (Fin n → ZMod p)) ⋊[φ] (Multiplicative (ZMod d))),
      (Q : Subgroup ((Multiplicative (Fin n → ZMod p)) ⋊[φ] (Multiplicative (ZMod d)))).Normal) := by
  have : NeZero d := ⟨by omega⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact q.Prime := ⟨hq⟩
  let A := (Multiplicative (Fin n → ZMod p)) ⋊[φ] (Multiplicative (ZMod d))
  intro hnorm
  let Q : Sylow q A := Classical.arbitrary _
  have hQn : (Q : Subgroup A).Normal := hnorm Q
  have hne : p ≠ q := by
    rintro rfl
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hqd)
  have hQle : (Q : Subgroup A) ≤ coreOnPrimes {q} A := by
    refine le_coreOnPrimes {q} hQn fun r hr hdvd => ?_
    exact (isPGroup_iff_prime_dvd hq).mp Q.isPGroup' r hr hdvd
  have hbot : coreOnPrimes {q} A = ⊥ :=
    affine_coreOnPrimes_eq_bot_of_not_mem hp hd {q} (by simpa using hne) φ hinj
  rw [hbot, le_bot_iff] at hQle
  have hqcard : q ∣ Nat.card A := by
    have e : A ≃ (Fin n → ZMod p) × ZMod d :=
      { toFun := fun x => (Multiplicative.toAdd x.left, Multiplicative.toAdd x.right)
        invFun := fun y => ⟨Multiplicative.ofAdd y.1, Multiplicative.ofAdd y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card]
    exact dvd_mul_of_dvd_right hqd _
  have hqidx : (Q : Subgroup A).index = Nat.card A := by
    rw [hQle, Subgroup.index_bot]
  rw [← hqidx] at hqcard
  exact Q.not_dvd_index hqcard

lemma affine_pow_mem_fitting_imp {p d n r a m : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    (hcop : Nat.Coprime p d) (hr : r.Prime) (hrad : r ^ a ∣ d)
    (φ : Multiplicative (ZMod d) →* MulAut (Multiplicative (Fin n → ZMod p)))
    (hinj : Function.Injective φ)
    (hpow : ∀ (P : Sylow r ((Multiplicative (Fin n → ZMod p)) ⋊[φ] (Multiplicative (ZMod d))))
      (x : P), (x : (Multiplicative (Fin n → ZMod p)) ⋊[φ] (Multiplicative (ZMod d))) ^ m ∈
        fittingSubgroup ((Multiplicative (Fin n → ZMod p)) ⋊[φ] (Multiplicative (ZMod d)))) :
    r ^ a ∣ m := by
  have : NeZero d := ⟨by omega⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact r.Prime := ⟨hr⟩
  let A := (Multiplicative (Fin n → ZMod p)) ⋊[φ] (Multiplicative (ZMod d))
  obtain ⟨k, hk⟩ := hrad
  let c : Multiplicative (ZMod d) := Multiplicative.ofAdd (k : ZMod d)
  let x : A := SemidirectProduct.inr c
  have hx_pow : x ^ (r ^ a) = 1 := by
    change (SemidirectProduct.inr c : A) ^ (r ^ a) = 1
    rw [← map_pow]
    have hc : c ^ (r ^ a) = 1 := by
      apply Multiplicative.toAdd.injective
      change r ^ a • (k : ZMod d) = 0
      rw [nsmul_eq_mul, ← Nat.cast_mul, ← hk, ZMod.natCast_self]
    rw [hc, map_one]
  have hP : IsPGroup r (Subgroup.zpowers x) := by
    rw [IsPGroup.iff_card]
    have hord : orderOf x ∣ r ^ a := orderOf_dvd_of_pow_eq_one hx_pow
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hr).mp hord
    exact ⟨j, by rw [Nat.card_zpowers, hj]⟩
  obtain ⟨P, hPle⟩ := hP.exists_le_sylow
  have hxm : x ^ m ∈ fittingSubgroup A := hpow P ⟨x, hPle (Subgroup.mem_zpowers x)⟩
  rw [affine_fittingSubgroup_eq_inl hp hd hcop φ hinj] at hxm
  rcases hxm with ⟨v, hv⟩
  have hright := congrArg SemidirectProduct.right hv
  change 1 = (SemidirectProduct.inr c ^ m : A).right at hright
  rw [← map_pow] at hright
  have hc1 : c ^ m = 1 := hright.symm
  have hmod : (m * k : ZMod d) = 0 := by
    have := congrArg Multiplicative.toAdd hc1
    simpa [c, nsmul_eq_mul] using this
  have hdvd : d ∣ m * k := (ZMod.natCast_eq_zero_iff (m * k) d).mp (by simpa using hmod)
  rw [hk] at hdvd
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
    rw [hk0, mul_zero] at hk
    omega
  exact (Nat.mul_dvd_mul_iff_right hk_pos).mp (by simpa [mul_comm] using hdvd)

lemma affine_exclusions_inClassB {G : Type} [Group G] [Fintype G] (hB : InClassB G) :
    ¬ HasAffineSection G 3 4 ∧ ¬ HasAffineSection G 2 9 ∧
    ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → 5 ≤ max p q → ¬ HasAffineSection G p q := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hp, hd, hcop, n, φ, _, hinj, _, hsec⟩
    have hBA := inClassB_of_section hsec hB
    have h4 : 2 ^ 2 ∣ 6 := affine_pow_mem_fitting_imp hp hd hcop Nat.prime_two (by decide) φ hinj
      (fun _ x => hBA.2.2.2.2 x.1)
    omega
  · rintro ⟨hp, hd, hcop, n, φ, _, hinj, _, hsec⟩
    have hBA := inClassB_of_section hsec hB
    have h9 : 3 ^ 2 ∣ 6 := affine_pow_mem_fitting_imp hp hd hcop Nat.prime_three (by decide) φ hinj
      (fun _ x => hBA.2.2.2.2 x.1)
    omega
  · rintro p q hp hq hne hmax ⟨_, hd, hcop, n, φ, _, hinj, _, hsec⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero q := ⟨hq.ne_zero⟩
    have hBA := inClassB_of_section hsec hB
    by_cases hq5 : 5 ≤ q
    · have hq6 : q ∣ 6 := by
        have h1 : q ^ 1 ∣ 6 := affine_pow_mem_fitting_imp hp hd hcop hq (by rw [pow_one]) φ hinj
          (fun _ x => hBA.2.2.2.2 x.1)
        simpa using h1
      have hle : q ≤ 6 := Nat.le_of_dvd (by norm_num) hq6
      have hne6 : q ≠ 6 := fun h6 => by rw [h6] at hq; exact absurd hq (by decide)
      have hqeq5 : q = 5 := by omega
      rw [hqeq5] at hq6
      exact absurd hq6 (by decide)
    · have hp5 : 5 ≤ p := by rcases le_max_iff.mp hmax with h | h <;> omega
      let A := (Multiplicative (Fin n → ZMod p)) ⋊[φ] (Multiplicative (ZMod q))
      have hpnot : p ∉ ({2, 3} : Set ℕ) := by simp; omega
      have hRbot : coreOnPrimes {2, 3} A = ⊥ :=
        affine_coreOnPrimes_eq_bot_of_not_mem hp hd {2, 3} hpnot φ hinj
      have hP5top : coreOnPrimes {r | 5 ≤ r} A = ⊤ := by
        have hsup := hBA.2.2.1
        rwa [hRbot, bot_sup_eq] at hsup
      have hAnil : Group.IsNilpotent A := by
        have hnil := hBA.2.1
        rw [hP5top] at hnil
        exact (Group.isNilpotent_top (G := A)).mp hnil
      have hFtop : fittingSubgroup A = ⊤ :=
        eq_top_iff.mpr (le_fittingSubgroup Subgroup.normal_top ((Group.isNilpotent_top (G := A)).mpr hAnil))
      rw [affine_fittingSubgroup_eq_inl hp hd hcop φ hinj] at hFtop
      have hmem : (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod q)) : A) ∈
          SemidirectProduct.inl.range := by rw [hFtop]; trivial
      rcases hmem with ⟨v, hv⟩
      have hright := congrArg SemidirectProduct.right hv
      have h10 : (1 : ZMod q) = 0 := by
        have := congrArg Multiplicative.toAdd hright.symm
        simpa using this
      have : Fact q.Prime := ⟨hq⟩
      exact one_ne_zero h10

lemma affine_exclusions_inClassI {G : Type} [Group G] [Fintype G] (hI : InClassI G) :
    ¬ HasAffineSection G 2 9 ∧ ¬ HasAffineSection G 3 8 ∧
    (∀ p : ℕ, p.Prime → 5 ≤ p → ¬ HasAffineSection G p 3 ∧ ¬ HasAffineSection G p 4) ∧
    (∀ p : ℕ, p.Prime → p ≠ 5 → ¬ HasAffineSection G p 5) := by
  rcases hI with ⟨_, hS5, h3R, h2R, h2F, h3F⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hp, hd, hcop, n, φ, _, hinj, _, hsec⟩
    have hA := sylow_pow_mem_fitting_of_section hsec h3F
    have h9 : 3 ^ 2 ∣ 3 := affine_pow_mem_fitting_imp hp hd hcop Nat.prime_three (by decide) φ hinj hA
    omega
  · rintro ⟨hp, hd, hcop, n, φ, _, hinj, _, hsec⟩
    have hA := sylow_pow_mem_fitting_of_section hsec h2F
    have h8 : 2 ^ 3 ∣ 4 := affine_pow_mem_fitting_imp hp hd hcop Nat.prime_two (by decide) φ hinj hA
    omega
  · intro p hp hp5
    constructor
    · rintro ⟨_, hd, hcop, n, φ, _, hinj, _, hsec⟩
      have : NeZero p := ⟨hp.ne_zero⟩
      have h3A := not_dvd_coreOnPrimes_index_of_section {2, 3} hsec h3R
      have hbot : coreOnPrimes {2, 3} _ = ⊥ :=
        affine_coreOnPrimes_eq_bot_of_not_mem hp hd {2, 3} (by simp; omega) φ hinj
      rw [hbot, Subgroup.index_bot] at h3A
      apply h3A
      have e : ((Multiplicative (Fin n → ZMod p)) ⋊[φ] (Multiplicative (ZMod 3))) ≃
          (Fin n → ZMod p) × ZMod 3 :=
        { toFun := fun x => (Multiplicative.toAdd x.left, Multiplicative.toAdd x.right)
          invFun := fun y => ⟨Multiplicative.ofAdd y.1, Multiplicative.ofAdd y.2⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card]
      exact dvd_mul_left 3 _
    · rintro ⟨_, hd, hcop, n, φ, _, hinj, _, hsec⟩
      have : NeZero p := ⟨hp.ne_zero⟩
      have h2A := sylow_pow_mem_coreOnPrimes_of_section {2, 3} hsec h2R
      have hbot : coreOnPrimes {2, 3} _ = ⊥ :=
        affine_coreOnPrimes_eq_bot_of_not_mem hp hd {2, 3} (by simp; omega) φ hinj
      let A := (Multiplicative (Fin n → ZMod p)) ⋊[φ] (Multiplicative (ZMod 4))
      let x : A := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 4))
      have hx4 : x ^ (2 ^ 2) = 1 := by
        change (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 4)) : A) ^ 4 = 1
        rw [← map_pow]
        have : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 4 = 1 := by
          apply Multiplicative.toAdd.injective; decide
        rw [this, map_one]
      have hP : IsPGroup 2 (Subgroup.zpowers x) := by
        rw [IsPGroup.iff_card]
        obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hx4)
        exact ⟨j, by rw [Nat.card_zpowers, hj]⟩
      obtain ⟨P, hPle⟩ := hP.exists_le_sylow
      have hx2 : x ^ 2 ∈ coreOnPrimes {2, 3} A := h2A P ⟨x, hPle (Subgroup.mem_zpowers x)⟩
      rw [hbot, Subgroup.mem_bot] at hx2
      have hright := congrArg SemidirectProduct.right hx2
      change (Multiplicative.ofAdd (1 : ZMod 4) ^ 2) = 1 at hright
      have h20 : (2 : ZMod 4) = 0 := by
        have := congrArg Multiplicative.toAdd hright
        simpa using this
      exact absurd h20 (by decide)
  · rintro p hp hne ⟨_, hd, hcop, n, φ, _, hinj, _, hsec⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    exact affine_not_normal_sylow hp hd hcop (by decide) dvd_rfl φ hinj
      (isNormal_sylow_of_section hsec hS5)

lemma affine_exclusions_inClassJ {G : Type} [Group G] [Fintype G] (hJ : InClassJ G) :
    ¬ HasAffineSection G 3 4 ∧
    ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ HasAffineSection G p 2 := by
  rcases hJ with ⟨_, B₀, P₅, Q, hB0small, hP5, hQ, hMn, hcomm, hsup, hfitB0⟩
  obtain ⟨hB0n, _, hB0idx_5, _⟩ := inClassJ_normal_parts hB0small hP5 hQ hMn hcomm hsup
  have hB0leR : B₀ ≤ coreOnPrimes {2, 3} G :=
    le_coreOnPrimes {2, 3} hB0n fun p hp hdvd => by simpa using hB0small p hp hdvd
  have hFB0le : (fittingSubgroup B₀).map B₀.subtype ≤ fittingSubgroup G :=
    fittingSubgroup_normal_le B₀
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2R : ¬ 2 ∣ (coreOnPrimes {2, 3} G).index := fun h2 => by
    have := hB0idx_5 2 Nat.prime_two (dvd_trans h2 (Subgroup.index_dvd_of_le hB0leR))
    omega
  have h2F : ∀ (P : Sylow 2 G) (x : P), (x : G) ^ 2 ∈ fittingSubgroup G := by
    intro P x
    have h2idx : ¬ 2 ∣ B₀.index := fun hdvd => by have := hB0idx_5 2 Nat.prime_two hdvd; omega
    have hxB : x.1 ∈ B₀ := sylow_le_normal_of_coprime_index B₀ h2idx P x.2
    obtain ⟨k, hk⟩ := P.isPGroup' x
    have hx_pow : (⟨x.1, hxB⟩ : B₀) ^ (2 ^ k) = 1 :=
      Subtype.ext (congrArg (fun z : P => z.1) hk)
    have hx6 : (⟨x.1, hxB⟩ : B₀) ^ (3 * 2) ∈ fittingSubgroup B₀ := by simpa using hfitB0 ⟨x.1, hxB⟩
    have hx2 : (⟨x.1, hxB⟩ : B₀) ^ 2 ∈ fittingSubgroup B₀ :=
      pow_mem_of_coprime_order (fittingSubgroup B₀) (pow_pos (by decide) k)
        (Nat.Coprime.pow_right k (by decide)) hx6 hx_pow
    exact hFB0le ⟨⟨x.1, hxB⟩ ^ 2, hx2, rfl⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨hp, hd, hcop, n, φ, _, hinj, _, hsec⟩
    have hA := sylow_pow_mem_fitting_of_section hsec h2F
    have h4 : 2 ^ 2 ∣ 2 := affine_pow_mem_fitting_imp hp hd hcop Nat.prime_two (by decide) φ hinj hA
    omega
  · rintro p hp hp5 ⟨_, hd, hcop, n, φ, _, hinj, _, hsec⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have h2A := not_dvd_coreOnPrimes_index_of_section {2, 3} hsec h2R
    have hbot : coreOnPrimes {2, 3} _ = ⊥ :=
      affine_coreOnPrimes_eq_bot_of_not_mem hp hd {2, 3} (by simp; omega) φ hinj
    rw [hbot, Subgroup.index_bot] at h2A
    apply h2A
    have e : ((Multiplicative (Fin n → ZMod p)) ⋊[φ] (Multiplicative (ZMod 2))) ≃
        (Fin n → ZMod p) × ZMod 2 :=
      { toFun := fun x => (Multiplicative.toAdd x.left, Multiplicative.toAdd x.right)
        invFun := fun y => ⟨Multiplicative.ofAdd y.1, Multiplicative.ofAdd y.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card]
    exact dvd_mul_left 2 _

lemma affine_exclusions_inClassO {G : Type} [Group G] [Fintype G] (hO : InClassO G) :
    ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → 7 ≤ q → ¬ HasAffineSection G p q := by
  rcases hO with ⟨_, hnil5, B₀, hB0small, hsup, _, _⟩
  let P5 := coreOnPrimes {p | 5 ≤ p} G
  have hP5n : P5.Normal := coreOnPrimes_normal {p | 5 ≤ p}
  have hcop : Nat.Coprime (Nat.card P5) (Nat.card B₀) := by
    by_contra hnc
    obtain ⟨p, hp, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hge5 : 5 ≤ p := coreOnPrimes_prime_mem {p | 5 ≤ p} hp h1
    rcases hB0small p hp h2 with rfl | rfl <;> omega
  have hcardG : Nat.card G = Nat.card P5 * Nat.card B₀ := by
    have := card_sup_mul_card_inf_of_normal B₀ P5
    rw [sup_comm, hsup, inf_comm, inf_eq_bot_of_coprime_card hcop, Subgroup.card_top,
      Subgroup.card_bot, mul_one, mul_comm] at this
    exact this
  have hP5idx : P5.index = Nat.card B₀ := by
    have := P5.card_mul_index
    rw [hcardG] at this
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos this
  rintro p q hp hq hne hq7 ⟨_, hd, hcop_pq, n, φ, _, hinj, _, hsec⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : Fact q.Prime := ⟨hq⟩
  have hSq : ∀ Q : Sylow q G, (Q : Subgroup G).Normal := by
    intro Q
    have hqidx : ¬ q ∣ P5.index := by
      rw [hP5idx]
      intro hdvd
      rcases hB0small q hq hdvd with rfl | rfl <;> omega
    have hQle : (Q : Subgroup G) ≤ P5 := sylow_le_normal_of_coprime_index P5 hqidx Q
    let Q' : Sylow q P5 :=
      { toSubgroup := (Q : Subgroup G).subgroupOf P5
        isPGroup' := by
          rw [isPGroup_iff_prime_dvd hq]
          intro r hr hdvd
          rw [card_subgroupOf_eq_card_inf, inf_eq_right.mpr hQle] at hdvd
          exact (isPGroup_iff_prime_dvd hq).mp Q.isPGroup' r hr hdvd
        is_maximal' := by
          intro R hRp hle
          have hRmap : IsPGroup q (R.map P5.subtype) := hRp.map P5.subtype
          have hQleR : (Q : Subgroup G) ≤ R.map P5.subtype := fun x hx => ⟨⟨x, hQle hx⟩, hle hx, rfl⟩
          have heq := Q.is_maximal' hRmap hQleR
          apply le_antisymm _ hle
          intro y hy; exact heq ▸ Subgroup.mem_map_of_mem P5.subtype hy }
    have hTFAE : Group.IsNilpotent P5 ↔
        ∀ (r : ℕ) (_ : Fact r.Prime) (R : Sylow r P5), (↑R : Subgroup P5).Normal :=
      (Group.isNilpotent_of_finite_tfae (G := P5)).out 1 4
    have hQ'n : (Q' : Subgroup P5).Normal := hTFAE.mp hnil5 q inferInstance Q'
    have : Subsingleton (Sylow q P5) := subsingleton_sylow_of_normal Q' hQ'n
    have : (Q' : Subgroup P5).Characteristic := Sylow.characteristic_of_subsingleton Q'
    have hmap : (Q' : Subgroup P5).map P5.subtype = Q := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx; exact ⟨⟨x, hQle hx⟩, hx, rfl⟩
    rw [← hmap]
    exact normal_map_of_characteristic P5 Q'
  exact affine_not_normal_sylow hp hd hcop_pq hq dvd_rfl φ hinj
    (isNormal_sylow_of_section hsec hSq)

/-! ### Part 5: Converse Prime-Power Fitting-Quotient Theorem (§2.2) -/

/-- Any finite abelian group of prime exponent `p` is isomorphic to `Multiplicative (Fin n → ZMod p)`. -/
lemma elemAbelian_mulEquiv_fin {V : Type*} [CommGroup V] [Finite V] {p : ℕ} (hp : p.Prime)
    (hexp : ∀ v : V, v ^ p = 1) (hnt : Nontrivial V) :
    ∃ (n : ℕ), 1 ≤ n ∧ Nonempty (V ≃* Multiplicative (Fin n → ZMod p)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Module (ZMod p) (Additive V) :=
    { smul := fun c x => c.val • x
      one_smul := fun x => by
        change (1 : ZMod p).val • x = x
        rw [ZMod.val_one, one_nsmul]
      mul_smul := fun a b x => by
        change (a * b).val • x = a.val • (b.val • x)
        rw [ZMod.val_mul, ← mul_nsmul, mul_comm b.val a.val]
        have hpx : p • x = 0 := by
          change Additive.ofMul ((Additive.toMul x) ^ p) = Additive.ofMul 1
          rw [hexp]
        have hdiv := Nat.div_add_mod (a.val * b.val) p
        conv_rhs => rw [← hdiv, add_nsmul, mul_nsmul, hpx, smul_zero, zero_add]
      smul_zero := fun a => nsmul_zero a.val
      smul_add := fun a x y => nsmul_add x y a.val
      add_smul := fun a b x => by
        change (a + b).val • x = a.val • x + b.val • x
        rw [ZMod.val_add, ← add_nsmul]
        have hpx : p • x = 0 := by
          change Additive.ofMul ((Additive.toMul x) ^ p) = Additive.ofMul 1
          rw [hexp]
        have hdiv := Nat.div_add_mod (a.val + b.val) p
        conv_rhs => rw [← hdiv, add_nsmul, mul_nsmul, hpx, smul_zero, zero_add]
      zero_smul := fun x => by
        change (0 : ZMod p).val • x = 0
        simp }
  let b := Module.finBasis (ZMod p) (Additive V)
  let n := Module.finrank (ZMod p) (Additive V)
  have hn_pos : 1 ≤ n := by
    have : Nontrivial (Additive V) := hnt
    exact Module.finrank_pos (R := ZMod p) (M := Additive V)
  let eLin : Additive V ≃ₗ[ZMod p] (Fin n → ZMod p) := b.equivFun
  let eMul : V ≃* Multiplicative (Fin n → ZMod p) :=
    { toFun := fun v => Multiplicative.ofAdd (eLin (Additive.ofMul v))
      invFun := fun w => Additive.toMul (eLin.symm (Multiplicative.toAdd w))
      left_inv := fun v => by simp
      right_inv := fun w => by simp
      map_mul' := fun u v => by
        apply Multiplicative.toAdd.injective
        change eLin (Additive.ofMul u + Additive.ofMul v) =
          eLin (Additive.ofMul u) + eLin (Additive.ofMul v)
        exact map_add eLin _ _ }
  exact ⟨n, hn_pos, ⟨eMul⟩⟩

/-- Key 5-line coprime-action descent: if an automorphism `σ` of prime order `r` acts trivially on
a `σ`-invariant normal subgroup `U ⊴ W` of a finite `p`-group `W` (`p ≠ r`), and nontrivially on
`W`, then `σ` acts nontrivially on `W ⧸ U`. -/
lemma coprime_action_quotient_nontriv {W : Type*} [Group W] [Finite W] {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) (hWp : IsPGroup p W)
    (σ : MulAut W) (hσr : σ ^ r = 1) (hσ_nt : ∃ w : W, σ w ≠ w)
    (U : Subgroup W) [U.Normal]
    (hUtriv : ∀ u ∈ U, σ u = u) :
    ∃ w : W, (w⁻¹ * σ w) ∉ U := by
  by_contra hall
  push Not at hall
  rcases hσ_nt with ⟨w, hw⟩
  let u : W := w⁻¹ * σ w
  have huU : u ∈ U := hall w
  have hσw : σ w = w * u := by simp [u]
  have hσu : σ u = u := hUtriv u huU
  have hpow : ∀ k : ℕ, (σ ^ k) w = w * u ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_mul, hσw, map_pow, hσu, mul_assoc, ← pow_succ']
  have hr1 : w * u ^ r = w * 1 := by
    have := hpow r
    rw [hσr, MulAut.one_apply] at this
    simpa using this.symm
  have hur : u ^ r = 1 := mul_left_cancel hr1
  obtain ⟨k, hk⟩ := hWp u
  have hcop : Nat.Coprime r (p ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes hr hp).mpr hne.symm)
  have hu1 : u = 1 := by
    have h1 : orderOf u ∣ r := orderOf_dvd_of_pow_eq_one hur
    have h2 : orderOf u ∣ p ^ k := orderOf_dvd_of_pow_eq_one hk
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 h2))
  apply hw
  rw [hσw, hu1, mul_one]

/-- Any homomorphism out of `Multiplicative (ZMod (r ^ a))` (`r` prime, `1 ≤ a`) is injective iff
it is nontrivial on `ofAdd (r ^ (a - 1))`. -/
lemma injective_of_map_prime_pow_ne_one {H : Type*} [Group H] {r a : ℕ}
    (hr : r.Prime) (ha : 1 ≤ a) [NeZero (r ^ a)]
    (φ : Multiplicative (ZMod (r ^ a)) →* H)
    (hne : φ (Multiplicative.ofAdd ((r ^ (a - 1) : ℕ) : ZMod (r ^ a))) ≠ 1) :
    Function.Injective φ := by
  rw [injective_iff_map_eq_one]
  intro c hc
  by_contra hc1
  let x : ZMod (r ^ a) := Multiplicative.toAdd c
  have hx0 : x ≠ 0 := fun h => hc1 (Multiplicative.toAdd.injective (by simpa [x] using h))
  have hxval_pos : 0 < x.val := Nat.pos_of_ne_zero fun h => hx0 ((ZMod.val_eq_zero x).mp h)
  have hxval_lt : x.val < r ^ a := ZMod.val_lt x
  let v := x.val.factorization r
  have hv_lt : v < a := by
    by_contra hge
    have hle : a ≤ v := not_lt.mp hge
    have hdvd : r ^ a ∣ x.val :=
      dvd_trans (Nat.pow_dvd_pow r hle) (Nat.ordProj_dvd x.val r)
    exact not_le_of_gt hxval_lt (Nat.le_of_dvd hxval_pos hdvd)
  obtain ⟨m, hm⟩ := Nat.ordProj_dvd x.val r
  have hrm : ¬ r ∣ m := by
    intro hrm
    have h1 : r ^ (v + 1) ∣ x.val := by
      rcases hrm with ⟨k, rfl⟩
      exact ⟨k, by rw [hm, pow_succ]; ring⟩
    have h2 : v + 1 ≤ v := (hr.pow_dvd_iff_le_factorization hxval_pos.ne').mp h1
    omega
  have hcop : Nat.Coprime m r := (hr.coprime_iff_not_dvd.mpr hrm).symm
  have hgcd : Nat.gcd m r = 1 := hcop.gcd_eq_one
  obtain ⟨u, hu⟩ : ∃ u : ℕ, r ∣ (m * u - 1) ∧ 1 ≤ m * u := by
    have hu_raw : ∃ u : ℕ, m * u % r = 1 % r := by
      refine ⟨(Nat.gcdA m r % r).toNat, ?_⟩
      have hbez : (m : ℤ) * Nat.gcdA m r + (r : ℤ) * Nat.gcdB m r = 1 := by
        have := Nat.gcd_eq_gcd_ab m r; omega
      have hmod_nonneg : 0 ≤ Nat.gcdA m r % (r : ℤ) :=
        Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr hr.ne_zero)
      have hcoe : ((Nat.gcdA m r % (r : ℤ)).toNat : ℤ) = Nat.gcdA m r % (r : ℤ) :=
        Int.toNat_of_nonneg hmod_nonneg
      have hcong : ((m * (Nat.gcdA m r % (r : ℤ)).toNat : ℕ) : ℤ) % (r : ℤ) = (1 : ℤ) % (r : ℤ) := by
        rw [Nat.cast_mul, hcoe, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
        have h1 : (m : ℤ) * Nat.gcdA m r = 1 - (r : ℤ) * Nat.gcdB m r := by linarith
        rw [h1, sub_eq_add_neg, ← mul_neg, Int.add_mul_emod_self_left]
      exact Int.ofNat.inj (by simpa [Int.natCast_emod] using hcong)
    rcases hu_raw with ⟨u, hu⟩
    rw [Nat.mod_eq_of_lt hr.one_lt] at hu
    have hpos : 1 ≤ m * u := by
      by_contra h0; have : m * u = 0 := by omega
      rw [this] at hu; simp at hu
    refine ⟨u, ?_, hpos⟩
    have hdiv := Nat.div_add_mod (m * u) r
    exact ⟨m * u / r, by omega⟩
  rcases hu with ⟨⟨q, hq⟩, _⟩
  have hmul_eq : (u * r ^ (a - 1 - v)) • x = ((r ^ (a - 1) : ℕ) : ZMod (r ^ a)) := by
    have hx_cast : x = (x.val : ZMod (r ^ a)) := (ZMod.natCast_zmod_val x).symm
    rw [hx_cast, nsmul_eq_mul, ← Nat.cast_mul]
    have heq_nat : u * r ^ (a - 1 - v) * x.val = r ^ (a - 1) + r ^ a * q := by
      have h1 : r ^ (a - 1 - v) * r ^ v = r ^ (a - 1) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have h2 : r ^ (a - 1) * r = r ^ a := by
        rw [← pow_succ, Nat.sub_add_cancel ha]
      calc u * r ^ (a - 1 - v) * x.val = u * r ^ (a - 1 - v) * (r ^ v * m) := by rw [hm]
        _ = (r ^ (a - 1 - v) * r ^ v) * (m * u) := by ring
        _ = r ^ (a - 1) * (1 + r * q) := by rw [h1, show m * u = 1 + r * q by omega]
        _ = r ^ (a - 1) + (r ^ (a - 1) * r) * q := by ring
        _ = r ^ (a - 1) + r ^ a * q := by rw [h2]
    rw [heq_nat, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  have hpow_c : c ^ (u * r ^ (a - 1 - v)) =
      Multiplicative.ofAdd ((r ^ (a - 1) : ℕ) : ZMod (r ^ a)) := by
    apply Multiplicative.toAdd.injective
    simpa [x] using hmul_eq
  apply hne
  rw [← hpow_c, map_pow, hc, one_pow]

/-- Step A: find `C`-invariant `U₀ ≤ W₀ ≤ Q` with `U₀ ⊴ W₀`, `W₀ / U₀` abelian of exponent `p`,
and `z₀` acting nontrivially on `W₀ / U₀`. -/
lemma coprime_action_elemAbelian_subgroups {Q C : Type*} [Group Q] [Finite Q] [Group C]
    {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) (hQp : IsPGroup p Q)
    (α : C →* MulAut Q) (z₀ : C) (hz0_r : z₀ ^ r = 1) (hnt : ∃ q : Q, α z₀ q ≠ q) :
    ∃ (W₀ U₀ : Subgroup Q),
      U₀ ≤ W₀ ∧
      (U₀.subgroupOf W₀).Normal ∧
      (∀ c : C, ∀ w ∈ W₀, α c w ∈ W₀) ∧
      (∀ c : C, ∀ u ∈ U₀, α c u ∈ U₀) ∧
      (∀ a ∈ W₀, ∀ b ∈ W₀, a * b * a⁻¹ * b⁻¹ ∈ U₀) ∧
      (∀ a ∈ W₀, a ^ p ∈ U₀) ∧
      (∃ w ∈ W₀, w⁻¹ * α z₀ w ∉ U₀) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hexW0 : ∃ m : ℕ, ∃ W : Subgroup Q,
      (∀ c : C, ∀ w ∈ W, α c w ∈ W) ∧ (∃ w ∈ W, α z₀ w ≠ w) ∧ Nat.card W = m := by
    rcases hnt with ⟨q, hqne⟩
    exact ⟨Nat.card (⊤ : Subgroup Q), ⊤, fun _ _ _ => trivial, ⟨q, trivial, hqne⟩, rfl⟩
  let m₀ := Nat.find hexW0
  obtain ⟨W₀, hW0_inv, hW0_nt, hW0_card⟩ := Nat.find_spec hexW0
  let α₀ : C →* MulAut W₀ :=
    { toFun := fun c =>
        { toFun := fun w => ⟨α c w.1, hW0_inv c w.1 w.2⟩
          invFun := fun w => ⟨α c⁻¹ w.1, hW0_inv c⁻¹ w.1 w.2⟩
          left_inv := fun w => by
            apply Subtype.ext
            change α c⁻¹ (α c w.1) = w.1
            rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
          right_inv := fun w => by
            apply Subtype.ext
            change α c (α c⁻¹ w.1) = w.1
            rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
          map_mul' := fun u v => Subtype.ext (map_mul (α c) u.1 v.1) }
      map_one' := by apply MulEquiv.ext; intro w; apply Subtype.ext; change α 1 w.1 = w.1; simp
      map_mul' := fun c₁ c₂ => by
        apply MulEquiv.ext; intro w; apply Subtype.ext
        change α (c₁ * c₂) w.1 = α c₁ (α c₂ w.1); rw [map_mul]; rfl }
  let Φ : Subgroup W₀ :=
    Subgroup.closure {u : W₀ | (∃ s t : W₀, u = s * t * s⁻¹ * t⁻¹) ∨ (∃ s : W₀, u = s ^ p)}
  have hΦ_map : ∀ e : MulAut W₀, Φ.map e.toMonoidHom ≤ Φ := by
    rintro e _ ⟨x, hx, rfl⟩
    refine Subgroup.closure_induction
      (p := fun y _ => e y ∈ Φ)
      ?_ (by rw [map_one]; exact Φ.one_mem)
      (fun _ _ _ _ ha hb => by rw [map_mul]; exact Φ.mul_mem ha hb)
      (fun _ _ ha => by rw [map_inv]; exact Φ.inv_mem ha) hx
    rintro u (⟨s, t, rfl⟩ | ⟨s, rfl⟩)
    · exact Subgroup.subset_closure (Or.inl ⟨e s, e t, by simp [map_mul, map_inv]⟩)
    · exact Subgroup.subset_closure (Or.inr ⟨e s, by simp [map_pow]⟩)
  have hΦ_char : Φ.Characteristic := by
    refine Subgroup.characteristic_iff_comap_le.mpr fun e x hx => ?_
    have hmem : e.symm (e x) ∈ Φ := hΦ_map e.symm ⟨e x, hx, rfl⟩
    simpa using hmem
  have hΦ_norm : Φ.Normal := inferInstance
  have hΦ_inv : ∀ c : C, ∀ u ∈ Φ, α₀ c u ∈ Φ := fun c u hu => by
    have hfix : Φ.comap (α₀ c⁻¹).toMonoidHom = Φ := hΦ_char.fixed (α₀ c⁻¹)
    rw [← hfix]; change α₀ c⁻¹ (α₀ c u) ∈ Φ
    rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; exact hu
  have hW0_p : IsPGroup p W₀ := by
    rw [isPGroup_iff_prime_dvd hp]
    intro q hq hdvd
    exact (isPGroup_iff_prime_dvd hp).mp hQp q hq (dvd_trans hdvd (Subgroup.card_subgroup_dvd_card W₀))
  have hW0_nt' : Nontrivial W₀ := by
    rcases hW0_nt with ⟨w, hw, hne⟩
    refine ⟨⟨⟨w, hw⟩, 1, fun h => hne ?_⟩⟩
    have hw1 : w = 1 := congrArg Subtype.val h
    rw [hw1, map_one]
  have hΦ_lt : Φ < ⊤ := by
    have hW0_nil : Group.IsNilpotent W₀ := hW0_p.isNilpotent
    have hp_dvd : p ∣ Nat.card W₀ := by
      obtain ⟨k, hk⟩ := hW0_p.exists_card_eq
      cases k with
      | zero => exact absurd (by simpa using hk : Nat.card W₀ = 1) (Finite.one_lt_card.ne')
      | succ k => exact hk ▸ dvd_pow_self p (Nat.succ_ne_zero k)
    obtain ⟨M, hMidx, hMn⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card hp_dvd
    have hMcard : Nat.card (W₀ ⧸ M) = p := hMidx
    have hMcyc : IsCyclic (W₀ ⧸ M) := isCyclic_of_prime_card hMcard
    have hΦleM : Φ ≤ M := by
      rw [Subgroup.closure_le]
      rintro u (⟨s, t, rfl⟩ | ⟨s, rfl⟩)
      · change s * t * s⁻¹ * t⁻¹ ∈ M
        rw [← QuotientGroup.eq_one_iff]
        obtain ⟨g, hg⟩ := hMcyc.exists_generator
        obtain ⟨ms, hms⟩ := hg (QuotientGroup.mk s)
        obtain ⟨mt, hmt⟩ := hg (QuotientGroup.mk t)
        have h1 : (QuotientGroup.mk s : W₀ ⧸ M) * QuotientGroup.mk t =
            QuotientGroup.mk t * QuotientGroup.mk s := by
          rw [← hms, ← hmt, ← zpow_add, ← zpow_add, add_comm]
        change (QuotientGroup.mk s : W₀ ⧸ M) * QuotientGroup.mk t *
          (QuotientGroup.mk s)⁻¹ * (QuotientGroup.mk t)⁻¹ = 1
        rw [h1]; group
      · change s ^ p ∈ M
        rw [← QuotientGroup.eq_one_iff]
        change (QuotientGroup.mk s : W₀ ⧸ M) ^ p = 1
        rw [← hMcard]; exact pow_natCard_eq_one _
    refine lt_top_iff_ne_top.mpr fun htop => ?_
    have hMtop : M = ⊤ := eq_top_iff.mpr (htop ▸ hΦleM)
    rw [hMtop, Subgroup.index_top] at hMidx
    exact hp.ne_one hMidx.symm
  have hΦ_triv : ∀ u ∈ Φ, α₀ z₀ u = u := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨u, hu, hune⟩
    let ΦQ : Subgroup Q := Φ.map W₀.subtype
    have hcard_lt : Nat.card ΦQ < m₀ := by
      change Nat.card ΦQ < Nat.find hexW0
      rw [← hW0_card]
      have hcardEq : Nat.card ΦQ = Nat.card Φ :=
        Nat.card_congr (Φ.equivMapOfInjective W₀.subtype W₀.subtype_injective).toEquiv.symm
      rw [hcardEq]
      have hmul := Φ.card_mul_index
      have hidx_gt : 1 < Φ.index := by
        by_contra hle
        have hpos : 0 < Φ.index := by
          by_contra h0
          have hz : Φ.index = 0 := by omega
          rw [hz, mul_zero] at hmul
          exact (Nat.card_pos (α := W₀)).ne' hmul.symm
        have h1 : Φ.index = 1 := by omega
        exact hΦ_lt.ne (Subgroup.eq_top_of_card_eq Φ (by rw [← hmul, h1, mul_one]))
      nlinarith [Nat.card_pos (α := Φ)]
    refine Nat.find_min hexW0 hcard_lt ⟨ΦQ, ?_, ?_, rfl⟩
    · rintro c _ ⟨v, hv, rfl⟩
      exact ⟨α₀ c v, hΦ_inv c v hv, rfl⟩
    · exact ⟨u.1, ⟨u, hu, rfl⟩, fun h => hune (Subtype.ext h)⟩
  have hV0_nt : ∃ w : W₀, (w⁻¹ * α₀ z₀ w) ∉ Φ :=
    coprime_action_quotient_nontriv hp hr hpr hW0_p (α₀ z₀)
      (by rw [← map_pow, hz0_r, map_one])
      (by rcases hW0_nt with ⟨w, hw, hne⟩; exact ⟨⟨w, hw⟩, fun h => hne (congrArg Subtype.val h)⟩)
      Φ hΦ_triv
  let U₀ : Subgroup Q := Φ.map W₀.subtype
  have hU0_sub : U₀.subgroupOf W₀ = Φ := by
    ext w; constructor
    · rintro ⟨v, hv, heq⟩; have : v = w := Subtype.ext heq; rwa [← this]
    · intro hw; exact ⟨w, hw, rfl⟩
  refine ⟨W₀, U₀, Subgroup.map_subtype_le _, hU0_sub.symm ▸ hΦ_norm, hW0_inv, ?_, ?_, ?_, ?_⟩
  · rintro c _ ⟨u, hu, rfl⟩; exact ⟨α₀ c u, hΦ_inv c u hu, rfl⟩
  · intro a ha b hb
    exact ⟨⟨a, ha⟩ * ⟨b, hb⟩ * ⟨a, ha⟩⁻¹ * ⟨b, hb⟩⁻¹,
      Subgroup.subset_closure (Or.inl ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩), rfl⟩
  · intro a ha
    exact ⟨⟨a, ha⟩ ^ p, Subgroup.subset_closure (Or.inr ⟨⟨a, ha⟩, rfl⟩), rfl⟩
  · rcases hV0_nt with ⟨w, hw⟩
    refine ⟨w.1, w.2, fun hmem => hw ?_⟩
    rw [← hU0_sub]; exact hmem

/-- Step B: inside `U₀ ≤ W₀ ≤ Q` with `W₀ / U₀` abelian of exponent `p`, minimize `|W / U|` over
`C`-invariant `U₀ ≤ U ≤ W ≤ W₀` with `z₀` acting nontrivially on `W / U` to obtain an irreducible
elementary abelian `p`-section on which `z₀` acts nontrivially. -/
lemma coprime_action_minimal_irred_subgroups {Q C : Type*} [Group Q] [Finite Q] [Group C]
    {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) (hQp : IsPGroup p Q)
    (α : C →* MulAut Q) (z₀ : C) (hz0_r : z₀ ^ r = 1)
    (W₀ U₀ : Subgroup Q) (hU0W0 : U₀ ≤ W₀)
    (hW0_inv : ∀ c : C, ∀ w ∈ W₀, α c w ∈ W₀)
    (hU0_inv : ∀ c : C, ∀ u ∈ U₀, α c u ∈ U₀)
    (hcomm0 : ∀ a ∈ W₀, ∀ b ∈ W₀, a * b * a⁻¹ * b⁻¹ ∈ U₀)
    (hexp0 : ∀ a ∈ W₀, a ^ p ∈ U₀)
    (hnt0 : ∃ w ∈ W₀, w⁻¹ * α z₀ w ∉ U₀) :
    ∃ (W U : Subgroup Q),
      U ≤ W ∧
      (U.subgroupOf W).Normal ∧
      (∀ c : C, ∀ w ∈ W, α c w ∈ W) ∧
      (∀ c : C, ∀ u ∈ U, α c u ∈ U) ∧
      (∀ a ∈ W, ∀ b ∈ W, a * b * a⁻¹ * b⁻¹ ∈ U) ∧
      (∀ a ∈ W, a ^ p ∈ U) ∧
      (∃ w ∈ W, w⁻¹ * α z₀ w ∉ U) ∧
      (∀ K : Subgroup Q, U ≤ K → K ≤ W → (∀ c : C, ∀ k ∈ K, α c k ∈ K) → K = U ∨ K = W) := by
  classical
  have hnorm_any : ∀ (W U : Subgroup Q), U₀ ≤ U → U ≤ W → W ≤ W₀ → (U.subgroupOf W).Normal := by
    intro W U hU0 hUW hWW0
    constructor
    rintro ⟨u, huW⟩ huU ⟨g, hgW⟩
    change g * u * g⁻¹ ∈ U
    have h1 : g * u * g⁻¹ * u⁻¹ ∈ U := hU0 (hcomm0 g (hWW0 hgW) u (hWW0 huW))
    have h2 : (g * u * g⁻¹ * u⁻¹) * u = g * u * g⁻¹ := by group
    rw [← h2]
    exact U.mul_mem h1 huU
  have hex : ∃ d : ℕ, ∃ (W U : Subgroup Q),
      U₀ ≤ U ∧ U ≤ W ∧ W ≤ W₀ ∧
      (∀ c : C, ∀ w ∈ W, α c w ∈ W) ∧
      (∀ c : C, ∀ u ∈ U, α c u ∈ U) ∧
      (∃ w ∈ W, w⁻¹ * α z₀ w ∉ U) ∧
      Nat.card (W ⧸ U.subgroupOf W) = d :=
    ⟨Nat.card (W₀ ⧸ U₀.subgroupOf W₀), W₀, U₀, le_rfl, hU0W0, le_rfl, hW0_inv, hU0_inv, hnt0, rfl⟩
  let d₀ := Nat.find hex
  obtain ⟨W, U, hU0U, hUW, hWW0, hW_inv, hU_inv, hWU_nt, hWU_card⟩ := Nat.find_spec hex
  have hUn : (U.subgroupOf W).Normal := hnorm_any W U hU0U hUW hWW0
  refine ⟨W, U, hUW, hUn, hW_inv, hU_inv,
    fun a ha b hb => hU0U (hcomm0 a (hWW0 ha) b (hWW0 hb)),
    fun a ha => hU0U (hexp0 a (hWW0 ha)), hWU_nt, ?_⟩
  intro K hUK hKW hK_inv
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨hKU, hKW_ne⟩
  have hKn : (K.subgroupOf W).Normal := hnorm_any W K (le_trans hU0U hUK) hKW hWW0
  have hUnK : (U.subgroupOf K).Normal := hnorm_any K U hU0U hUK (le_trans hKW hWW0)
  by_cases hKtriv : ∀ k ∈ K, k⁻¹ * α z₀ k ∈ U
  · -- z₀ acts trivially on K / U, hence nontrivially on (W / U) / (K / U) ≃ W / K!
    let V := W ⧸ U.subgroupOf W
    let KV : Subgroup V := (K.subgroupOf W).map (QuotientGroup.mk' (U.subgroupOf W))
    have hKVn : KV.Normal :=
      Subgroup.Normal.map hKn _ (QuotientGroup.mk'_surjective (U.subgroupOf W))
    let αW : MulAut W :=
      { toFun := fun w => ⟨α z₀ w.1, hW_inv z₀ w.1 w.2⟩
        invFun := fun w => ⟨α z₀⁻¹ w.1, hW_inv z₀⁻¹ w.1 w.2⟩
        left_inv := fun w => Subtype.ext (by
          change α z₀⁻¹ (α z₀ w.1) = w.1
          rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl)
        right_inv := fun w => Subtype.ext (by
          change α z₀ (α z₀⁻¹ w.1) = w.1
          rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl)
        map_mul' := fun a b => Subtype.ext (map_mul (α z₀) a.1 b.1) }
    have hαW_r : αW ^ r = 1 := by
      apply MulEquiv.ext; intro w; apply Subtype.ext
      have hpow : ∀ n : ℕ, ((αW ^ n) w).1 = (α (z₀ ^ n)) w.1 := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', pow_succ', MulAut.mul_apply, map_mul, MulAut.mul_apply]
          change α z₀ ((αW ^ n) w).1 = α z₀ (α (z₀ ^ n) w.1)
          rw [ih]
      rw [hpow r, hz0_r, map_one]; rfl
    let σ_hom : V →* V :=
      QuotientGroup.lift (U.subgroupOf W) ((QuotientGroup.mk' (U.subgroupOf W)).comp αW.toMonoidHom)
        fun u hu => (QuotientGroup.eq_one_iff _).mpr (hU_inv z₀ u.1 hu)
    let σ_inv : V →* V :=
      QuotientGroup.lift (U.subgroupOf W) ((QuotientGroup.mk' (U.subgroupOf W)).comp αW.symm.toMonoidHom)
        fun u hu => (QuotientGroup.eq_one_iff _).mpr (hU_inv z₀⁻¹ u.1 hu)
    let σ : MulAut V :=
      { toFun := σ_hom
        invFun := σ_inv
        left_inv := fun v => by
          obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (U.subgroupOf W) v
          change QuotientGroup.mk (αW.symm (αW w)) = QuotientGroup.mk w
          simp
        right_inv := fun v => by
          obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (U.subgroupOf W) v
          change QuotientGroup.mk (αW (αW.symm w)) = QuotientGroup.mk w
          simp
        map_mul' := map_mul σ_hom }
    have hσr : σ ^ r = 1 := by
      apply MulEquiv.ext; intro v
      obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (U.subgroupOf W) v
      have hpow : ∀ n : ℕ, (σ ^ n) (QuotientGroup.mk' (U.subgroupOf W) w) =
          QuotientGroup.mk' (U.subgroupOf W) ((αW ^ n) w) := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, ih]; rfl
      rw [hpow r, hαW_r]; rfl
    have hσ_nt : ∃ v : V, σ v ≠ v := by
      rcases hWU_nt with ⟨w, hw, hwne⟩
      refine ⟨QuotientGroup.mk' (U.subgroupOf W) ⟨w, hw⟩, fun heq => hwne ?_⟩
      have hq : (QuotientGroup.mk (⟨w, hw⟩⁻¹ * αW ⟨w, hw⟩) : V) = 1 := by
        change (QuotientGroup.mk' (U.subgroupOf W) ⟨w, hw⟩)⁻¹ *
            σ (QuotientGroup.mk' (U.subgroupOf W) ⟨w, hw⟩) = 1
        rw [heq, inv_mul_cancel]
      exact (QuotientGroup.eq_one_iff (N := U.subgroupOf W) (⟨w, hw⟩⁻¹ * αW ⟨w, hw⟩)).mp hq
    have hKV_triv : ∀ v ∈ KV, σ v = v := by
      rintro _ ⟨k, hk, rfl⟩
      have h1 := hKtriv k.1 hk
      have hq : (QuotientGroup.mk (k⁻¹ * αW k) : V) = 1 :=
        (QuotientGroup.eq_one_iff (N := U.subgroupOf W) (k⁻¹ * αW k)).mpr h1
      have hq' : (QuotientGroup.mk' (U.subgroupOf W) k)⁻¹ *
          σ (QuotientGroup.mk' (U.subgroupOf W) k) = 1 := hq
      exact (inv_mul_eq_one.mp hq').symm
    have hVp : IsPGroup p V := by
      rw [isPGroup_iff_prime_dvd hp]
      intro q hq hdvd
      have h1 : Nat.card V ∣ Nat.card W := ⟨Nat.card (U.subgroupOf W), by
        simpa [Subgroup.index, mul_comm] using (U.subgroupOf W).card_mul_index.symm⟩
      exact (isPGroup_iff_prime_dvd hp).mp hQp q hq
        (dvd_trans hdvd (dvd_trans h1 (Subgroup.card_subgroup_dvd_card W)))
    obtain ⟨v, hv⟩ := coprime_action_quotient_nontriv hp hr hpr hVp σ hσr hσ_nt KV hKV_triv
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (U.subgroupOf W) v
    have hcard_lt : Nat.card (W ⧸ K.subgroupOf W) < d₀ := by
      change Nat.card (W ⧸ K.subgroupOf W) < Nat.find hex
      rw [← hWU_card]
      have h1 := (U.subgroupOf W).card_mul_index
      have h2 := (K.subgroupOf W).card_mul_index
      have hUleK : U.subgroupOf W ≤ K.subgroupOf W := Subgroup.subgroupOf_mono W hUK
      have hcard_lt_sub : Nat.card (U.subgroupOf W) < Nat.card (K.subgroupOf W) := by
        rw [card_subgroupOf_eq_card_inf, card_subgroupOf_eq_card_inf,
          inf_eq_right.mpr hUW, inf_eq_right.mpr hKW]
        have hlt : U < K := lt_of_le_of_ne hUK hKU.symm
        have hpos : 0 < Nat.card U := Nat.card_pos
        have hdiv : Nat.card U ∣ Nat.card K := Subgroup.card_dvd_of_le hUK
        have hne : Nat.card U ≠ Nat.card K := fun heq =>
          hKU.symm (Subgroup.eq_of_le_of_card_ge hUK (le_of_eq heq.symm))
        have hle := Nat.le_of_dvd Nat.card_pos hdiv
        omega
      change Nat.card (W ⧸ K.subgroupOf W) < Nat.card (W ⧸ U.subgroupOf W)
      change Nat.card (U.subgroupOf W) * Nat.card (W ⧸ U.subgroupOf W) = Nat.card W at h1
      change Nat.card (K.subgroupOf W) * Nat.card (W ⧸ K.subgroupOf W) = Nat.card W at h2
      nlinarith [Nat.card_pos (α := W ⧸ K.subgroupOf W)]
    refine Nat.find_min hex hcard_lt ⟨W, K, le_trans hU0U hUK, hKW, hWW0, hW_inv, hK_inv,
      ⟨w.1, w.2, fun hmem => hv ?_⟩, rfl⟩
    exact ⟨⟨w.1⁻¹ * α z₀ w.1, W.mul_mem (W.inv_mem w.2) (hW_inv z₀ w.1 w.2)⟩, hmem, rfl⟩
  · -- z₀ acts nontrivially on K / U, contradicting minimality of d₀!
    push Not at hKtriv
    rcases hKtriv with ⟨k, hk, hkne⟩
    have hcard_lt : Nat.card (K ⧸ U.subgroupOf K) < d₀ := by
      change Nat.card (K ⧸ U.subgroupOf K) < Nat.find hex
      rw [← hWU_card]
      have h1 := (U.subgroupOf K).card_mul_index
      have h2 := (U.subgroupOf W).card_mul_index
      rw [card_subgroupOf_eq_card_inf, inf_eq_right.mpr hUK] at h1
      rw [card_subgroupOf_eq_card_inf, inf_eq_right.mpr hUW] at h2
      have hKltW : Nat.card K < Nat.card W := by
        have hdiv : Nat.card K ∣ Nat.card W := Subgroup.card_dvd_of_le hKW
        have hne : Nat.card K ≠ Nat.card W := fun heq =>
          hKW_ne (Subgroup.eq_of_le_of_card_ge hKW (le_of_eq heq.symm))
        have hle := Nat.le_of_dvd Nat.card_pos hdiv
        omega
      change Nat.card U * Nat.card (K ⧸ U.subgroupOf K) = Nat.card K at h1
      change Nat.card U * Nat.card (W ⧸ U.subgroupOf W) = Nat.card W at h2
      nlinarith [Nat.card_pos (α := U)]
    exact Nat.find_min hex hcard_lt
      ⟨K, U, hU0U, hUK, le_trans hKW hWW0, hK_inv, hU_inv, ⟨k, hk, hkne⟩, rfl⟩

/-- Step C: given `U ≤ W ≤ Gbar` (`U ⊴ W`, `W` a `p`-group) and injective `ι : C →* Gbar`
(`C` of order `r ^ a`, `p ≠ r`) normalizing both `W` and `U`, the semidirect product
`(W ⧸ U) ⋊ C` occurs as a section of `Gbar`. -/
lemma semidirect_section_of_inv_quotient {Gbar : Type*} [Group Gbar] [Finite Gbar]
    {p r a : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) [NeZero (r ^ a)]
    (W U : Subgroup Gbar) (hUW : U ≤ W) (hUn : (U.subgroupOf W).Normal) (hWp : IsPGroup p W)
    (ι : Multiplicative (ZMod (r ^ a)) →* Gbar) (hι_inj : Function.Injective ι)
    (hW_inv : ∀ c, ∀ w ∈ W, ι c * w * (ι c)⁻¹ ∈ W)
    (hU_inv : ∀ c, ∀ u ∈ U, ι c * u * (ι c)⁻¹ ∈ U)
    (γ : Multiplicative (ZMod (r ^ a)) →* MulAut (W ⧸ U.subgroupOf W))
    (hγ_eq : ∀ c (w : W), γ c (QuotientGroup.mk' (U.subgroupOf W) w) =
      QuotientGroup.mk' (U.subgroupOf W) ⟨ι c * w.1 * (ι c)⁻¹, hW_inv c w.1 w.2⟩) :
    IsSectionOf ((W ⧸ U.subgroupOf W) ⋊[γ] Multiplicative (ZMod (r ^ a))) Gbar := by
  let C := Multiplicative (ZMod (r ^ a))
  let V := W ⧸ U.subgroupOf W
  let K : Subgroup Gbar := W ⊔ ι.range
  have hUK : (U.subgroupOf K).Normal := by
    constructor
    rintro ⟨x, hxK⟩ hxU ⟨g, hgK⟩
    change g * x * g⁻¹ ∈ U
    change g ∈ W ⊔ ι.range at hgK
    rw [Subgroup.sup_eq_closure] at hgK
    refine Subgroup.closure_induction
      (p := fun g _ => ∀ y ∈ U, g * y * g⁻¹ ∈ U)
      ?_ ?_ ?_ ?_ hgK x hxU
    · intro s hs y hy
      rcases hs with hsW | ⟨c, rfl⟩
      · exact hUn.conj_mem ⟨y, hUW hy⟩ hy ⟨s, hsW⟩
      · exact hU_inv c y hy
    · intro y hy; simpa using hy
    · intro s t _ _ ihs iht y hy
      simpa [mul_assoc] using ihs (t * y * t⁻¹) (iht y hy)
    · intro s _ ihs y hy
      have hord : 0 < orderOf s := orderOf_pos s
      have hpow : ∀ k : ℕ, ∀ v ∈ U, s ^ k * v * (s ^ k)⁻¹ ∈ U := by
        intro k; induction k with
        | zero => intro v hv; simpa using hv
        | succ k ih =>
          intro v hv
          simpa [pow_succ', mul_assoc] using ihs (s ^ k * v * (s ^ k)⁻¹) (ih v hv)
      have hinv : s ^ (orderOf s - 1) = s⁻¹ := by
        apply eq_inv_of_mul_eq_one_right
        rw [← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one]
      have := hpow (orderOf s - 1) y hy
      rwa [hinv] at this
  let fL : V →* (K ⧸ U.subgroupOf K) :=
    QuotientGroup.lift (U.subgroupOf W)
      ((QuotientGroup.mk' (U.subgroupOf K)).comp (Subgroup.inclusion le_sup_left))
      fun u hu => (QuotientGroup.eq_one_iff _).mpr hu
  let fR : C →* (K ⧸ U.subgroupOf K) :=
    (QuotientGroup.mk' (U.subgroupOf K)).comp
      (ι.codRestrict K (fun c => Subgroup.mem_sup_right ⟨c, rfl⟩))
  let ψ : (V ⋊[γ] C) →* (K ⧸ U.subgroupOf K) :=
    SemidirectProduct.lift fL fR fun c => by
      apply MonoidHom.ext; intro v
      obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (U.subgroupOf W) v
      change fL (γ c (QuotientGroup.mk' (U.subgroupOf W) w)) =
        fR c * fL (QuotientGroup.mk' (U.subgroupOf W) w) * (fR c)⁻¹
      rw [hγ_eq c w]
      change QuotientGroup.mk ⟨ι c * w.1 * (ι c)⁻¹, Subgroup.mem_sup_left (hW_inv c w.1 w.2)⟩ =
        (QuotientGroup.mk (⟨ι c, Subgroup.mem_sup_right ⟨c, rfl⟩⟩ : K) : K ⧸ U.subgroupOf K) *
          QuotientGroup.mk ⟨w.1, Subgroup.mem_sup_left w.2⟩ *
          (QuotientGroup.mk ⟨ι c, Subgroup.mem_sup_right ⟨c, rfl⟩⟩)⁻¹
      rfl
  have hψ_surj : Function.Surjective ψ := by
    intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (U.subgroupOf K) y
    have hmem : ∀ z : Gbar, (hz : z ∈ W ⊔ ι.range) →
        QuotientGroup.mk' (U.subgroupOf K) ⟨z, hz⟩ ∈ ψ.range := by
      intro z hz
      rw [Subgroup.sup_eq_closure] at hz
      refine Subgroup.closure_induction
        (p := fun z hz => QuotientGroup.mk' (U.subgroupOf K)
          ⟨z, by change z ∈ W ⊔ ι.range; rwa [Subgroup.sup_eq_closure]⟩ ∈ ψ.range)
        ?_ ?_ ?_ ?_ hz
      · intro s hs
        rcases hs with hsW | ⟨c, rfl⟩
        · refine ⟨SemidirectProduct.inl (QuotientGroup.mk' (U.subgroupOf W) ⟨s, hsW⟩), ?_⟩
          rw [SemidirectProduct.lift_inl]; rfl
        · refine ⟨SemidirectProduct.inr c, ?_⟩
          rw [SemidirectProduct.lift_inr]; rfl
      · exact ψ.range.one_mem
      · intro s t _ _ ihs iht; exact ψ.range.mul_mem ihs iht
      · intro s _ ihs; exact ψ.range.inv_mem ihs
    exact hmem g.1 g.2
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    rintro ⟨v, c⟩ hvc
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (U.subgroupOf W) v
    have hvc' : fL (QuotientGroup.mk' (U.subgroupOf W) w) * fR c = 1 := by
      have hdecomp : (⟨QuotientGroup.mk' (U.subgroupOf W) w, c⟩ : V ⋊[γ] C) =
          SemidirectProduct.inl (QuotientGroup.mk' (U.subgroupOf W) w) * SemidirectProduct.inr c := by
        apply SemidirectProduct.ext
        · change QuotientGroup.mk' (U.subgroupOf W) w =
            QuotientGroup.mk' (U.subgroupOf W) w * γ 1 1; simp
        · change c = 1 * c; simp
      rw [hdecomp, map_mul, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr] at hvc
      exact hvc
    have hmk : (QuotientGroup.mk ((⟨w.1, Subgroup.mem_sup_left w.2⟩ : K) *
        ⟨ι c, Subgroup.mem_sup_right ⟨c, rfl⟩⟩) : K ⧸ U.subgroupOf K) = 1 := hvc'
    have hmemU : w.1 * ι c ∈ U :=
      (QuotientGroup.eq_one_iff (N := U.subgroupOf K)
        ((⟨w.1, Subgroup.mem_sup_left w.2⟩ : K) * ⟨ι c, Subgroup.mem_sup_right ⟨c, rfl⟩⟩)).mp hmk
    have hιc_W : ι c ∈ W := by
      have : ι c = w.1⁻¹ * (w.1 * ι c) := by group
      rw [this]; exact W.mul_mem (W.inv_mem w.2) (hUW hmemU)
    have hord1 : orderOf (ι c) ∣ r ^ a := by
      apply orderOf_dvd_of_pow_eq_one
      rw [← map_pow]
      have : c ^ (r ^ a) = 1 := by
        apply Multiplicative.toAdd.injective
        change r ^ a • Multiplicative.toAdd c = 0
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      rw [this, map_one]
    obtain ⟨k, hk⟩ := hWp ⟨ι c, hιc_W⟩
    have hord2 : orderOf (ι c) ∣ p ^ k := orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hk)
    have hcop_rp : Nat.Coprime (r ^ a) (p ^ k) :=
      Nat.Coprime.pow a k ((Nat.coprime_primes hr hp).mpr hpr.symm)
    have hιc1 : ι c = 1 :=
      orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop_rp.gcd_eq_one ▸ Nat.dvd_gcd hord1 hord2))
    have hc1 : c = 1 := hι_inj (by simpa using hιc1)
    have hwU : w.1 ∈ U := by rwa [hιc1, mul_one] at hmemU
    have hv1 : QuotientGroup.mk' (U.subgroupOf W) w = 1 := (QuotientGroup.eq_one_iff w).mpr hwU
    exact SemidirectProduct.ext hv1 hc1
  exact ⟨K, U.subgroupOf K, hUK, ⟨(MulEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm⟩⟩

lemma converse_prime_power_core {G : Type} [Group G] [Fintype G]
    (hsol : Group.IsSolvable G) (r a : ℕ) (hr : r.Prime) (ha : 1 ≤ a)
    (hnoaff : ∀ p : ℕ, p.Prime → p ≠ r → ¬ HasAffineSection G p (r ^ a)) :
    ∀ (P : Sylow r G) (x : P), (x : G) ^ (r ^ (a - 1)) ∈ coreOnPrimes {r} G := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  have : NeZero (r ^ a) := ⟨pow_ne_zero a hr.ne_zero⟩
  let R := coreOnPrimes {r} G
  have hRn : R.Normal := coreOnPrimes_normal {r}
  let Gbar := G ⧸ R
  have hGbar_sec : IsSectionOf Gbar G := by
    refine ⟨⊤, R.subgroupOf ⊤, Subgroup.normal_subgroupOf, ⟨?_⟩⟩
    let f : (⊤ : Subgroup G) →* Gbar := (QuotientGroup.mk' R).comp (⊤ : Subgroup G).subtype
    have hf_surj : Function.Surjective f := fun y => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective R y
      exact ⟨⟨g, trivial⟩, rfl⟩
    have hf_ker : f.ker = R.subgroupOf ⊤ := by
      ext x; rw [MonoidHom.mem_ker]
      exact QuotientGroup.eq_one_iff x.1
    exact (QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)
  have hcore_bot : coreOnPrimes {r} Gbar = ⊥ := by
    let Mbar := coreOnPrimes {r} Gbar
    have hMbarn : Mbar.Normal := coreOnPrimes_normal {r}
    let M : Subgroup G := Mbar.comap (QuotientGroup.mk' R)
    have hMn : M.Normal := inferInstance
    have hRleM : R ≤ M := fun g hg => by
      change (QuotientGroup.mk g : Gbar) ∈ Mbar
      rw [(QuotientGroup.eq_one_iff g).mpr hg]
      exact Mbar.one_mem
    have hMp : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ ({r} : Set ℕ) := by
      intro q hq hdvd
      let f : M →* Mbar :=
        ((QuotientGroup.mk' R).comp M.subtype).codRestrict Mbar (fun m => m.2)
      have hf_surj : Function.Surjective f := by
        rintro ⟨y, hy⟩
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective R y
        exact ⟨⟨g, hy⟩, rfl⟩
      have hf_ker : f.ker = R.subgroupOf M := by
        ext m; rw [MonoidHom.mem_ker]
        exact (Subtype.ext_iff.trans (QuotientGroup.eq_one_iff m.1))
      have hcardM : Nat.card M = Nat.card R * Nat.card Mbar := by
        have h1 : Nat.card f.ker * Nat.card (M ⧸ f.ker) = Nat.card M := by
          simpa [Subgroup.index] using f.ker.card_mul_index
        have h2 : Nat.card (M ⧸ f.ker) = Nat.card Mbar :=
          Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
        have h3 : Nat.card f.ker = Nat.card R := by
          rw [hf_ker, card_subgroupOf_eq_card_inf, inf_eq_right.mpr hRleM]
        rw [h2, h3] at h1
        exact h1.symm
      rw [hcardM] at hdvd
      rcases hq.dvd_mul.mp hdvd with h1 | h2
      · exact coreOnPrimes_prime_mem {r} hq h1
      · exact coreOnPrimes_prime_mem {r} hq h2
    have hMleR : M ≤ R := le_coreOnPrimes {r} hMn hMp
    rw [eq_bot_iff]; intro y hy
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective R y
    exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff g).mpr (hMleR hy))
  intro P x
  by_contra hxnot
  let xbar : Gbar := QuotientGroup.mk' R x.1
  have hxbar_ne : xbar ^ (r ^ (a - 1)) ≠ 1 := by
    intro h1
    apply hxnot
    have : QuotientGroup.mk' R (x.1 ^ (r ^ (a - 1))) = 1 := by rwa [map_pow]
    exact (QuotientGroup.eq_one_iff _).mp this
  obtain ⟨k, hk⟩ := P.isPGroup' x
  have hxbar_pow : xbar ^ (r ^ k) = 1 := by
    rw [← map_pow, show x.1 ^ (r ^ k) = 1 from congrArg (fun z : P => z.1) hk, map_one]
  obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hr).mp (orderOf_dvd_of_pow_eq_one hxbar_pow)
  have hma : a ≤ m := by
    by_contra hlt
    have hmle : m ≤ a - 1 := by omega
    apply hxbar_ne
    have hpow : xbar ^ (r ^ m) = 1 := hm ▸ pow_orderOf_eq_one xbar
    rcases Nat.pow_dvd_pow r hmle with ⟨t, ht⟩
    rw [ht, pow_mul, hpow, one_pow]
  let y : Gbar := xbar ^ (r ^ (m - a))
  have hy_pow : y ^ (r ^ a) = 1 := by
    change (xbar ^ (r ^ (m - a))) ^ (r ^ a) = 1
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hma, ← hm, pow_orderOf_eq_one]
  have hy_prev_ne : y ^ (r ^ (a - 1)) ≠ 1 := by
    intro h1
    change (xbar ^ (r ^ (m - a))) ^ (r ^ (a - 1)) = 1 at h1
    rw [← pow_mul, ← pow_add, show m - a + (a - 1) = m - 1 by omega] at h1
    have hdvd : orderOf xbar ∣ r ^ (m - 1) := orderOf_dvd_of_pow_eq_one h1
    rw [hm] at hdvd
    have := (Nat.pow_dvd_pow_iff_le_right hr.one_lt).mp hdvd
    omega
  have hsolBar : Group.IsSolvable Gbar := inferInstance
  let F := fittingSubgroup Gbar
  have hFn : F.Normal := fittingSubgroup_normal
  have hFnil : Group.IsNilpotent F := fittingSubgroup_isNilpotent
  have hFcent : Subgroup.centralizer (F : Set Gbar) ≤ F :=
    centralizer_fittingSubgroup_le hsolBar
  have hr_ndvd_F : ¬ r ∣ Nat.card F := by
    intro hrdvd
    let Fr : Sylow r F := Classical.arbitrary _
    have hTFAE : Group.IsNilpotent F ↔
        ∀ (q : ℕ) (_ : Fact q.Prime) (Q : Sylow q F), (↑Q : Subgroup F).Normal :=
      (Group.isNilpotent_of_finite_tfae (G := F)).out 1 4
    have hFrn : (Fr : Subgroup F).Normal := hTFAE.mp hFnil r inferInstance Fr
    have : Subsingleton (Sylow r F) := subsingleton_sylow_of_normal Fr hFrn
    have : (Fr : Subgroup F).Characteristic := Sylow.characteristic_of_subsingleton Fr
    have hmapN : ((Fr : Subgroup F).map F.subtype).Normal := normal_map_of_characteristic F Fr
    have hmapP : IsPGroup r ((Fr : Subgroup F).map F.subtype) := Fr.isPGroup'.map F.subtype
    have hle : (Fr : Subgroup F).map F.subtype ≤ coreOnPrimes {r} Gbar :=
      le_coreOnPrimes {r} hmapN fun q hq hdvd => (isPGroup_iff_prime_dvd hr).mp hmapP q hq hdvd
    rw [hcore_bot, le_bot_iff] at hle
    have hFrbot : (Fr : Subgroup F) = ⊥ := by
      rw [eq_bot_iff]; intro u hu
      have : u.1 ∈ (⊥ : Subgroup Gbar) := hle ▸ Subgroup.mem_map_of_mem F.subtype hu
      exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp this))
    have hidx : (Fr : Subgroup F).index = Nat.card F := by rw [hFrbot, Subgroup.index_bot]
    exact Fr.not_dvd_index (hidx.symm ▸ hrdvd)
  let z : Gbar := y ^ (r ^ (a - 1))
  have hz_r : z ^ r = 1 := by
    change (y ^ (r ^ (a - 1))) ^ r = 1
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel ha, hy_pow]
  have hz_not_cent : ∃ f ∈ F, z * f * z⁻¹ ≠ f := by
    by_contra hall; push Not at hall
    have hzC : z ∈ Subgroup.centralizer (F : Set Gbar) := fun f hf => by
      have := congrArg (· * z) (hall f hf)
      simpa [mul_assoc] using this.symm
    have hzF : z ∈ F := hFcent hzC
    have hordz : orderOf (⟨z, hzF⟩ : F) = r := by
      have hdvd : orderOf (⟨z, hzF⟩ : F) ∣ r := orderOf_dvd_of_pow_eq_one (Subtype.ext hz_r)
      rcases hr.eq_one_or_self_of_dvd _ hdvd with h1 | hEq
      · exact absurd (congrArg Subtype.val (orderOf_eq_one_iff.mp h1)) hy_prev_ne
      · exact hEq
    exact hr_ndvd_F (hordz ▸ orderOf_dvd_natCard (⟨z, hzF⟩ : F))
  have hexQ : ∃ (p : ℕ) (_ : p.Prime), p ≠ r ∧
      ∃ (Q : Subgroup Gbar), Q.Normal ∧ IsPGroup p Q ∧ ∃ q ∈ Q, z * q * z⁻¹ ≠ q := by
    by_contra hnone; push Not at hnone
    let Z : Subgroup F :=
      { carrier := {f : F | z * f.1 * z⁻¹ = f.1}
        mul_mem' := fun {a b} ha hb => by
          change z * (a.1 * b.1) * z⁻¹ = a.1 * b.1
          calc z * (a.1 * b.1) * z⁻¹ = (z * a.1 * z⁻¹) * (z * b.1 * z⁻¹) := by group
            _ = a.1 * b.1 := by rw [ha, hb]
        one_mem' := by change z * 1 * z⁻¹ = 1; group
        inv_mem' := fun {a} ha => by
          change z * a.1⁻¹ * z⁻¹ = a.1⁻¹
          have h1 : (z * a.1 * z⁻¹)⁻¹ = a.1⁻¹ := congrArg Inv.inv ha
          have h2 : (z * a.1 * z⁻¹)⁻¹ = z * a.1⁻¹ * z⁻¹ := by group
          rwa [h2] at h1 }
    have hZtop : Z = ⊤ := by
      have hidx1 : Z.index = 1 := by
        by_contra hne1
        obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne1
        have : Fact p.Prime := ⟨hp⟩
        have hpF : p ∣ Nat.card F := dvd_trans hdvd (Subgroup.index_dvd_card Z)
        have hpr : p ≠ r := fun h => hr_ndvd_F (h ▸ hpF)
        let Fp : Sylow p F := Classical.arbitrary _
        have hTFAE : Group.IsNilpotent F ↔
            ∀ (q : ℕ) (_ : Fact q.Prime) (Q : Sylow q F), (↑Q : Subgroup F).Normal :=
          (Group.isNilpotent_of_finite_tfae (G := F)).out 1 4
        have hFpn : (Fp : Subgroup F).Normal := hTFAE.mp hFnil p inferInstance Fp
        have : Subsingleton (Sylow p F) := subsingleton_sylow_of_normal Fp hFpn
        have : (Fp : Subgroup F).Characteristic := Sylow.characteristic_of_subsingleton Fp
        let Q : Subgroup Gbar := (Fp : Subgroup F).map F.subtype
        have hFpleZ : (Fp : Subgroup F) ≤ Z := fun u hu =>
          hnone p hp hpr Q (normal_map_of_characteristic F Fp) (Fp.isPGroup'.map F.subtype)
            u.1 (Subgroup.mem_map_of_mem F.subtype hu)
        exact Fp.not_dvd_index (dvd_trans hdvd (Subgroup.index_dvd_of_le hFpleZ))
      exact Subgroup.eq_top_of_card_eq Z (by have := Z.card_mul_index; rw [hidx1, mul_one] at this; exact this)
    rcases hz_not_cent with ⟨f, hf, hne⟩
    have hmem : (⟨f, hf⟩ : F) ∈ Z := hZtop.symm ▸ trivial
    exact hne hmem
  rcases hexQ with ⟨p, hp, hpr, Q, hQn, hQp, hQz_nt⟩
  have : Fact p.Prime := ⟨hp⟩
  let C := Multiplicative (ZMod (r ^ a))
  let ι : C →* Gbar :=
    { toFun := fun c => y ^ (Multiplicative.toAdd c).val
      map_one' := by change y ^ (0 : ZMod (r ^ a)).val = 1; simp
      map_mul' := fun c₁ c₂ => by
        change y ^ (Multiplicative.toAdd c₁ + Multiplicative.toAdd c₂).val =
          y ^ (Multiplicative.toAdd c₁).val * y ^ (Multiplicative.toAdd c₂).val
        rw [ZMod.val_add, ← pow_add]
        have hdiv := Nat.div_add_mod ((Multiplicative.toAdd c₁).val + (Multiplicative.toAdd c₂).val) (r ^ a)
        conv_rhs => rw [← hdiv, pow_add, pow_mul, hy_pow, one_pow, one_mul] }
  let z₀ : C := Multiplicative.ofAdd ((r ^ (a - 1) : ℕ) : ZMod (r ^ a))
  have hιz0 : ι z₀ = z := by
    change y ^ (((r ^ (a - 1) : ℕ) : ZMod (r ^ a)).val) = y ^ (r ^ (a - 1))
    rw [ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right hr.one_lt (by omega))]
  have hι_inj : Function.Injective ι :=
    injective_of_map_prime_pow_ne_one hr ha ι (hιz0.symm ▸ hy_prev_ne)
  have hz0_r : z₀ ^ r = 1 := by
    apply Multiplicative.toAdd.injective
    change r • ((r ^ (a - 1) : ℕ) : ZMod (r ^ a)) = 0
    rw [nsmul_eq_mul, ← Nat.cast_mul, mul_comm, ← pow_succ, Nat.sub_add_cancel ha, ZMod.natCast_self]
  let α : C →* MulAut Q :=
    { toFun := fun c =>
        { toFun := fun q => ⟨ι c * q.1 * (ι c)⁻¹, Subgroup.Normal.conj_mem hQn q.1 q.2 (ι c)⟩
          invFun := fun q => ⟨(ι c)⁻¹ * q.1 * ι c, by
            have h := Subgroup.Normal.conj_mem hQn q.1 q.2 (ι c)⁻¹
            rwa [inv_inv] at h⟩
          left_inv := fun q => Subtype.ext (by simp [mul_assoc])
          right_inv := fun q => Subtype.ext (by simp [mul_assoc])
          map_mul' := fun q₁ q₂ => Subtype.ext (by simp [mul_assoc]) }
      map_one' := by apply MulEquiv.ext; intro q; apply Subtype.ext; simp
      map_mul' := fun c₁ c₂ => by
        apply MulEquiv.ext; intro q; apply Subtype.ext
        change ι (c₁ * c₂) * q.1 * (ι (c₁ * c₂))⁻¹ = ι c₁ * (ι c₂ * q.1 * (ι c₂)⁻¹) * (ι c₁)⁻¹
        rw [map_mul]; group }
  have hα_nt : ∃ q : Q, α z₀ q ≠ q := by
    rcases hQz_nt with ⟨q, hq, hqne⟩
    exact ⟨⟨q, hq⟩, fun h => hqne (by simpa [α, hιz0] using congrArg Subtype.val h)⟩
  obtain ⟨W₀, U₀, hU0W0, _, hW0_inv, hU0_inv, hcomm0, hexp0, hnt0⟩ :=
    coprime_action_elemAbelian_subgroups hp hr hpr hQp α z₀ hz0_r hα_nt
  obtain ⟨W, U, hUW, hUn, hW_inv, hU_inv, hcommW, hexpW, hntW, hirredW⟩ :=
    coprime_action_minimal_irred_subgroups hp hr hpr hQp α z₀ hz0_r W₀ U₀ hU0W0
      hW0_inv hU0_inv hcomm0 hexp0 hnt0
  -- Push W and U from Q to Gbar via Q.subtype
  let Wtilde : Subgroup Gbar := W.map Q.subtype
  let Utilde : Subgroup Gbar := U.map Q.subtype
  have hUleW : Utilde ≤ Wtilde := Subgroup.map_mono hUW
  have hWtilde_p : IsPGroup p Wtilde := by
    rw [isPGroup_iff_prime_dvd hp]
    intro q hq hdvd
    exact (isPGroup_iff_prime_dvd hp).mp hQp q hq
      (dvd_trans hdvd (Subgroup.card_dvd_of_le (Subgroup.map_subtype_le W)))
  have hWtilde_inv : ∀ c : C, ∀ g ∈ Wtilde, ι c * g * (ι c)⁻¹ ∈ Wtilde := by
    rintro c _ ⟨w, hw, rfl⟩
    exact ⟨α c w, hW_inv c w hw, rfl⟩
  have hUtilde_inv : ∀ c : C, ∀ g ∈ Utilde, ι c * g * (ι c)⁻¹ ∈ Utilde := by
    rintro c _ ⟨u, hu, rfl⟩
    exact ⟨α c u, hU_inv c u hu, rfl⟩
  have hUtilde_norm : (Utilde.subgroupOf Wtilde).Normal := by
    constructor
    rintro ⟨_, ⟨u, hu, rfl⟩⟩ huU ⟨_, ⟨w, hw, rfl⟩⟩
    rcases huU with ⟨u', hu', heq⟩
    have hu_eq : u' = u := Subtype.ext heq
    refine ⟨w * u * w⁻¹, ?_, rfl⟩
    have h1 := hcommW w hw u (hUW (hu_eq ▸ hu'))
    have h2 : (w * u * w⁻¹ * u⁻¹) * u = w * u * w⁻¹ := by group
    rw [← h2]; exact U.mul_mem h1 (hu_eq ▸ hu')
  let V := Wtilde ⧸ Utilde.subgroupOf Wtilde
  have hV_comm : ∀ a b : V, a * b = b * a := by
    intro a b
    obtain ⟨⟨_, ⟨wa, hwa, rfl⟩⟩, rfl⟩ := QuotientGroup.mk'_surjective (Utilde.subgroupOf Wtilde) a
    obtain ⟨⟨_, ⟨wb, hwb, rfl⟩⟩, rfl⟩ := QuotientGroup.mk'_surjective (Utilde.subgroupOf Wtilde) b
    have hc : (⟨wa.1, ⟨wa, hwa, rfl⟩⟩ : Wtilde) * ⟨wb.1, ⟨wb, hwb, rfl⟩⟩ *
        (⟨wa.1, ⟨wa, hwa, rfl⟩⟩ : Wtilde)⁻¹ * (⟨wb.1, ⟨wb, hwb, rfl⟩⟩ : Wtilde)⁻¹ ∈
        Utilde.subgroupOf Wtilde := ⟨wa * wb * wa⁻¹ * wb⁻¹, hcommW wa hwa wb hwb, rfl⟩
    have hq1 : (QuotientGroup.mk ((⟨wa.1, ⟨wa, hwa, rfl⟩⟩ : Wtilde) * ⟨wb.1, ⟨wb, hwb, rfl⟩⟩ *
        (⟨wa.1, ⟨wa, hwa, rfl⟩⟩ : Wtilde)⁻¹ * (⟨wb.1, ⟨wb, hwb, rfl⟩⟩ : Wtilde)⁻¹) : V) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hc
    have h2 := mul_eq_one_iff_eq_inv.mp (by simpa [mul_assoc] using hq1 :
      ((QuotientGroup.mk ⟨wa.1, ⟨wa, hwa, rfl⟩⟩ : V) * QuotientGroup.mk ⟨wb.1, ⟨wb, hwb, rfl⟩⟩) *
        ((QuotientGroup.mk ⟨wb.1, ⟨wb, hwb, rfl⟩⟩ : V) * QuotientGroup.mk ⟨wa.1, ⟨wa, hwa, rfl⟩⟩)⁻¹ = 1)
    simpa using h2
  let _ : CommGroup V := { mul_comm := hV_comm }
  have hV_exp : ∀ v : V, v ^ p = 1 := by
    intro v
    obtain ⟨⟨_, ⟨w, hw, rfl⟩⟩, rfl⟩ := QuotientGroup.mk'_surjective (Utilde.subgroupOf Wtilde) v
    change (QuotientGroup.mk (⟨w.1, ⟨w, hw, rfl⟩⟩ ^ p : Wtilde) : V) = 1
    exact (QuotientGroup.eq_one_iff _).mpr ⟨w ^ p, hexpW w hw, rfl⟩
  have hV_nt : Nontrivial V := by
    rcases hntW with ⟨w, hw, hwne⟩
    refine ⟨⟨QuotientGroup.mk' (Utilde.subgroupOf Wtilde) ⟨w.1, ⟨w, hw, rfl⟩⟩, 1, fun h => hwne ?_⟩⟩
    have hwU : w.1 ∈ Utilde :=
      (QuotientGroup.eq_one_iff (N := Utilde.subgroupOf Wtilde) ⟨w.1, ⟨w, hw, rfl⟩⟩).mp h
    rcases hwU with ⟨u, hu, heq⟩
    have hwu : u = w := Subtype.ext heq
    exact U.mul_mem (U.inv_mem (hwu ▸ hu)) (hU_inv z₀ w (hwu ▸ hu))
  -- Action γ : C →* MulAut V induced by conjugation by ι c
  let γ_step : C → (V →* V) := fun c =>
    QuotientGroup.lift (Utilde.subgroupOf Wtilde)
      ((QuotientGroup.mk' (Utilde.subgroupOf Wtilde)).comp
        { toFun := fun w => ⟨ι c * w.1 * (ι c)⁻¹, hWtilde_inv c w.1 w.2⟩
          map_one' := Subtype.ext (by simp)
          map_mul' := fun x y => Subtype.ext (by
            change ι c * (x.1 * y.1) * (ι c)⁻¹ = (ι c * x.1 * (ι c)⁻¹) * (ι c * y.1 * (ι c)⁻¹)
            group) })
      fun u hu => (QuotientGroup.eq_one_iff _).mpr (hUtilde_inv c u.1 hu)
  let γ : C →* MulAut V :=
    { toFun := fun c =>
        { toFun := γ_step c
          invFun := γ_step c⁻¹
          left_inv := fun v => by
            obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (Utilde.subgroupOf Wtilde) v
            change (QuotientGroup.mk (⟨ι c⁻¹ * (ι c * w.1 * (ι c)⁻¹) * (ι c⁻¹)⁻¹, _⟩ : Wtilde) : V) =
              QuotientGroup.mk w
            congr 1; apply Subtype.ext
            change ι c⁻¹ * (ι c * w.1 * (ι c)⁻¹) * (ι c⁻¹)⁻¹ = w.1
            rw [map_inv]; group
          right_inv := fun v => by
            obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (Utilde.subgroupOf Wtilde) v
            change (QuotientGroup.mk (⟨ι c * (ι c⁻¹ * w.1 * (ι c⁻¹)⁻¹) * (ι c)⁻¹, _⟩ : Wtilde) : V) =
              QuotientGroup.mk w
            congr 1; apply Subtype.ext
            change ι c * (ι c⁻¹ * w.1 * (ι c⁻¹)⁻¹) * (ι c)⁻¹ = w.1
            rw [map_inv]; group
          map_mul' := map_mul (γ_step c) }
      map_one' := by
        apply MulEquiv.ext; intro v
        obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (Utilde.subgroupOf Wtilde) v
        change (QuotientGroup.mk (⟨ι 1 * w.1 * (ι 1)⁻¹, _⟩ : Wtilde) : V) = QuotientGroup.mk w
        congr 1; apply Subtype.ext
        change ι 1 * w.1 * (ι 1)⁻¹ = w.1
        simp
      map_mul' := fun c₁ c₂ => by
        apply MulEquiv.ext; intro v
        obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (Utilde.subgroupOf Wtilde) v
        change (QuotientGroup.mk (⟨ι (c₁ * c₂) * w.1 * (ι (c₁ * c₂))⁻¹, _⟩ : Wtilde) : V) =
          QuotientGroup.mk (⟨ι c₁ * (ι c₂ * w.1 * (ι c₂)⁻¹) * (ι c₁)⁻¹, _⟩ : Wtilde)
        congr 1; apply Subtype.ext
        change ι (c₁ * c₂) * w.1 * (ι (c₁ * c₂))⁻¹ = ι c₁ * (ι c₂ * w.1 * (ι c₂)⁻¹) * (ι c₁)⁻¹
        rw [map_mul]; group }
  have hγ_eq : ∀ c (w : Wtilde), γ c (QuotientGroup.mk' (Utilde.subgroupOf Wtilde) w) =
      QuotientGroup.mk' (Utilde.subgroupOf Wtilde) ⟨ι c * w.1 * (ι c)⁻¹, hWtilde_inv c w.1 w.2⟩ :=
    fun _ _ => rfl
  have hγ_z0_nt : γ z₀ ≠ 1 := by
    intro h1
    rcases hntW with ⟨w, hw, hwne⟩
    let wt : Wtilde := ⟨w.1, ⟨w, hw, rfl⟩⟩
    have h2 : γ z₀ (QuotientGroup.mk' (Utilde.subgroupOf Wtilde) wt) =
        QuotientGroup.mk' (Utilde.subgroupOf Wtilde) wt := by rw [h1]; rfl
    have hq : (QuotientGroup.mk (wt⁻¹ * ⟨ι z₀ * w.1 * (ι z₀)⁻¹, hWtilde_inv z₀ w.1 wt.2⟩) : V) = 1 := by
      change (QuotientGroup.mk' (Utilde.subgroupOf Wtilde) wt)⁻¹ *
          γ z₀ (QuotientGroup.mk' (Utilde.subgroupOf Wtilde) wt) = 1
      rw [h2, inv_mul_cancel]
    have hmem : wt⁻¹ * ⟨ι z₀ * w.1 * (ι z₀)⁻¹, hWtilde_inv z₀ w.1 wt.2⟩ ∈ Utilde.subgroupOf Wtilde :=
      (QuotientGroup.eq_one_iff (N := Utilde.subgroupOf Wtilde) _).mp hq
    rcases hmem with ⟨u, hu, heq⟩
    have : u = w⁻¹ * α z₀ w := Subtype.ext heq
    exact hwne (this ▸ hu)
  have hγ_inj : Function.Injective γ := injective_of_map_prime_pow_ne_one hr ha γ hγ_z0_nt
  have hγ_irred : ∀ S : Subgroup V, (∀ c : C, S.map (γ c).toMonoidHom = S) → S = ⊥ ∨ S = ⊤ := by
    intro S hSinv
    let K : Subgroup Q :=
      { carrier := {q : Q | ∃ hqW : q ∈ W, QuotientGroup.mk' (Utilde.subgroupOf Wtilde) ⟨q.1, ⟨q, hqW, rfl⟩⟩ ∈ S}
        mul_mem' := fun {x y} ⟨hxW, hxS⟩ ⟨hyW, hyS⟩ =>
          ⟨W.mul_mem hxW hyW, by
            have := S.mul_mem hxS hyS
            exact this⟩
        one_mem' := ⟨W.one_mem, S.one_mem⟩
        inv_mem' := fun {x} ⟨hxW, hxS⟩ => ⟨W.inv_mem hxW, S.inv_mem hxS⟩ }
    have hUK : U ≤ K := fun u hu =>
      ⟨hUW hu, by
        have h1 : (QuotientGroup.mk ⟨u.1, ⟨u, hUW hu, rfl⟩⟩ : V) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr ⟨u, hu, rfl⟩
        change QuotientGroup.mk ⟨u.1, ⟨u, hUW hu, rfl⟩⟩ ∈ S
        rw [h1]; exact S.one_mem⟩
    have hKW : K ≤ W := fun _ ⟨hqW, _⟩ => hqW
    have hKinv : ∀ c : C, ∀ q ∈ K, α c q ∈ K := fun c q ⟨hqW, hqS⟩ =>
      ⟨hW_inv c q hqW, by
        rw [← hSinv c]
        exact ⟨QuotientGroup.mk' (Utilde.subgroupOf Wtilde) ⟨q.1, ⟨q, hqW, rfl⟩⟩, hqS, rfl⟩⟩
    rcases hirredW K hUK hKW hKinv with hKU | hKW_eq
    · left; rw [eq_bot_iff]; intro v hv
      obtain ⟨⟨_, ⟨w, hw, rfl⟩⟩, rfl⟩ := QuotientGroup.mk'_surjective (Utilde.subgroupOf Wtilde) v
      have hwK : w ∈ K := ⟨hw, hv⟩
      rw [hKU] at hwK
      exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff _).mpr ⟨w, hwK, rfl⟩)
    · right; rw [eq_top_iff]; intro v _
      obtain ⟨⟨_, ⟨w, hw, rfl⟩⟩, rfl⟩ := QuotientGroup.mk'_surjective (Utilde.subgroupOf Wtilde) v
      have hwK : w ∈ K := hKW_eq.symm ▸ hw
      exact hwK.2
  -- Transport V ≃* Multiplicative (Fin n → ZMod p)
  obtain ⟨n, hn1, ⟨eV⟩⟩ := elemAbelian_mulEquiv_fin hp hV_exp hV_nt
  let φ : C →* MulAut (Multiplicative (Fin n → ZMod p)) :=
    { toFun := fun c => eV.symm.trans ((γ c).trans eV)
      map_one' := by apply MulEquiv.ext; intro x; simp
      map_mul' := fun c₁ c₂ => by apply MulEquiv.ext; intro x; simp [map_mul] }
  have hφ_inj : Function.Injective φ := fun c₁ c₂ h => hγ_inj (MulEquiv.ext fun v => by
    have := congrArg (fun f => eV.symm (f (eV v))) h
    simpa [φ] using this)
  have hφ_irred : ∀ S : Subgroup (Multiplicative (Fin n → ZMod p)),
      (∀ c : C, S.map (φ c).toMonoidHom = S) → S = ⊥ ∨ S = ⊤ := by
    intro S hSinv
    let KS : Subgroup V := S.comap eV.toMonoidHom
    have hKSinv : ∀ c : C, KS.map (γ c).toMonoidHom = KS := by
      intro c; ext v; constructor
      · rintro ⟨u, hu, rfl⟩
        change eV (γ c u) ∈ S
        rw [← hSinv c]
        exact ⟨eV u, hu, by simp [φ]⟩
      · intro hv
        refine ⟨(γ c)⁻¹ v, ?_, by simp⟩
        change eV ((γ c)⁻¹ v) ∈ S
        have hvS : eV v ∈ S.map (φ c).toMonoidHom := by rw [hSinv c]; exact hv
        rcases hvS with ⟨x, hx, hxe⟩
        have hx' : x = eV ((γ c)⁻¹ v) := by
          have := congrArg (φ c).symm hxe
          simpa [φ] using this
        rwa [← hx']
    rcases hγ_irred KS hKSinv with hbot | htop
    · left; ext x; simpa [KS] using SetLike.ext_iff.mp hbot (eV.symm x)
    · right; ext x; simpa [KS] using SetLike.ext_iff.mp htop (eV.symm x)
  have hsec_VC : IsSectionOf (V ⋊[γ] C) Gbar :=
    semidirect_section_of_inv_quotient hp hr hpr Wtilde Utilde hUleW hUtilde_norm hWtilde_p
      ι hι_inj hWtilde_inv hUtilde_inv γ hγ_eq
  have hsec_bar : IsSectionOf ((Multiplicative (Fin n → ZMod p)) ⋊[φ] C) Gbar := by
    rcases hsec_VC with ⟨Kbar, Nbar, hNbarn, ⟨eSec⟩⟩
    let eT : (V ⋊[γ] C) ≃* ((Multiplicative (Fin n → ZMod p)) ⋊[φ] C) :=
      { toFun := fun p => ⟨eV p.left, p.right⟩
        invFun := fun p => ⟨eV.symm p.left, p.right⟩
        left_inv := fun p => SemidirectProduct.ext (eV.symm_apply_apply _) rfl
        right_inv := fun p => SemidirectProduct.ext (eV.apply_symm_apply _) rfl
        map_mul' := fun p₁ p₂ => SemidirectProduct.ext
          (by change eV (p₁.left * γ p₁.right p₂.left) = eV p₁.left * φ p₁.right (eV p₂.left)
              rw [map_mul]; simp [φ]) rfl }
    exact ⟨Kbar, Nbar, hNbarn, ⟨eSec.trans eT⟩⟩
  exact hnoaff p hp hpr ⟨hp, Nat.one_le_pow a r hr.pos,
    Nat.Coprime.pow_right a ((Nat.coprime_primes hp hr).mpr hpr),
    n, φ, hn1, hφ_inj, hφ_irred, isSectionOf_trans hsec_bar hGbar_sec⟩

/-! ### Main Target 01 Theorem -/

/-- Target 01 (§§1.2, 2.1, 2.2): Fitting's theorem and self-centralization for finite solvable
groups, exact inclusions among the five hereditary classes `𝒞 ⊆ ℬ ⊆ 𝒪 ⊆ ℐ` and `ℬ ⊆ 𝒥 ⊆ ℐ`,
explicit realization of `ExtraSpecialT` (order `27`, exponent `3`) and `𝔽₂⁶ ⋊ T ∈ ℬ \ 𝒞`
(order `1728`), all affine section-exclusion rules for `ℬ, 𝒞, ℐ, 𝒥, 𝒪`, and the converse
Fitting-quotient prime-power exponent characterization. -/
theorem t01_group_classes_and_affine_section_exclusions :
    (∀ (G : Type) [Group G] [Fintype G], Group.IsSolvable G →
      (fittingSubgroup G).Normal ∧
      Group.IsNilpotent (fittingSubgroup G) ∧
      (∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → N ≤ fittingSubgroup G) ∧
      Subgroup.centralizer (fittingSubgroup G : Set G) ≤ fittingSubgroup G) ∧
    (∀ (G : Type) [Group G] [Fintype G],
      (InClassC G → InClassB G) ∧
      (InClassB G → InClassO G) ∧
      (InClassO G → InClassI G) ∧
      (InClassB G → InClassJ G) ∧
      (InClassJ G → InClassI G)) ∧
    (Nat.card ExtraSpecialT = 27 ∧
      (∀ g : ExtraSpecialT, g ^ 3 = 1) ∧
      (∃ x y : ExtraSpecialT, x * y ≠ y * x) ∧
      Function.Injective f26Action ∧
      Nat.card F26SemidirectT = 1728 ∧
      InClassB F26SemidirectT ∧ ¬ InClassC F26SemidirectT) ∧
    (∀ (G : Type) [Group G] [Fintype G],
      (InClassB G →
        ¬ HasAffineSection G 3 4 ∧ ¬ HasAffineSection G 2 9 ∧
        ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → 5 ≤ max p q → ¬ HasAffineSection G p q) ∧
      (InClassC G → ¬ IsSectionOf F26SemidirectT G) ∧
      (InClassI G →
        ¬ HasAffineSection G 2 9 ∧ ¬ HasAffineSection G 3 8 ∧
        (∀ p : ℕ, p.Prime → 5 ≤ p → ¬ HasAffineSection G p 3 ∧ ¬ HasAffineSection G p 4) ∧
        (∀ p : ℕ, p.Prime → p ≠ 5 → ¬ HasAffineSection G p 5)) ∧
      (InClassJ G →
        ¬ HasAffineSection G 3 4 ∧
        ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ HasAffineSection G p 2) ∧
      (InClassO G →
        ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → 7 ≤ q → ¬ HasAffineSection G p q)) ∧
    (∀ (G : Type) [Group G] [Fintype G], Group.IsSolvable G →
      ∀ (r a : ℕ), r.Prime → 1 ≤ a →
        (∀ p : ℕ, p.Prime → p ≠ r → ¬ HasAffineSection G p (r ^ a)) →
        ∀ (P : Sylow r G) (x : P), (x : G) ^ (r ^ (a - 1)) ∈ coreOnPrimes {r} G) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G _ _ hsol
    exact ⟨fittingSubgroup_normal, fittingSubgroup_isNilpotent,
      fun N hN hNil => le_fittingSubgroup hN hNil, centralizer_fittingSubgroup_le hsol⟩
  · intro G _ _
    exact ⟨inClassC_imp_inClassB, inClassB_imp_inClassO, inClassO_imp_inClassI,
      inClassB_imp_inClassJ, inClassJ_imp_inClassI⟩
  · exact ⟨card_extraSpecialT, pow_three_extraSpecialT, nonabelian_extraSpecialT,
      f26Action_injective, card_f26SemidirectT, inClassB_f26SemidirectT,
      not_inClassC_f26SemidirectT⟩
  · intro G _ _
    exact ⟨affine_exclusions_inClassB,
      fun hC hsec => not_inClassC_f26SemidirectT (inClassC_of_section hsec hC),
      affine_exclusions_inClassI, affine_exclusions_inClassJ, affine_exclusions_inClassO⟩
  · intro G _ _ hsol r a hr ha hnoaff
    exact converse_prime_power_core hsol r a hr ha hnoaff

end ArtinHolomorphy
