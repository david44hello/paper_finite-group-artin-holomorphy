-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ArtinHolomorphy.Core.Basic
import ArtinHolomorphy.Theorems.T01_GroupClassesAndSections
import ArtinHolomorphy.Theorems.T03_StrongTransferAssembly
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace ArtinHolomorphy

open scoped BigOperators Pointwise

/-! ### Part 1: Perfect Alternating Pairing Forces Abelian Elementary Primary Parts (§5.1) -/

private lemma perfect_alternating_abelian_elem
    (X H : Type) [Group X] [Fintype X] [Group H]
    (φ : H →* MulAut X) (e : X → X → ℂˣ)
    (hl : ∀ x y z, e (x * y) z = e x z * e y z)
    (hr : ∀ x y z, e x (y * z) = e x y * e x z)
    (_halt : ∀ x, e x x = 1)
    (hnondeg : ∀ x, (∀ y, e x y = 1) → x = 1)
    (_hinv : ∀ h x y, e (φ h x) (φ h y) = e x y)
    (hnoiso : ∀ K : Subgroup X, (∀ h, K.map (φ h).toMonoidHom = K) →
      (∀ x ∈ K, ∀ y ∈ K, e x y = 1) → K = ⊥) :
    (∀ x y : X, x * y = y * x) ∧
    (∀ (p : ℕ), p.Prime → ∀ x : X, x ^ (p ^ 2) = 1 → x ^ p = 1) := by
  have he_one_left : ∀ z : X, e 1 z = 1 := fun z => by
    have h := hl 1 1 z
    rw [one_mul] at h
    exact mul_left_cancel (h.symm.trans (mul_one (e 1 z)).symm)
  have he_one_right : ∀ x : X, e x 1 = 1 := fun x => by
    have h := hr x 1 1
    rw [one_mul] at h
    exact mul_left_cancel (h.symm.trans (mul_one (e x 1)).symm)
  have he_inv_left : ∀ x z : X, e x⁻¹ z = (e x z)⁻¹ := fun x z => by
    apply eq_inv_of_mul_eq_one_left
    rw [← hl, inv_mul_cancel, he_one_left]
  have he_pow_left : ∀ (x z : X) (n : ℕ), e (x ^ n) z = (e x z) ^ n := by
    intro x z n
    induction n with
    | zero => simp [he_one_left]
    | succ n ih => rw [pow_succ, pow_succ, hl, ih]
  have he_pow_right : ∀ (x z : X) (n : ℕ), e x (z ^ n) = (e x z) ^ n := by
    intro x z n
    induction n with
    | zero => simp [he_one_right]
    | succ n ih => rw [pow_succ, pow_succ, hr, ih]
  have hcomm : ∀ x y : X, x * y = y * x := by
    intro x y
    have hcomm1 : x * y * x⁻¹ * y⁻¹ = 1 := by
      apply hnondeg
      intro z
      rw [hl, hl, hl, he_inv_left, he_inv_left]
      calc e x z * e y z * (e x z)⁻¹ * (e y z)⁻¹
          = (e x z * (e x z)⁻¹) * (e y z * (e y z)⁻¹) := by ac_rfl
        _ = 1 := by simp
    calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
      _ = 1 * (y * x) := by rw [hcomm1]
      _ = y * x := one_mul _
  refine ⟨hcomm, ?_⟩
  let : CommGroup X := { (inferInstance : Group X) with mul_comm := hcomm }
  intro p hp x hx
  -- `K = {z : X | z ^ p = 1 ∧ ∃ y : X, y ^ p = z}` is `H`-invariant and isotropic.
  let K : Subgroup X :=
    { carrier := {z | z ^ p = 1 ∧ ∃ y : X, y ^ p = z}
      mul_mem' := fun {a b} ha hb => by
        rcases ha with ⟨hap, y₁, rfl⟩
        rcases hb with ⟨hbp, y₂, rfl⟩
        exact ⟨by rw [mul_pow, hap, hbp, mul_one], ⟨y₁ * y₂, mul_pow y₁ y₂ p⟩⟩
      one_mem' := ⟨one_pow p, ⟨1, one_pow p⟩⟩
      inv_mem' := fun {a} ha => by
        rcases ha with ⟨hap, y, rfl⟩
        exact ⟨by rw [inv_pow, hap, inv_one], ⟨y⁻¹, inv_pow y p⟩⟩ }
  have hKinv : ∀ h : H, K.map (φ h).toMonoidHom = K := by
    intro h
    ext z
    constructor
    · rintro ⟨w, ⟨hwp, y, rfl⟩, rfl⟩
      refine ⟨?_, ⟨φ h y, by rw [← map_pow]; rfl⟩⟩
      change (φ h (y ^ p)) ^ p = 1
      rw [← map_pow (φ h) (y ^ p) p, hwp, map_one]
    · rintro ⟨hzp, y, rfl⟩
      refine ⟨(φ h)⁻¹ (y ^ p), ⟨?_, ⟨(φ h)⁻¹ y, by rw [← map_pow]⟩⟩, by simp⟩
      rw [← map_pow (φ h)⁻¹ (y ^ p) p, hzp, map_one]
  have hKiso : ∀ a ∈ K, ∀ b ∈ K, e a b = 1 := by
    rintro a ⟨_, y₁, rfl⟩ b ⟨hbp, _⟩
    rw [he_pow_left, ← he_pow_right, hbp, he_one_right]
  have hKbot : K = ⊥ := hnoiso K hKinv hKiso
  have hxp_mem : x ^ p ∈ K := by
    refine ⟨?_, ⟨x, rfl⟩⟩
    rw [← pow_mul, ← sq]
    exact hx
  rw [hKbot, Subgroup.mem_bot] at hxp_mem
  exact hxp_mem

/-! ### Part 2: Absence of Faithful Simple Characteristic-3 Symplectic Modules (§5.2) -/

private lemma faithful_simple_symplectic_mod3_empty
    (H : Type) [Group H] [Fintype H]
    (hsolv : Group.IsSolvable H)
    (hsmall : IsSmallGroup H)
    (hsylow2 : ∀ (P : Sylow 2 H) (x : P), (x : H) ^ 2 = 1) :
    IsEmpty (FaithfulSimpleSymplecticMod 3 H) := by
  classical
  refine ⟨fun M => ?_⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let n := M.dim
  have hn : 1 ≤ n := M.dim_pos
  let V := Fin n → ZMod 3
  -- Linear action `g • v` on `V = Fin n → ZMod 3`.
  let actV : H → V → V := fun g v => Multiplicative.toAdd (M.act g (Multiplicative.ofAdd v))
  have hactV_one : ∀ v : V, actV 1 v = v := fun v => by simp [actV]
  have hactV_mul : ∀ g₁ g₂ : H, ∀ v : V, actV (g₁ * g₂) v = actV g₁ (actV g₂ v) := fun g₁ g₂ v => by
    simp [actV, map_mul]
  have hactV_add : ∀ g : H, ∀ u v : V, actV g (u + v) = actV g u + actV g v := fun g u v => by
    change Multiplicative.toAdd (M.act g (Multiplicative.ofAdd u * Multiplicative.ofAdd v)) = _
    rw [map_mul, toAdd_mul]
  have hactV_zero : ∀ g : H, actV g 0 = 0 := fun g => by
    dsimp [actV]; simp
  have hactV_smul : ∀ (g : H) (c : ZMod 3) (v : V), actV g (c • v) = c • actV g v := by
    intro g c v
    fin_cases c
    · change actV g ((0 : ZMod 3) • v) = (0 : ZMod 3) • actV g v
      simp [hactV_zero]
    · change actV g ((1 : ZMod 3) • v) = (1 : ZMod 3) • actV g v
      simp
    · change actV g ((1 + 1 : ZMod 3) • v) = (1 + 1 : ZMod 3) • actV g v
      rw [add_smul, one_smul, hactV_add, add_smul, one_smul]
  have hform_zero_left : ∀ v : V, M.form 0 v = 0 := fun v => by
    have h := M.form_add_left 0 0 v
    rw [zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hform_zero_right : ∀ u : V, M.form u 0 = 0 := fun u => by
    have h := M.form_add_right u 0 0
    rw [zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hform_smul_left : ∀ (c : ZMod 3) (u v : V), M.form (c • u) v = c * M.form u v := by
    intro c u v
    fin_cases c
    · change M.form ((0 : ZMod 3) • u) v = (0 : ZMod 3) * M.form u v
      simp [hform_zero_left]
    · change M.form ((1 : ZMod 3) • u) v = (1 : ZMod 3) * M.form u v
      simp
    · change M.form ((1 + 1 : ZMod 3) • u) v = (1 + 1 : ZMod 3) * M.form u v
      rw [add_smul, one_smul, M.form_add_left, add_mul, one_mul]
  have hform_smul_right : ∀ (c : ZMod 3) (u v : V), M.form u (c • v) = c * M.form u v := by
    intro c u v
    fin_cases c
    · change M.form u ((0 : ZMod 3) • v) = (0 : ZMod 3) * M.form u v
      simp [hform_zero_right]
    · change M.form u ((1 : ZMod 3) • v) = (1 : ZMod 3) * M.form u v
      simp
    · change M.form u ((1 + 1 : ZMod 3) • v) = (1 + 1 : ZMod 3) * M.form u v
      rw [add_smul, one_smul, M.form_add_right, add_mul, one_mul]
  -- `V` is a nontrivial finite `3`-group.
  have hV_card : 1 < Nat.card (Multiplicative V) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact one_lt_pow₀ (by norm_num) (by omega)
  have hV_3grp : IsPGroup 3 (Multiplicative V) := by
    rw [isPGroup_iff_prime_dvd (by decide : Nat.Prime 3)]
    intro q hq hdvd
    rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd,
      Fintype.card_fun, ZMod.card, Fintype.card_fin] at hdvd
    exact (Nat.Prime.dvd_of_dvd_pow hq hdvd) |>
      fun h => ((by decide : Nat.Prime 3).eq_one_or_self_of_dvd q h).resolve_left hq.ne_one
  -- Step 1: `O_3(H) = coreOnPrimes {3} H = ⊥`.
  have hO3_bot : coreOnPrimes {3} H = ⊥ := by
    by_contra hne
    have hO3_norm : (coreOnPrimes {3} H).Normal := coreOnPrimes_normal {3}
    have hO3_3grp : IsPGroup 3 (coreOnPrimes {3} H) :=
      coreOnPrimes_singleton_isPGroup (by decide : Nat.Prime 3)
    obtain ⟨v₀, hv₀ne, hv₀fix⟩ :=
      pgroup_action_exists_fixed (by decide : Nat.Prime 3) hV_3grp hO3_3grp hV_card
        (M.act.comp (coreOnPrimes {3} H).subtype)
    let W : Subgroup (Multiplicative V) :=
      { carrier := {v | ∀ x : coreOnPrimes {3} H, M.act x.1 v = v}
        mul_mem' := fun {a b} ha hb x => by rw [map_mul, ha x, hb x]
        one_mem' := fun x => map_one _
        inv_mem' := fun {a} ha x => by rw [map_inv, ha x] }
    have hWne : W ≠ ⊥ := by
      intro hbot
      have : v₀ ∈ (⊥ : Subgroup (Multiplicative V)) := hbot ▸ hv₀fix
      exact hv₀ne this
    have hWinv : ∀ h : H, W.map (M.act h).toMonoidHom = W := by
      intro h
      ext v
      constructor
      · rintro ⟨u, hu, rfl⟩ x
        have hconj : h⁻¹ * x.1 * h ∈ coreOnPrimes {3} H := by
          have := hO3_norm.conj_mem x.1 x.2 h⁻¹; simpa using this
        have h1 := hu ⟨h⁻¹ * x.1 * h, hconj⟩
        calc M.act x.1 (M.act h u) = M.act (x.1 * h) u := by rw [map_mul]; rfl
          _ = M.act (h * (h⁻¹ * x.1 * h)) u := by congr 1; group
          _ = M.act h (M.act (h⁻¹ * x.1 * h) u) := by rw [map_mul]; rfl
          _ = M.act h u := by rw [h1]
      · intro hv
        refine ⟨(M.act h)⁻¹ v, ?_, by simp⟩
        intro x
        have hconj : h * x.1 * h⁻¹ ∈ coreOnPrimes {3} H := hO3_norm.conj_mem x.1 x.2 h
        have h1 := hv ⟨h * x.1 * h⁻¹, hconj⟩
        calc M.act x.1 ((M.act h)⁻¹ v) = M.act (x.1 * h⁻¹) v := by rw [map_mul, map_inv]; rfl
          _ = M.act (h⁻¹ * (h * x.1 * h⁻¹)) v := by congr 1; group
          _ = M.act h⁻¹ (M.act (h * x.1 * h⁻¹) v) := by rw [map_mul]; rfl
          _ = (M.act h)⁻¹ v := by rw [h1, map_inv]
    have hWtop : W = ⊤ := (M.simple W hWinv).resolve_left hWne
    obtain ⟨⟨x, hxmem⟩, hxne1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
    have hx1 : x = 1 := by
      apply M.faithful
      apply MulEquiv.ext
      intro v
      rw [map_one]
      have hv : v ∈ W := hWtop ▸ Subgroup.mem_top v
      exact hv ⟨x, hxmem⟩
    exact hxne1 (Subtype.ext hx1)
  -- Step 2: `F := fittingSubgroup H` is a normal elementary abelian Sylow `2`-subgroup of `H`.
  let F : Subgroup H := fittingSubgroup H
  have hFnorm : F.Normal := fittingSubgroup_normal
  have hFnilp : Group.IsNilpotent F := fittingSubgroup_isNilpotent
  have hF2grp : IsPGroup 2 F := by
    rw [isPGroup_iff_prime_dvd (by decide : Nat.Prime 2)]
    intro q hq hqF
    have hqH : q ∣ Nat.card H := hqF.trans (Subgroup.card_subgroup_dvd_card F)
    rcases hsmall q hq hqH with rfl | rfl
    · rfl
    · exfalso
      let S3 : Sylow 3 F := Classical.arbitrary (Sylow 3 F)
      have hS3normF : (S3 : Subgroup F).Normal := inferInstance
      let O3F : Subgroup F := coreOnPrimes {3} F
      have hO3F_char : O3F.Characteristic := by
        refine Subgroup.characteristic_iff_map_le.mpr (fun e => ?_)
        apply le_coreOnPrimes {3}
        · exact Subgroup.Normal.map (coreOnPrimes_normal {3}) e.toMonoidHom e.surjective
        · intro r hr hrM
          have hcard : Nat.card (O3F.map e.toMonoidHom) = Nat.card O3F :=
            Nat.card_congr
              { toFun := fun ⟨y, hy⟩ => ⟨e.symm y, by obtain ⟨x, hx, rfl⟩ := hy; simpa using hx⟩
                invFun := fun ⟨x, hx⟩ => ⟨e x, ⟨x, hx, rfl⟩⟩
                left_inv := fun ⟨y, _⟩ => by ext; simp
                right_inv := fun ⟨x, _⟩ => by ext; simp }
          rw [hcard] at hrM
          exact coreOnPrimes_prime_mem {3} hr hrM
      have hO3F_normH : (O3F.map F.subtype).Normal := normal_map_of_characteristic F O3F
      have hO3F_le_O3 : O3F.map F.subtype ≤ coreOnPrimes {3} H := by
        apply le_coreOnPrimes {3} hO3F_normH
        intro r hr hrS
        have hcard : Nat.card (O3F.map F.subtype) = Nat.card O3F :=
          Nat.card_congr
            { toFun := fun ⟨y, hy⟩ => ⟨⟨y, by obtain ⟨x, _, rfl⟩ := hy; exact x.2⟩, by
                obtain ⟨x, hx, rfl⟩ := hy; exact hx⟩
              invFun := fun ⟨x, hx⟩ => ⟨x.1, ⟨x, hx, rfl⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [hcard] at hrS
        exact coreOnPrimes_prime_mem {3} hr hrS
      have hS3_le_O3F : (S3 : Subgroup F) ≤ O3F :=
        le_coreOnPrimes {3} hS3normF (fun r hr hrS =>
          (isPGroup_iff_prime_dvd (by decide : Nat.Prime 3)).mp S3.isPGroup' r hr hrS)
      have hS3_le_O3 : (S3 : Subgroup F).map F.subtype ≤ coreOnPrimes {3} H :=
        (Subgroup.map_mono hS3_le_O3F).trans hO3F_le_O3
      rw [hO3_bot] at hS3_le_O3
      have hS3card : Nat.card S3 = 1 := by
        have h1 : Nat.card ((S3 : Subgroup F).map F.subtype) = 1 := by
          rw [eq_bot_iff.mpr hS3_le_O3, Subgroup.card_bot]
        have hcard : Nat.card ((S3 : Subgroup F).map F.subtype) = Nat.card S3 :=
          Nat.card_congr
            { toFun := fun ⟨y, hy⟩ => ⟨⟨y, by obtain ⟨x, _, rfl⟩ := hy; exact x.2⟩, by
                obtain ⟨x, hx, rfl⟩ := hy; exact hx⟩
              invFun := fun ⟨x, hx⟩ => ⟨x.1, ⟨x, hx, rfl⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        omega
      have hS3mult := S3.card_eq_multiplicity
      rw [hS3card] at hS3mult
      have h0 : (Nat.card F).factorization 3 = 0 := by
        have := congrArg (fun k => k.factorization 3) hS3mult.symm
        simp [(by decide : Nat.Prime 3).factorization_self] at this
        rwa [Nat.card_eq_fintype_card]
      have hne0 : (Nat.card F).factorization 3 ≠ 0 :=
        Finsupp.mem_support_iff.mp
          (Nat.mem_primeFactors.mpr ⟨by decide, hqF, Nat.card_pos.ne'⟩)
      exact hne0 h0
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨S2, hFleS2⟩ := hF2grp.exists_le_sylow
  have hS2_exp2 : ∀ x : S2, (x : H) ^ 2 = 1 := hsylow2 S2
  have hS2_comm : ∀ x y : S2, (x : H) * (y : H) = (y : H) * (x : H) := by
    intro x y
    have hinv : ∀ z : S2, (z : H)⁻¹ = (z : H) := fun z => by
      rw [inv_eq_iff_mul_eq_one, ← sq]; exact hS2_exp2 z
    calc (x : H) * (y : H) = ((x * y : S2) : H) := rfl
      _ = ((x * y : S2) : H)⁻¹ := (hinv (x * y)).symm
      _ = (y : H)⁻¹ * (x : H)⁻¹ := mul_inv_rev x.1 y.1
      _ = (y : H) * (x : H) := by rw [hinv y, hinv x]
  have hS2_le_F : (S2 : Subgroup H) ≤ F := by
    have hcent : (S2 : Subgroup H) ≤ Subgroup.centralizer (F : Set H) := by
      intro x hx y hy
      exact (hS2_comm ⟨x, hx⟩ ⟨y, hFleS2 hy⟩).symm
    exact hcent.trans (centralizer_fittingSubgroup_le hsolv)
  have hF_eq_S2 : F = (S2 : Subgroup H) := le_antisymm hFleS2 hS2_le_F
  have hF_exp2 : ∀ t : F, t ^ 2 = 1 := fun t => Subtype.ext (hS2_exp2 ⟨t.1, hFleS2 t.2⟩)
  have hF_comm : ∀ t₁ t₂ : F, t₁ * t₂ = t₂ * t₁ := fun t₁ t₂ =>
    Subtype.ext (hS2_comm ⟨t₁.1, hFleS2 t₁.2⟩ ⟨t₂.1, hFleS2 t₂.2⟩)
  let : CommGroup F := { (inferInstance : Group F) with mul_comm := hF_comm }
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let P3 : Sylow 3 H := Classical.arbitrary (Sylow 3 H)
  have hFP3_sup : F ⊔ (P3 : Subgroup H) = ⊤ := by
    let FP : Subgroup H := F ⊔ (P3 : Subgroup H)
    have hcop : Nat.Coprime (Nat.card F) (Nat.card P3) := by
      apply Nat.coprime_of_dvd
      intro q hq hqF hqP
      have h2 := (isPGroup_iff_prime_dvd (by decide : Nat.Prime 2)).mp hF2grp q hq hqF
      have h3 := (isPGroup_iff_prime_dvd (by decide : Nat.Prime 3)).mp P3.isPGroup' q hq hqP
      omega
    have hinf : (P3 : Subgroup H) ⊓ F = ⊥ := inf_eq_bot_of_coprime_card hcop.symm
    have hmul := card_sup_mul_card_inf_of_normal (P3 : Subgroup H) F
    rw [sup_comm, hinf, Subgroup.card_bot, mul_one] at hmul
    have hcard_eq : Nat.card FP = Nat.card H := by
      have hmul' : Nat.card FP = Nat.card P3 * Nat.card F := hmul
      rw [hmul', mul_comm, hF_eq_S2, S2.card_eq_multiplicity, P3.card_eq_multiplicity]
      have hfac : ∀ q : ℕ, (2 ^ (Nat.card H).factorization 2 * 3 ^ (Nat.card H).factorization 3).factorization q =
          (Nat.card H).factorization q := by
        intro q
        rw [Nat.factorization_mul (by positivity) (by positivity),
          (by decide : Nat.Prime 2).factorization_pow,
          (by decide : Nat.Prime 3).factorization_pow]
        simp only [Finsupp.add_apply, Finsupp.single_apply]
        by_cases hq2 : q = 2
        · subst hq2; simp
        · by_cases hq3 : q = 3
          · subst hq3; simp
          · have hne2 : 2 ≠ q := Ne.symm hq2
            have hne3 : 3 ≠ q := Ne.symm hq3
            simp only [hne2, hne3, ↓reduceIte, add_zero]
            symm
            by_contra hne0
            have hmem := Nat.mem_primeFactors.mp (Finsupp.mem_support_iff.mpr hne0)
            rcases hsmall q hmem.1 hmem.2.1 with rfl | rfl
            · exact hq2 rfl
            · exact hq3 rfl
      exact Nat.eq_of_factorization_eq (by positivity) Nat.card_pos.ne' hfac
    exact Subgroup.eq_top_of_card_eq FP hcard_eq
  -- Step 3: Existence of a common eigenvector `v_eig ≠ 0` for `F` with character `χ₀ : F →* (ZMod 3)ˣ`.
  have hex_eig : ∃ (χ₀ : F →* (ZMod 3)ˣ) (v : V), v ≠ 0 ∧ ∀ t : F, actV t.1 v = (χ₀ t : ZMod 3) • v := by
    have hfin_eig : ∀ s : Finset F,
        ∃ (v : V) (ε : F → (ZMod 3)ˣ), v ≠ 0 ∧ ∀ t ∈ s, actV t.1 v = (ε t : ZMod 3) • v := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        refine ⟨fun _ => 1, fun _ => 1, ?_, by simp⟩
        intro h0
        have : (1 : ZMod 3) = 0 := congrFun h0 ⟨0, hn⟩
        exact one_ne_zero this
      | @insert t s hts ih =>
        obtain ⟨v, ε, hvne, hvs⟩ := ih
        let vplus : V := v + actV t.1 v
        let vminus : V := v - actV t.1 v
        have hdecomp : (2 : ZMod 3) • vplus + (2 : ZMod 3) • vminus = v := by
          ext i
          change 2 * (v i + actV t.1 v i) + 2 * (v i - actV t.1 v i) = v i
          have h22 : (2 : ZMod 3) + 2 = 1 := by decide
          have h2n : (2 : ZMod 3) - 2 = 0 := by decide
          calc 2 * (v i + actV t.1 v i) + 2 * (v i - actV t.1 v i)
              = (2 + 2) * v i + (2 - 2) * actV t.1 v i := by ring
            _ = 1 * v i + 0 * actV t.1 v i := by rw [h22, h2n]
            _ = v i := by ring
        have ht2 : actV t.1 (actV t.1 v) = v := by
          rw [← hactV_mul]
          have : t.1 * t.1 = 1 := by rw [← sq]; exact congrArg Subtype.val (hF_exp2 t)
          rw [this, hactV_one]
        by_cases hvp : vplus ≠ 0
        · refine ⟨vplus, Function.update ε t 1, hvp, ?_⟩
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hus
          · simp only [Function.update_self, Units.val_one, one_smul]
            dsimp [vplus]
            rw [hactV_add, ht2, add_comm]
          · have hut : u ≠ t := fun h => hts (h ▸ hus)
            rw [Function.update_of_ne hut]
            dsimp [vplus]
            have hcm : u.1 * t.1 = t.1 * u.1 := congrArg Subtype.val (hF_comm u t)
            rw [hactV_add, hvs u hus, ← hactV_mul, hcm, hactV_mul, hvs u hus, hactV_smul, smul_add]
        · push Not at hvp
          have hvm : vminus ≠ 0 := by
            intro h0
            rw [hvp, h0, smul_zero, add_zero] at hdecomp
            exact hvne hdecomp.symm
          refine ⟨vminus, Function.update ε t (-1), hvm, ?_⟩
          intro u hu
          rcases Finset.mem_insert.mp hu with hteq | hus
          · rw [hteq]
            simp only [Function.update_self, Units.val_neg, Units.val_one, neg_smul, one_smul]
            dsimp [vminus]
            rw [sub_eq_add_neg, hactV_add]
            have hneg : actV t.1 (-actV t.1 v) = -v := by
              have : (-actV t.1 v) = (-1 : ZMod 3) • actV t.1 v := by simp
              rw [this, hactV_smul, ht2]; simp
            rw [hneg]
            ext i
            change actV t.1 v i + -(v i) = -(v i + -(actV t.1 v i))
            ring
          · have hut : u ≠ t := fun h => hts (h ▸ hus)
            rw [Function.update_of_ne hut]
            dsimp [vminus]
            have hcm : u.1 * t.1 = t.1 * u.1 := congrArg Subtype.val (hF_comm u t)
            rw [sub_eq_add_neg, hactV_add, hvs u hus]
            have hneg : actV u.1 (-actV t.1 v) = -((ε u : ZMod 3) • actV t.1 v) := by
              have h1 : (-actV t.1 v) = (-1 : ZMod 3) • actV t.1 v := by simp
              rw [h1, hactV_smul, ← hactV_mul, hcm, hactV_mul, hvs u hus, hactV_smul]
              ext i; simp
            rw [hneg]
            ext i
            change (ε u : ZMod 3) * v i + -((ε u : ZMod 3) * actV t.1 v i) =
              (ε u : ZMod 3) * (v i + -(actV t.1 v i))
            ring
    obtain ⟨v, ε, hvne, hε⟩ := hfin_eig Finset.univ
    have hv_idx : ∃ i : Fin n, v i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hvne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hv_idx
    have hcancel3 : ∀ a b c : ZMod 3, c ≠ 0 → a * c = b * c → a = b := by decide
    let χ₀ : F →* (ZMod 3)ˣ :=
      { toFun := ε
        map_one' := by
          have h1 := hε 1 (Finset.mem_univ 1)
          rw [show (1 : F).1 = 1 from rfl, hactV_one] at h1
          apply Units.ext
          have hi := congrFun h1 i₀
          change v i₀ = (ε 1 : ZMod 3) * v i₀ at hi
          exact hcancel3 _ _ (v i₀) hi₀ (hi.symm.trans (one_mul _).symm)
        map_mul' := fun t₁ t₂ => by
          have h12 := hε (t₁ * t₂) (Finset.mem_univ _)
          have h1 := hε t₁ (Finset.mem_univ _)
          have h2 := hε t₂ (Finset.mem_univ _)
          rw [show (t₁ * t₂ : F).1 = t₁.1 * t₂.1 from rfl, hactV_mul, h2, hactV_smul, h1, smul_smul] at h12
          apply Units.ext
          have hi := congrFun h12 i₀
          change ((ε t₂ : ZMod 3) * (ε t₁ : ZMod 3)) * v i₀ = (ε (t₁ * t₂) : ZMod 3) * v i₀ at hi
          rw [mul_comm (ε t₂ : ZMod 3)] at hi
          exact hcancel3 _ _ (v i₀) hi₀ hi.symm }
    exact ⟨χ₀, v, hvne, fun t => hε t (Finset.mem_univ t)⟩
  obtain ⟨χ₀, v_init, hv_init_ne, hv_init_eig⟩ := hex_eig
  -- Step 4: Eigenspace `V_{χ₀}` and its stabilizer `P3_stab ≤ P3`.
  let Vχ : Subgroup (Multiplicative V) :=
    { carrier := {w | ∀ t : F, actV t.1 (Multiplicative.toAdd w) = (χ₀ t : ZMod 3) • Multiplicative.toAdd w}
      mul_mem' := fun {a b} ha hb t => by
        rw [toAdd_mul, hactV_add, ha t, hb t, smul_add]
      one_mem' := fun t => by simp [hactV_zero]
      inv_mem' := fun {a} ha t => by
        rw [toAdd_inv]
        have h1 : (-Multiplicative.toAdd a) = (-1 : ZMod 3) • Multiplicative.toAdd a := by simp
        rw [h1, hactV_smul, ha t]; ext i; simp }
  have hVχ_gt1 : 1 < Nat.card Vχ := by
    have hvmem : Multiplicative.ofAdd v_init ∈ Vχ := by
      intro t; simpa using hv_init_eig t
    have hvne1 : (⟨Multiplicative.ofAdd v_init, hvmem⟩ : Vχ) ≠ 1 := by
      intro h
      exact hv_init_ne (Multiplicative.ofAdd.injective (congrArg Subtype.val h))
    by_contra hle
    have : Fintype Vχ := Fintype.ofFinite Vχ
    have : Subsingleton Vχ :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
    exact hvne1 (Subsingleton.elim _ _)
  have hVχ_3grp : IsPGroup 3 Vχ := by
    intro w
    obtain ⟨k, hk⟩ := hV_3grp w.1
    exact ⟨k, Subtype.ext hk⟩
  let conjF : H → F → F := fun g t => ⟨g⁻¹ * t.1 * g, by
    have := hFnorm.conj_mem t.1 t.2 g⁻¹; simpa using this⟩
  let P3stab : Subgroup P3 :=
    { carrier := {g | ∀ t : F, χ₀ (conjF g.1 t) = χ₀ t}
      mul_mem' := fun {g₁ g₂} hg₁ hg₂ t => by
        have h : conjF (g₁ * g₂).1 t = conjF g₂.1 (conjF g₁.1 t) := by
          apply Subtype.ext; show (g₁.1 * g₂.1)⁻¹ * t.1 * (g₁.1 * g₂.1) = g₂.1⁻¹ * (g₁.1⁻¹ * t.1 * g₁.1) * g₂.1
          group
        rw [h, hg₂, hg₁]
      one_mem' := fun t => by
        have h : conjF (1 : P3).1 t = t := by apply Subtype.ext; simp [conjF]
        rw [h]
      inv_mem' := fun {g} hg t => by
        have h : conjF g.1 (conjF g⁻¹.1 t) = t := by
          apply Subtype.ext; show g.1⁻¹ * ((g.1⁻¹)⁻¹ * t.1 * g.1⁻¹) * g.1 = t.1; group
        rw [← hg (conjF g⁻¹.1 t), h] }
  have hP3stab_3grp : IsPGroup 3 P3stab := by
    intro g
    obtain ⟨k, hk⟩ := P3.isPGroup' g.1
    exact ⟨k, Subtype.ext hk⟩
  have hP3stab_pres : ∀ (g : P3stab) (w : Vχ), M.act g.1.1 w.1 ∈ Vχ := by
    intro g w t
    have hconj_eq : t.1 * g.1.1 = g.1.1 * (conjF g.1.1 t).1 := by
      change t.1 * g.1.1 = g.1.1 * (g.1.1⁻¹ * t.1 * g.1.1); group
    have h1 : actV t.1 (Multiplicative.toAdd (M.act g.1.1 w.1)) =
        actV g.1.1 (actV (conjF g.1.1 t).1 (Multiplicative.toAdd w.1)) := by
      have hw : Multiplicative.toAdd (M.act g.1.1 w.1) = actV g.1.1 (Multiplicative.toAdd w.1) := rfl
      rw [hw, ← hactV_mul, ← hactV_mul, hconj_eq]
    rw [h1, w.2 (conjF g.1.1 t), hactV_smul, g.2 t]
    rfl
  let stabAct : P3stab →* MulAut Vχ :=
    { toFun := fun g =>
        { toFun := fun w => ⟨M.act g.1.1 w.1, hP3stab_pres g w⟩
          invFun := fun w => ⟨M.act g⁻¹.1.1 w.1, hP3stab_pres g⁻¹ w⟩
          left_inv := fun w => by
            apply Subtype.ext
            show M.act g.1.1⁻¹ (M.act g.1.1 w.1) = w.1
            calc M.act g.1.1⁻¹ (M.act g.1.1 w.1) = M.act (g.1.1⁻¹ * g.1.1) w.1 := by rw [map_mul]; rfl
              _ = w.1 := by rw [inv_mul_cancel, map_one]; rfl
          right_inv := fun w => by
            apply Subtype.ext
            show M.act g.1.1 (M.act g.1.1⁻¹ w.1) = w.1
            calc M.act g.1.1 (M.act g.1.1⁻¹ w.1) = M.act (g.1.1 * g.1.1⁻¹) w.1 := by rw [map_mul]; rfl
              _ = w.1 := by rw [mul_inv_cancel, map_one]; rfl
          map_mul' := fun a b => by apply Subtype.ext; exact map_mul _ _ _ }
      map_one' := by apply MulEquiv.ext; intro w; apply Subtype.ext; simp
      map_mul' := fun g₁ g₂ => by
        apply MulEquiv.ext; intro w; apply Subtype.ext
        show M.act (g₁.1.1 * g₂.1.1) w.1 = M.act g₁.1.1 (M.act g₂.1.1 w.1)
        rw [map_mul]; rfl }
  obtain ⟨w₀, hw₀ne, hw₀fix⟩ :=
    pgroup_action_exists_fixed (by decide : Nat.Prime 3) hVχ_3grp hP3stab_3grp hVχ_gt1 stabAct
  let v₀ : V := Multiplicative.toAdd w₀.1
  have hv₀ne : v₀ ≠ 0 := by
    intro h0
    apply hw₀ne
    apply Subtype.ext
    exact Multiplicative.toAdd.injective h0
  have hv₀_eig : ∀ t : F, actV t.1 v₀ = (χ₀ t : ZMod 3) • v₀ := w₀.2
  have hv₀_stab : ∀ g : P3stab, actV g.1.1 v₀ = v₀ := fun g => by
    have h := congrArg (fun x : Vχ => Multiplicative.toAdd x.1) (hw₀fix g)
    simpa [stabAct, actV, v₀] using h
  -- Step 5: `W = closure {act g w₀ | g : P3}` is `H`-invariant and nontrivial, hence `W = ⊤`.
  let W : Subgroup (Multiplicative V) :=
    Subgroup.closure (Set.range (fun g : P3 => M.act g.1 w₀.1))
  have hWne : W ≠ ⊥ := by
    intro hbot
    have hwmem : w₀.1 ∈ W := Subgroup.subset_closure ⟨1, by simp⟩
    rw [hbot, Subgroup.mem_bot] at hwmem
    exact hw₀ne (Subtype.ext hwmem)
  have hWinv : ∀ h : H, W.map (M.act h).toMonoidHom = W := by
    have hWle : ∀ h : H, W.map (M.act h).toMonoidHom ≤ W := by
      have hP3_pres : ∀ g : P3, W.map (M.act g.1).toMonoidHom ≤ W := by
        intro g
        rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
        rintro _ ⟨g', rfl⟩
        change M.act g.1 (M.act g'.1 w₀.1) ∈ W
        have : M.act g.1 (M.act g'.1 w₀.1) = M.act (g * g').1 w₀.1 := by
          show M.act g.1 (M.act g'.1 w₀.1) = M.act (g.1 * g'.1) w₀.1
          rw [map_mul]; rfl
        rw [this]
        exact Subgroup.subset_closure ⟨g * g', rfl⟩
      have hF_pres : ∀ t : F, W.map (M.act t.1).toMonoidHom ≤ W := by
        intro t
        rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
        rintro _ ⟨g, rfl⟩
        change M.act t.1 (M.act g.1 w₀.1) ∈ W
        have hconj_eq : t.1 * g.1 = g.1 * (conjF g.1 t).1 := by
          change t.1 * g.1 = g.1 * (g.1⁻¹ * t.1 * g.1); group
        have hact_eq : actV t.1 (actV g.1 v₀) = (χ₀ (conjF g.1 t) : ZMod 3) • actV g.1 v₀ := by
          rw [← hactV_mul, hconj_eq, hactV_mul, hv₀_eig, hactV_smul]
        have heq_mul : M.act t.1 (M.act g.1 w₀.1) =
            Multiplicative.ofAdd ((χ₀ (conjF g.1 t) : ZMod 3) • actV g.1 v₀) := by
          apply Multiplicative.toAdd.injective
          simpa [actV, v₀] using hact_eq
        rw [heq_mul]
        have hbase : M.act g.1 w₀.1 ∈ W := Subgroup.subset_closure ⟨g, rfl⟩
        have hbase' : Multiplicative.ofAdd (actV g.1 v₀) ∈ W := by simpa [actV, v₀] using hbase
        generalize (χ₀ (conjF g.1 t) : ZMod 3) = c
        fin_cases c
        · change Multiplicative.ofAdd ((0 : ZMod 3) • actV g.1 v₀) ∈ W
          rw [zero_smul]; exact W.one_mem
        · change Multiplicative.ofAdd ((1 : ZMod 3) • actV g.1 v₀) ∈ W
          rw [one_smul]; exact hbase'
        · change Multiplicative.ofAdd ((2 : ZMod 3) • actV g.1 v₀) ∈ W
          have h2 : (2 : ZMod 3) • actV g.1 v₀ = actV g.1 v₀ + actV g.1 v₀ := by
            change (1 + 1 : ZMod 3) • actV g.1 v₀ = _; rw [add_smul, one_smul]
          rw [h2, ofAdd_add]
          exact W.mul_mem hbase' hbase'
      let N : Subgroup H :=
        { carrier := {h | W.map (M.act h).toMonoidHom ≤ W ∧ W.map (M.act h⁻¹).toMonoidHom ≤ W}
          mul_mem' := fun {a b} ha hb => by
            constructor
            · calc W.map (M.act (a * b)).toMonoidHom
                  = (W.map (M.act b).toMonoidHom).map (M.act a).toMonoidHom := by
                    rw [map_mul, Subgroup.map_map]; rfl
                _ ≤ W.map (M.act a).toMonoidHom := Subgroup.map_mono hb.1
                _ ≤ W := ha.1
            · calc W.map (M.act (a * b)⁻¹).toMonoidHom
                  = (W.map (M.act a⁻¹).toMonoidHom).map (M.act b⁻¹).toMonoidHom := by
                    rw [mul_inv_rev, map_mul, Subgroup.map_map]; rfl
                _ ≤ W.map (M.act b⁻¹).toMonoidHom := Subgroup.map_mono ha.2
                _ ≤ W := hb.2
          one_mem' := by
            show W.map (M.act 1).toMonoidHom ≤ W ∧ W.map (M.act (1 : H)⁻¹).toMonoidHom ≤ W
            rw [inv_one, map_one]
            exact ⟨(Subgroup.map_id W).le, (Subgroup.map_id W).le⟩
          inv_mem' := fun {a} ha => ⟨ha.2, by simpa using ha.1⟩ }
      have hNtop : N = ⊤ := by
        rw [eq_top_iff, ← hFP3_sup]
        refine sup_le ?_ ?_
        · intro t ht; exact ⟨hF_pres ⟨t, ht⟩, hF_pres ⟨t⁻¹, F.inv_mem ht⟩⟩
        · intro g hg; exact ⟨hP3_pres ⟨g, hg⟩, hP3_pres ⟨g⁻¹, P3.inv_mem hg⟩⟩
      intro h
      exact (hNtop ▸ Subgroup.mem_top h).1
    intro h
    refine le_antisymm (hWle h) ?_
    have h1 := Subgroup.map_mono (hWle h⁻¹) (f := (M.act h).toMonoidHom)
    rw [Subgroup.map_map] at h1
    have hcomp : (M.act h).toMonoidHom.comp (M.act h⁻¹).toMonoidHom = MonoidHom.id _ := by
      ext x; simp
    rw [hcomp, Subgroup.map_id] at h1
    exact h1
  have hWtop : W = ⊤ := (M.simple W hWinv).resolve_left hWne
  -- Step 6: `M.form v₀ (actV g.1 v₀) = 0` for all `g : P3`, hence `∀ u : V, M.form v₀ u = 0`!
  have horth_gen : ∀ g : P3, M.form v₀ (actV g.1 v₀) = 0 := by
    intro g
    by_cases hgst : g ∈ P3stab
    · rw [hv₀_stab ⟨g, hgst⟩, M.form_alt]
    · -- `g ∉ P3stab`, so `∃ t : F, χ₀ (conjF g.1 t) ≠ χ₀ t`.
      have hex_t : ∃ t : F, χ₀ (conjF g.1 t) ≠ χ₀ t := by
        by_contra hall; push Not at hall; exact hgst hall
      obtain ⟨t, htne⟩ := hex_t
      have hconj_eq : t.1 * g.1 = g.1 * (conjF g.1 t).1 := by
        change t.1 * g.1 = g.1 * (g.1⁻¹ * t.1 * g.1); group
      have hact_gv : actV t.1 (actV g.1 v₀) = (χ₀ (conjF g.1 t) : ZMod 3) • actV g.1 v₀ := by
        rw [← hactV_mul, hconj_eq, hactV_mul, hv₀_eig, hactV_smul]
      have hinv_form : M.form v₀ (actV g.1 v₀) =
          (χ₀ t : ZMod 3) * (χ₀ (conjF g.1 t) : ZMod 3) * M.form v₀ (actV g.1 v₀) := by
        have h1 : M.form v₀ (actV g.1 v₀) = M.form (actV t.1 v₀) (actV t.1 (actV g.1 v₀)) :=
          (M.form_inv t.1 v₀ (actV g.1 v₀)).symm
        calc M.form v₀ (actV g.1 v₀) = M.form (actV t.1 v₀) (actV t.1 (actV g.1 v₀)) := h1
          _ = M.form ((χ₀ t : ZMod 3) • v₀) ((χ₀ (conjF g.1 t) : ZMod 3) • actV g.1 v₀) := by
              rw [hv₀_eig t, hact_gv]
          _ = (χ₀ t : ZMod 3) * (χ₀ (conjF g.1 t) : ZMod 3) * M.form v₀ (actV g.1 v₀) := by
              rw [hform_smul_left, hform_smul_right, mul_assoc]
      have hprod2 : (χ₀ t : ZMod 3) * (χ₀ (conjF g.1 t) : ZMod 3) = 2 := by
        have hne_val : (χ₀ t : ZMod 3) ≠ (χ₀ (conjF g.1 t) : ZMod 3) :=
          fun h => htne (Units.ext h).symm
        have hne0_1 : (χ₀ t : ZMod 3) ≠ 0 := Units.ne_zero _
        have hne0_2 : (χ₀ (conjF g.1 t) : ZMod 3) ≠ 0 := Units.ne_zero _
        have h3 : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → a ≠ b → a * b = 2 := by decide
        exact h3 _ _ hne0_1 hne0_2 hne_val
      rw [hprod2] at hinv_form
      have hz0 : ∀ z : ZMod 3, z = 2 * z → z = 0 := by decide
      exact hz0 _ hinv_form
  have horth_all : ∀ u : V, M.form v₀ u = 0 := by
    intro u
    have huW : Multiplicative.ofAdd u ∈ W := hWtop ▸ Subgroup.mem_top _
    have hind : ∀ w : Multiplicative V, w ∈ W → M.form v₀ (Multiplicative.toAdd w) = 0 := by
      intro w hw
      refine Subgroup.closure_induction (p := fun w _ => M.form v₀ (Multiplicative.toAdd w) = 0)
        ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨g, rfl⟩
        simpa [actV, v₀] using horth_gen g
      · simp [hform_zero_right]
      · intro a b _ _ ha hb
        rw [toAdd_mul, M.form_add_right, ha, hb, add_zero]
      · intro a _ ha
        rw [toAdd_inv]
        have hneg : (-Multiplicative.toAdd a) = (-1 : ZMod 3) • Multiplicative.toAdd a := by simp
        rw [hneg, hform_smul_right, ha, mul_zero]
    simpa using hind (Multiplicative.ofAdd u) huW
  exact hv₀ne (M.form_nondeg v₀ horth_all)

/-! ### Part 3: Plane-Rank Bound `2 * r + 1 ≤ Nat.card P` (§5.3) -/

private lemma plane_rank_bound
    (P : Type) [CommGroup P] [Fintype P] (r : ℕ)
    (χ : Fin r → (P →* ℂˣ))
    (hexp3 : ∀ x : P, x ^ 3 = 1)
    (hnt : ∀ i : Fin r, ∃ x : P, χ i x ≠ 1)
    (hdist : ∀ i j : Fin r, i ≠ j → χ i ≠ χ j ∧ (fun x => (χ i x)⁻¹) ≠ χ j) :
    2 * r + 1 ≤ Nat.card P := by
  classical
  have hcard_dual : Nat.card (P →* ℂˣ) = Nat.card P := (card_hom_complexUnits_eq_and_sep P).1
  have : Finite (P →* ℂˣ) := Nat.finite_of_card_ne_zero (by rw [hcard_dual]; exact Nat.card_pos.ne')
  have : Fintype (P →* ℂˣ) := Fintype.ofFinite _
  let invHom : (P →* ℂˣ) → (P →* ℂˣ) := fun μ =>
    { toFun := fun x => (μ x)⁻¹
      map_one' := by simp
      map_mul' := fun a b => by rw [map_mul, mul_inv] }
  let f : Option (Fin r ⊕ Fin r) → (P →* ℂˣ) := fun o =>
    match o with
    | none => 1
    | some (Sum.inl i) => χ i
    | some (Sum.inr i) => invHom (χ i)
  have hf_inj : Function.Injective f := by
    have hχ_ne1 : ∀ i : Fin r, χ i ≠ 1 := fun i h => by
      obtain ⟨x, hx⟩ := hnt i
      exact hx (by rw [h]; rfl)
    have hinv_ne1 : ∀ i : Fin r, invHom (χ i) ≠ 1 := fun i h => by
      obtain ⟨x, hx⟩ := hnt i
      have h1 : (χ i x)⁻¹ = 1 := congrArg (fun μ : P →* ℂˣ => μ x) h
      exact hx (inv_eq_one.mp h1)
    have hinv_ne_self : ∀ i : Fin r, invHom (χ i) ≠ χ i := fun i h => by
      obtain ⟨x, hx⟩ := hnt i
      have h1 : (χ i x)⁻¹ = χ i x := congrArg (fun μ : P →* ℂˣ => μ x) h
      have h2 : (χ i x) ^ 2 = 1 := by
        calc (χ i x) ^ 2 = (χ i x)⁻¹ * χ i x := by rw [sq, h1]
          _ = 1 := inv_mul_cancel _
      have h3 : (χ i x) ^ 3 = 1 := by rw [← map_pow, hexp3 x, map_one]
      have hx1 : χ i x = 1 := by
        calc χ i x = (χ i x) ^ 3 * ((χ i x) ^ 2)⁻¹ := by group
          _ = 1 * 1⁻¹ := by rw [h3, h2]
          _ = 1 := by simp
      exact hx hx1
    rintro (⟨⟩ | (i | i)) (⟨⟩ | (j | j)) heq
    · rfl
    · exact absurd heq.symm (hχ_ne1 j)
    · exact absurd heq.symm (hinv_ne1 j)
    · exact absurd heq (hχ_ne1 i)
    · by_cases hij : i = j
      · subst hij; rfl
      · exact absurd heq (hdist i j hij).1
    · by_cases hij : i = j
      · subst hij; exact absurd heq.symm (hinv_ne_self i)
      · exfalso
        apply (hdist j i (Ne.symm hij)).2
        funext x
        exact congrArg (fun μ : P →* ℂˣ => μ x) heq.symm
    · exact absurd heq (hinv_ne1 i)
    · by_cases hij : i = j
      · subst hij; exact absurd heq (hinv_ne_self i)
      · exfalso
        apply (hdist i j hij).2
        funext x
        exact congrArg (fun μ : P →* ℂˣ => μ x) heq
    · by_cases hij : i = j
      · subst hij; rfl
      · exfalso
        apply (hdist i j hij).1
        ext x
        have hx : (χ i x)⁻¹ = (χ j x)⁻¹ := congrArg (fun μ : P →* ℂˣ => μ x) heq
        exact congrArg Units.val (inv_injective hx)
  have hle : Fintype.card (Option (Fin r ⊕ Fin r)) ≤ Fintype.card (P →* ℂˣ) :=
    Fintype.card_le_of_injective f hf_inj
  rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, ← Nat.card_eq_fintype_card,
    hcard_dual] at hle
  omega

/-! ### Part 4: Exact `3`-Parts of `|Sp_{2r}(2)|` (`r = 1, 2, 3`) -/

private lemma sp2r_three_parts :
    Nat.factorization (2 ^ 1 * (4 ^ 1 - 1)) 3 = 1 ∧
    Nat.factorization (2 ^ 4 * (4 ^ 1 - 1) * (4 ^ 2 - 1)) 3 = 2 ∧
    Nat.factorization (2 ^ 9 * (4 ^ 1 - 1) * (4 ^ 2 - 1) * (4 ^ 3 - 1)) 3 = 4 := by
  have hp3 : Nat.Prime 3 := by decide
  refine ⟨?_, ?_, ?_⟩
  · have h : 2 ^ 1 * (4 ^ 1 - 1) = 3 ^ 1 * 2 := by norm_num
    rw [h, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      hp3.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (3 ∣ 2)), add_zero]
  · have h : 2 ^ 4 * (4 ^ 1 - 1) * (4 ^ 2 - 1) = 3 ^ 2 * 80 := by norm_num
    rw [h, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      hp3.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (3 ∣ 80)), add_zero]
  · have h : 2 ^ 9 * (4 ^ 1 - 1) * (4 ^ 2 - 1) * (4 ^ 3 - 1) = 3 ^ 4 * 17920 := by norm_num
    rw [h, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      hp3.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (3 ∣ 17920)), add_zero]

/-! ### Part 5: Transitive Permutation of Three Orthogonal Binary Planes by `ExtraSpecialT` -/

private lemma f26_three_planes_transitive :
    ∃ (P₀ P₁ P₂ : Subgroup (Multiplicative (ZMod 3 → F4))),
      Nat.card P₀ = 4 ∧ Nat.card P₁ = 4 ∧ Nat.card P₂ = 4 ∧
      P₀ ⊔ P₁ ⊔ P₂ = ⊤ ∧
      P₀.map (f26Action ⟨0, 1, 0⟩).toMonoidHom = P₂ ∧
      P₂.map (f26Action ⟨0, 1, 0⟩).toMonoidHom = P₁ ∧
      P₁.map (f26Action ⟨0, 1, 0⟩).toMonoidHom = P₀ := by
  let plane : ZMod 3 → Subgroup (Multiplicative (ZMod 3 → F4)) := fun k =>
    { carrier := {v | ∀ i : ZMod 3, i ≠ k → Multiplicative.toAdd v i = 0}
      mul_mem' := fun {a b} ha hb i hi => by
        simp [toAdd_mul, ha i hi, hb i hi]
      one_mem' := fun i _ => rfl
      inv_mem' := fun {a} ha i hi => by
        simp [toAdd_inv, ha i hi] }
  have hcard : ∀ k : ZMod 3, Nat.card (plane k) = 4 := by
    intro k
    let e : plane k ≃ F4 :=
      { toFun := fun v => Multiplicative.toAdd v.1 k
        invFun := fun c => ⟨Multiplicative.ofAdd (fun i => if i = k then c else 0),
          fun i hi => by simp [hi]⟩
        left_inv := fun v => by
          apply Subtype.ext
          apply Multiplicative.toAdd.injective
          funext i
          by_cases hik : i = k
          · subst hik; simp
          · simp [hik, v.2 i hik]
        right_inv := fun c => by simp }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    decide
  have hsup : plane 0 ⊔ plane 1 ⊔ plane 2 = ⊤ := by
    rw [eq_top_iff]
    intro v _
    let f := Multiplicative.toAdd v
    let v0 : Multiplicative (ZMod 3 → F4) := Multiplicative.ofAdd (fun i => if i = 0 then f 0 else 0)
    let v1 : Multiplicative (ZMod 3 → F4) := Multiplicative.ofAdd (fun i => if i = 1 then f 1 else 0)
    let v2 : Multiplicative (ZMod 3 → F4) := Multiplicative.ofAdd (fun i => if i = 2 then f 2 else 0)
    have hv0 : v0 ∈ plane 0 := fun i hi => by simp [v0, hi]
    have hv1 : v1 ∈ plane 1 := fun i hi => by simp [v1, hi]
    have hv2 : v2 ∈ plane 2 := fun i hi => by simp [v2, hi]
    have hv_eq : v = v0 * v1 * v2 := by
      apply Multiplicative.toAdd.injective
      funext i
      simp only [toAdd_mul, Pi.add_apply, v0, v1, v2, toAdd_ofAdd]
      fin_cases i
      · change f 0 = ((if (0 : ZMod 3) = 0 then f 0 else 0) + if (0 : ZMod 3) = 1 then f 1 else 0) +
          if (0 : ZMod 3) = 2 then f 2 else 0
        simp [show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide]
      · change f 1 = ((if (1 : ZMod 3) = 0 then f 0 else 0) + if (1 : ZMod 3) = 1 then f 1 else 0) +
          if (1 : ZMod 3) = 2 then f 2 else 0
        simp [show (1 : ZMod 3) ≠ 0 by decide, show (1 : ZMod 3) ≠ 2 by decide]
      · change f 2 = ((if (2 : ZMod 3) = 0 then f 0 else 0) + if (2 : ZMod 3) = 1 then f 1 else 0) +
          if (2 : ZMod 3) = 2 then f 2 else 0
        simp [show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide]
    rw [hv_eq]
    exact Subgroup.mul_mem _
      (Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.mem_sup_left hv0))
        (Subgroup.mem_sup_left (Subgroup.mem_sup_right hv1)))
      (Subgroup.mem_sup_right hv2)
  have hshift : ∀ k : ZMod 3, (plane k).map (f26Action ⟨0, 1, 0⟩).toMonoidHom = plane (k - 1) := by
    intro k
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩ i hi
      change f4OmegaPow (0 - 0 * (i + 1)) * Multiplicative.toAdd u (i + 1) = 0
      have hi1 : i + 1 ≠ k := fun h => hi (by linear_combination h)
      rw [hu (i + 1) hi1, mul_zero]
    · intro hw
      refine ⟨(f26Action ⟨0, 1, 0⟩)⁻¹ w, ?_, by simp⟩
      intro i hi
      have hinv_eq : ((⟨0, 1, 0⟩ : ExtraSpecialT)⁻¹) = ⟨0, 2, 0⟩ := by decide
      have hact : Multiplicative.toAdd ((f26Action ⟨0, 1, 0⟩)⁻¹ w) i =
          f4OmegaPow (0 - 0 * (i + 2)) * Multiplicative.toAdd w (i + 2) := by
        rw [← map_inv, hinv_eq]; rfl
      rw [hact]
      have hi2 : i + 2 ≠ k - 1 := by
        intro h
        apply hi
        have h3 : (2 : ZMod 3) + 1 = 0 := by decide
        calc i = (i + 2) + 1 := by linear_combination -h3
          _ = (k - 1) + 1 := by rw [h]
          _ = k := by ring
      rw [hw (i + 2) hi2, mul_zero]
  refine ⟨plane 0, plane 1, plane 2, hcard 0, hcard 1, hcard 2, hsup, ?_, ?_, ?_⟩
  · have h0 : (0 : ZMod 3) - 1 = 2 := by decide
    rw [← h0]; exact hshift 0
  · have h2 : (2 : ZMod 3) - 1 = 1 := by decide
    rw [← h2]; exact hshift 2
  · have h1 : (1 : ZMod 3) - 1 = 0 := by decide
    rw [← h1]; exact hshift 1

/-! ### Part 6: Target 05 Main Theorem -/

/-- Target 05 (Theorem 5.1, §§5.1–5.3): Perfect alternating pairing forces a finite group with
no nontrivial `H`-invariant isotropic subgroup to be abelian with elementary primary parts;
absence of faithful simple characteristic-3 symplectic modules for small `{2, 3}`-groups with
elementary abelian Sylow `2`-subgroups (`X_3 = 0`); plane-rank bound `r ≤ (|P| - 1) / 2` for
elementary abelian `3`-groups acting on symplectic `𝔽₂`-spaces; exact `3`-parts `3, 9, 81` of
`|Sp_{2r}(2)|` for `r = 1, 2, 3`; and transitive permutation of `3` orthogonal binary planes by
`ExtraSpecialT` on `𝔽₄³`. -/
theorem t05_primitive_symplectic_planes_and_theorem_5_1 :
    (∀ (X H : Type) [Group X] [Fintype X] [Group H]
      (φ : H →* MulAut X) (e : X → X → ℂˣ),
      (∀ x y z, e (x * y) z = e x z * e y z) →
      (∀ x y z, e x (y * z) = e x y * e x z) →
      (∀ x, e x x = 1) →
      (∀ x, (∀ y, e x y = 1) → x = 1) →
      (∀ h x y, e (φ h x) (φ h y) = e x y) →
      (∀ K : Subgroup X, (∀ h, K.map (φ h).toMonoidHom = K) →
        (∀ x ∈ K, ∀ y ∈ K, e x y = 1) → K = ⊥) →
      (∀ x y : X, x * y = y * x) ∧
      (∀ (p : ℕ), p.Prime → ∀ x : X, x ^ (p ^ 2) = 1 → x ^ p = 1)) ∧
    (∀ (H : Type) [Group H] [Fintype H],
      Group.IsSolvable H →
      IsSmallGroup H →
      (∀ (P : Sylow 2 H) (x : P), (x : H) ^ 2 = 1) →
      IsEmpty (FaithfulSimpleSymplecticMod 3 H)) ∧
    (∀ (P : Type) [CommGroup P] [Fintype P] (r : ℕ)
      (χ : Fin r → (P →* ℂˣ)),
      (∀ x : P, x ^ 3 = 1) →
      (∀ i : Fin r, ∃ x : P, χ i x ≠ 1) →
      (∀ i j : Fin r, i ≠ j → χ i ≠ χ j ∧ (fun x => (χ i x)⁻¹) ≠ χ j) →
      2 * r + 1 ≤ Nat.card P) ∧
    (Nat.factorization (2 ^ 1 * (4 ^ 1 - 1)) 3 = 1 ∧
      Nat.factorization (2 ^ 4 * (4 ^ 1 - 1) * (4 ^ 2 - 1)) 3 = 2 ∧
      Nat.factorization (2 ^ 9 * (4 ^ 1 - 1) * (4 ^ 2 - 1) * (4 ^ 3 - 1)) 3 = 4) ∧
    (∃ (P₀ P₁ P₂ : Subgroup (Multiplicative (ZMod 3 → F4))),
      Nat.card P₀ = 4 ∧ Nat.card P₁ = 4 ∧ Nat.card P₂ = 4 ∧
      P₀ ⊔ P₁ ⊔ P₂ = ⊤ ∧
      P₀.map (f26Action ⟨0, 1, 0⟩).toMonoidHom = P₂ ∧
      P₂.map (f26Action ⟨0, 1, 0⟩).toMonoidHom = P₁ ∧
      P₁.map (f26Action ⟨0, 1, 0⟩).toMonoidHom = P₀) :=
  ⟨perfect_alternating_abelian_elem,
    faithful_simple_symplectic_mod3_empty,
    plane_rank_bound,
    sp2r_three_parts,
    f26_three_planes_transitive⟩

end ArtinHolomorphy
