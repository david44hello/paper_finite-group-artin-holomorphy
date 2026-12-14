-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ArtinHolomorphy.Core.Basic
import Mathlib.Tactic

@[expose] public section

namespace ArtinHolomorphy

open scoped BigOperators Matrix

private lemma matC4_free_action :
    matC4 ^ 4 = 1 ∧ matC4 ^ 2 ≠ 1 ∧
      ∀ (v : Fin 2 → ZMod 3), v ≠ 0 → ∀ (k : Fin 4), k.val ≠ 0 → (matC4 ^ k.val).mulVec v ≠ v := by
  refine ⟨by decide, by decide, ?_⟩
  intro v hv k hk hfix
  have hzero : (matC4 ^ k.val - 1).mulVec v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hfix, sub_self]
  have hinv : ∃ N : Matrix (Fin 2) (Fin 2) (ZMod 3), N * (matC4 ^ k.val - 1) = 1 := by
    fin_cases k
    · exact absurd rfl hk
    · exact ⟨![![1, 2], ![1, 1]], by decide⟩
    · exact ⟨![![1, 0], ![0, 1]], by decide⟩
    · exact ⟨![![1, 1], ![2, 1]], by decide⟩
  rcases hinv with ⟨N, hN⟩
  apply hv
  calc v = (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)).mulVec v := (Matrix.one_mulVec v).symm
    _ = (N * (matC4 ^ k.val - 1)).mulVec v := by rw [hN]
    _ = N.mulVec ((matC4 ^ k.val - 1).mulVec v) := by rw [Matrix.mulVec_mulVec]
    _ = 0 := by rw [hzero, Matrix.mulVec_zero]

private lemma matC9_poly : matC9 ^ 6 + matC9 ^ 3 + 1 = 0 := by decide

private lemma matC9_pow9 : matC9 ^ 9 = 1 := by decide

private lemma matC9_pow3_ne : matC9 ^ 3 ≠ 1 := by decide

private lemma matC9_free_action :
    matC9 ^ 9 = 1 ∧ matC9 ^ 3 ≠ 1 ∧
      ∀ (v : Fin 6 → ZMod 2), v ≠ 0 → ∀ (k : Fin 9), k.val ≠ 0 → (matC9 ^ k.val).mulVec v ≠ v := by
  refine ⟨matC9_pow9, matC9_pow3_ne, ?_⟩
  intro v hv k hk hfix
  have hzero : (matC9 ^ k.val + 1).mulVec v = 0 := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, hfix]
    funext i
    change v i + v i = 0
    have := CharTwo.add_self_eq_zero (v i)
    exact this
  have hadd_self : ∀ M : Matrix (Fin 6) (Fin 6) (ZMod 2), M + M = 0 := by
    intro M
    ext i j
    change M i j + M i j = 0
    exact CharTwo.add_self_eq_zero (M i j)
  have hpoly : matC9 ^ 6 + matC9 ^ 3 = 1 := by
    have h := matC9_poly
    have h1 : (matC9 ^ 6 + matC9 ^ 3 + 1) + 1 = 0 + 1 := congrArg (· + 1) h
    rw [add_assoc, hadd_self, add_zero, zero_add] at h1
    exact h1
  have hcube_inv : ∀ (B : Matrix (Fin 6) (Fin 6) (ZMod 2)),
      B ^ 6 + B ^ 3 = 1 → (B ^ 5 + B ^ 4 + B ^ 3) * (B + 1) = 1 := by
    intro B hB
    calc (B ^ 5 + B ^ 4 + B ^ 3) * (B + 1)
        = (B ^ 6 + B ^ 5) + (B ^ 5 + B ^ 4) + (B ^ 4 + B ^ 3) := by
            simp only [add_mul, mul_add, mul_one, ← pow_succ]
            abel
      _ = B ^ 6 + (B ^ 5 + B ^ 5) + (B ^ 4 + B ^ 4) + B ^ 3 := by abel
      _ = B ^ 6 + B ^ 3 := by rw [hadd_self, hadd_self, add_zero, add_zero]
      _ = 1 := hB
  have hB3 : ∀ B : Matrix (Fin 6) (Fin 6) (ZMod 2),
      B ^ 3 = matC9 ^ 3 ∨ B ^ 3 = matC9 ^ 6 → B ^ 6 + B ^ 3 = 1 := by
    intro B hB
    rcases hB with h | h
    · have h6 : B ^ 6 = matC9 ^ 6 := by
        calc B ^ 6 = (B ^ 3) ^ 2 := by rw [← pow_mul]
          _ = (matC9 ^ 3) ^ 2 := by rw [h]
          _ = matC9 ^ 6 := by rw [← pow_mul]
      rw [h6, h, hpoly]
    · have h6 : B ^ 6 = matC9 ^ 3 := by
        calc B ^ 6 = (B ^ 3) ^ 2 := by rw [← pow_mul]
          _ = (matC9 ^ 6) ^ 2 := by rw [h]
          _ = matC9 ^ 12 := by rw [← pow_mul]
          _ = matC9 ^ 9 * matC9 ^ 3 := by rw [← pow_add]
          _ = matC9 ^ 3 := by rw [matC9_pow9, one_mul]
      rw [h6, h, add_comm, hpoly]
  have hinv : ∃ N : Matrix (Fin 6) (Fin 6) (ZMod 2), N * (matC9 ^ k.val + 1) = 1 := by
    fin_cases k
    · exact absurd rfl hk
    · exact ⟨_, hcube_inv _ (hB3 _ (Or.inl (by rw [pow_one])))⟩
    · refine ⟨_, hcube_inv _ (hB3 _ (Or.inr ?_))⟩
      change (matC9 ^ 2) ^ 3 = matC9 ^ 6
      rw [← pow_mul]
    · refine ⟨matC9 ^ 3, ?_⟩
      change matC9 ^ 3 * (matC9 ^ 3 + 1) = 1
      rw [mul_add, mul_one, ← pow_add, hpoly]
    · refine ⟨_, hcube_inv _ (hB3 _ (Or.inl ?_))⟩
      change (matC9 ^ 4) ^ 3 = matC9 ^ 3
      calc (matC9 ^ 4) ^ 3 = matC9 ^ 12 := by rw [← pow_mul]
        _ = matC9 ^ 9 * matC9 ^ 3 := by rw [← pow_add]
        _ = matC9 ^ 3 := by rw [matC9_pow9, one_mul]
    · refine ⟨_, hcube_inv _ (hB3 _ (Or.inr ?_))⟩
      change (matC9 ^ 5) ^ 3 = matC9 ^ 6
      calc (matC9 ^ 5) ^ 3 = matC9 ^ 15 := by rw [← pow_mul]
        _ = matC9 ^ 9 * matC9 ^ 6 := by rw [← pow_add]
        _ = matC9 ^ 6 := by rw [matC9_pow9, one_mul]
    · refine ⟨matC9 ^ 6, ?_⟩
      change matC9 ^ 6 * (matC9 ^ 6 + 1) = 1
      rw [mul_add, mul_one, ← pow_add]
      calc matC9 ^ 12 + matC9 ^ 6 = matC9 ^ 9 * matC9 ^ 3 + matC9 ^ 6 := by rw [← pow_add]
        _ = matC9 ^ 3 + matC9 ^ 6 := by rw [matC9_pow9, one_mul]
        _ = 1 := by rw [add_comm, hpoly]
    · refine ⟨_, hcube_inv _ (hB3 _ (Or.inl ?_))⟩
      change (matC9 ^ 7) ^ 3 = matC9 ^ 3
      calc (matC9 ^ 7) ^ 3 = matC9 ^ 21 := by rw [← pow_mul]
        _ = matC9 ^ 9 * matC9 ^ 9 * matC9 ^ 3 := by rw [← pow_add, ← pow_add]
        _ = matC9 ^ 3 := by rw [matC9_pow9, one_mul, one_mul]
    · refine ⟨_, hcube_inv _ (hB3 _ (Or.inr ?_))⟩
      change (matC9 ^ 8) ^ 3 = matC9 ^ 6
      calc (matC9 ^ 8) ^ 3 = matC9 ^ 24 := by rw [← pow_mul]
        _ = matC9 ^ 9 * matC9 ^ 9 * matC9 ^ 6 := by rw [← pow_add, ← pow_add]
        _ = matC9 ^ 6 := by rw [matC9_pow9, one_mul, one_mul]
  rcases hinv with ⟨N, hN⟩
  apply hv
  calc v = (1 : Matrix (Fin 6) (Fin 6) (ZMod 2)).mulVec v := (Matrix.one_mulVec v).symm
    _ = (N * (matC9 ^ k.val + 1)).mulVec v := by rw [hN]
    _ = N.mulVec ((matC9 ^ k.val + 1).mulVec v) := by rw [Matrix.mulVec_mulVec]
    _ = 0 := by rw [hzero, Matrix.mulVec_zero]

private lemma c4_endomorphism_multiplicities (c₁ c₂ c₃ : ZMod 4) :
    let mult : ZMod 4 → ℕ := fun r =>
      (Finset.univ.filter (fun p : Fin 3 × Fin 3 =>
        (![c₁, c₂, c₃] p.1) - (![c₁, c₂, c₃] p.2) = r)).card
    (c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ → mult 0 = 3 ∧ mult 1 = 2 ∧ mult 2 = 2 ∧ mult 3 = 2) ∧
    (c₁ = c₂ ∧ c₃ - c₁ = 1 ∨ c₁ = c₂ ∧ c₃ - c₁ = 3 →
      mult 0 = 5 ∧ mult 1 = 2 ∧ mult 2 = 0 ∧ mult 3 = 2) := by
  dsimp only
  simp only [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hZ4 : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
    intro x
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  rcases hZ4 c₁ with rfl | rfl | rfl | rfl <;>
  rcases hZ4 c₂ with rfl | rfl | rfl | rfl <;>
  rcases hZ4 c₃ with rfl | rfl | rfl | rfl <;>
  decide

private lemma principal_unit_isUnit {p a : ℕ} [Fact p.Prime] [NeZero (p ^ a)] (ha : 2 ≤ a)
    (x : ZMod (p ^ a)) :
    IsUnit (1 + (p ^ (a - 1) : ZMod (p ^ a)) * x) := by
  have hsq : ((p ^ (a - 1) : ZMod (p ^ a)) * x) * ((p ^ (a - 1) : ZMod (p ^ a)) * x) = 0 := by
    have hpow : (p ^ (a - 1) : ZMod (p ^ a)) * (p ^ (a - 1) : ZMod (p ^ a)) = 0 := by
      rw [← pow_add, ← Nat.cast_pow]
      have hdvd : p ^ a ∣ p ^ (a - 1 + (a - 1)) := Nat.pow_dvd_pow p (by omega)
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    calc ((p ^ (a - 1) : ZMod (p ^ a)) * x) * ((p ^ (a - 1) : ZMod (p ^ a)) * x)
        = ((p ^ (a - 1) : ZMod (p ^ a)) * (p ^ (a - 1) : ZMod (p ^ a))) * (x * x) := by ring
      _ = 0 := by rw [hpow, zero_mul]
  refine ⟨⟨1 + (p ^ (a - 1) : ZMod (p ^ a)) * x, 1 - (p ^ (a - 1) : ZMod (p ^ a)) * x, ?_, ?_⟩, rfl⟩
  · calc (1 + (p ^ (a - 1) : ZMod (p ^ a)) * x) * (1 - (p ^ (a - 1) : ZMod (p ^ a)) * x)
        = 1 - ((p ^ (a - 1) : ZMod (p ^ a)) * x) * ((p ^ (a - 1) : ZMod (p ^ a)) * x) := by ring
      _ = 1 := by rw [hsq, sub_zero]
  · calc (1 - (p ^ (a - 1) : ZMod (p ^ a)) * x) * (1 + (p ^ (a - 1) : ZMod (p ^ a)) * x)
        = 1 - ((p ^ (a - 1) : ZMod (p ^ a)) * x) * ((p ^ (a - 1) : ZMod (p ^ a)) * x) := by ring
      _ = 1 := by rw [hsq, sub_zero]

private lemma principal_unit_val_mod {p a : ℕ} [Fact p.Prime] [NeZero (p ^ a)] (ha : 2 ≤ a)
    (x : ZMod (p ^ a)) :
    ((1 + (p ^ (a - 1) : ZMod (p ^ a)) * x : ZMod (p ^ a)).val) % p = 1 := by
  have hp : p.Prime := Fact.out
  have hcast : ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p)
      (1 + (p ^ (a - 1) : ZMod (p ^ a)) * x) = 1 := by
    rw [map_add, map_one, map_mul]
    have hp0 : ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p)
        (p ^ (a - 1) : ZMod (p ^ a)) = 0 := by
      rw [map_pow, map_natCast, ZMod.natCast_self, zero_pow (by omega)]
    rw [hp0, zero_mul, add_zero]
  have hval : ((1 + (p ^ (a - 1) : ZMod (p ^ a)) * x : ZMod (p ^ a)).val : ZMod p) = 1 := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val] at hcast
    exact hcast
  have hmod : ((1 + (p ^ (a - 1) : ZMod (p ^ a)) * x : ZMod (p ^ a)).val : ZMod p).val =
      (1 : ZMod p).val := congrArg ZMod.val hval
  rw [ZMod.val_natCast, ZMod.val_one] at hmod
  exact hmod

private lemma principal_unit_mul {p a : ℕ} [Fact p.Prime] [NeZero (p ^ a)] (ha : 2 ≤ a)
    (x y : ZMod (p ^ a)) :
    (principal_unit_isUnit ha x).unit * (principal_unit_isUnit ha y).unit =
      (principal_unit_isUnit ha (x + y)).unit := by
  apply Units.ext
  simp only [Units.val_mul, IsUnit.unit_spec]
  have hpow : (p ^ (a - 1) : ZMod (p ^ a)) * (p ^ (a - 1) : ZMod (p ^ a)) = 0 := by
    rw [← pow_add, ← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow p (by omega))
  calc (1 + (p ^ (a - 1) : ZMod (p ^ a)) * x) * (1 + (p ^ (a - 1) : ZMod (p ^ a)) * y)
      = 1 + (p ^ (a - 1) : ZMod (p ^ a)) * (x + y) +
        ((p ^ (a - 1) : ZMod (p ^ a)) * (p ^ (a - 1) : ZMod (p ^ a))) * (x * y) := by ring
    _ = 1 + (p ^ (a - 1) : ZMod (p ^ a)) * (x + y) := by rw [hpow, zero_mul, add_zero]

private lemma sum_hom_eq_zero_of_ne_one {G : Type*} [Group G] [Fintype G]
    (χ : G →* ℂˣ) (hχ : ∃ g : G, (χ g : ℂ) ≠ 1) :
    ∑ x : G, (χ x : ℂ) = 0 := by
  rcases hχ with ⟨g, hg⟩
  have hmul : (χ g : ℂ) * ∑ x : G, (χ x : ℂ) = ∑ x : G, (χ x : ℂ) := by
    rw [Finset.mul_sum]
    calc ∑ x : G, (χ g : ℂ) * (χ x : ℂ)
        = ∑ x : G, (χ (g * x) : ℂ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [map_mul, Units.val_mul]
      _ = ∑ x : G, (χ x : ℂ) :=
            Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  have hsub : ((χ g : ℂ) - 1) * ∑ x : G, (χ x : ℂ) = 0 := by linear_combination hmul
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hg)

private lemma xi_eq_of_val_mod_eq {p a : ℕ} [Fact p.Prime] [NeZero (p ^ a)] (ha : 2 ≤ a)
    (ξ : (ZMod (p ^ a))ˣ →* ℂˣ)
    (hξ : ∀ u : (ZMod (p ^ a))ˣ, ((u : ZMod (p ^ a)).val % p = 1) → ξ u = 1)
    (u u₀ : (ZMod (p ^ a))ˣ)
    (hmod : (u : ZMod (p ^ a)).val % p = (u₀ : ZMod (p ^ a)).val % p) :
    ξ u = ξ u₀ := by
  have hp : p.Prime := Fact.out
  let f : ZMod (p ^ a) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p)
  have hfeq : f (u : ZMod (p ^ a)) = f (u₀ : ZMod (p ^ a)) := by
    have hu : f (u : ZMod (p ^ a)) = (((u : ZMod (p ^ a)).val % p : ℕ) : ZMod p) := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ← ZMod.natCast_mod]
    have hu₀ : f (u₀ : ZMod (p ^ a)) = (((u₀ : ZMod (p ^ a)).val % p : ℕ) : ZMod p) := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ← ZMod.natCast_mod]
    rw [hu, hu₀, hmod]
  have hf1 : f ((u * u₀⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)) = 1 := by
    rw [Units.val_mul, map_mul, hfeq, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      map_one]
  have hmod1 : (((u * u₀⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)).val) % p = 1 := by
    have h1 := congrArg ZMod.val hf1
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast, ZMod.val_one] at h1
    exact h1
  have hq : ξ (u * u₀⁻¹) = 1 := hξ (u * u₀⁻¹) hmod1
  rw [map_mul, map_inv, mul_inv_eq_one] at hq
  exact hq

private lemma tate_gauss_sum_tame_mult (p a : ℕ) [Fact p.Prime] [NeZero (p ^ a)] (ha : 2 ≤ a)
    (μ ξ : (ZMod (p ^ a))ˣ →* ℂˣ) (ψ : Multiplicative (ZMod (p ^ a)) →* ℂˣ)
    (hξ : ∀ u : (ZMod (p ^ a))ˣ, ((u : ZMod (p ^ a)).val % p = 1) → ξ u = 1)
    (huniq : ∃ u₀ : (ZMod (p ^ a))ˣ, ∀ (u : (ZMod (p ^ a))ˣ),
      (∀ x : ZMod (p ^ a),
        (∀ hx : IsUnit (1 + (p ^ (a - 1) : ZMod (p ^ a)) * x),
          (μ hx.unit : ℂ) = (ψ (Multiplicative.ofAdd ((u : ZMod (p ^ a)) * (p ^ (a - 1) : ZMod (p ^ a)) * x)) : ℂ))) →
      (u : ZMod (p ^ a)).val % p = (u₀ : ZMod (p ^ a)).val % p) :
    ∃ u₀ : (ZMod (p ^ a))ˣ,
      tateCharSum (μ * ξ) ψ = ((ξ u₀)⁻¹ : ℂ) * tateCharSum μ ψ := by
  rcases huniq with ⟨u₀, hu₀⟩
  refine ⟨u₀, ?_⟩
  let hU : ZMod (p ^ a) → (ZMod (p ^ a))ˣ := fun x => (principal_unit_isUnit ha x).unit
  have hξ_hU : ∀ x : ZMod (p ^ a), ξ (hU x) = 1 := fun x =>
    hξ (hU x) (principal_unit_val_mod ha x)
  have hshift : ∀ (ν : (ZMod (p ^ a))ˣ →* ℂˣ),
      (∀ x : ZMod (p ^ a), ν (hU x) = μ (hU x)) →
      ((p ^ a : ℕ) : ℂ) * tateCharSum ν ψ =
        ∑ u : (ZMod (p ^ a))ˣ,
          (((ν u)⁻¹ : ℂ) * (ψ (Multiplicative.ofAdd (u : ZMod (p ^ a))) : ℂ)) *
          ∑ x : ZMod (p ^ a),
            (((μ (hU x))⁻¹ : ℂ) *
              (ψ (Multiplicative.ofAdd ((u : ZMod (p ^ a)) * (p ^ (a - 1) : ZMod (p ^ a)) * x)) : ℂ)) := by
    intro ν hν
    have hcard : ((p ^ a : ℕ) : ℂ) = ∑ _x : ZMod (p ^ a), (1 : ℂ) := by
      simp [ZMod.card]
    calc ((p ^ a : ℕ) : ℂ) * tateCharSum ν ψ
        = ∑ x : ZMod (p ^ a), tateCharSum ν ψ := by
            rw [hcard, Finset.sum_mul]
            simp
      _ = ∑ x : ZMod (p ^ a), ∑ u : (ZMod (p ^ a))ˣ,
            (((ν (u * hU x))⁻¹ : ℂ) *
              (ψ (Multiplicative.ofAdd ((u * hU x : (ZMod (p ^ a))ˣ) : ZMod (p ^ a))) : ℂ)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            unfold tateCharSum
            exact (Fintype.sum_equiv (Equiv.mulRight (hU x)) _ _ (fun _ => rfl)).symm
      _ = ∑ u : (ZMod (p ^ a))ˣ, ∑ x : ZMod (p ^ a),
            (((ν u)⁻¹ : ℂ) * (ψ (Multiplicative.ofAdd (u : ZMod (p ^ a))) : ℂ)) *
            (((μ (hU x))⁻¹ : ℂ) *
              (ψ (Multiplicative.ofAdd ((u : ZMod (p ^ a)) * (p ^ (a - 1) : ZMod (p ^ a)) * x)) : ℂ)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => ?_
            have hadd : ((u * hU x : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)) =
                (u : ZMod (p ^ a)) + (u : ZMod (p ^ a)) * (p ^ (a - 1) : ZMod (p ^ a)) * x := by
              simp only [Units.val_mul, hU, IsUnit.unit_spec]
              ring
            rw [hadd, ofAdd_add, map_mul, Units.val_mul, map_mul, hν x, mul_inv, Units.val_mul]
            ring
      _ = _ := by
            refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
  have hinner_zero : ∀ u : (ZMod (p ^ a))ˣ,
      (u : ZMod (p ^ a)).val % p ≠ (u₀ : ZMod (p ^ a)).val % p →
      ∑ x : ZMod (p ^ a),
        (((μ (hU x))⁻¹ : ℂ) *
          (ψ (Multiplicative.ofAdd ((u : ZMod (p ^ a)) * (p ^ (a - 1) : ZMod (p ^ a)) * x)) : ℂ)) = 0 := by
    intro u hne
    let χ : Multiplicative (ZMod (p ^ a)) →* ℂˣ :=
      { toFun := fun mx =>
          (μ (hU (Multiplicative.toAdd mx)))⁻¹ *
            ψ (Multiplicative.ofAdd ((u : ZMod (p ^ a)) * (p ^ (a - 1) : ZMod (p ^ a)) * Multiplicative.toAdd mx))
        map_one' := by
          have h0 : hU 0 = 1 := by
            apply Units.ext
            simp [hU]
          simp [h0]
        map_mul' := fun mx my => by
          simp only [toAdd_mul]
          have hm : hU (Multiplicative.toAdd mx + Multiplicative.toAdd my) =
              hU (Multiplicative.toAdd mx) * hU (Multiplicative.toAdd my) :=
            (principal_unit_mul ha _ _).symm
          rw [hm, map_mul, mul_inv, mul_add, ofAdd_add, map_mul]
          ac_rfl }
    have hnot1 : ∃ mx : Multiplicative (ZMod (p ^ a)), (χ mx : ℂ) ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hne
      apply hu₀ u
      intro x hx
      have h1 : (χ (Multiplicative.ofAdd x) : ℂ) = 1 := hall (Multiplicative.ofAdd x)
      have hxeq : hx.unit = hU x := Units.ext (by simp [hU])
      rw [hxeq]
      simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Units.val_mul] at h1
      have hmul := congrArg (fun z : ℂ => (μ (hU x) : ℂ) * z) h1
      simp only [mul_one, ← mul_assoc] at hmul
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] at hmul
      exact hmul.symm
    have hsum0 := sum_hom_eq_zero_of_ne_one χ hnot1
    have heq : (∑ x : ZMod (p ^ a),
        (((μ (hU x))⁻¹ : ℂ) *
          (ψ (Multiplicative.ofAdd ((u : ZMod (p ^ a)) * (p ^ (a - 1) : ZMod (p ^ a)) * x)) : ℂ))) =
        ∑ mx : Multiplicative (ZMod (p ^ a)), (χ mx : ℂ) :=
      Fintype.sum_equiv Multiplicative.ofAdd _ _ (fun x => by simp [χ])
    rw [heq, hsum0]
  have hmul_eq : ((p ^ a : ℕ) : ℂ) * tateCharSum (μ * ξ) ψ =
      ((p ^ a : ℕ) : ℂ) * (((ξ u₀)⁻¹ : ℂ) * tateCharSum μ ψ) := by
    rw [hshift (μ * ξ) (fun x => by simp [hξ_hU x]),
      mul_left_comm, hshift μ (fun _ => rfl), Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hmod : (u : ZMod (p ^ a)).val % p = (u₀ : ZMod (p ^ a)).val % p
    · have hξu : ξ u = ξ u₀ := xi_eq_of_val_mod_eq ha ξ hξ u u₀ hmod
      simp only [MonoidHom.mul_apply, hξu, mul_inv, Units.val_mul]
      ring
    · rw [hinner_zero u hmod, mul_zero, mul_zero, mul_zero]
  have hpa_ne : ((p ^ a : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast NeZero.ne (p ^ a)
  exact mul_left_cancel₀ hpa_ne hmul_eq

private lemma shared_multiple_zero_pigeonhole (l : ℕ) (ordA ordP : Fin l → ℕ) (ordY : Fin l → ℤ)
    (b : ℕ) (_hl : 2 ≤ l)
    (hsum : ∑ j : Fin l, ordY j = ∑ j : Fin l, (ordA j : ℤ))
    (hP : ∀ j : Fin l, (ordP j : ℤ) = ordY j + (b : ℤ))
    (hneg : ∃ j₀ : Fin l, ordY j₀ < 0) :
    1 ≤ b ∧ ∃ j : Fin l, b < ordP j := by
  rcases hneg with ⟨j₀, hj₀⟩
  have hb1 : 1 ≤ b := by
    have h0 := hP j₀
    omega
  refine ⟨hb1, ?_⟩
  by_contra hall
  push Not at hall
  have hle : ∀ j : Fin l, ordY j ≤ 0 := by
    intro j
    have hj := hall j
    have hPj := hP j
    omega
  have hsum_neg : ∑ j : Fin l, ordY j < 0 := by
    calc ∑ j : Fin l, ordY j
        < ∑ _j : Fin l, (0 : ℤ) :=
          Finset.sum_lt_sum (fun j _ => hle j) ⟨j₀, Finset.mem_univ j₀, hj₀⟩
      _ = 0 := by simp
  have hsum_nonneg : 0 ≤ ∑ j : Fin l, (ordA j : ℤ) :=
    Finset.sum_nonneg fun j _ => Int.natCast_nonneg _
  linarith

/-- Target 12 (Theorem 11.1, §§11.1–11.3): Exact free-orbit decompositions for `𝔽₃² ⋊ C_4`
(`8 = 2 × 4`) and `𝔽₂⁶ ⋊ C_9` (`63 = 7 × 9`); exact `C_4` endomorphism multiplicity difference
`(5, 2, 0, 2) - (3, 2, 2, 2) = 2 (1 - ε)` (§11.3); exact conductor-`a ≥ 2` Tate Gauss-sum
tame-twist multiplicativity (§11.2); and the Theorem 11.1 shared-multiple-zero inequality
Eq. (11.1) plus sharpness witness for Eq. (11.2). -/
theorem t12_cyclic_stabilizers_tate_epsilon_and_shared_zeros :
    ((matC4 ^ 4 = 1 ∧ matC4 ^ 2 ≠ 1 ∧
        ∀ (v : Fin 2 → ZMod 3), v ≠ 0 → ∀ (k : Fin 4), k.val ≠ 0 → (matC4 ^ k.val).mulVec v ≠ v) ∧
      (matC9 ^ 9 = 1 ∧ matC9 ^ 3 ≠ 1 ∧
        ∀ (v : Fin 6 → ZMod 2), v ≠ 0 → ∀ (k : Fin 9), k.val ≠ 0 → (matC9 ^ k.val).mulVec v ≠ v)) ∧
    (∀ (c₁ c₂ c₃ : ZMod 4),
      let mult : ZMod 4 → ℕ := fun r =>
        (Finset.univ.filter (fun p : Fin 3 × Fin 3 =>
          (![c₁, c₂, c₃] p.1) - (![c₁, c₂, c₃] p.2) = r)).card
      (c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ → mult 0 = 3 ∧ mult 1 = 2 ∧ mult 2 = 2 ∧ mult 3 = 2) ∧
      (c₁ = c₂ ∧ c₃ - c₁ = 1 ∨ c₁ = c₂ ∧ c₃ - c₁ = 3 →
        mult 0 = 5 ∧ mult 1 = 2 ∧ mult 2 = 0 ∧ mult 3 = 2)) ∧
    (∀ (p a : ℕ) [Fact p.Prime] [NeZero (p ^ a)], 2 ≤ a →
      ∀ (μ ξ : (ZMod (p ^ a))ˣ →* ℂˣ) (ψ : Multiplicative (ZMod (p ^ a)) →* ℂˣ),
        (∀ u : (ZMod (p ^ a))ˣ, ((u : ZMod (p ^ a)).val % p = 1) → ξ u = 1) →
        (∃ u₀ : (ZMod (p ^ a))ˣ, ∀ (u : (ZMod (p ^ a))ˣ),
          (∀ x : ZMod (p ^ a),
            (∀ hx : IsUnit (1 + (p ^ (a - 1) : ZMod (p ^ a)) * x),
              (μ hx.unit : ℂ) = (ψ (Multiplicative.ofAdd ((u : ZMod (p ^ a)) * (p ^ (a - 1) : ZMod (p ^ a)) * x)) : ℂ))) →
          (u : ZMod (p ^ a)).val % p = (u₀ : ZMod (p ^ a)).val % p) →
        ∃ u₀ : (ZMod (p ^ a))ˣ,
          tateCharSum (μ * ξ) ψ = ((ξ u₀)⁻¹ : ℂ) * tateCharSum μ ψ) ∧
    (∀ (l : ℕ) (ordA ordP : Fin l → ℕ) (ordY : Fin l → ℤ) (b : ℕ),
      2 ≤ l →
      (∑ j : Fin l, ordY j = ∑ j : Fin l, (ordA j : ℤ)) →
      (∀ j : Fin l, (ordP j : ℤ) = ordY j + (b : ℤ)) →
      (∃ j₀ : Fin l, ordY j₀ < 0) →
      1 ≤ b ∧ ∃ j : Fin l, b < ordP j) ∧
    (∃ (ordA ordP : Fin 2 → ℕ) (ordY : Fin 2 → ℤ) (b : ℕ),
      b = 1 ∧ ∑ j : Fin 2, ordA j = 1 ∧
      ∑ j : Fin 2, ordY j = ∑ j : Fin 2, (ordA j : ℤ) ∧
      (∀ j : Fin 2, (ordP j : ℤ) = ordY j + (b : ℤ)) ∧
      ordY 0 < 0 ∧ ordP 0 = 0 ∧ ordP 1 = 3) := by
  refine ⟨⟨matC4_free_action, matC9_free_action⟩,
    c4_endomorphism_multiplicities,
    fun p a _ _ ha μ ξ ψ hξ huniq => tate_gauss_sum_tame_mult p a ha μ ξ ψ hξ huniq,
    shared_multiple_zero_pigeonhole,
    ⟨![1, 0], ![0, 3], ![-1, 2], 1, ?_⟩⟩
  refine ⟨rfl, by decide, by decide, ?_, by decide, rfl, rfl⟩
  intro j
  fin_cases j <;> decide

end ArtinHolomorphy
