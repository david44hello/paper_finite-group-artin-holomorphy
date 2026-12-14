-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ArtinHolomorphy.Core.Basic
import Mathlib.Tactic

@[expose] public section

namespace ArtinHolomorphy

open scoped BigOperators Matrix

private lemma odd_order_and_sq_one_eq_one {G : Type} [Group G] (χ : G →* ℂˣ) (n : ℕ)
    (hn : Odd n) (h2 : ∀ g, (χ g) ^ 2 = 1) (hn' : ∀ g, (χ g) ^ n = 1) :
    ∀ g, χ g = 1 := by
  rcases hn with ⟨k, rfl⟩
  intro g
  have h := hn' g
  rw [pow_succ, pow_mul, h2 g, one_pow, one_mul] at h
  exact h

private lemma a5_char_identities :
    ∑ i : Fin 5, a5ClassSizes i = 60 ∧
      (∑ i : Fin 5, (a5ClassSizes i : ℝ) * a5Char3 i ^ 2 = 60) ∧
      (∑ i : Fin 5, (a5ClassSizes i : ℝ) * a5Char3' i ^ 2 = 60) ∧
      (∑ i : Fin 5, (a5ClassSizes i : ℝ) * a5Char4 i ^ 2 = 60) ∧
      (∑ i : Fin 5, (a5ClassSizes i : ℝ) * a5Char5 i ^ 2 = 60) ∧
      (∑ i : Fin 5, (a5ClassSizes i : ℝ) * a5Char3 i * a5Char3' i = 0) ∧
      (∑ i : Fin 5, (a5ClassSizes i : ℝ) * a5Char4 i * a5Char5 i = 0) ∧
      (∀ i : Fin 5, a5Char3 i ^ 2 - a5Char3 i - 1 = a5Char5 i) ∧
      (∀ i : Fin 5, a5Char3' i ^ 2 - a5Char3' i - 1 = a5Char5 i) ∧
      (∀ i : Fin 5, a5Char3' i ≠ 1 →
        (a5Char3 i + 1) * (a5Char3 i - 1) / (a5Char3' i - 1) = a5Char4 i) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_five, a5ClassSizes]
  · simp only [Fin.sum_univ_five, a5ClassSizes, a5Char3, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [h5]
  · simp only [Fin.sum_univ_five, a5ClassSizes, a5Char3', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [h5]
  · simp only [Fin.sum_univ_five, a5ClassSizes, a5Char4, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  · simp only [Fin.sum_univ_five, a5ClassSizes, a5Char5, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  · simp only [Fin.sum_univ_five, a5ClassSizes, a5Char3, a5Char3', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [h5]
  · simp only [Fin.sum_univ_five, a5ClassSizes, a5Char4, a5Char5, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  · intro i
    fin_cases i <;>
      simp only [a5Char3, a5Char5, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      nlinarith [h5]
  · intro i
    fin_cases i <;>
      simp only [a5Char3', a5Char5, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      nlinarith [h5]
  · intro i hi
    have hsub : a5Char3' i - 1 ≠ 0 := sub_ne_zero.mpr hi
    rw [div_eq_iff hsub]
    fin_cases i <;>
      simp only [a5Char3, a5Char3', a5Char4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      nlinarith [h5]

private lemma eq_4_1_product_formula (a₁ a₂ b₁ b₂ d : ℂ) (hd : d ≠ 0) (ha₂ : a₂ ≠ 1)
    (hcube : (a₁ - 1) * b₁ = (a₂ - 1) * b₂) (hb₁ : b₁ ^ 2 / d = a₁ + 1) :
    b₁ * b₂ / d = (a₁ + 1) * (a₁ - 1) / (a₂ - 1) := by
  have ha₂' : a₂ - 1 ≠ 0 := sub_ne_zero.mpr ha₂
  have hb₁' : b₁ ^ 2 = (a₁ + 1) * d := (div_eq_iff hd).mp hb₁
  rw [div_eq_div_iff hd ha₂']
  linear_combination -b₁ * hcube + (a₁ - 1) * hb₁'

private lemma joint_class_recognition (x y : ℝ) (hx1 : -1 ≤ x) (hx3 : x ≤ 3)
    (_hy1 : -1 ≤ y) (_hy3 : y ≤ 3)
    (h5 : x ^ 2 - x - 1 = y ^ 2 - y - 1)
    (h3 : (x - 1) ^ 2 * (x + 1) = (y - 1) ^ 2 * (y + 1)) :
    (x = y ∨ (x + y = 1 ∧ x * y = -1)) ∧
      0 ≤ jointClassCost x y ∧
      (x = y → jointClassCost x y = 2 * (x + 1) * x ^ 2 * (3 - x)) ∧
      (jointClassCost x y = 0 ↔
        (x = 3 ∧ y = 3) ∨ (x = -1 ∧ y = -1) ∨ (x = 0 ∧ y = 0) ∨
        (x + y = 1 ∧ x * y = -1)) := by
  have hcases : x = y ∨ (x + y = 1 ∧ x * y = -1) := by
    by_cases hxy : x = y
    · exact Or.inl hxy
    · right
      have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
      have hfac1 : (x - y) * (x + y - 1) = 0 := by linear_combination h5
      have hsum : x + y = 1 := by
        have := (mul_eq_zero.mp hfac1).resolve_left hne
        linarith
      have hfac2 : (x - y) * (-(x * y + 1)) = 0 := by
        linear_combination h3 - (x - y) * (x + y) * hsum
      have hprod : x * y = -1 := by
        have := (mul_eq_zero.mp hfac2).resolve_left hne
        linarith
      exact ⟨hsum, hprod⟩
  have hdiag : x = y → jointClassCost x y = 2 * (x + 1) * x ^ 2 * (3 - x) := by
    intro hxy
    subst hxy
    unfold jointClassCost
    ring
  have hoff : x + y = 1 → x * y = -1 → jointClassCost x y = 0 := by
    intro hsum hprod
    have hq : x ^ 2 - x - 1 = 0 := by nlinarith
    unfold jointClassCost
    nlinarith
  have hnonneg : 0 ≤ jointClassCost x y := by
    rcases hcases with hxy | ⟨hsum, hprod⟩
    · rw [hdiag hxy]
      have h1 : 0 ≤ x + 1 := by linarith
      have h2 : 0 ≤ x ^ 2 := sq_nonneg x
      have h3' : 0 ≤ 3 - x := by linarith
      positivity
    · rw [hoff hsum hprod]
  have hzero : jointClassCost x y = 0 ↔
      (x = 3 ∧ y = 3) ∨ (x = -1 ∧ y = -1) ∨ (x = 0 ∧ y = 0) ∨
      (x + y = 1 ∧ x * y = -1) := by
    constructor
    · intro hz
      rcases hcases with hxy | hpair
      · rw [hdiag hxy] at hz
        have hmul : (x + 1) * x ^ 2 * (3 - x) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h12 | h3'
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · right; left; exact ⟨by linarith, by linarith⟩
          · right; right; left
            have hx0 : x = 0 := sq_eq_zero_iff.mp h2
            exact ⟨hx0, by linarith⟩
        · left; exact ⟨by linarith, by linarith⟩
      · exact Or.inr (Or.inr (Or.inr hpair))
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hsum, hprod⟩)
      · rw [hdiag rfl]; norm_num
      · rw [hdiag rfl]; norm_num
      · rw [hdiag rfl]; norm_num
      · exact hoff hsum hprod
  exact ⟨hcases, hnonneg, hdiag, hzero⟩

/-- Target 04 (Theorem B(1) algebraic core, §§4.1–4.3): Odd-rank unique descent character
rigidity, exact `A_5` character table orthogonality on `(1, 15, 20, 12, 12)`, `Sym⁴` and
`Sym³ ⊗ det⁻¹` identities (Eq. (4.1)) recovering the `4`-dimensional permutation complement,
and the exact joint-class positivity inequality of Eq. (4.2) characterizing the five ordinary
`A_5` pairs. -/
theorem t04_icosahedral_lifts_cube_alignment_and_joint_classes :
    (∀ (G : Type) [Group G] (χ : G →* ℂˣ) (n : ℕ), Odd n →
      (∀ g, (χ g) ^ 2 = 1) → (∀ g, (χ g) ^ n = 1) → ∀ g, χ g = 1) ∧
    (∑ i : Fin 5, a5ClassSizes i = 60 ∧
      (∑ i : Fin 5, (a5ClassSizes i : ℝ) * a5Char3 i ^ 2 = 60) ∧
      (∑ i : Fin 5, (a5ClassSizes i : ℝ) * a5Char3' i ^ 2 = 60) ∧
      (∑ i : Fin 5, (a5ClassSizes i : ℝ) * a5Char4 i ^ 2 = 60) ∧
      (∑ i : Fin 5, (a5ClassSizes i : ℝ) * a5Char5 i ^ 2 = 60) ∧
      (∑ i : Fin 5, (a5ClassSizes i : ℝ) * a5Char3 i * a5Char3' i = 0) ∧
      (∑ i : Fin 5, (a5ClassSizes i : ℝ) * a5Char4 i * a5Char5 i = 0) ∧
      (∀ i : Fin 5, a5Char3 i ^ 2 - a5Char3 i - 1 = a5Char5 i) ∧
      (∀ i : Fin 5, a5Char3' i ^ 2 - a5Char3' i - 1 = a5Char5 i) ∧
      (∀ i : Fin 5, a5Char3' i ≠ 1 →
        (a5Char3 i + 1) * (a5Char3 i - 1) / (a5Char3' i - 1) = a5Char4 i)) ∧
    (∀ (a₁ a₂ b₁ b₂ d : ℂ), d ≠ 0 → a₂ ≠ 1 →
      (a₁ - 1) * b₁ = (a₂ - 1) * b₂ → b₁ ^ 2 / d = a₁ + 1 →
      b₁ * b₂ / d = (a₁ + 1) * (a₁ - 1) / (a₂ - 1)) ∧
    (∀ (x y : ℝ), -1 ≤ x → x ≤ 3 → -1 ≤ y → y ≤ 3 →
      x ^ 2 - x - 1 = y ^ 2 - y - 1 →
      (x - 1) ^ 2 * (x + 1) = (y - 1) ^ 2 * (y + 1) →
      (x = y ∨ (x + y = 1 ∧ x * y = -1)) ∧
      0 ≤ jointClassCost x y ∧
      (x = y → jointClassCost x y = 2 * (x + 1) * x ^ 2 * (3 - x)) ∧
      (jointClassCost x y = 0 ↔
        (x = 3 ∧ y = 3) ∨ (x = -1 ∧ y = -1) ∨ (x = 0 ∧ y = 0) ∨
        (x + y = 1 ∧ x * y = -1))) := by
  exact ⟨fun _ _ χ n hn h2 hn' => odd_order_and_sq_one_eq_one χ n hn h2 hn',
    a5_char_identities,
    eq_4_1_product_formula,
    joint_class_recognition⟩

end ArtinHolomorphy
