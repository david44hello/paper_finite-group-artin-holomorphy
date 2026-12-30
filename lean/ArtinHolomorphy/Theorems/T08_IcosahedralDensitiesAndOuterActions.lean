-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ArtinHolomorphy.Core.Basic
import Mathlib.Tactic

@[expose] public section

namespace ArtinHolomorphy

open scoped BigOperators Matrix

private lemma coupling_diag_lower_bound (S : Finset (Fin 5)) (P : Fin 5 → Fin 5 → ℝ)
    (hP : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, ∑ j : Fin 5, P i j = (a5ClassSizes i : ℝ) / 60)
    (hcol : ∀ j, ∑ i : Fin 5, P i j = (a5ClassSizes j : ℝ) / 60)
    (hsupp : ∀ i j, i ≠ j → P i j ≠ 0 → i ∈ S ∧ j ∈ S)
    (b : ℝ) (hb : ∃ i₀ ∈ S, (a5ClassSizes i₀ : ℝ) = b) :
    1 - min (∑ i ∈ S, (a5ClassSizes i : ℝ)) (2 * ((∑ i ∈ S, (a5ClassSizes i : ℝ)) - b)) / 60 ≤
      ∑ i : Fin 5, P i i := by
  set m : ℝ := ∑ i ∈ S, (a5ClassSizes i : ℝ)
  have htot : ∑ i : Fin 5, ∑ j : Fin 5, P i j = 1 := by
    simp only [hrow]
    simp [Fin.sum_univ_five, a5ClassSizes]
    norm_num
  have hdiag_split : ∑ i : Fin 5, ∑ j : Fin 5, P i j =
      (∑ i : Fin 5, P i i) + ∑ i : Fin 5, ∑ j : Fin 5, if i = j then 0 else P i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit : ∑ j : Fin 5, P i j =
        (∑ j : Fin 5, if i = j then P i j else 0) +
        (∑ j : Fin 5, if i = j then 0 else P i j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j <;> simp [hij]
    rw [hsplit]
    have hsingle : ∑ j : Fin 5, (if i = j then P i j else 0) = P i i := by
      simp
    rw [hsingle]
  set off : ℝ := ∑ i : Fin 5, ∑ j : Fin 5, if i = j then 0 else P i j
  have hoff_eq : off = 1 - ∑ i : Fin 5, P i i := by linarith
  have hrow_le : ∀ i : Fin 5, (∑ j : Fin 5, if i = j then 0 else P i j) ≤
      if i ∈ S then (a5ClassSizes i : ℝ) / 60 else 0 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, ← hrow i]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hij : i = j
      · simp [hij]; exact hP j j
      · simp [hij]
    · simp only [hi, ↓reduceIte]
      have hz : ∀ j : Fin 5, (if i = j then 0 else P i j) = 0 := by
        intro j
        by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ↓reduceIte]
          by_contra hne
          exact hi (hsupp i j hij hne).1
      simp [hz]
  have hoff_le_m : off ≤ m / 60 := by
    calc off ≤ ∑ i : Fin 5, (if i ∈ S then (a5ClassSizes i : ℝ) / 60 else 0) :=
          Finset.sum_le_sum fun i _ => hrow_le i
      _ = ∑ i ∈ S, (a5ClassSizes i : ℝ) / 60 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = m / 60 := by rw [← Finset.sum_div]
  have hoff_le_2mb : off ≤ 2 * (m - b) / 60 := by
    rcases hb with ⟨i₀, hi₀S, hbi₀⟩
    have hoff_split : off =
        (∑ j : Fin 5, if i₀ = j then 0 else P i₀ j) +
        ∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin 5, if i = j then 0 else P i j := by
      change ∑ i : Fin 5, (∑ j : Fin 5, if i = j then 0 else P i j) = _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have h1 : (∑ j : Fin 5, if i₀ = j then 0 else P i₀ j) ≤ (m - b) / 60 := by
      have hterm : ∀ j : Fin 5, (if i₀ = j then 0 else P i₀ j) ≤
          if j ∈ S.erase i₀ then (a5ClassSizes j : ℝ) / 60 else 0 := by
        intro j
        by_cases hij : i₀ = j
        · subst hij
          simp
        · by_cases hjS : j ∈ S
          · have hj : j ∈ S.erase i₀ := Finset.mem_erase.mpr ⟨Ne.symm hij, hjS⟩
            simp only [hij, hj, ↓reduceIte, ← hcol j]
            exact Finset.single_le_sum (fun i _ => hP i j) (Finset.mem_univ i₀)
          · have hj : j ∉ S.erase i₀ := fun h => hjS (Finset.mem_of_mem_erase h)
            simp only [hij, hj, ↓reduceIte]
            by_contra hgt
            push Not at hgt
            exact hjS (hsupp i₀ j hij (ne_of_gt hgt)).2
      calc (∑ j : Fin 5, if i₀ = j then 0 else P i₀ j)
          ≤ ∑ j : Fin 5, if j ∈ S.erase i₀ then (a5ClassSizes j : ℝ) / 60 else 0 :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = ∑ j ∈ S.erase i₀, (a5ClassSizes j : ℝ) / 60 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = (∑ j ∈ S.erase i₀, (a5ClassSizes j : ℝ)) / 60 := by rw [← Finset.sum_div]
        _ = (m - b) / 60 := by
            have hsum_er : (a5ClassSizes i₀ : ℝ) + ∑ j ∈ S.erase i₀, (a5ClassSizes j : ℝ) = m :=
              Finset.add_sum_erase S (fun j => (a5ClassSizes j : ℝ)) hi₀S
            linarith [hbi₀, hsum_er]
    have h2 : (∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin 5, if i = j then 0 else P i j) ≤
        (m - b) / 60 := by
      calc (∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin 5, if i = j then 0 else P i j)
          ≤ ∑ i ∈ Finset.univ.erase i₀, if i ∈ S then (a5ClassSizes i : ℝ) / 60 else 0 :=
            Finset.sum_le_sum fun i _ => hrow_le i
        _ = ∑ i ∈ (Finset.univ.erase i₀).filter (· ∈ S), (a5ClassSizes i : ℝ) / 60 := by
            rw [Finset.sum_filter]
        _ = ∑ i ∈ S.erase i₀, (a5ClassSizes i : ℝ) / 60 := by
            congr 1
            ext i
            simp [and_comm]
        _ = (∑ i ∈ S.erase i₀, (a5ClassSizes i : ℝ)) / 60 := by rw [← Finset.sum_div]
        _ = (m - b) / 60 := by
            have hsum_er : (a5ClassSizes i₀ : ℝ) + ∑ j ∈ S.erase i₀, (a5ClassSizes j : ℝ) = m :=
              Finset.add_sum_erase S (fun j => (a5ClassSizes j : ℝ)) hi₀S
            linarith [hbi₀, hsum_er]
    linarith
  have hmin : off ≤ min m (2 * (m - b)) / 60 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 60), le_min_iff]
    constructor <;> linarith
  linarith

private lemma order_floor_bound (u : Fin 3 → ℤ) (f : Fin 3 → ℕ)
    (hsum : ∑ j : Fin 3, u j = 0)
    (heven : ∀ j : Fin 3, Even (u j))
    (hge : ∀ j : Fin 3, -(f j : ℤ) ≤ u j) :
    ∑ j : Fin 3, |u j| ≤ 4 * ∑ j : Fin 3, ((f j / 2 : ℕ) : ℤ) := by
  simp only [Fin.sum_univ_three] at hsum ⊢
  rcases heven 0 with ⟨k0, hk0⟩
  rcases heven 1 with ⟨k1, hk1⟩
  rcases heven 2 with ⟨k2, hk2⟩
  have h0 := hge 0
  have h1 := hge 1
  have h2 := hge 2
  rw [hk0] at h0 hsum ⊢
  rw [hk1] at h1 hsum ⊢
  rw [hk2] at h2 hsum ⊢
  have hf0 : -k0 ≤ ((f 0 / 2 : ℕ) : ℤ) := by omega
  have hf1 : -k1 ≤ ((f 1 / 2 : ℕ) : ℤ) := by omega
  have hf2 : -k2 ≤ ((f 2 / 2 : ℕ) : ℤ) := by omega
  have ha0 : |k0 + k0| = 2 * |k0| := by
    rw [show k0 + k0 = 2 * k0 by ring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
  have ha1 : |k1 + k1| = 2 * |k1| := by
    rw [show k1 + k1 = 2 * k1 by ring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
  have ha2 : |k2 + k2| = 2 * |k2| := by
    rw [show k2 + k2 = 2 * k2 by ring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
  rw [ha0, ha1, ha2]
  have hk_sum : k0 + k1 + k2 = 0 := by omega
  have hneg : |k0| + |k1| + |k2| ≤ 2 * (max (-k0) 0 + max (-k1) 0 + max (-k2) 0) := by
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> omega
  have hm0 : max (-k0) 0 ≤ ((f 0 / 2 : ℕ) : ℤ) := max_le hf0 (Int.natCast_nonneg _)
  have hm1 : max (-k1) 0 ≤ ((f 1 / 2 : ℕ) : ℤ) := max_le hf1 (Int.natCast_nonneg _)
  have hm2 : max (-k2) 0 ≤ ((f 2 / 2 : ℕ) : ℤ) := max_le hf2 (Int.natCast_nonneg _)
  linarith

/-- Target 08 (Theorem B(3), §§8.2, 8.3, 8.6): Exact odd `q`-group descent density table
(`29/30` and `44/45` at `q = 3`; `7/12`, `2/3`, and `3/5` at `q = 5`/`C_{25}`; `1` for `q ≥ 7`;
`29/30` projective at `q = 2`) from the optimal-transport coupling bound `min(m, 2(m - b)) / 60`;
exact nonnegativity tables for the `S_5` outer actions (`W` in dim `5` and Asai `𝒜 / L(Ω ⊗ ε)`
in dim `16`); and the §8.6 cubic icosahedral error identity Eq. (8.3), `Sym⁵` unit norm, and
order-floor inequality `∑ |u_j| ≤ 4 ∑ ⌊f_j / 2⌋`. -/
theorem t08_icosahedral_q_group_densities_outer_s5_and_cubic_cost :
    (∀ (S : Finset (Fin 5)) (P : Fin 5 → Fin 5 → ℝ),
      (∀ i j, 0 ≤ P i j) →
      (∀ i, ∑ j : Fin 5, P i j = (a5ClassSizes i : ℝ) / 60) →
      (∀ j, ∑ i : Fin 5, P i j = (a5ClassSizes j : ℝ) / 60) →
      (∀ i j, i ≠ j → P i j ≠ 0 → i ∈ S ∧ j ∈ S) →
      let m : ℝ := ∑ i ∈ S, (a5ClassSizes i : ℝ)
      ∀ b : ℝ, (∃ i₀ ∈ S, (a5ClassSizes i₀ : ℝ) = b) →
        1 - min m (2 * (m - b)) / 60 ≤ ∑ i : Fin 5, P i i) ∧
    ((1 : ℚ) - min 21 (2 * (21 - 20)) / 60 = 29 / 30 ∧
      (1 : ℚ) - (2 / 3) * (1 / 30) = 44 / 45 ∧
      (1 : ℚ) - min 25 (2 * (25 - 12)) / 60 = 7 / 12 ∧
      (1 : ℚ) - (4 / 5) * (5 / 12) = 2 / 3 ∧
      (1 : ℚ) - (24 / 25) * (25 / 60) = 3 / 5 ∧
      (1 : ℚ) - min 1 (2 * (1 - 1)) / 60 = 1 ∧
      (1 : ℚ) - min 16 (2 * (16 - 15)) / 60 = 29 / 30) ∧
    ((∀ a : ℤ, (a = 5 ∨ a = 1 ∨ a = -3) → 0 ≤ a * (a - 1) - 1 * (1 - 1) ∧
        (a * (a - 1) - 1 * (1 - 1) = 0 ↔ a = 1)) ∧
      (∀ a : ℤ, (a = 3 ∨ a = -1) → 0 ≤ a * (a - 1) - (-1) * (-1 - 1) ∧
        (a * (a - 1) - (-1) * (-1 - 1) = 0 ↔ a = -1)) ∧
      (∀ a : ℤ, (a = 3 ∨ a = 1 ∨ a = -1) → 0 ≤ a * (a - 1) - 1 * (1 - 1) ∧
        (a * (a - 1) - 1 * (1 - 1) = 0 ↔ a = 1)) ∧
      (4 - 2 * (-2) = (8 : ℤ) ∧ 4 - 2 * 2 = (0 : ℤ) ∧
        1 - (-(1)) = (2 : ℤ) ∧ 1 - (-(-1)) = (0 : ℤ))) ∧
    (((36 : ℚ) + 24) / 60 = 1 ∧
      ∀ (u : Fin 3 → ℤ) (f : Fin 3 → ℕ),
        ∑ j : Fin 3, u j = 0 →
        (∀ j : Fin 3, Even (u j)) →
        (∀ j : Fin 3, -(f j : ℤ) ≤ u j) →
        ∑ j : Fin 3, |u j| ≤ 4 * ∑ j : Fin 3, ((f j / 2 : ℕ) : ℤ)) := by
  refine ⟨coupling_diag_lower_bound, ?_, ?_, ?_⟩
  · norm_num
  · refine ⟨?_, ?_, ?_, by norm_num⟩
    · intro a ha; rcases ha with rfl | rfl | rfl <;> omega
    · intro a ha; rcases ha with rfl | rfl <;> omega
    · intro a ha; rcases ha with rfl | rfl | rfl <;> omega
  · exact ⟨by norm_num, order_floor_bound⟩

end ArtinHolomorphy
