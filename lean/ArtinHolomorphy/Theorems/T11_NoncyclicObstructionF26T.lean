-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ArtinHolomorphy.Core.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace ArtinHolomorphy

open scoped BigOperators

private instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private lemma f32_eq_scale_lineRep (v : Fin 2 → ZMod 3) (hv : v ≠ 0) :
    ∃ (t : ZMod 3) (j : Fin 4), t ≠ 0 ∧ v = fun i => t * f32LineReps j i := by
  have h01 : ∀ (a b : ZMod 3), (a ≠ 0 ∨ b ≠ 0) →
      ∃ (t : ZMod 3) (j : Fin 4), t ≠ 0 ∧ a = t * f32LineReps j 0 ∧ b = t * f32LineReps j 1 := by
    decide
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h; push Not at h
    apply hv; funext i; fin_cases i
    · exact h.1
    · exact h.2
  rcases h01 (v 0) (v 1) hne with ⟨t, j, ht, h0, h1⟩
  refine ⟨t, j, ht, ?_⟩
  funext i; fin_cases i
  · exact h0
  · exact h1

private lemma f32Dot_scale (a v : Fin 2 → ZMod 3) (t : ZMod 3) :
    f32Dot a (fun i => t * v i) = t * f32Dot a v := by
  unfold f32Dot; ring

private lemma zmod3_ind_eq_one_sub_sq :
    ∀ x y : ZMod 3, (if x = y then (1 : ZMod 3) else 0) = 1 - (x - y) ^ 2 := by
  decide

private lemma f32Dot_sq_sum_zero (a : Fin 2 → ZMod 3) :
    ∑ j : Fin 4, f32Dot a (f32LineReps j) ^ 2 = 0 := by
  have h : ∀ a0 a1 : ZMod 3,
      ∑ j : Fin 4, f32Dot ![a0, a1] (f32LineReps j) ^ 2 = 0 := by decide
  have ha : a = ![a 0, a 1] := by funext i; fin_cases i <;> rfl
  rw [ha]; exact h (a 0) (a 1)

private lemma f32ThreeC_mod3 {d : (Fin 2 → ZMod 3) → ZMod 3} (a : Fin 2 → ZMod 3) :
    ((f32ThreeC d a : ZMod 3)) =
      -(∑ j : Fin 4, d (f32LineReps j) ^ 2) +
        2 * f32Dot a (fun i => ∑ j : Fin 4, d (f32LineReps j) * f32LineReps j i) := by
  unfold f32ThreeC
  push_cast
  have hcard :
      ((Finset.univ.filter (fun j : Fin 4 => f32Dot a (f32LineReps j) = d (f32LineReps j))).card : ZMod 3) =
        ∑ j : Fin 4, if f32Dot a (f32LineReps j) = d (f32LineReps j) then (1 : ZMod 3) else 0 := by
    rw [Finset.sum_boole]
  rw [hcard]
  have hrew :
      ∑ j : Fin 4, (if f32Dot a (f32LineReps j) = d (f32LineReps j) then (1 : ZMod 3) else 0) =
        ∑ j : Fin 4, (1 - (f32Dot a (f32LineReps j) - d (f32LineReps j)) ^ 2) :=
    Finset.sum_congr rfl fun j _ => zmod3_ind_eq_one_sub_sq _ _
  rw [hrew]
  have hexp :
      ∑ j : Fin 4, (1 - (f32Dot a (f32LineReps j) - d (f32LineReps j)) ^ 2) =
        (4 : ZMod 3) - (∑ j : Fin 4, f32Dot a (f32LineReps j) ^ 2) +
          2 * (∑ j : Fin 4, f32Dot a (f32LineReps j) * d (f32LineReps j)) -
          ∑ j : Fin 4, d (f32LineReps j) ^ 2 := by
    have hterm : ∀ j : Fin 4,
        (1 : ZMod 3) - (f32Dot a (f32LineReps j) - d (f32LineReps j)) ^ 2 =
          (1 - f32Dot a (f32LineReps j) ^ 2) +
            (2 * (f32Dot a (f32LineReps j) * d (f32LineReps j)) - d (f32LineReps j) ^ 2) := fun j => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  rw [hexp, f32Dot_sq_sum_zero]
  have hdot :
      ∑ j : Fin 4, f32Dot a (f32LineReps j) * d (f32LineReps j) =
        f32Dot a (fun i => ∑ j : Fin 4, d (f32LineReps j) * f32LineReps j i) := by
    unfold f32Dot
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    ring
  rw [hdot]
  have h41 : (4 : ZMod 3) - 1 = 0 := by decide
  linear_combination h41

private lemma f32_hom_zero {d : (Fin 2 → ZMod 3) → ZMod 3} (hd : IsLineHomogeneous d) :
    d 0 = 0 := by
  have h := hd 0 0
  have h0 : (fun i : Fin 2 => (0 : ZMod 3) * (0 : Fin 2 → ZMod 3) i) = 0 := by
    funext i; simp
  rw [h0, zero_mul] at h
  exact h

private lemma f32_nonlinear_iff {d : (Fin 2 → ZMod 3) → ZMod 3} (hd : IsLineHomogeneous d) :
    IsNonlinearF32 d ↔ (fun i => ∑ j : Fin 4, d (f32LineReps j) * f32LineReps j i) ≠ 0 := by
  set w : Fin 2 → ZMod 3 := fun i => ∑ j : Fin 4, d (f32LineReps j) * f32LineReps j i
  constructor
  · intro hnl hw
    apply hnl
    refine ⟨![d (f32LineReps 0), d (f32LineReps 1)], fun v => ?_⟩
    by_cases hv : v = 0
    · subst hv; simp [f32_hom_zero hd, f32Dot]
    · rcases f32_eq_scale_lineRep v hv with ⟨t, j, _, rfl⟩
      rw [hd t (f32LineReps j), f32Dot_scale]
      congr 1
      have hsolve : ∀ d0 d1 d2 d3 : ZMod 3,
          d0 + d2 + d3 = 0 → d1 + d2 + d3 * 2 = 0 →
          d2 = d0 + d1 ∧ d3 = d0 + 2 * d1 := by decide
      have hw0 : d (f32LineReps 0) + d (f32LineReps 2) + d (f32LineReps 3) = 0 := by
        have h := congrFun hw 0
        simp only [w, Fin.sum_univ_four, f32LineReps, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, mul_one, mul_zero, add_zero, Pi.zero_apply] at h
        exact h
      have hw1 : d (f32LineReps 1) + d (f32LineReps 2) + d (f32LineReps 3) * 2 = 0 := by
        have h := congrFun hw 1
        simp only [w, Fin.sum_univ_four, f32LineReps, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, mul_one, mul_zero, zero_add, Pi.zero_apply] at h
        exact h
      rcases hsolve _ _ _ _ hw0 hw1 with ⟨hd2, hd3⟩
      fin_cases j
      · simp [f32Dot, f32LineReps]
      · simp [f32Dot, f32LineReps]
      · change d (f32LineReps 2) = f32Dot ![d (f32LineReps 0), d (f32LineReps 1)] (f32LineReps 2)
        rw [hd2]; simp [f32Dot, f32LineReps]
      · change d (f32LineReps 3) = f32Dot ![d (f32LineReps 0), d (f32LineReps 1)] (f32LineReps 3)
        rw [hd3]; simp [f32Dot, f32LineReps]; ring
  · intro hw ⟨a, ha⟩
    apply hw
    have hlin_zero : ∀ (a0 a1 : ZMod 3) (i : Fin 2),
        ∑ j : Fin 4, f32Dot ![a0, a1] (f32LineReps j) * f32LineReps j i = 0 := by decide
    have ha' : ∀ j : Fin 4, d (f32LineReps j) = f32Dot ![a 0, a 1] (f32LineReps j) := fun j => by
      rw [ha]; simp [f32Dot]
    funext i
    simp only [w, Pi.zero_apply, ha']
    exact hlin_zero (a 0) (a 1) i

private lemma f32_rep_disj :
    ∀ (j₁ j₂ : Fin 4) (t₁ t₂ : ZMod 3), t₁ ≠ 0 → t₂ ≠ 0 →
      (t₁ * f32LineReps j₁ 0 = t₂ * f32LineReps j₂ 0 ∧ t₁ * f32LineReps j₁ 1 = t₂ * f32LineReps j₂ 1) →
      j₁ = j₂ ∧ t₁ = t₂ := by
  decide

private lemma f32_one_line_norm {d : (Fin 2 → ZMod 3) → ZMod 3}
    (hd : IsLineHomogeneous d) (hnl : IsNonlinearF32 d) :
    ∃ (a₀ w : Fin 2 → ZMod 3), w ≠ 0 ∧
      ∀ v : Fin 2 → ZMod 3,
        d v - f32Dot a₀ v =
          if v = w then 1 else if v = (fun i => 2 * w i) then 2 else 0 := by
  have htab : ∀ d0 d1 d2 d3 : ZMod 3,
      ¬ (d2 = d0 + d1 ∧ d3 = d0 + 2 * d1) →
      ∃ (a0 a1 : ZMod 3) (j₀ : Fin 4) (c : ZMod 3), c ≠ 0 ∧
        (∀ j : Fin 4, ![d0, d1, d2, d3] j - f32Dot ![a0, a1] (f32LineReps j) =
          if j = j₀ then c else 0) := by
    decide
  have hnotlin : ¬ (d (f32LineReps 2) = d (f32LineReps 0) + d (f32LineReps 1) ∧
      d (f32LineReps 3) = d (f32LineReps 0) + 2 * d (f32LineReps 1)) := by
    rintro ⟨hd2, hd3⟩
    apply hnl
    refine ⟨![d (f32LineReps 0), d (f32LineReps 1)], fun v => ?_⟩
    by_cases hv : v = 0
    · subst hv; simp [f32_hom_zero hd, f32Dot]
    · rcases f32_eq_scale_lineRep v hv with ⟨t, j, _, rfl⟩
      rw [hd t, f32Dot_scale]
      congr 1
      fin_cases j
      · simp [f32Dot, f32LineReps]
      · simp [f32Dot, f32LineReps]
      · change d (f32LineReps 2) = f32Dot ![d (f32LineReps 0), d (f32LineReps 1)] (f32LineReps 2)
        rw [hd2]; simp [f32Dot, f32LineReps]
      · change d (f32LineReps 3) = f32Dot ![d (f32LineReps 0), d (f32LineReps 1)] (f32LineReps 3)
        rw [hd3]; simp [f32Dot, f32LineReps]; ring
  rcases htab _ _ _ _ hnotlin with ⟨a0, a1, j₀, c, hc, hval⟩
  let a' : Fin 2 → ZMod 3 := ![a0, a1]
  have hval' : ∀ j : Fin 4, d (f32LineReps j) - f32Dot a' (f32LineReps j) = if j = j₀ then c else 0 := by
    intro j
    have hj := hval j
    fin_cases j <;> exact hj
  let w : Fin 2 → ZMod 3 := fun i => c⁻¹ * f32LineReps j₀ i
  have hrep_ne : ∀ j : Fin 4, f32LineReps j 0 ≠ 0 ∨ f32LineReps j 1 ≠ 0 := by decide
  have hw_ne : w ≠ 0 := by
    intro h0
    rcases hrep_ne j₀ with hr | hr
    · have := congrFun h0 0; simp only [w, Pi.zero_apply] at this
      exact hr ((mul_eq_zero.mp this).resolve_left (inv_ne_zero hc))
    · have := congrFun h0 1; simp only [w, Pi.zero_apply] at this
      exact hr ((mul_eq_zero.mp this).resolve_left (inv_ne_zero hc))
  refine ⟨a', w, hw_ne, fun v => ?_⟩
  by_cases hv : v = 0
  · subst hv
    have hne1 : (0 : Fin 2 → ZMod 3) ≠ w := hw_ne.symm
    have hne2 : (0 : Fin 2 → ZMod 3) ≠ (fun i => 2 * w i) := by
      intro h2; apply hw_ne; funext i
      have hi := congrFun h2 i; simp only [Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi.symm).resolve_left (by decide)
    simp [f32_hom_zero hd, f32Dot, hne1, hne2]
  · rcases f32_eq_scale_lineRep v hv with ⟨t, j, ht, rfl⟩
    have hdiff : d (fun i => t * f32LineReps j i) - f32Dot a' (fun i => t * f32LineReps j i) =
        t * (if j = j₀ then c else 0) := by
      rw [hd t, f32Dot_scale, ← mul_sub, hval' j]
    rw [hdiff]
    by_cases hj : j = j₀
    · subst hj
      simp only [↓reduceIte]
      have htc_ne : t * c ≠ 0 := mul_ne_zero ht hc
      have h12 : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = 2 := by decide
      have hcases : t = c⁻¹ ∨ t = 2 * c⁻¹ := by
        rcases h12 (t * c) htc_ne with h1 | h2
        · left; calc t = (t * c) * c⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hc, mul_one]
            _ = c⁻¹ := by rw [h1, one_mul]
        · right; calc t = (t * c) * c⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hc, mul_one]
            _ = 2 * c⁻¹ := by rw [h2]
      rcases hcases with rfl | rfl
      · have heq1 : (fun i => c⁻¹ * f32LineReps j i) = w := rfl
        simp only [heq1, ↓reduceIte, inv_mul_cancel₀ hc]
      · have heq2 : (fun i => 2 * c⁻¹ * f32LineReps j i) = (fun i => 2 * w i) := by
          funext i; simp only [w]; ring
        have hne1 : (fun i => 2 * c⁻¹ * f32LineReps j i) ≠ w := by
          intro h
          have hpair := f32_rep_disj j j (2 * c⁻¹) c⁻¹ ht (inv_ne_zero hc)
            ⟨congrFun h 0, congrFun h 1⟩
          have h21 : (2 : ZMod 3) = 1 := by
            have := congrArg (· * c) hpair.2
            simpa [mul_assoc, inv_mul_cancel₀ hc] using this
          exact absurd h21 (by decide)
        have hne1' : (fun i => 2 * w i) ≠ w := by rwa [← heq2]
        simp only [heq2, hne1', ↓reduceIte]
        rw [mul_assoc, inv_mul_cancel₀ hc, mul_one]
    · simp only [hj, ↓reduceIte, mul_zero]
      have hne1 : (fun i => t * f32LineReps j i) ≠ w := by
        intro h
        exact hj (f32_rep_disj j j₀ t c⁻¹ ht (inv_ne_zero hc) ⟨congrFun h 0, congrFun h 1⟩).1
      have hne2 : (fun i => t * f32LineReps j i) ≠ (fun i => 2 * w i) := by
        intro h
        have h2c : (2 : ZMod 3) * c⁻¹ ≠ 0 := mul_ne_zero (by decide) (inv_ne_zero hc)
        have h0 : t * f32LineReps j 0 = (2 * c⁻¹) * f32LineReps j₀ 0 := by
          have := congrFun h 0; simp only [w] at this; linear_combination this
        have h1 : t * f32LineReps j 1 = (2 * c⁻¹) * f32LineReps j₀ 1 := by
          have := congrFun h 1; simp only [w] at this; linear_combination this
        exact hj (f32_rep_disj j j₀ t (2 * c⁻¹) ht h2c ⟨h0, h1⟩).1
      simp only [hne1, hne2, ↓reduceIte]

private lemma f4_mul_eq_self_iff : ∀ w x : F4, x ≠ 0 → (w * x = x ↔ w = 1) := by decide
private lemma f4OmegaPow_eq_one_iff : ∀ k : ZMod 3, f4OmegaPow k = 1 ↔ k = 0 := by decide
private lemma f4_div_exists : ∀ x y : F4, x ≠ 0 → y ≠ 0 → ∃ k : ZMod 3, f4OmegaPow k * x = y := by
  decide
private lemma f4_div_uniq : ∀ (x : F4) (k₁ k₂ : ZMod 3), x ≠ 0 →
    f4OmegaPow k₁ * x = f4OmegaPow k₂ * x → k₁ = k₂ := by decide
private lemma f4_mul_ne_zero : ∀ x y : F4, x ≠ 0 → y ≠ 0 → x * y ≠ 0 := by decide
private lemma f4OmegaPow_ne_zero : ∀ k : ZMod 3, f4OmegaPow k ≠ 0 := by decide
private lemma zmod3_add_one_ne : ∀ i : ZMod 3, i + 1 ≠ i := by decide
private lemma zmod3_add_two_ne : ∀ i : ZMod 3, i + 2 ≠ i := by decide
private lemma zmod3_add_two_ne_add_one : ∀ i : ZMod 3, i + 2 ≠ i + 1 := by decide
private lemma zmod3_trich : ∀ i j : ZMod 3, i = j ∨ i = j + 1 ∨ i = j + 2 := by decide

private lemma f26_stab_card_by_supp (v : ZMod 3 → F4) (hv : v ≠ 0) :
    (Finset.univ.filter (fun g : ExtraSpecialT => f26ActFun g v = v)).card =
      if (Finset.univ.filter (fun i : ZMod 3 => v i ≠ 0)).card = 2 then 1 else 3 := by
  let supp := Finset.univ.filter (fun i : ZMod 3 => v i ≠ 0)
  have hsupp_pos : 1 ≤ supp.card := by
    have hex : ∃ i, v i ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    rcases hex with ⟨i, hi⟩
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hsupp_le : supp.card ≤ 3 := by
    calc supp.card ≤ (Finset.univ : Finset (ZMod 3)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = 3 := by decide
  have hfix_supp : ∀ g : ExtraSpecialT, f26ActFun g v = v →
      ∀ i : ZMod 3, (i + g.b ∈ supp ↔ i ∈ supp) := by
    intro g hg i
    have hi := congrFun hg i
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    constructor
    · intro hne h0
      rw [h0] at hi
      exact f4_mul_ne_zero _ _ (f4OmegaPow_ne_zero _) hne hi
    · intro hne h0
      unfold f26ActFun at hi
      rw [h0, mul_zero] at hi
      exact hne hi.symm
  have hsupp_cases : supp.card = 1 ∨ supp.card = 2 ∨ supp.card = 3 := by omega
  rcases hsupp_cases with h1 | h2 | h3
  · have hne2 : supp.card ≠ 2 := by omega
    change (Finset.univ.filter (fun g : ExtraSpecialT => f26ActFun g v = v)).card =
      if supp.card = 2 then 1 else 3
    simp only [hne2, ↓reduceIte]
    rcases Finset.card_eq_one.mp h1 with ⟨i₀, hi₀⟩
    have hv_i0 : v i₀ ≠ 0 := (Finset.mem_filter.mp (show i₀ ∈ supp from hi₀ ▸ Finset.mem_singleton_self i₀)).2
    have hv_other : ∀ i : ZMod 3, i ≠ i₀ → v i = 0 := fun i hne => by
      by_contra h
      have hmem : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [hi₀, Finset.mem_singleton] at hmem
      exact hne hmem
    have hset : Finset.univ.filter (fun g : ExtraSpecialT => f26ActFun g v = v) =
        Finset.univ.image (fun a : ZMod 3 => (⟨a, 0, a * i₀⟩ : ExtraSpecialT)) := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hg
        have hb0 : g.b = 0 := by
          have hmem : i₀ + g.b ∈ supp := (hfix_supp g hg i₀).mpr (hi₀ ▸ Finset.mem_singleton_self i₀)
          rw [hi₀, Finset.mem_singleton] at hmem
          linear_combination hmem
        have hci : g.c = g.a * i₀ := by
          have hi := congrFun hg i₀
          simp only [f26ActFun, hb0, add_zero] at hi
          have h1' := (f4_mul_eq_self_iff _ _ hv_i0).mp hi
          have h0' := (f4OmegaPow_eq_one_iff _).mp h1'
          linear_combination h0'
        exact ⟨g.a, by ext <;> simp [hb0, hci]⟩
      · rintro ⟨a, rfl⟩
        funext i
        by_cases hi : i = i₀
        · subst hi; simp [f26ActFun, f4OmegaPow_zero]
        · simp [f26ActFun, hv_other i hi]
    rw [hset, Finset.card_image_of_injective _ (fun a₁ a₂ h => by simpa using congrArg ExtraSpecialT.a h)]
    decide
  · change (Finset.univ.filter (fun g : ExtraSpecialT => f26ActFun g v = v)).card =
      if supp.card = 2 then 1 else 3
    simp only [h2, ↓reduceIte]
    have hcompl_card : (Finset.univ \ supp).card = 1 := by
      have := Finset.card_sdiff_of_subset (Finset.subset_univ supp)
      have huniv : (Finset.univ : Finset (ZMod 3)).card = 3 := by decide
      omega
    rcases Finset.card_eq_one.mp hcompl_card with ⟨i₀, hi₀⟩
    have hset : Finset.univ.filter (fun g : ExtraSpecialT => f26ActFun g v = v) = {1} := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hg
        have hb0 : g.b = 0 := by
          have hnot : i₀ + g.b ∉ supp := by
            intro hmem
            have : i₀ ∈ supp := (hfix_supp g hg i₀).mp hmem
            have hmemc : i₀ ∈ Finset.univ \ supp := hi₀ ▸ Finset.mem_singleton_self i₀
            exact (Finset.mem_sdiff.mp hmemc).2 this
          have hmemc : i₀ + g.b ∈ Finset.univ \ supp := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
          rw [hi₀, Finset.mem_singleton] at hmemc
          linear_combination hmemc
        have hmem_other : ∀ i : ZMod 3, i ≠ i₀ → g.c - g.a * i = 0 := fun i hne => by
          have hmem : i ∈ supp := by
            by_contra hnot
            have : i ∈ Finset.univ \ supp := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
            rw [hi₀, Finset.mem_singleton] at this
            exact hne this
          have hvi : v i ≠ 0 := (Finset.mem_filter.mp hmem).2
          have hi := congrFun hg i
          simp only [f26ActFun, hb0, add_zero] at hi
          exact (f4OmegaPow_eq_one_iff _).mp ((f4_mul_eq_self_iff _ _ hvi).mp hi)
        have h1' := hmem_other (i₀ + 1) (zmod3_add_one_ne i₀)
        have h2' := hmem_other (i₀ + 2) (zmod3_add_two_ne i₀)
        have ha0 : g.a = 0 := by linear_combination h1' - h2'
        have hc0 : g.c = 0 := by linear_combination h1' + (i₀ + 1) * ha0
        exact ExtraSpecialT.ext ha0 hb0 hc0
      · rintro rfl
        funext i
        change f4OmegaPow (0 - 0 * (i + 0)) * v (i + 0) = v i
        simp [f4OmegaPow_zero]
    rw [hset, Finset.card_singleton]
  · have hne2 : supp.card ≠ 2 := by omega
    change (Finset.univ.filter (fun g : ExtraSpecialT => f26ActFun g v = v)).card =
      if supp.card = 2 then 1 else 3
    simp only [hne2, ↓reduceIte]
    have hv_all : ∀ i : ZMod 3, v i ≠ 0 := fun i => by
      have heq : supp = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [h3]; decide)
      exact (Finset.mem_filter.mp (show i ∈ supp from heq ▸ Finset.mem_univ i)).2
    have hex_b : ∀ b : ZMod 3, ∃! p : ZMod 3 × ZMod 3, f26ActFun ⟨p.1, b, p.2⟩ v = v := by
      intro b
      rcases f4_div_exists (v (0 + b)) (v 0) (hv_all (0 + b)) (hv_all 0) with ⟨k0, hk0⟩
      rcases f4_div_exists (v (1 + b)) (v 1) (hv_all (1 + b)) (hv_all 1) with ⟨k1, hk1⟩
      rcases f4_div_exists (v (2 + b)) (v 2) (hv_all (2 + b)) (hv_all 2) with ⟨k2, hk2⟩
      have hsum_k : k0 + k1 + k2 = 0 := by
        have hprod : f4OmegaPow (k0 + k1 + k2) * (v (0 + b) * v (1 + b) * v (2 + b)) =
            v 0 * v 1 * v 2 := by
          rw [f4OmegaPow_add, f4OmegaPow_add]
          calc
            f4OmegaPow k0 * f4OmegaPow k1 * f4OmegaPow k2 * (v (0 + b) * v (1 + b) * v (2 + b))
              = (f4OmegaPow k0 * v (0 + b)) * (f4OmegaPow k1 * v (1 + b)) * (f4OmegaPow k2 * v (2 + b)) := by ring
            _ = v 0 * v 1 * v 2 := by rw [hk0, hk1, hk2]
        have hperm : v (0 + b) * v (1 + b) * v (2 + b) = v 0 * v 1 * v 2 := by
          rcases zmod3_trich b 0 with rfl | rfl | rfl
          · simp
          · have h01 : (0 : ZMod 3) + (0 + 1) = 1 := by decide
            have h11 : (1 : ZMod 3) + (0 + 1) = 2 := by decide
            have h21 : (2 : ZMod 3) + (0 + 1) = 0 := by decide
            rw [h01, h11, h21]; ring
          · have h02 : (0 : ZMod 3) + (0 + 2) = 2 := by decide
            have h12 : (1 : ZMod 3) + (0 + 2) = 0 := by decide
            have h22 : (2 : ZMod 3) + (0 + 2) = 1 := by decide
            rw [h02, h12, h22]; ring
        rw [hperm] at hprod
        have hne := f4_mul_ne_zero _ _ (f4_mul_ne_zero _ _ (hv_all 0) (hv_all 1)) (hv_all 2)
        exact (f4OmegaPow_eq_one_iff _).mp ((f4_mul_eq_self_iff _ _ hne).mp hprod)
      refine ⟨(k0 - k1, k0 + (k0 - k1) * b), ?_, ?_⟩
      · funext i
        rcases zmod3_trich i 0 with rfl | rfl | rfl
        · simp only [f26ActFun]
          have : k0 + (k0 - k1) * b - (k0 - k1) * (0 + b) = k0 := by ring
          rw [this]; exact hk0
        · simp only [f26ActFun, zero_add]
          have : k0 + (k0 - k1) * b - (k0 - k1) * (1 + b) = k1 := by ring
          rw [this]; exact hk1
        · simp only [f26ActFun, zero_add]
          have h3' : (3 : ZMod 3) = 0 := rfl
          have : k0 + (k0 - k1) * b - (k0 - k1) * (2 + b) = k2 := by
            linear_combination -hsum_k + k1 * h3'
          rw [this]; exact hk2
      · rintro ⟨a, c⟩ hac
        have h0' : c - a * (0 + b) = k0 := f4_div_uniq _ _ _ (hv_all (0 + b)) ((congrFun hac 0).trans hk0.symm)
        have h1' : c - a * (1 + b) = k1 := f4_div_uniq _ _ _ (hv_all (1 + b)) ((congrFun hac 1).trans hk1.symm)
        ext
        · linear_combination h0' - h1'
        · linear_combination h0' + b * (h0' - h1')
    choose f hf hfu using hex_b
    have hset : Finset.univ.filter (fun g : ExtraSpecialT => f26ActFun g v = v) =
        Finset.univ.image (fun b : ZMod 3 => (⟨(f b).1, b, (f b).2⟩ : ExtraSpecialT)) := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hg
        have heq := hfu g.b (g.a, g.c) hg
        exact ⟨g.b, by ext <;> simp [← heq]⟩
      · rintro ⟨b, rfl⟩; exact hf b
    rw [hset, Finset.card_image_of_injective _ (fun b₁ b₂ h => by simpa using congrArg ExtraSpecialT.b h)]
    decide

/-- Target 11 (Theorem D, §§10.1–10.3). -/
theorem t11_noncyclic_f26_t_obstruction_and_triple_zeros :
    (IsLineHomogeneous (fun v => v 0 ^ 2 * v 1) ∧ IsNonlinearF32 (fun v => v 0 ^ 2 * v 1)) ∧
    (∀ (d : (Fin 2 → ZMod 3) → ZMod 3), IsLineHomogeneous d →
      (∀ a : Fin 2 → ZMod 3,
        ((f32ThreeC d a : ZMod 3)) =
          -(∑ j : Fin 4, d (f32LineReps j) ^ 2) +
            2 * f32Dot a (fun i => ∑ j : Fin 4, d (f32LineReps j) * f32LineReps j i)) ∧
      (IsNonlinearF32 d ↔ (fun i => ∑ j : Fin 4, d (f32LineReps j) * f32LineReps j i) ≠ 0) ∧
      (IsNonlinearF32 d →
        ∀ (u v' : (Fin 2 → ZMod 3) → ℤ),
          (∀ a, 3 * v' a = ∑ b : Fin 2 → ZMod 3, f32ThreeC d b * u (a + b)) →
          (3 : ℤ) ∣ ∑ a : Fin 2 → ZMod 3, u a) ∧
      (IsNonlinearF32 d →
        ∃ (a₀ : Fin 2 → ZMod 3) (w : Fin 2 → ZMod 3), w ≠ 0 ∧
          ∀ v : Fin 2 → ZMod 3,
            d v - f32Dot a₀ v =
              if v = w then 1 else if v = (fun i => 2 * w i) then 2 else 0)) ∧
    ((Finset.univ.filter (fun v : ZMod 3 → F4 => v ≠ 0)).card = 63 ∧
      (Finset.univ.filter (fun v : ZMod 3 → F4 =>
        v ≠ 0 ∧ (Finset.univ.filter (fun g : ExtraSpecialT => f26ActFun g v = v)).card = 3)).card = 36 ∧
      (Finset.univ.filter (fun v : ZMod 3 → F4 =>
        v ≠ 0 ∧ (Finset.univ.filter (fun g : ExtraSpecialT => f26ActFun g v = v)).card = 1)).card = 27) ∧
    (∀ (w : Fin 2 → ZMod 3) (m : (Fin 2 → ZMod 3) → ℕ) (b : ℕ),
      w ≠ 0 → 1 ≤ b →
      let r0 : ℕ := ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod 3 => f32Dot a w = 0), m a
      let r1 : ℕ := ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod 3 => f32Dot a w = 1), m a
      (r0 : ℤ) - (r1 : ℤ) = 3 * ((m 0 : ℤ) + (b : ℤ)) →
      3 ≤ r0 ∧ ∃ a : Fin 2 → ZMod 3, a ≠ 0 ∧ f32Dot a w = 0 ∧ 2 ≤ m a) ∧
    (∀ (r0 r1 : ℕ), (r0 : ℤ) ≡ (r1 : ℤ) [ZMOD 3] →
      |(r0 : ℤ) - (r1 : ℤ)| ≤ 3 * (((r0 / 3 : ℕ) : ℤ) + ((r1 / 3 : ℕ) : ℤ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: d0(a, b) = a^2 * b is line-homogeneous and nonlinear
    refine ⟨fun t v => ?_, fun ⟨a, ha⟩ => ?_⟩
    · have ht3 : ∀ x : ZMod 3, x ^ 3 = x := by decide
      calc
        (t * v 0) ^ 2 * (t * v 1) = t ^ 3 * (v 0 ^ 2 * v 1) := by ring
        _ = t * (v 0 ^ 2 * v 1) := by rw [ht3 t]
    · have h0 := ha ![1, 0]
      have h1 := ha ![0, 1]
      have h2 := ha ![1, 1]
      simp only [f32Dot, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2
      have ha0 : a 0 = 0 := by linear_combination -h0
      have ha1 : a 1 = 0 := by linear_combination -h1
      rw [ha0, ha1] at h2
      have h10 : (1 : ZMod 3) ≠ 0 := by decide
      apply h10; linear_combination h2
  · -- Part 2: Eq. (10.1), nonlinearity iff, 3 | sum u_a, one-line normalization
    intro d hd
    refine ⟨fun a => f32ThreeC_mod3 a, f32_nonlinear_iff hd, ?_, fun hnl => f32_one_line_norm hd hnl⟩
    intro hnl u v' hrel
    set w : Fin 2 → ZMod 3 := fun i => ∑ j : Fin 4, d (f32LineReps j) * f32LineReps j i
    have hw : w ≠ 0 := (f32_nonlinear_iff hd).mp hnl
    have hzero : ∀ a : Fin 2 → ZMod 3,
        ∑ c : Fin 2 → ZMod 3, (f32ThreeC d (c - a) : ZMod 3) * (u c : ZMod 3) = 0 := by
      intro a
      have h1 : (0 : ZMod 3) = ∑ b : Fin 2 → ZMod 3, (f32ThreeC d b : ZMod 3) * (u (a + b) : ZMod 3) := by
        have hcast := congrArg (Int.cast (R := ZMod 3)) (hrel a)
        simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_sum] at hcast
        have h30 : (3 : ZMod 3) = 0 := rfl
        rw [h30, zero_mul] at hcast
        exact hcast
      rw [h1]
      refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun c => ?_
      simp [Equiv.subRight_apply]
    have hsub : ∀ a : Fin 2 → ZMod 3,
        (2 * f32Dot a w) * (∑ c : Fin 2 → ZMod 3, (u c : ZMod 3)) = 0 := by
      intro a
      have h0 := hzero 0
      have ha := hzero a
      have hdiff : ∑ c : Fin 2 → ZMod 3,
          ((f32ThreeC d (c - 0) : ZMod 3) - (f32ThreeC d (c - a) : ZMod 3)) * (u c : ZMod 3) = 0 := by
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib, h0, ha, sub_self]
      have hterm : ∀ c : Fin 2 → ZMod 3,
          (f32ThreeC d (c - 0) : ZMod 3) - (f32ThreeC d (c - a) : ZMod 3) = 2 * f32Dot a w := by
        intro c
        rw [f32ThreeC_mod3, f32ThreeC_mod3]
        simp only [f32Dot, Pi.sub_apply, Pi.zero_apply, sub_zero]
        ring
      simp_rw [hterm, ← Finset.mul_sum] at hdiff
      exact hdiff
    have hex_a : ∃ a : Fin 2 → ZMod 3, f32Dot a w ≠ 0 := by
      by_cases hw0 : w 0 ≠ 0
      · exact ⟨![1, 0], by simp [f32Dot, hw0]⟩
      · have hw1 : w 1 ≠ 0 := by
          intro h1
          apply hw
          funext i; fin_cases i
          · exact not_not.mp hw0
          · exact h1
        exact ⟨![0, 1], by simp [f32Dot, hw1]⟩
    rcases hex_a with ⟨a, ha⟩
    have hsum0 : ((∑ c : Fin 2 → ZMod 3, u c : ℤ) : ZMod 3) = 0 := by
      rw [Int.cast_sum]
      have hprod := hsub a
      have h2a : (2 : ZMod 3) * f32Dot a w ≠ 0 := mul_ne_zero (by decide) ha
      exact (mul_eq_zero.mp hprod).resolve_left h2a
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hsum0
  · -- Part 3: 63 = 36 + 27 orbit count on F4^3
    have htot : (Finset.univ.filter (fun v : ZMod 3 → F4 => v ≠ 0)).card = 63 := by
      have hcard : (Finset.univ : Finset (ZMod 3 → F4)).card = 64 := by
        simp only [Finset.card_univ, Fintype.card_fun, ZMod.card]
        have hf4 : Fintype.card F4 = 4 := rfl
        rw [hf4]; norm_num
      have hcomp : Finset.univ.filter (fun v : ZMod 3 → F4 => v ≠ 0) = Finset.univ.erase 0 := by
        ext v; simp
      rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ _), hcard]
    have hsupp2 : (Finset.univ.filter (fun v : ZMod 3 → F4 =>
        (Finset.univ.filter (fun i : ZMod 3 => v i ≠ 0)).card = 2)).card = 27 := by
      let f : ZMod 3 × {x : F4 // x ≠ 0} × {x : F4 // x ≠ 0} → (ZMod 3 → F4) :=
        fun ⟨i₀, x, y⟩ i => if i = i₀ then 0 else if i = i₀ + 1 then x.1 else y.1
      have hfinj : Function.Injective f := by
        rintro ⟨i₀, x, y⟩ ⟨j₀, x', y'⟩ heq
        have hi0 : i₀ = j₀ := by
          by_contra hne
          have h1 := congrFun heq i₀
          simp only [f, ↓reduceIte, hne] at h1
          by_cases h2 : i₀ = j₀ + 1
          · simp only [h2, ↓reduceIte] at h1; exact x'.2 h1.symm
          · simp only [h2, ↓reduceIte] at h1; exact y'.2 h1.symm
        subst hi0
        have hx : x = x' := Subtype.ext (by
          have h1 := congrFun heq (i₀ + 1)
          simpa [f, zmod3_add_one_ne i₀] using h1)
        have hy : y = y' := Subtype.ext (by
          have h1 := congrFun heq (i₀ + 2)
          simpa [f, zmod3_add_two_ne i₀, zmod3_add_two_ne_add_one i₀] using h1)
        simp [hx, hy]
      have hset : Finset.univ.filter (fun v : ZMod 3 → F4 =>
          (Finset.univ.filter (fun i : ZMod 3 => v i ≠ 0)).card = 2) = Finset.univ.image f := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hcard2
          have hcompl : (Finset.univ \ Finset.univ.filter (fun i : ZMod 3 => v i ≠ 0)).card = 1 := by
            have := Finset.card_sdiff_of_subset (Finset.subset_univ (Finset.univ.filter (fun i : ZMod 3 => v i ≠ 0)))
            have huniv : (Finset.univ : Finset (ZMod 3)).card = 3 := by decide
            omega
          rcases Finset.card_eq_one.mp hcompl with ⟨i₀, hi₀⟩
          have hv0 : v i₀ = 0 := by
            have hmem : i₀ ∈ Finset.univ \ Finset.univ.filter (fun i : ZMod 3 => v i ≠ 0) :=
              hi₀ ▸ Finset.mem_singleton_self i₀
            simpa using (Finset.mem_sdiff.mp hmem).2
          have hv_ne : ∀ i : ZMod 3, i ≠ i₀ → v i ≠ 0 := fun i hne h0 => by
            have hmem : i ∈ Finset.univ \ Finset.univ.filter (fun i : ZMod 3 => v i ≠ 0) :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h0]⟩
            rw [hi₀, Finset.mem_singleton] at hmem
            exact hne hmem
          refine ⟨(i₀, ⟨v (i₀ + 1), hv_ne _ (zmod3_add_one_ne i₀)⟩,
            ⟨v (i₀ + 2), hv_ne _ (zmod3_add_two_ne i₀)⟩), ?_⟩
          funext i
          rcases zmod3_trich i i₀ with rfl | rfl | rfl
          · simp [f, hv0]
          · simp [f, zmod3_add_one_ne i₀]
          · simp [f, zmod3_add_two_ne i₀, zmod3_add_two_ne_add_one i₀]
        · rintro ⟨⟨i₀, x, y⟩, rfl⟩
          have hfilt : Finset.univ.filter (fun i : ZMod 3 => f (i₀, x, y) i ≠ 0) = Finset.univ.erase i₀ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, f]
            by_cases h1 : i = i₀
            · simp [h1]
            · simp only [h1, ↓reduceIte, ne_eq, not_false_eq_true, iff_true]
              split_ifs
              · exact x.2
              · exact y.2
          rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _)]
          decide
      rw [hset, Finset.card_image_of_injective _ hfinj]
      simp only [Finset.card_univ, Fintype.card_prod, ZMod.card]
      have hne_card : Fintype.card {x : F4 // x ≠ 0} = 3 := by decide
      rw [hne_card]
    have hcard1 : (Finset.univ.filter (fun v : ZMod 3 → F4 =>
        v ≠ 0 ∧ (Finset.univ.filter (fun g : ExtraSpecialT => f26ActFun g v = v)).card = 1)).card = 27 := by
      have heq : Finset.univ.filter (fun v : ZMod 3 → F4 =>
          v ≠ 0 ∧ (Finset.univ.filter (fun g : ExtraSpecialT => f26ActFun g v = v)).card = 1) =
          Finset.univ.filter (fun v : ZMod 3 → F4 =>
            (Finset.univ.filter (fun i : ZMod 3 => v i ≠ 0)).card = 2) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hv, h1⟩
          rw [f26_stab_card_by_supp v hv] at h1
          by_contra hne2
          simp only [hne2, ↓reduceIte] at h1
          omega
        · intro h2
          have hv : v ≠ 0 := by
            intro h0; subst h0; simp at h2
          refine ⟨hv, ?_⟩
          rw [f26_stab_card_by_supp v hv]
          simp only [h2, ↓reduceIte]
      rw [heq, hsupp2]
    have hcard3 : (Finset.univ.filter (fun v : ZMod 3 → F4 =>
        v ≠ 0 ∧ (Finset.univ.filter (fun g : ExtraSpecialT => f26ActFun g v = v)).card = 3)).card = 36 := by
      let S_all := Finset.univ.filter (fun v : ZMod 3 → F4 => v ≠ 0)
      let S1 := Finset.univ.filter (fun v : ZMod 3 → F4 =>
        v ≠ 0 ∧ (Finset.univ.filter (fun g : ExtraSpecialT => f26ActFun g v = v)).card = 1)
      let S3 := Finset.univ.filter (fun v : ZMod 3 → F4 =>
        v ≠ 0 ∧ (Finset.univ.filter (fun g : ExtraSpecialT => f26ActFun g v = v)).card = 3)
      have hunion : S1 ∪ S3 = S_all := by
        ext v
        simp only [Finset.mem_union, S1, S3, S_all, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
        · intro hv
          rw [f26_stab_card_by_supp v hv]
          split_ifs
          · left; exact ⟨hv, rfl⟩
          · right; exact ⟨hv, rfl⟩
      have hdisj : Disjoint S1 S3 := by
        rw [Finset.disjoint_left]
        intro v h1 h3
        have hc1 := (Finset.mem_filter.mp h1).2.2
        have hc3 := (Finset.mem_filter.mp h3).2.2
        omega
      have hadd := Finset.card_union_of_disjoint hdisj
      rw [hunion] at hadd
      have h1' : S1.card = 27 := hcard1
      have ha' : S_all.card = 63 := htot
      change S3.card = 36
      omega
    exact ⟨htot, hcard3, hcard1⟩
  · -- Part 4: Eq. (10.4) pole forces double zero on a non-identity base twist
    intro w m b hw hb r0 r1 heq
    have hr0_ge : 3 ≤ r0 := by omega
    refine ⟨hr0_ge, ?_⟩
    let S0 := Finset.univ.filter (fun a : Fin 2 → ZMod 3 => f32Dot a w = 0)
    have h0_mem : (0 : Fin 2 → ZMod 3) ∈ S0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f32Dot]⟩
    have hcard_S0 : S0.card = 3 := by
      let g : ZMod 3 → (Fin 2 → ZMod 3) := fun t => ![t * (-w 1), t * w 0]
      have hginj : Function.Injective g := by
        intro t₁ t₂ h
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        by_cases hw0 : w 0 ≠ 0
        · exact mul_right_cancel₀ hw0 h1
        · have hw1 : w 1 ≠ 0 := by
            intro h'; apply hw; funext i; fin_cases i
            · exact not_not.mp hw0
            · exact h'
          exact mul_right_cancel₀ (neg_ne_zero.mpr hw1) h0
      have hS0_eq : S0 = Finset.univ.image g := by
        ext a
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hdot
          unfold f32Dot at hdot
          by_cases hw0 : w 0 ≠ 0
          · refine ⟨a 1 * (w 0)⁻¹, ?_⟩
            funext i; fin_cases i
            · change a 1 * (w 0)⁻¹ * (-w 1) = a 0
              have hinv : a 1 * (w 0)⁻¹ * (-w 1) * w 0 = a 0 * w 0 := by
                calc
                  a 1 * (w 0)⁻¹ * (-w 1) * w 0 = -(a 1 * w 1) * ((w 0)⁻¹ * w 0) := by ring
                  _ = -(a 1 * w 1) * 1 := by rw [inv_mul_cancel₀ hw0]
                  _ = a 0 * w 0 := by linear_combination -hdot
              exact mul_right_cancel₀ hw0 hinv
            · change a 1 * (w 0)⁻¹ * w 0 = a 1
              rw [mul_assoc, inv_mul_cancel₀ hw0, mul_one]
          · have hw0' : w 0 = 0 := not_not.mp hw0
            have hw1 : w 1 ≠ 0 := by
              intro h'; apply hw; funext i; fin_cases i <;> assumption
            rw [hw0', mul_zero, zero_add] at hdot
            have ha1 : a 1 = 0 := (mul_eq_zero.mp hdot).resolve_right hw1
            refine ⟨a 0 * (-w 1)⁻¹, ?_⟩
            funext i; fin_cases i
            · change a 0 * (-w 1)⁻¹ * (-w 1) = a 0
              rw [mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr hw1), mul_one]
            · change a 0 * (-w 1)⁻¹ * w 0 = a 1
              simp [hw0', ha1]
        · rintro ⟨t, rfl⟩
          simp only [g, f32Dot, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
      rw [hS0_eq, Finset.card_image_of_injective _ hginj]
      decide
    let S0' := S0.erase 0
    have hcard_S0' : S0'.card = 2 := by
      rw [Finset.card_erase_of_mem h0_mem, hcard_S0]
    have hsum_S0' : ∑ a ∈ S0', m a = r0 - m 0 := by
      have hsplit := Finset.add_sum_erase S0 m h0_mem
      have : r0 = m 0 + ∑ a ∈ S0', m a := hsplit.symm
      omega
    have hsum_ge3 : 3 ≤ ∑ a ∈ S0', m a := by omega
    by_contra hall
    push Not at hall
    have hle1 : ∀ a ∈ S0', m a ≤ 1 := fun a ha => by
      have hne : a ≠ 0 := (Finset.mem_erase.mp ha).1
      have hdot : f32Dot a w = 0 := (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).2
      have := hall a hne hdot
      omega
    have hsum_le2 : ∑ a ∈ S0', m a ≤ 2 := by
      calc
        ∑ a ∈ S0', m a ≤ ∑ _a ∈ S0', 1 := Finset.sum_le_sum hle1
        _ = S0'.card := by simp
        _ = 2 := hcard_S0'
    omega
  · -- Part 5: Eq. (10.5) floor bound
    intro r0 r1 hmod
    have hrem : r0 % 3 = r1 % 3 := by
      have h1 : ((r0 : ℤ) % 3) = ((r1 : ℤ) % 3) := hmod
      omega
    have hdiv0 : r0 = 3 * (r0 / 3) + r0 % 3 := (Nat.div_add_mod r0 3).symm
    have hdiv1 : r1 = 3 * (r1 / 3) + r1 % 3 := (Nat.div_add_mod r1 3).symm
    have hdiff : (r0 : ℤ) - (r1 : ℤ) = 3 * (((r0 / 3 : ℕ) : ℤ) - ((r1 / 3 : ℕ) : ℤ)) := by
      omega
    rw [hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 3)]
    have habs : |((r0 / 3 : ℕ) : ℤ) - ((r1 / 3 : ℕ) : ℤ)| ≤ ((r0 / 3 : ℕ) : ℤ) + ((r1 / 3 : ℕ) : ℤ) := by
      rw [abs_le]; constructor <;> omega
    linarith

end ArtinHolomorphy
