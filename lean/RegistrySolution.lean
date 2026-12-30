-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Sylow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import ArtinHolomorphy

/-! # Solvable Group-Class Section Exclusions, Symplectic Module Obstructions, Real-Axis Parseval Rigidity, Cubic-Fibre Quartic Moment Barriers, Mod-3 Fourier Divisor Quantization, and Tate Gauss-Sum Multiplicativity for Artin Holomorphy

Zero-custom-definition pure-Mathlib `v4.35.0` standalone target for the six
unconditional pure-Mathlib mathematical pillars backing Theorems A--D, 5.1,
6.2, and 11.1 (Sections 1.2, 2.1--2.2, 3.1--3.2, 4.3, 5.1--5.3, 6.1, 6.4,
7.1--7.4, 8.2, 8.6, 9.1--9.5, 10.1--10.3, and 11.1--11.3: Lemmas 6.1, 7.1;
Propositions 7.2, 7.3, 9.1; Eqs. (3.1), (3.2), (3.4), (4.2), (7.2), (7.5),
(9.2), (10.1), (10.4), (11.1)) of *Finite Group Rules Break the Base-Change
Barrier in Artin's (1923) Conjecture*.

With zero custom definitions, zero custom interface structures, and zero custom
axioms, it establishes six coupled pure-Mathlib theorems:

1. **Solvable Fitting theory, five hereditary classes, affine section
   exclusions, and global character-correction mechanisms (Sections 1.2,
   2.1--2.2, 3.1--3.2; Eqs. (3.1), (3.2), (3.4)):**
   - Fitting's theorem and self-centralization `C_G(Fit(G)) ≤ Fit(G)` for
     finite solvable groups, exact class inclusions `𝒞 ⊆ ℬ ⊆ 𝒪 ⊆ ℐ` and
     `ℬ ⊆ 𝒥 ⊆ ℐ`, all affine section-exclusion rules for `ℬ, ℐ, 𝒥, 𝒪`, and the
     converse prime-power Fitting-quotient exponent theorem.
   - All three global `Eq. (3.1)` character-correction mechanisms (proper Sylow
     `ℓ`-subgroup, prime-to-rank determinant, and non-`2`-generated stabilizer
     `H`), the `Eq. (3.2)` opposite-determinant binary trace identity for all
     odd powers, and the `Eq. (3.4)` Fourier orbit-induction fixed-point
     identity on `N ⋊ H`.

2. **Symplectic module obstructions and modular alternating-form exclusions
   (Theorem 5.1, Lemma 6.1, Sections 5.1--5.3, 6.4):**
   - Perfect alternating pairing forces a finite group with no nontrivial
     `H`-invariant isotropic subgroup to be abelian with elementary primary
     parts.
   - Absence of faithful simple characteristic-`3` symplectic modules for small
     `{2, 3}`-groups with elementary abelian Sylow `2`-subgroups (`X_3 = 0`),
     absence of faithful simple characteristic-`p` symplectic modules for
     abelian groups under odd multiplicative orders `ord_q(p)`, plane-rank
     lower bound `2r + 1 ≤ |P|` for elementary abelian `3`-groups, and
     `Lemma 6.1` Gaussian-unit and sign-parity trace identification (`d = 2, 4`).

3. **Real-axis mean-square trigonometric inequality, Parseval root-multiplicity
   rigidity, Eisenstein `d = 6` rigidity, and mixed order-12 dichotomy
   (Lemma 7.1, Propositions 7.2--7.3, Section 7.4; Eqs. (7.2), (7.5)):**
   - `Eq. (7.2)` mean-square integral bound with explicit `C > 0`,
     `Proposition 7.2` Parseval rigidity (`d ∑ m_j² = n² + d - 1` forces
     `n ≡ ±1 (mod d)` and unique extra/missing root), `Proposition 7.3`
     Eisenstein `d = 6` unit-distance rigidity, and `Eq. (7.5)` mixed order-12
     dichotomy (`≥ 12` with empty row/column vs. explicit `(2, 1, 1) × (3, 2, 2, 2)`
     counterexample with `25 - 14√3 < 1`).

4. **Icosahedral joint-class positivity and optimal-transport `q`-group
   coupling bound (Theorem B(1),(3), Sections 4.3, 8.2, 8.6; Eq. (4.2)):**
   - `Eq. (4.2)` joint-class positivity `0 ≤ jointClassCost x y` and exact
     zero-locus characterization of the five ordinary `A₅` pairs.
   - Optimal-transport coupling bound `1 - min(m, 2(m - b)) / 60 ≤ ∑ P_{ii}`
     over `A₅` conjugacy classes and the Section 8.6 order-floor bound
     `∑ |u_j| ≤ 4 ∑ ⌊f_j / 2⌋`.

5. **Cubic-fibre quartic moment barrier `1/6`, exact Haar integrals (`> 0.188`),
   rank-3 cubic barrier `g(t, d) ≤ 27/16`, and `PSL₂(7)` test polynomial
   (Proposition 9.1, Sections 9.2--9.5; Eq. (9.2)):**
   - `Proposition 9.1` quartic moment polynomial `P(x) = -x(x - 5)²(x + 4) ≤ 108`
     on `[-1, ∞)`, `P(x) + P(y) = s(s - 1)²(s - 10) ≤ 0` along distinct
     cubic-fibre pairs, forcing `1/6 ≤ ∑_{i ∈ s, m i} w_i` for moments
     `(0, 1, 1, 3)`.
   - Exact two-Haar integral `√3 / π - 1/3`, one-Haar difference identity and
     sharp maximum `49√21 / 72`, exact closed-form integrals `I, J`, and strict
     bound `> 0.188`.
   - Rank-3 Newton/exterior-square identity `Eq. (9.2)` and wrong-determinant
     bound, `rank3CubicG t d ≤ 27/16`, `rank3CubicG t d + rank3CubicG t' d =
     -(‖t‖² - ‖t'‖²)² / 3`, and `PSL₂(7)` `Q(2ζ₇ - t) - Q(t) = 68 + 36 v > 0`.

6. **Noncyclic `𝔽₃²` mod-3 Fourier divisor quantization, cyclic affine
   stabilizers, and conductor-`a ≥ 2` Tate Gauss-sum tame-twist multiplicativity
   (Theorem D, Theorem 11.1, Sections 10.1--10.3, 11.1--11.3; Eqs. (10.1),
   (10.4), (11.1)):**
   - Exact `Eq. (10.1)` mod-3 Fourier formula for every line-homogeneous
     `d : 𝔽₃² → 𝔽₃`, nonlinearity characterization, `3 ∣ ∑ u_a` divisor
     quantization, canonical one-line normalization, and `Eq. (10.4)`
     pole-forces-double-zero.
   - Exact free-orbit actions for `𝔽₃² ⋊ C_4` and `𝔽₂⁶ ⋊ C_9`, `C_4`
     endomorphism multiplicity gap `(3, 2, 2, 2)` vs. `(5, 2, 0, 2)`,
     conductor-`a ≥ 2` Tate Gauss-sum tame-twist multiplicativity
     `tateCharSum (μ * ξ) ψ = (ξ u₀)⁻¹ * tateCharSum μ ψ`, and
     `Theorem 11.1` `Eq. (11.1)` shared-multiple-zero inequality.

External automorphic and analytic number theory inputs (Arthur--Clozel cyclic
transfer, Jacquet--Piatetski-Shapiro--Shalika nonnormal cubic and Wang `A₄`
quartic transfers, Rankin--Selberg converse theorems, and global `L`-function
continuation) remain outside this pure-Mathlib comparison.
-/

@[expose] public section

namespace ArtinHolomorphyTarget

open scoped BigOperators Matrix

/-- Unified zero-custom-definition theorem establishing all six unconditional
pure-Mathlib mathematical pillars of Sections 1--11 of *Finite Group Rules
Break the Base-Change Barrier in Artin's (1923) Conjecture*. -/
theorem artin_holomorphy_core_engines :
    -- Pure-Mathlib local shorthands (zero custom declarations in environment)
    let isSmallGroup : {G : Type} → [Group G] → Prop :=
      fun {G} [_] => ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p = 2 ∨ p = 3
    let fittingSubgroup : (G : Type) → [Group G] → Subgroup G :=
      fun G [_] => sSup {N : Subgroup G | N.Normal ∧ Group.IsNilpotent N}
    let coreOnPrimes : Set ℕ → (G : Type) → [Group G] → Subgroup G :=
      fun P G [_] => sSup {N : Subgroup G | N.Normal ∧ ∀ p : ℕ, p.Prime → p ∣ Nat.card N → p ∈ P}
    let fitQuotExpDivides : (G : Type) → [Group G] → ℕ → Prop :=
      fun G [_] m => ∀ g : G, g ^ m ∈ fittingSubgroup G
    let isSectionOf : (H : Type) → [Group H] → (G : Type) → [Group G] → Prop :=
      fun H [_] G [_] => ∃ (K : Subgroup G) (N : Subgroup K) (_ : N.Normal), Nonempty ((K ⧸ N) ≃* H)
    let inClassB : (G : Type) → [Group G] → Prop := fun G [_] =>
      Group.IsSolvable G ∧
      Group.IsNilpotent (coreOnPrimes {p | 5 ≤ p} G) ∧
      (coreOnPrimes {2, 3} G) ⊔ (coreOnPrimes {p | 5 ≤ p} G) = ⊤ ∧
      (∀ r ∈ coreOnPrimes {2, 3} G, ∀ s ∈ coreOnPrimes {p | 5 ≤ p} G, r * s = s * r) ∧
      fitQuotExpDivides G 6
    let inClassC : (G : Type) → [Group G] → Prop := fun G [_] =>
      inClassB G ∧
      ∀ (P : Sylow 3 G) (x y : P),
        (x : G) * (y : G) * (x : G)⁻¹ * (y : G)⁻¹ ∈ fittingSubgroup G
    let inClassO : (G : Type) → [Group G] → Prop := fun G [_] =>
      Group.IsSolvable G ∧
      Group.IsNilpotent (coreOnPrimes {p | 5 ≤ p} G) ∧
      ∃ B₀ : Subgroup G,
        @isSmallGroup B₀ _ ∧
        (coreOnPrimes {p | 5 ≤ p} G) ⊔ B₀ = ⊤ ∧
        (∀ b ∈ B₀, ∀ x ∈ coreOnPrimes {p | 5 ≤ p} G, b ^ 2 * x * (b ^ 2)⁻¹ = x) ∧
        fitQuotExpDivides B₀ 12
    let inClassI : (G : Type) → [Group G] → Prop := fun G [_] =>
      Group.IsSolvable G ∧
      (∀ P : Sylow 5 G, (P : Subgroup G).Normal) ∧
      ¬ (3 ∣ (coreOnPrimes {2, 3} G).index) ∧
      (∀ (P : Sylow 2 G) (x : P), (x : G) ^ 2 ∈ coreOnPrimes {2, 3} G) ∧
      (∀ (P : Sylow 2 G) (x : P), (x : G) ^ 4 ∈ fittingSubgroup G) ∧
      (∀ (P : Sylow 3 G) (x : P), (x : G) ^ 3 ∈ fittingSubgroup G)
    let inClassJ : (G : Type) → [Group G] → Prop := fun G [_] =>
      Group.IsSolvable G ∧
      ∃ (B₀ P₅ Q : Subgroup G),
        @isSmallGroup B₀ _ ∧
        IsPGroup 5 P₅ ∧
        (∀ p : ℕ, p.Prime → p ∣ Nat.card Q → 7 ≤ p) ∧
        (B₀ ⊔ P₅).Normal ∧
        (∀ b ∈ B₀, ∀ x ∈ P₅, b * x = x * b) ∧
        (B₀ ⊔ P₅) ⊔ Q = ⊤ ∧
        fitQuotExpDivides B₀ 6
    let hasAffineSection : (G : Type) → [Group G] → ℕ → ℕ → Prop := fun G [_] p d =>
      p.Prime ∧ 1 ≤ d ∧ Nat.Coprime p d ∧
      ∃ (n : ℕ) (φ : Multiplicative (ZMod d) →* MulAut (Multiplicative (Fin n → ZMod p))),
        1 ≤ n ∧
        Function.Injective φ ∧
        (∀ W : Subgroup (Multiplicative (Fin n → ZMod p)),
          (∀ c, W.map (φ c).toMonoidHom = W) → W = ⊥ ∨ W = ⊤) ∧
        isSectionOf ((Multiplicative (Fin n → ZMod p)) ⋊[φ] (Multiplicative (ZMod d))) G
    let hasFaithfulSimpleSymplecticMod : ℕ → (H : Type) → [Group H] → Prop := fun p H [_] =>
      ∃ (dim : ℕ) (act : H →* MulAut (Multiplicative (Fin dim → ZMod p)))
        (form : (Fin dim → ZMod p) → (Fin dim → ZMod p) → ZMod p),
        1 ≤ dim ∧
        Function.Injective act ∧
        (∀ W : Subgroup (Multiplicative (Fin dim → ZMod p)),
          (∀ h : H, W.map (act h).toMonoidHom = W) → W = ⊥ ∨ W = ⊤) ∧
        (∀ u v w, form (u + v) w = form u w + form v w) ∧
        (∀ u v w, form u (v + w) = form u v + form u w) ∧
        (∀ v, form v v = 0) ∧
        (∀ u, (∀ v, form u v = 0) → u = 0) ∧
        (∀ (h : H) (u v : Fin dim → ZMod p),
          form (Multiplicative.toAdd (act h (Multiplicative.ofAdd u)))
            (Multiplicative.toAdd (act h (Multiplicative.ofAdd v))) = form u v)
    let omega3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    let zeta7 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)
    let a5ClassSizes : Fin 5 → ℕ := ![1, 15, 20, 12, 12]
    let jointClassCost : ℝ → ℝ → ℝ := fun x y => 2 + 2 * (x + y) + 4 * x * y - 2 * (x ^ 2 - x - 1) ^ 2
    let quarticMomentP : ℝ → ℝ := fun x => -x * (x - 5) ^ 2 * (x + 4)
    let oneHaarP0 : ℝ → ℝ := fun x => (-20 * x + 21 * x ^ 2 - 2 * x ^ 4) / 9
    let oneHaarF : ℝ → ℝ := fun s => (4 - s) * (2 * (s - 1) ^ 2 + 3) / 9
    let rank3CubicG : ℂ → ℂ → ℝ := fun t d => 2 * (t ^ 3 / d).re - (‖t‖ ^ 2) ^ 2
    let psl27PolyQ : ℂ → ℝ := fun t => ‖t‖ ^ 4 + 6 * ‖t‖ ^ 2 + (52 - 12 * ‖t‖ ^ 2) * t.re
    let f32LineReps : Fin 4 → (Fin 2 → ZMod 3) := ![![1, 0], ![0, 1], ![1, 1], ![1, 2]]
    let f32Dot : (Fin 2 → ZMod 3) → (Fin 2 → ZMod 3) → ZMod 3 := fun a v => a 0 * v 0 + a 1 * v 1
    let isLineHomogeneous : ((Fin 2 → ZMod 3) → ZMod 3) → Prop :=
      fun d => ∀ (t : ZMod 3) (v : Fin 2 → ZMod 3), d (fun i => t * v i) = t * d v
    let isNonlinearF32 : ((Fin 2 → ZMod 3) → ZMod 3) → Prop :=
      fun d => ¬ ∃ a : Fin 2 → ZMod 3, ∀ v, d v = f32Dot a v
    let f32ThreeC : ((Fin 2 → ZMod 3) → ZMod 3) → (Fin 2 → ZMod 3) → ℤ := fun d a =>
      ((Finset.univ.filter (fun j : Fin 4 => f32Dot a (f32LineReps j) = d (f32LineReps j))).card : ℤ) - 1
    let matC4 : Matrix (Fin 2) (Fin 2) (ZMod 3) := ![![0, 2], ![1, 0]]
    let matC9 : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
      (Matrix.of fun (i j : Fin 6) =>
        if i.val = 0 then (if j.val = 5 then (1 : ZMod 2) else 0)
        else if i.val = 1 then (if j.val = 0 ∨ j.val = 5 then 1 else 0)
        else if j.val + 1 = i.val then 1 else 0) ^ 7
    let tateCharSum : {p a : ℕ} → [NeZero (p ^ a)] →
        ((ZMod (p ^ a))ˣ →* ℂˣ) → (Multiplicative (ZMod (p ^ a)) →* ℂˣ) → ℂ :=
      fun {p} {a} [_] μ ψ =>
        ∑ u : (ZMod (p ^ a))ˣ, ((μ u)⁻¹ : ℂ) * (ψ (Multiplicative.ofAdd (u : ZMod (p ^ a))) : ℂ)
    -- Pillar 1: Solvable Fitting Theory, Five Hereditary Classes, Affine Exclusions & Character Correction (Secs 1.2, 2.1--2.2, 3.1--3.2)
    ((∀ (G : Type) [Group G] [Fintype G], Group.IsSolvable G →
        (fittingSubgroup G).Normal ∧
        Group.IsNilpotent (fittingSubgroup G) ∧
        (∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → N ≤ fittingSubgroup G) ∧
        Subgroup.centralizer (fittingSubgroup G : Set G) ≤ fittingSubgroup G) ∧
      (∀ (G : Type) [Group G] [Fintype G],
        (inClassC G → inClassB G) ∧
        (inClassB G → inClassO G) ∧
        (inClassO G → inClassI G) ∧
        (inClassB G → inClassJ G) ∧
        (inClassJ G → inClassI G)) ∧
      (∀ (G : Type) [Group G] [Fintype G],
        (inClassB G →
          ¬ hasAffineSection G 3 4 ∧ ¬ hasAffineSection G 2 9 ∧
          ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → 5 ≤ max p q → ¬ hasAffineSection G p q) ∧
        (inClassI G →
          ¬ hasAffineSection G 2 9 ∧ ¬ hasAffineSection G 3 8 ∧
          (∀ p : ℕ, p.Prime → 5 ≤ p → ¬ hasAffineSection G p 3 ∧ ¬ hasAffineSection G p 4) ∧
          (∀ p : ℕ, p.Prime → p ≠ 5 → ¬ hasAffineSection G p 5)) ∧
        (inClassJ G →
          ¬ hasAffineSection G 3 4 ∧
          ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ hasAffineSection G p 2) ∧
        (inClassO G →
          ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → 7 ≤ q → ¬ hasAffineSection G p q)) ∧
      (∀ (G : Type) [Group G] [Fintype G], Group.IsSolvable G →
        ∀ (r a : ℕ), r.Prime → 1 ≤ a →
          (∀ p : ℕ, p.Prime → p ≠ r → ¬ hasAffineSection G p (r ^ a)) →
          ∀ (P : Sylow r G) (x : P), (x : G) ^ (r ^ (a - 1)) ∈ coreOnPrimes {r} G) ∧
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
            if (∀ n : N, lam (φ g.2 n) = lam n) then (lam g.1 : ℂ) else 0)) ∧
    -- Pillar 2: Symplectic Module Obstructions & Modular Alternating-Form Exclusions (Thm 5.1, Lem 6.1, Secs 5.1--5.3, 6.4)
    ((∀ (X H : Type) [Group X] [Fintype X] [Group H]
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
        @isSmallGroup H _ →
        (∀ (P : Sylow 2 H) (x : P), (x : H) ^ 2 = 1) →
        ¬ hasFaithfulSimpleSymplecticMod 3 H) ∧
      (∀ (P : Type) [CommGroup P] [Fintype P] (r : ℕ)
        (χ : Fin r → (P →* ℂˣ)),
        (∀ x : P, x ^ 3 = 1) →
        (∀ i : Fin r, ∃ x : P, χ i x ≠ 1) →
        (∀ i j : Fin r, i ≠ j → χ i ≠ χ j ∧ (fun x => (χ i x)⁻¹) ≠ χ j) →
        2 * r + 1 ≤ Nat.card P) ∧
      (∀ (p : ℕ) (H : Type) [CommGroup H] [Fintype H], p.Prime →
        Nat.Coprime p (Nat.card H) →
        (p = 2 → Odd (Nat.card H)) →
        (∀ (P : Sylow 2 H) (x : P), (x : H) ^ 2 = 1) →
        (∀ q : ℕ, q.Prime → Odd q → q ∣ Nat.card H → Odd (orderOf (p : ZMod q))) →
        ¬ hasFaithfulSimpleSymplecticMod p H) ∧
      (∀ (n : ℕ) (a b : Fin n → ℂ),
        (∀ i, a i = 1 ∨ a i = -1) → (∀ i, b i = 1 ∨ b i = -1) →
        ∏ i, a i = ∏ i, b i → ‖∑ i, a i‖ = 1 → ‖∑ i, b i‖ = 1 →
        ∑ i, a i = ∑ i, b i) ∧
      (∀ (n : ℕ) (a b : Fin n → ℂ),
        (∀ i, a i ^ 4 = 1) → (∀ i, b i ^ 4 = 1) →
        (Finset.univ.filter (fun i => a i ^ 2 = 1)).card =
          (Finset.univ.filter (fun i => b i ^ 2 = 1)).card →
        ∏ i, a i = ∏ i, b i → ‖∑ i, a i‖ = 1 → ‖∑ i, b i‖ = 1 →
        ∑ i, a i = ∑ i, b i)) ∧
    -- Pillar 3: Real-Axis Mean-Square Bound, Parseval Rigidity, Eisenstein d=6 & Order-12 Dichotomy (Lem 7.1, Props 7.2--7.3, Sec 7.4)
    ((∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 1 ≤ T → ∀ (ι : Type) (s : Finset ι)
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
        25 - 14 * Real.sqrt 3 < 1)) ∧
    -- Pillar 4: Icosahedral Joint-Class Positivity & Optimal-Transport Coupling Bound (Thm B(1),(3), Secs 4.3, 8.2, 8.6)
    ((∀ (x y : ℝ), -1 ≤ x → x ≤ 3 → -1 ≤ y → y ≤ 3 →
        x ^ 2 - x - 1 = y ^ 2 - y - 1 →
        (x - 1) ^ 2 * (x + 1) = (y - 1) ^ 2 * (y + 1) →
        (x = y ∨ (x + y = 1 ∧ x * y = -1)) ∧
        0 ≤ jointClassCost x y ∧
        (x = y → jointClassCost x y = 2 * (x + 1) * x ^ 2 * (3 - x)) ∧
        (jointClassCost x y = 0 ↔
          (x = 3 ∧ y = 3) ∨ (x = -1 ∧ y = -1) ∨ (x = 0 ∧ y = 0) ∨
          (x + y = 1 ∧ x * y = -1))) ∧
      (∀ (S : Finset (Fin 5)) (P : Fin 5 → Fin 5 → ℝ),
        (∀ i j, 0 ≤ P i j) →
        (∀ i, ∑ j : Fin 5, P i j = (a5ClassSizes i : ℝ) / 60) →
        (∀ j, ∑ i : Fin 5, P i j = (a5ClassSizes j : ℝ) / 60) →
        (∀ i j, i ≠ j → P i j ≠ 0 → i ∈ S ∧ j ∈ S) →
        let m : ℝ := ∑ i ∈ S, (a5ClassSizes i : ℝ)
        ∀ b : ℝ, (∃ i₀ ∈ S, (a5ClassSizes i₀ : ℝ) = b) →
          1 - min m (2 * (m - b)) / 60 ≤ ∑ i : Fin 5, P i i) ∧
      (∀ (u : Fin 3 → ℤ) (f : Fin 3 → ℕ),
        ∑ j : Fin 3, u j = 0 →
        (∀ j : Fin 3, Even (u j)) →
        (∀ j : Fin 3, -(f j : ℤ) ≤ u j) →
        ∑ j : Fin 3, |u j| ≤ 4 * ∑ j : Fin 3, ((f j / 2 : ℕ) : ℤ))) ∧
    -- Pillar 5: Cubic-Fibre Quartic Barrier, Exact Haar Integrals, Rank-3 Cubic Barrier & PSL₂(7) (Prop 9.1, Secs 9.2--9.5)
    (((∀ x : ℝ, -1 ≤ x → quarticMomentP x ≤ 108) ∧
        quarticMomentP (-1) = 108 ∧
        (∀ x y : ℝ, x ≠ y → (x - 1) ^ 3 - 3 * (x - 1) = (y - 1) ^ 3 - 3 * (y - 1) →
          let s := x + y
          x * y = s ^ 2 - 3 * s ∧ 0 ≤ s ∧ s ≤ 4 ∧
          quarticMomentP x + quarticMomentP y = s * (s - 1) ^ 2 * (s - 10) ∧
          quarticMomentP x + quarticMomentP y ≤ 0) ∧
        (∀ (ι : Type) (s : Finset ι) (w x y : ι → ℝ) (m : ι → Prop) [DecidablePred m],
          (∀ i ∈ s, 0 ≤ w i) →
          (∀ i ∈ s, -1 ≤ x i ∧ -1 ≤ y i) →
          (∀ i ∈ s, ¬ m i → quarticMomentP (x i) + quarticMomentP (y i) ≤ 0) →
          (∑ i ∈ s, w i = 1) →
          (∑ i ∈ s, w i * x i = 0 ∧ ∑ i ∈ s, w i * x i ^ 2 = 1 ∧
            ∑ i ∈ s, w i * x i ^ 3 = 1 ∧ ∑ i ∈ s, w i * x i ^ 4 = 3) →
          (∑ i ∈ s, w i * y i = 0 ∧ ∑ i ∈ s, w i * y i ^ 2 = 1 ∧
            ∑ i ∈ s, w i * y i ^ 3 = 1 ∧ ∑ i ∈ s, w i * y i ^ 4 = 3) →
          (1 / 6 : ℝ) ≤ ∑ i ∈ s.filter m, w i)) ∧
      ((3 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 3), (-(1 - Real.cos φ - Real.sqrt 3 * Real.sin φ) / 3) =
        Real.sqrt 3 / Real.pi - 1 / 3) ∧
      ((∀ x y : ℝ, x < y → (x - 1) ^ 3 - 3 * (x - 1) = (y - 1) ^ 3 - 3 * (y - 1) →
        oneHaarP0 x - oneHaarP0 y = (y - x) * oneHaarF (x + y) ∧
        y - x = Real.sqrt (3 * (x + y) * (4 - (x + y)))) ∧
        (∀ s : ℝ, 0 ≤ s → s ≤ 1 → Real.sqrt (3 * s * (4 - s)) * oneHaarF s ≤ 49 * Real.sqrt 21 / 72) ∧
        Real.sqrt (3 * (1 / 2) * (4 - 1 / 2)) * oneHaarF (1 / 2) = 49 * Real.sqrt 21 / 72 ∧
        (∫ q in (1 : ℝ)..2, (Real.sqrt (3 * (4 - q ^ 2)) - 2 + q) * oneHaarF (2 - q) =
          20 * Real.pi * Real.sqrt 3 / 27 - 82 / 45) ∧
        (∫ q in (1 : ℝ)..2, (4 - q - Real.sqrt (3 * (4 - q ^ 2))) * oneHaarF (2 + q) =
          188 / 45 - 20 * Real.pi * Real.sqrt 3 / 27) ∧
        (188 / 1000 : ℝ) < (5 / 3 - 88 * Real.sqrt 3 / (45 * Real.pi)) * 72 / (49 * Real.sqrt 21)) ∧
      (∀ (a b c : ℂ), ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 →
        let t := a + b + c
        let d := a * b * c
        let T := ‖t‖ ^ 2
        let x := T - 1
        let z := (a ^ 3 + b ^ 3 + c ^ 3) / d
        z = t ^ 3 / d - 3 * (x : ℂ) ∧
        (x ^ 2 - ‖t ^ 2 - 2 * d * star t‖ ^ 2 + 1) / 2 = 2 * z.re + 3 * x - 2 ∧
        (∀ (ξ : ℂ), ξ ^ 2 + ξ + 1 = 0 →
          z.re + (ξ * z).re ≤ ‖t‖ ^ 3 - 3 * x / 2)) ∧
      (∀ (t d : ℂ), ‖d‖ = 1 → rank3CubicG t d ≤ 27 / 16) ∧
      (∀ (a b c : ℂ), ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 →
        let t := a + b + c
        let t' := a + omega3 * b + omega3 ^ 2 * c
        let d := a * b * c
        rank3CubicG t d + rank3CubicG t' d = -((‖t‖ ^ 2 - ‖t'‖ ^ 2) ^ 2) / 3) ∧
      (let a := zeta7
       let t := a + a ^ 2 + a ^ 4
       let v : ℝ := (a ^ 2 + a ^ 5).re
       v ^ 3 + v ^ 2 - 2 * v - 1 = 0 ∧
       psl27PolyQ (2 * a - t) - psl27PolyQ t = 68 + 36 * v ∧
       0 < 68 + 36 * v)) ∧
    -- Pillar 6: Mod-3 Fourier Divisor Quantization, Cyclic Affine Stabilizers & Tate Gauss-Sum Multiplicativity (Thms D, 11.1, Secs 10--11)
    ((∀ (d : (Fin 2 → ZMod 3) → ZMod 3), isLineHomogeneous d →
        (∀ a : Fin 2 → ZMod 3,
          ((f32ThreeC d a : ZMod 3)) =
            -(∑ j : Fin 4, d (f32LineReps j) ^ 2) +
              2 * f32Dot a (fun i => ∑ j : Fin 4, d (f32LineReps j) * f32LineReps j i)) ∧
        (isNonlinearF32 d ↔ (fun i => ∑ j : Fin 4, d (f32LineReps j) * f32LineReps j i) ≠ 0) ∧
        (isNonlinearF32 d →
          ∀ (u v' : (Fin 2 → ZMod 3) → ℤ),
            (∀ a, 3 * v' a = ∑ b : Fin 2 → ZMod 3, f32ThreeC d b * u (a + b)) →
            (3 : ℤ) ∣ ∑ a : Fin 2 → ZMod 3, u a) ∧
        (isNonlinearF32 d →
          ∃ (a₀ : Fin 2 → ZMod 3) (w : Fin 2 → ZMod 3), w ≠ 0 ∧
            ∀ v : Fin 2 → ZMod 3,
              d v - f32Dot a₀ v =
                if v = w then 1 else if v = (fun i => 2 * w i) then 2 else 0)) ∧
      (∀ (w : Fin 2 → ZMod 3) (m : (Fin 2 → ZMod 3) → ℕ) (b : ℕ),
        w ≠ 0 → 1 ≤ b →
        let r0 : ℕ := ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod 3 => f32Dot a w = 0), m a
        let r1 : ℕ := ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod 3 => f32Dot a w = 1), m a
        (r0 : ℤ) - (r1 : ℤ) = 3 * ((m 0 : ℤ) + (b : ℤ)) →
        3 ≤ r0 ∧ ∃ a : Fin 2 → ZMod 3, a ≠ 0 ∧ f32Dot a w = 0 ∧ 2 ≤ m a) ∧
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
        1 ≤ b ∧ ∃ j : Fin l, b < ordP j)) := by
  have h1 := ArtinHolomorphy.t01_group_classes_and_affine_section_exclusions
  have h2 := ArtinHolomorphy.t02_stabilizer_comparison_and_auxiliary_tower_limit
  have h3 := ArtinHolomorphy.t03_strong_transfer_algebra_and_theorem_a_assembly
  have h4 := ArtinHolomorphy.t04_icosahedral_lifts_cube_alignment_and_joint_classes
  have h5 := ArtinHolomorphy.t05_primitive_symplectic_planes_and_theorem_5_1
  have h6 := ArtinHolomorphy.t06_primitive_blocks_alternating_test_and_sectional_ranks
  have h7 := ArtinHolomorphy.t07_real_axis_mean_square_parseval_and_order_twelve
  have h8 := ArtinHolomorphy.t08_icosahedral_q_group_densities_outer_s5_and_cubic_cost
  have h9 := ArtinHolomorphy.t09_cubic_fibre_quartic_barrier_and_haar_integrals
  have h10 := ArtinHolomorphy.t10_rank_three_determinant_densities_and_psl2_7
  have h11 := ArtinHolomorphy.t11_noncyclic_f26_t_obstruction_and_triple_zeros
  have h12 := ArtinHolomorphy.t12_cyclic_stabilizers_tate_epsilon_and_shared_zeros
  refine ⟨⟨h1.1, h1.2.1, ?_, h1.2.2.2.2, h2.2.1, h3.1, h3.2.1⟩,
    ⟨h5.1, ?_, h5.2.2.1, ?_, h6.1, h6.2.1⟩,
    h7,
    ⟨h4.2.2.2, h8.1, h8.2.2.2.2⟩,
    ⟨⟨h9.1.1, h9.1.2.1, h9.1.2.2.2.1, h9.1.2.2.2.2⟩, h9.2.1, h9.2.2,
      h10.1, h10.2.2.1, h10.2.2.2.1, h10.2.2.2.2.2.2.2.2.2.2.1⟩,
    ⟨h11.2.1, h11.2.2.2.1, h12.1, h12.2.1, h12.2.2.1, h12.2.2.2.1⟩⟩
  · intro G _ _
    exact ⟨(h1.2.2.2.1 G).1, (h1.2.2.2.1 G).2.2.1, (h1.2.2.2.1 G).2.2.2.1, (h1.2.2.2.1 G).2.2.2.2⟩
  · intro H _ _ hsol hsm h2s
    rintro ⟨dim, act, form, hdim, hfaith, hsimp, hal, har, halt, hnd, hinv⟩
    exact (h5.2.1 H hsol hsm h2s).false ⟨dim, hdim, act, hfaith, hsimp, form, hal, har, halt, hnd, hinv⟩
  · intro p H _ _ hp hcop hodd2 h2s hord
    rintro ⟨dim, act, form, hdim, hfaith, hsimp, hal, har, halt, hnd, hinv⟩
    exact (h6.2.2.2.1 p H hp hcop hodd2 h2s hord).false ⟨dim, hdim, act, hfaith, hsimp, form, hal, har, halt, hnd, hinv⟩

end ArtinHolomorphyTarget
