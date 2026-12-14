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
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace ArtinHolomorphy

open scoped BigOperators Matrix

/-! ## Section 1: Finite Group Invariants, Five Solvable Classes, and Affine Sections -/

/-- A finite group is a `{2, 3}`-group ("small group" in §1.2). -/
def IsSmallGroup (G : Type*) [Group G] : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p = 2 ∨ p = 3

/-- The Fitting subgroup `Fit(G)`: join of all nilpotent normal subgroups. -/
def fittingSubgroup (G : Type*) [Group G] : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ Group.IsNilpotent N}

/-- The largest normal `𝒫`-subgroup `O_𝒫(G)`. -/
def coreOnPrimes (P : Set ℕ) (G : Type*) [Group G] : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ ∀ p : ℕ, p.Prime → p ∣ Nat.card N → p ∈ P}

/-- The Fitting-quotient exponent `e(G) = exp(G / Fit(G))` divides `m`. -/
def FitQuotExpDivides (G : Type*) [Group G] (m : ℕ) : Prop :=
  ∀ g : G, g ^ m ∈ fittingSubgroup G

/-- `H` occurs as a section (quotient of a subgroup) of `G`. -/
def IsSectionOf (H : Type*) [Group H] (G : Type*) [Group G] : Prop :=
  ∃ (K : Subgroup G) (N : Subgroup K) (_ : N.Normal), Nonempty ((K ⧸ N) ≃* H)

/-- Class `ℬ` (§1.2): `B₀ × ∏_{p ≥ 5} P_p` with `B₀` small and `e(B₀) ∣ 6`. -/
def InClassB (G : Type*) [Group G] : Prop :=
  Group.IsSolvable G ∧
  Group.IsNilpotent (coreOnPrimes {p | 5 ≤ p} G) ∧
  (coreOnPrimes {2, 3} G) ⊔ (coreOnPrimes {p | 5 ≤ p} G) = ⊤ ∧
  (∀ r ∈ coreOnPrimes {2, 3} G, ∀ s ∈ coreOnPrimes {p | 5 ≤ p} G, r * s = s * r) ∧
  FitQuotExpDivides G 6

/-- Class `𝒞` (§1.2): `G ∈ ℬ` with abelian Sylow `3`-subgroup in `G / Fit(G)`. -/
def InClassC (G : Type*) [Group G] : Prop :=
  InClassB G ∧
  ∀ (P : Sylow 3 G) (x y : P),
    (x : G) * (y : G) * (x : G)⁻¹ * (y : G)⁻¹ ∈ fittingSubgroup G

/-- Class `𝒪` (§1.2): `(∏_{p ≥ 5} P_p) ⋊ B₀` with `B₀` small, `e(B₀) ∣ 12`, and `B₀` acting
on `∏_{p ≥ 5} P_p` through an elementary abelian `2`-group. -/
def InClassO (G : Type*) [Group G] : Prop :=
  Group.IsSolvable G ∧
  Group.IsNilpotent (coreOnPrimes {p | 5 ≤ p} G) ∧
  ∃ B₀ : Subgroup G,
    IsSmallGroup B₀ ∧
    (coreOnPrimes {p | 5 ≤ p} G) ⊔ B₀ = ⊤ ∧
    (∀ b ∈ B₀, ∀ x ∈ coreOnPrimes {p | 5 ≤ p} G, b ^ 2 * x * (b ^ 2)⁻¹ = x) ∧
    FitQuotExpDivides B₀ 12

/-- Class `ℐ` (§1.2): normal Sylow `5`-subgroup, `3 ∤ |G / R_G|`, elementary abelian Sylow
`2`-subgroups in `G / R_G`, and `2`- and `3`-parts of `e(G)` dividing `4` and `3`. -/
def InClassI (G : Type*) [Group G] : Prop :=
  Group.IsSolvable G ∧
  (∀ P : Sylow 5 G, (P : Subgroup G).Normal) ∧
  ¬ (3 ∣ (coreOnPrimes {2, 3} G).index) ∧
  (∀ (P : Sylow 2 G) (x : P), (x : G) ^ 2 ∈ coreOnPrimes {2, 3} G) ∧
  (∀ (P : Sylow 2 G) (x : P), (x : G) ^ 4 ∈ fittingSubgroup G) ∧
  (∀ (P : Sylow 3 G) (x : P), (x : G) ^ 3 ∈ fittingSubgroup G)

/-- Class `𝒥` (§1.2): `(B₀ × P₅) ⋊ Q` with `B₀` small, `e(B₀) ∣ 6`, `P₅` a `5`-group,
and `Q` a solvable `{≥ 7}`-group. -/
def InClassJ (G : Type*) [Group G] : Prop :=
  Group.IsSolvable G ∧
  ∃ (B₀ P₅ Q : Subgroup G),
    IsSmallGroup B₀ ∧
    IsPGroup 5 P₅ ∧
    (∀ p : ℕ, p.Prime → p ∣ Nat.card Q → 7 ≤ p) ∧
    (B₀ ⊔ P₅).Normal ∧
    (∀ b ∈ B₀, ∀ x ∈ P₅, b * x = x * b) ∧
    (B₀ ⊔ P₅) ⊔ Q = ⊤ ∧
    FitQuotExpDivides B₀ 6

/-- Affine section `(p, d)` (§2.1): faithful irreducible action of `C_d` (`p ∤ d`) on a
nontrivial elementary abelian `p`-group `V = (ZMod p)^n`. -/
def HasAffineSection (G : Type*) [Group G] (p d : ℕ) : Prop :=
  p.Prime ∧ 1 ≤ d ∧ Nat.Coprime p d ∧
  ∃ (n : ℕ) (φ : Multiplicative (ZMod d) →* MulAut (Multiplicative (Fin n → ZMod p))),
    1 ≤ n ∧
    Function.Injective φ ∧
    (∀ W : Subgroup (Multiplicative (Fin n → ZMod p)),
      (∀ c, W.map (φ c).toMonoidHom = W) → W = ⊥ ∨ W = ⊤) ∧
    IsSectionOf ((Multiplicative (Fin n → ZMod p)) ⋊[φ] (Multiplicative (ZMod d))) G

/-! ### Concrete Field `𝔽₄`, Extraspecial `T` (Order 27, Exponent 3), and `𝔽₂⁶ ⋊ T` -/

/-- Concrete four-element field `𝔽₄ = 𝔽₂[ω] / (ω² + ω + 1)`. -/
@[ext]
structure F4 where
  c0 : ZMod 2
  c1 : ZMod 2
  deriving DecidableEq

/-- Primitive cube root `ω ∈ 𝔽₄`. -/
def f4Omega : F4 := ⟨0, 1⟩

instance : Zero F4 := ⟨⟨0, 0⟩⟩
instance : One F4 := ⟨⟨1, 0⟩⟩
instance : Add F4 := ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1⟩⟩
instance : Neg F4 := ⟨fun x => x⟩
instance : Sub F4 := ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1⟩⟩
instance : Mul F4 := ⟨fun x y => ⟨x.c0 * y.c0 + x.c1 * y.c1, x.c0 * y.c1 + x.c1 * y.c0 + x.c1 * y.c1⟩⟩

instance : Fintype F4 where
  elems := {⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩}
  complete x := by
    rcases x with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> decide

instance : CommRing F4 where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul := nsmulRec
  add_comm a b := by ext <;> exact add_comm _ _
  zsmul := zsmulRec
  neg_add_cancel a := by
    rcases a with ⟨a0, a1⟩; fin_cases a0 <;> fin_cases a1 <;> decide
  mul_assoc a b c := by
    rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩; rcases c with ⟨c0, c1⟩
    fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;>
      fin_cases c0 <;> fin_cases c1 <;> decide
  one_mul a := by
    rcases a with ⟨a0, a1⟩; fin_cases a0 <;> fin_cases a1 <;> decide
  mul_one a := by
    rcases a with ⟨a0, a1⟩; fin_cases a0 <;> fin_cases a1 <;> decide
  left_distrib a b c := by
    rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩; rcases c with ⟨c0, c1⟩
    fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;>
      fin_cases c0 <;> fin_cases c1 <;> decide
  right_distrib a b c := by
    rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩; rcases c with ⟨c0, c1⟩
    fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;>
      fin_cases c0 <;> fin_cases c1 <;> decide
  zero_mul a := by
    rcases a with ⟨a0, a1⟩; fin_cases a0 <;> fin_cases a1 <;> decide
  mul_zero a := by
    rcases a with ⟨a0, a1⟩; fin_cases a0 <;> fin_cases a1 <;> decide
  mul_comm a b := by
    rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
    fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;> decide
  sub_eq_add_neg a b := rfl

/-- Power `ω^k` indexed by `k : ZMod 3`. -/
def f4OmegaPow (k : ZMod 3) : F4 :=
  if k = 0 then 1 else if k = 1 then f4Omega else f4Omega * f4Omega

/-- The nonabelian extraspecial group `T` of order `27` and exponent `3` (Heisenberg group
over `𝔽₃`): `(a₁, b₁, c₁) * (a₂, b₂, c₂) = (a₁ + a₂, b₁ + b₂, c₁ + c₂ + a₁ b₂)`. -/
@[ext]
structure ExtraSpecialT where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
  deriving DecidableEq

instance : Fintype ExtraSpecialT :=
  Fintype.ofEquiv (ZMod 3 × ZMod 3 × ZMod 3)
    { toFun := fun x => ⟨x.1, x.2.1, x.2.2⟩
      invFun := fun x => (x.a, x.b, x.c)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance : Group ExtraSpecialT where
  one := ⟨0, 0, 0⟩
  mul x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩
  inv x := ⟨-x.a, -x.b, -x.c + x.a * x.b⟩
  mul_assoc x y z := by
    apply ExtraSpecialT.ext
    · change (x.a + y.a) + z.a = x.a + (y.a + z.a); ring
    · change (x.b + y.b) + z.b = x.b + (y.b + z.b); ring
    · change (x.c + y.c + x.a * y.b) + z.c + (x.a + y.a) * z.b =
        x.c + (y.c + z.c + y.a * z.b) + x.a * (y.b + z.b); ring
  one_mul x := by
    apply ExtraSpecialT.ext
    · change 0 + x.a = x.a; ring
    · change 0 + x.b = x.b; ring
    · change 0 + x.c + 0 * x.b = x.c; ring
  mul_one x := by
    apply ExtraSpecialT.ext
    · change x.a + 0 = x.a; ring
    · change x.b + 0 = x.b; ring
    · change x.c + 0 + x.a * 0 = x.c; ring
  inv_mul_cancel x := by
    apply ExtraSpecialT.ext
    · change -x.a + x.a = 0; ring
    · change -x.b + x.b = 0; ring
    · change (-x.c + x.a * x.b) + x.c + (-x.a) * x.b = 0; ring

/-- Faithful irreducible action of `ExtraSpecialT` on `𝔽₄³ ≅ 𝔽₂⁶`:
`((a, b, c) • v)_i = ω^(c - a (i + b)) * v_{i + b}`. -/
def f26ActFun (g : ExtraSpecialT) (v : ZMod 3 → F4) : ZMod 3 → F4 :=
  fun i => f4OmegaPow (g.c - g.a * (i + g.b)) * v (i + g.b)

lemma f4OmegaPow_add (r s : ZMod 3) :
    f4OmegaPow (r + s) = f4OmegaPow r * f4OmegaPow s := by
  fin_cases r <;> fin_cases s <;> decide

lemma f4OmegaPow_zero : f4OmegaPow 0 = 1 := rfl

/-- Automorphism action of `ExtraSpecialT` on `Multiplicative (ZMod 3 → F4)`. -/
def f26Action : ExtraSpecialT →* MulAut (Multiplicative (ZMod 3 → F4)) where
  toFun g :=
    { toFun := fun v => Multiplicative.ofAdd (f26ActFun g (Multiplicative.toAdd v))
      invFun := fun v => Multiplicative.ofAdd (f26ActFun g⁻¹ (Multiplicative.toAdd v))
      left_inv := fun v => by
        change Multiplicative.ofAdd (f26ActFun g⁻¹ (f26ActFun g (Multiplicative.toAdd v))) = v
        apply Multiplicative.toAdd.injective
        funext i
        simp only [f26ActFun, ← mul_assoc, ← f4OmegaPow_add, toAdd_ofAdd]
        have hidx : i + g⁻¹.b + g.b = i := by
          change i + (-g.b) + g.b = i; ring
        have hexp : g⁻¹.c - g⁻¹.a * (i + g⁻¹.b) + (g.c - g.a * (i + g⁻¹.b + g.b)) = 0 := by
          change (-g.c + g.a * g.b) - (-g.a) * (i + -g.b) + (g.c - g.a * (i + -g.b + g.b)) = 0
          ring
        rw [hexp, hidx, f4OmegaPow_zero, one_mul]
      right_inv := fun v => by
        change Multiplicative.ofAdd (f26ActFun g (f26ActFun g⁻¹ (Multiplicative.toAdd v))) = v
        apply Multiplicative.toAdd.injective
        funext i
        simp only [f26ActFun, ← mul_assoc, ← f4OmegaPow_add, toAdd_ofAdd]
        have hidx : i + g.b + g⁻¹.b = i := by
          change i + g.b + (-g.b) = i; ring
        have hexp : g.c - g.a * (i + g.b) + (g⁻¹.c - g⁻¹.a * (i + g.b + g⁻¹.b)) = 0 := by
          change g.c - g.a * (i + g.b) + ((-g.c + g.a * g.b) - (-g.a) * (i + g.b + -g.b)) = 0
          ring
        rw [hexp, hidx, f4OmegaPow_zero, one_mul]
      map_mul' := fun u v => by
        apply Multiplicative.toAdd.injective
        funext i
        simp only [toAdd_mul, toAdd_ofAdd, Pi.add_apply, f26ActFun, mul_add] }
  map_one' := by
    apply MulEquiv.ext; intro v
    change Multiplicative.ofAdd (f26ActFun 1 (Multiplicative.toAdd v)) = v
    apply Multiplicative.toAdd.injective
    funext i
    change f4OmegaPow (0 - 0 * (i + 0)) * Multiplicative.toAdd v (i + 0) = Multiplicative.toAdd v i
    simp [f4OmegaPow_zero]
  map_mul' g h := by
    apply MulEquiv.ext; intro v
    change Multiplicative.ofAdd (f26ActFun (g * h) (Multiplicative.toAdd v)) =
      Multiplicative.ofAdd (f26ActFun g (f26ActFun h (Multiplicative.toAdd v)))
    apply Multiplicative.toAdd.injective
    funext i
    simp only [toAdd_ofAdd, f26ActFun, ← mul_assoc, ← f4OmegaPow_add]
    have hidx : i + (g * h).b = i + g.b + h.b := by
      change i + (g.b + h.b) = i + g.b + h.b; ring
    have hexp : (g * h).c - (g * h).a * (i + (g * h).b) =
        g.c - g.a * (i + g.b) + (h.c - h.a * (i + g.b + h.b)) := by
      change (g.c + h.c + g.a * h.b) - (g.a + h.a) * (i + (g.b + h.b)) =
        g.c - g.a * (i + g.b) + (h.c - h.a * (i + g.b + h.b))
      ring
    rw [hexp, hidx]

/-- The noncyclic degree-64 affine obstruction group `𝔽₂⁶ ⋊ T` of order `1728` (Theorem D). -/
abbrev F26SemidirectT := (Multiplicative (ZMod 3 → F4)) ⋊[f26Action] ExtraSpecialT

/-- Effective action of `H / ker φ` on `N` (§3.5). -/
def effectiveAction {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N) :
    (H ⧸ φ.ker) →* MulAut N :=
  QuotientGroup.lift φ.ker φ (fun _ hx => hx)

/-- `J`-stable filtration of a finite abelian group `N` whose successive effective affine
quotients lie in class `ℬ` (§3.5). -/
def HasClassBFiltration {N H : Type} [CommGroup N] [Group H]
    (φ : H →* MulAut N) (J : Subgroup H) : Prop :=
  ∃ (m : ℕ) (K : Fin (m + 1) → Subgroup N),
    K 0 = ⊥ ∧ K (Fin.last m) = ⊤ ∧
    (∀ i : Fin m, K i.castSucc ≤ K i.succ) ∧
    (∀ (i : Fin (m + 1)) (j : J) (x : N), x ∈ K i → φ j.1 x ∈ K i) ∧
    ∀ i : Fin m,
      ∃ (Q : Type) (_ : Group Q) (_ : Fintype Q)
        (ψ : J →* Q)
        (α : Q →* MulAut (K i.succ ⧸ (K i.castSucc).subgroupOf (K i.succ))),
        Function.Surjective ψ ∧
        Function.Injective α ∧
        (∀ (j : J) (x : K i.succ) (hx : φ j.1 x.1 ∈ K i.succ),
          α (ψ j) (QuotientGroup.mk x) = QuotientGroup.mk ⟨φ j.1 x.1, hx⟩) ∧
        InClassB ((K i.succ ⧸ (K i.castSucc).subgroupOf (K i.succ)) ⋊[α] Q)

/-- A finite group `G` is metacyclic: it has a cyclic normal subgroup with cyclic quotient (§6.2). -/
def IsMetacyclic (G : Type*) [Group G] : Prop :=
  ∃ (N : Subgroup G) (_ : N.Normal), IsCyclic N ∧ IsCyclic (G ⧸ N)

/-- A finite `𝔽_p[H]`-module `(V, ρ)` carries a faithful simple nondegenerate `H`-invariant
alternating form `B : V → V → ZMod p` (§§5.1, 5.3, 6.4). -/
structure FaithfulSimpleSymplecticMod (p : ℕ) (H : Type) [Group H] where
  /-- Dimension `n` of `V = (ZMod p)^n`. -/
  dim : ℕ
  dim_pos : 1 ≤ dim
  /-- Linear action of `H` on `(ZMod p)^dim`. -/
  act : H →* MulAut (Multiplicative (Fin dim → ZMod p))
  /-- Faithfulness of the action. -/
  faithful : Function.Injective act
  /-- Simplicity: no nontrivial proper `H`-invariant subgroup. -/
  simple : ∀ W : Subgroup (Multiplicative (Fin dim → ZMod p)),
    (∀ h : H, W.map (act h).toMonoidHom = W) → W = ⊥ ∨ W = ⊤
  /-- Alternating bilinear form `B` over `ZMod p`. -/
  form : (Fin dim → ZMod p) → (Fin dim → ZMod p) → ZMod p
  form_add_left : ∀ u v w, form (u + v) w = form u w + form v w
  form_add_right : ∀ u v w, form u (v + w) = form u v + form u w
  form_alt : ∀ v, form v v = 0
  form_nondeg : ∀ u, (∀ v, form u v = 0) → u = 0
  form_inv : ∀ (h : H) (u v : Fin dim → ZMod p),
    form (Multiplicative.toAdd (act h (Multiplicative.ofAdd u)))
      (Multiplicative.toAdd (act h (Multiplicative.ofAdd v))) = form u v

/-- Finite Tate Gauss sum `∑_{u ∈ (ℤ/p^a ℤ)ˣ} μ(u)⁻¹ ψ(u)` at conductor `a ≥ 2` (§11.2). -/
noncomputable def tateCharSum {p a : ℕ} [NeZero (p ^ a)]
    (μ : (ZMod (p ^ a))ˣ →* ℂˣ) (ψ : Multiplicative (ZMod (p ^ a)) →* ℂˣ) : ℂ :=
  ∑ u : (ZMod (p ^ a))ˣ, ((μ u)⁻¹ : ℂ) * (ψ (Multiplicative.ofAdd (u : ZMod (p ^ a))) : ℂ)

/-! ## Section 2: Strong Base-Change Transfer Interface (Theorem A, §3) -/

/-- Minimal transfer interface packaging the external automorphic base-change building blocks
of §§2.3–3.4 (cyclic prime-degree Arthur–Clozel, nonnormal cubic JPSS, `A_4` quartic Wang,
rank-specific stabilizer descent, and Proposition 3.1 quadratic-determinant descent).
The type `StrongChange G H` records that strong isobaric base change exists from `L^G` to `L^H`
for the fixed rank/duality regime. -/
structure BaseChangeTransferSystem where
  /-- Predicate recording availability of strong base change from `L^G` to `L^H`. -/
  StrongChange : ∀ (G : Type) [Group G] [Finite G], Subgroup G → Prop
  /-- Reflexivity: identity base change `E → E`. -/
  refl : ∀ (G : Type) [Group G] [Finite G], StrongChange G ⊤
  /-- Transitivity along nested subgroups `K ≤ H ≤ G`. -/
  trans : ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G) (K : Subgroup H),
    StrongChange G H → StrongChange H K → StrongChange G (K.map H.subtype)
  /-- Transfer through a quotient by a normal subgroup `N ≤ H`. -/
  of_quotient : ∀ (G : Type) [Group G] [Finite G] (N H : Subgroup G) [N.Normal],
    N ≤ H → StrongChange (G ⧸ N) (H.map (QuotientGroup.mk' N)) → StrongChange G H
  /-- Transport across group isomorphisms. -/
  of_mulEquiv : ∀ (G G' : Type) [Group G] [Finite G] [Group G'] [Finite G']
    (e : G ≃* G') (H : Subgroup G),
    StrongChange G' (H.map e.toMonoidHom) → StrongChange G H
  /-- Cyclic prime-degree transfer (Arthur–Clozel). -/
  cyclic_prime : ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
    H.Normal → H.index.Prime → StrongChange G H
  /-- Nonnormal cubic and `A_4` quartic transfers (JPSS, Wang). -/
  deg_le_four : ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
    H.index ≤ 4 → StrongChange G H
  /-- Noncyclic stabilizer descent when all proper subgroups `B < H` have strong change
  and no obstruction prevents character correction (§3.2). -/
  noncyclic_descent : ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
    (∀ B : Subgroup H, B < ⊤ → StrongChange G (B.map H.subtype)) →
    ¬ IsCyclic H →
    (∀ (J : Subgroup H), J.Normal → J.index.Prime →
      (∃ (P : Sylow J.index H), (P : Subgroup H) < ⊤) ∨
      ¬ (∃ a b : H, Subgroup.closure {a, b} = ⊤)) →
    StrongChange G H

/-! ## Section 3: Roots of Unity, `A_5` & `PSL₂(7)` Character Data, and Moment Polynomials -/

/-- Primitive cube root of unity `ω = e^{2πi/3}`. -/
noncomputable def omega3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

/-- Primitive seventh root of unity `ζ_7 = e^{2πi/7}`. -/
noncomputable def zeta7 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)

/-- Conjugacy class sizes of `A_5`: `(1, 15, 20, 12, 12)` summing to `60`. -/
def a5ClassSizes : Fin 5 → ℕ := ![1, 15, 20, 12, 12]

/-- The two ordinary `3`-dimensional irreducible characters of `A_5` (§4). -/
noncomputable def a5Char3 : Fin 5 → ℝ :=
  ![3, -1, 0, (1 + Real.sqrt 5) / 2, (1 - Real.sqrt 5) / 2]

noncomputable def a5Char3' : Fin 5 → ℝ :=
  ![3, -1, 0, (1 - Real.sqrt 5) / 2, (1 + Real.sqrt 5) / 2]

/-- The ordinary `4`-dimensional and `5`-dimensional irreducible characters of `A_5` (§4). -/
def a5Char4 : Fin 5 → ℝ := ![4, 0, 1, -1, -1]
def a5Char5 : Fin 5 → ℝ := ![5, 1, -1, 0, 0]

/-- Joint-class recognition log-coefficient polynomial from Eq. (4.2) (§4.3). -/
def jointClassCost (x y : ℝ) : ℝ :=
  2 + 2 * (x + y) + 4 * x * y - 2 * (x ^ 2 - x - 1) ^ 2

/-- Quartic cubic-fibre moment polynomial `P(x) = -x (x - 5)² (x + 4)` (Prop. 9.1, §9.1). -/
def quarticMomentP (x : ℝ) : ℝ := -x * (x - 5) ^ 2 * (x + 4)

/-- One-Haar moment polynomial `P_0(X) = (-20 X + 21 X² - 2 X⁴) / 9` (§9.2). -/
noncomputable def oneHaarP0 (x : ℝ) : ℝ := (-20 * x + 21 * x ^ 2 - 2 * x ^ 4) / 9

/-- One-Haar difference factor `f(s) = (4 - s) (2 (s - 1)² + 3) / 9` (§9.2). -/
noncomputable def oneHaarF (s : ℝ) : ℝ := (4 - s) * (2 * (s - 1) ^ 2 + 3) / 9

/-- Conjugacy class sizes of `PSL₂(7)` of order `168`: `(1, 21, 56, 42, 24, 24)` (§9.5). -/
def psl27ClassSizes : Fin 6 → ℕ := ![1, 21, 56, 42, 24, 24]

/-- Rank-3 cubic test function `g(t, d) = 2 Re(t³ / d) - |t|⁴` (§9.4). -/
noncomputable def rank3CubicG (t d : ℂ) : ℝ := 2 * (t ^ 3 / d).re - (‖t‖ ^ 2) ^ 2

/-- Quadratic sign-flip test polynomial `Q(t) = |t|⁴ + 6 |t|² + (52 - 12 |t|²) Re(t)` (§9.5). -/
noncomputable def psl27PolyQ (t : ℂ) : ℝ := ‖t‖ ^ 4 + 6 * ‖t‖ ^ 2 + (52 - 12 * ‖t‖ ^ 2) * t.re

/-! ## Section 4: `𝔽₃²` Line Representatives (§10) and Cyclic Affine Actions `𝔽₃² ⋊ C_4`, `𝔽₂⁶ ⋊ C_9` (§11) -/

/-- The four line representatives in `𝔽₃²`: `(1,0), (0,1), (1,1), (1,-1)` (§10.1). -/
def f32LineReps : Fin 4 → (Fin 2 → ZMod 3) :=
  ![![1, 0], ![0, 1], ![1, 1], ![1, 2]]

/-- Standard dot product on `𝔽₃²`. -/
def f32Dot (a v : Fin 2 → ZMod 3) : ZMod 3 := a 0 * v 0 + a 1 * v 1

/-- Homogeneity on lines in `𝔽₃²`: `d(t v) = t d(v)`. -/
def IsLineHomogeneous (d : (Fin 2 → ZMod 3) → ZMod 3) : Prop :=
  ∀ (t : ZMod 3) (v : Fin 2 → ZMod 3), d (fun i => t * v i) = t * d v

/-- Nonlinearity of a function `𝔽₃² → 𝔽₃`. -/
def IsNonlinearF32 (d : (Fin 2 → ZMod 3) → ZMod 3) : Prop :=
  ¬ ∃ a : Fin 2 → ZMod 3, ∀ v, d v = f32Dot a v

/-- Integer Fourier coefficient `3 c_a = m_a - 1` from Eq. (10.1) (§10.1). -/
def f32ThreeC (d : (Fin 2 → ZMod 3) → ZMod 3) (a : Fin 2 → ZMod 3) : ℤ :=
  ((Finset.univ.filter (fun j : Fin 4 => f32Dot a (f32LineReps j) = d (f32LineReps j))).card : ℤ) - 1

/-- Concrete matrix `M_4 = [[0, -1], [1, 0]]` of order `4` on `𝔽₃²` (§11). -/
def matC4 : Matrix (Fin 2) (Fin 2) (ZMod 3) := ![![0, 2], ![1, 0]]

/-- Companion matrix of the primitive polynomial `x⁶ + x + 1` over `𝔽₂`. -/
def matF64Gen : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of fun i j =>
    if i.val = 0 then (if j.val = 5 then 1 else 0)
    else if i.val = 1 then (if j.val = 0 ∨ j.val = 5 then 1 else 0)
    else if j.val + 1 = i.val then 1 else 0

/-- Matrix `M_9 = matF64Gen ^ 7` of exact order `9` acting freely on `𝔽₂⁶ \ {0}` (§11). -/
def matC9 : Matrix (Fin 6) (Fin 6) (ZMod 2) := matF64Gen ^ 7

end ArtinHolomorphy
