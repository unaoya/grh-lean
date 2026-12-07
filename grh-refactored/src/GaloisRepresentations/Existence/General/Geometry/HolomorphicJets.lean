module

public import GaloisRepresentations.Existence.General.Geometry.LineBundles
public import Foundations.LinearAlgebra.General.Topology
public import GaloisRepresentations.Existence.General.Geometry.PointFunctionDescent

/-!
# First-order jets of families of complex points

`Existence.IsJet` specifies a point over a trivial square-zero extension. The condition compares
evaluation on local functions with the differential of their pullback along the family.
The file also defines holomorphic families and immersions and proves the existence of their jets.
-/

open Existence MatrixAlgebra

@[expose] public section

namespace Existence

open CategoryTheory AlgebraicGeometry MonoidalCategory PointFn

noncomputable section ValuativeArcs

/-! ### Valuation rings of `ℂ` and sections over them -/

/-- A valuation ring O with fraction field ℂ, given with its algebra map O → ℂ, together with the
generic point Spec ℂ → Spec O, which is the morphism induced by O → ℂ. -/
class ValuativeArc (O : Type) [CommRing.{0} O] extends
    Algebra O ℂ, IsDomain O, ValuationRing O, IsFractionRing O ℂ where
  /-- The generic point `Spec ℂ ⟶ Spec O`. -/
  genericPt : Spec ⟨ℂ⟩ ⟶ Spec ⟨O⟩
  /-- The generic point is the morphism induced by the algebra map `O → ℂ`. -/
  genericPt_eq : genericPt = specMap algebraMap := by rfl

-- The projection ranks low, so that other algebra structures on `ℂ` are found first.
attribute [instance 100] ValuativeArc.toAlgebra

attribute [instance 10] ValuativeArc.toIsDomain ValuativeArc.toValuationRing

instance : ValuativeArc ℂ where
  genericPt := 𝟙 _
  genericPt_eq := by simp [specMap]

instance (V : ValuationSubring ℂ) : ValuativeArc V := ⟨_, rfl⟩

end ValuativeArcs

section JetDefinition

variable {X : Scheme} {P : Type} {M : Type _} [FinComplexSpace.{0} P]
  [AddCommGroup M] [Module ℂ M] [Module ℂᵐᵒᵖ M] [IsCentralScalar ℂ M]
  (φ : P → (Spec ⟨ℂ⟩ ⟶ X)) (w₀ : P)

/-- τ is a jet of the family φ at w₀ for ℓ. Here τ : Spec(ℂ ⊕ M) → X is a point of X over the
trivial square-zero extension ℂ ⊕ M of ℂ by the ℂ-module M, and ℓ sends differentials on P to M. The
condition: τ lands in every open U that contains φ(w₀), and s(τ) = s(φ w₀) + ℓ(d(s ∘ φ) at w₀) for
every section s of the structure sheaf over U. -/
def IsJet (ℓ : (P →ₗ[ℂ] ℂ) →ₗ[ℂ] M) (τ : Spec ⟨TrivSqZeroExt ℂ M⟩ ⟶ X) : Prop :=
  ∀ (U : X.Opens) (s : Γ(X, U)), LandsIn (φ w₀) U → LandsIn τ U ∧
    PointFn.ofSection s ⟨TrivSqZeroExt ℂ M⟩ τ = .inl (PointFn.ofSection s ⟨ℂ⟩ (φ w₀)) +
      .inr (ℓ (fderiv ℂ (fun w : P ↦ PointFn.ofSection s ⟨ℂ⟩ (φ w)) w₀))

end JetDefinition

section Germs

variable {X : Scheme} {T : Type _} {P : Type} [FinComplexSpace.{0} P]
  (φ : P → (Spec ⟨ℂ⟩ ⟶ X)) (w₀ : P)

/-! ### Holomorphic families of points and their jets -/

/-- For a family φ : T → X(ℂ) of complex points of the scheme X, a point w₀ of the space T and a
property Q of functions T → ℂ: for each open U of X containing φ(w₀) and each function f on the
points of X that is regular on U (at the points landing in U, f is given by a section over U), φ(w)
lies in U for w near w₀, and the function f ∘ φ satisfies Q. -/
def HasGermAt [TopologicalSpace T] (Q : (T → ℂ) → Prop) (φ : T → (Spec ⟨ℂ⟩ ⟶ X)) (w₀ : T) : Prop :=
  ∀ ⦃U : X.Opens⦄ ⦃f : PointFn X⦄, f.IsRegularOn U → LandsIn (φ w₀) U →
    (∀ᶠ w : T in nhds w₀, LandsIn (φ w) U) ∧ Q fun w : T ↦ f ⟨ℂ⟩ (φ w)

/-- The family φ : P → X(ℂ) of complex points of the scheme X, P a finite-dimensional complex
space, is holomorphic at w₀: functions regular near φ(w₀) pull back to functions analytic at w₀. -/
abbrev HolomorphicAt : Prop := HasGermAt (fun g : P → ℂ ↦ AnalyticAt ℂ g w₀) φ w₀

/-- φ is constant to first order at w₀ in the direction v: the constant point φ(w₀), seen over the
dual numbers, is the jet of φ for evaluation of differentials at v. Equivalently
(`Existence.isFirstOrderConst_iff`), d(s ∘ φ)(v) = 0 at w₀ for every section s over an open that contains
φ(w₀). -/
abbrev IsFirstOrderConst (v : P) : Prop :=
  IsJet φ w₀ (LinearMap.applyₗ v) (specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ φ w₀)

/-- φ is a holomorphic immersion at w₀: it is holomorphic there, and constant to first order
only in the direction 0. -/
def IsHolomorphicImmersionAt : Prop :=
  HolomorphicAt φ w₀ ∧ ∀ v : P, IsFirstOrderConst φ w₀ v → v = 0

end Germs

section JetCalculus

open Limits Filter Topology CommRingCat TrivSqZeroExt Spec ContinuousLinearMap

variable {X Y S : Scheme} {P : Type _} [FinComplexSpace P] {s : X ⟶ S}
  {φ ψ : P → (Spec (CommRingCat.of ℂ) ⟶ X)} {w₀ : P} {V M : Type}
  [FinComplexSpace V] [AddCommGroup M] [Module ℂ M] [Module ℂᵐᵒᵖ M]
  [IsCentralScalar ℂ M] {ℓ : (P →ₗ[ℂ] ℂ) →ₗ[ℂ] M}
  {τ τ' : Spec (CommRingCat.of (TrivSqZeroExt ℂ M)) ⟶ X} {v₀ : V}
  {b : Spec (CommRingCat.of ℂ) ⟶ S} {g : V → P}

namespace IsJet

/-! ### Jets -/

lemma landsIn (hτ : IsJet (M := M) φ w₀ ℓ τ) {U : X.Opens} (hU : LandsIn (φ w₀) U) : LandsIn τ U :=
  (hτ U 0 hU).left

/-- The value of a section `s` at a jet of `φ` is its value at `φ w₀` plus `ℓ` of the
derivative of `s ∘ φ` at `w₀`. -/
lemma ofSection_eq (hτ : IsJet (M := M) φ w₀ ℓ τ) {U : X.Opens} (hU : LandsIn (φ w₀) U)
    (s : Γ(X, U)) :
    PointFn.ofSection s (CommRingCat.of (TrivSqZeroExt ℂ M)) τ =
      inl (PointFn.ofSection s (CommRingCat.of ℂ) (φ w₀)) +
      inr (ℓ (fderiv ℂ (fun w : P ↦ PointFn.ofSection s (CommRingCat.of ℂ) (φ w)) w₀)) :=
  (hτ U s hU).right

/-- A family has at most one jet for a given linear map `ℓ` on differentials. -/
lemma unique (hτ : IsJet (M := M) φ w₀ ℓ τ) (hτ' : IsJet φ w₀ ℓ τ') : τ = τ' := by
  -- Both jets lie in an affine open set around `φ w₀` and give each section the same value.
  obtain ⟨U, hU, mem⟩ := exists_isAffineOpen_landsIn (φ w₀)
  exact point_eq_of_ofSection_eq hU (hτ.landsIn mem) (hτ'.landsIn mem) fun s ↦
    (hτ.ofSection_eq mem s).trans (hτ'.ofSection_eq mem s).symm

/-- The composite of a jet `τ` of `φ` with a morphism `p : X ⟶ Y` is a jet of `w ↦ φ w ≫ p`. -/
lemma comp_hom (hτ : IsJet (M := M) φ w₀ ℓ τ) (p : X ⟶ Y) : IsJet (φ · ≫ p) w₀ ℓ (τ ≫ p) :=
  fun U s ↦ hτ (p ⁻¹ᵁ U) (p.app U s)

/-- A jet of `φ` at `w₀` is also a jet of every family `ψ` that agrees with `φ` near `w₀`. -/
lemma congr (hτ : IsJet (M := M) φ w₀ ℓ τ) (h_eq : φ =ᶠ[𝓝 w₀] ψ) : IsJet ψ w₀ ℓ τ := by
  -- The value and the derivative at `w₀` depend only on the germ.
  intro U s
  have h_deriv : fderiv ℂ (fun w ↦ PointFn.ofSection s _ (φ w)) w₀ =
      fderiv ℂ (fun w ↦ PointFn.ofSection s _ (ψ w)) w₀ :=
    (h_eq.fun_comp (PointFn.ofSection s _)).fderiv_eq
  rw [← h_eq.eq_of_nhds, ← h_deriv]
  exact hτ U s

/-- Reducing a jet `τ` of `φ` at `w₀` modulo the square-zero part `M` gives the point `φ w₀`. -/
lemma fst_comp (hτ : IsJet (M := M) φ w₀ ℓ τ) : specMap (fstHom ℂ ℂ M).toRingHom ≫ τ = φ w₀ := by
  -- Both points lie in an affine open set `U` and give each section the same value.
  obtain ⟨U, hU, mem⟩ := exists_isAffineOpen_landsIn (φ w₀)
  refine point_eq_of_ofSection_eq hU ((hτ.landsIn mem).comp _) mem fun s ↦ ?_
  simp [isRegularOn_ofSection s _ _ (hτ.landsIn mem), hτ.ofSection_eq mem s]

/-- If all points `φ w` lie over one point `b` of `S`, a jet `τ` of `φ` lies over `b`, seen as a
point with values in `ℂ ⊕ M`. -/
lemma comp_base_eq (hτ : IsJet (M := M) φ w₀ ℓ τ) (h_over : ∀ w : P, φ w ≫ s = b) :
    τ ≫ s = specMap (algebraMap ℂ (TrivSqZeroExt ℂ M)) ≫ b := by
  -- `φ · ≫ s` is the constant family `b`, and its jet is the constant point `b`.
  have h_const_jet : IsJet (φ · ≫ s) w₀ ℓ (specMap (algebraMap ℂ (TrivSqZeroExt ℂ M)) ≫ b) := by
    simp +contextual [h_over, isRegularOn_ofSection _ _, IsJet, LandsIn.comp, algebraMap_eq_inl]
  exact (hτ.comp_hom s).unique h_const_jet

end IsJet

/-- A family holomorphic at `g v₀`, precomposed with a map `g` analytic at `v₀`, is holomorphic
at `v₀`. -/
lemma HolomorphicAt.comp (hφ : HolomorphicAt φ (g v₀)) (hg : AnalyticAt ℂ g v₀) :
    HolomorphicAt (fun v : V ↦ φ (g v)) v₀ :=
  fun _ _ hf hU ↦ ⟨hg.continuousAt (hφ hf hU).left, (hφ hf hU).right.comp hg⟩

/-- Let `φ` be a family of complex points of `X`, parametrised by a finite-dimensional complex space
`P` and holomorphic at `w₀`, and let `ℓ` be a linear map from linear functionals on `P` to a
ℂ-module `M`. Then there is a point `τ` of `X` over the trivial square-zero extension `ℂ ⊕ M` that
is a jet of `φ` at `w₀` for `ℓ`. That is, `τ` lands in every open containing `φ w₀`, and every
regular function `s` there satisfies `s(τ) = s(φ w₀) + ℓ(d(s ∘ φ) at w₀)`. -/
lemma HolomorphicAt.exists_isJet (hφ : HolomorphicAt φ w₀) (ℓ : (P →ₗ[ℂ] ℂ) →ₗ[ℂ] M) :
    ∃ τ : Spec (CommRingCat.of (TrivSqZeroExt ℂ M)) ⟶ X, IsJet (M := M) φ w₀ ℓ τ := by
  -- Sending a section `s` near `x = φ w₀` to the value and the derivative of `s ∘ φ` at `w₀` is a
  -- ring map to `ℂ ⊕ M` that is compatible with restriction, so it factors through the stalk at
  -- `x`; the jet is the corresponding point `Spec (ℂ ⊕ M) → Spec 𝒪_x → X`.
  let x : X := φ w₀ (IsLocalRing.closedPoint ℂ)
  have near {U : X.Opens} (hU : x ∈ U) : ∀ᶠ w : P in 𝓝 w₀, LandsIn (φ w) U :=
    (hφ (isRegularOn_ofSection 0) (landsIn_iff_mem.mpr hU)).left
  have diff {U : X.Opens} (hU : x ∈ U) (s : Γ(X, U)) :
      DifferentiableAt ℂ (fun w ↦ PointFn.ofSection s _ (φ w)) w₀ :=
    (hφ (isRegularOn_ofSection s) (landsIn_iff_mem.mpr hU)).right.differentiableAt
  let jet (f : P → ℂ) : TrivSqZeroExt ℂ M := inl (f w₀) + inr (ℓ (fderiv ℂ f w₀))
  have jet_congr {f g : P → ℂ} (h_eq : f =ᶠ[𝓝 w₀] g) : jet f = jet g := by
    simp only [jet, h_eq.eq_of_nhds, h_eq.fderiv_eq]
  let jetHom {U : X.Opens} (hU : x ∈ U) : Γ(X, U) →+* TrivSqZeroExt ℂ M :=
    { toFun s := jet fun w ↦ PointFn.ofSection s _ (φ w)
      map_one' := by
        have h_one_near : (fun w : P ↦ PointFn.ofSection (1 : Γ(X, U)) _ (φ w)) =ᶠ[𝓝 w₀] 1 :=
          (near hU).mono fun w hw ↦ by simp [ofSection_eq hw]
        simp [jet_congr h_one_near, jet]
      map_mul' s t := by simp [jet, diff hU, fderiv_fun_mul, TrivSqZeroExt.ext_iff]
      map_zero' := by simp [jet]
      map_add' s t := by simp [jet, diff hU, fderiv_fun_add, TrivSqZeroExt.ext_iff] }
  let cocone : Cocone ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf) :=
    { pt := of (TrivSqZeroExt ℂ M)
      ι.app U := ofHom (jetHom U.unop.property)
      ι.naturality _ V _ := hom_ext <| RingHom.ext fun _ ↦
        jet_congr ((near V.unop.property).mono fun _ ↦ ofSection_map _ _) }
  let stalkHom : X.presheaf.stalk x ⟶ of (TrivSqZeroExt ℂ M) := colimit.desc _ cocone
  refine ⟨map stalkHom ≫ X.fromSpecStalk x, fun U s hU ↦ ?_⟩
  have hx : x ∈ U := landsIn_iff_mem.mp hU
  refine ⟨(landsIn_fromSpecStalk hx).comp _, ?_⟩
  calc PointFn.ofSection s _ (map stalkHom ≫ X.fromSpecStalk x)
    _ = stalkHom (X.presheaf.germ U x hx s) := by
      rw [isRegularOn_ofSection s _ _ (landsIn_fromSpecStalk hx), ofSection_fromSpecStalk]
    _ = jet fun w ↦ PointFn.ofSection s _ (φ w) := colimit.ι_desc_apply cocone ..

/-- The chain rule: if `g : V → P` has derivative `g'` at `v₀`, the jet of `φ ∘ g` at `v₀` in the
direction `v : V` is the jet of `φ` at `g v₀` in the direction `g' v`. -/
lemma isJet_comp_iff {τ : Spec (CommRingCat.of (TrivSqZeroExt ℂ ℂ)) ⟶ X} {v₀ v : V}
    {g' : V →L[ℂ] P} {g : V → P} (hg : HasFDerivAt (𝕜 := ℂ) g g' v₀) (hφ : HolomorphicAt φ (g v₀)) :
    IsJet (fun u : V ↦ φ (g u)) v₀ (LinearMap.applyₗ v) τ ↔
      IsJet φ (g v₀) (LinearMap.applyₗ (g' v)) τ := by
  -- The chain rule for each section `s` near `φ (g v₀)`.
  refine forall₃_congr fun U s hU ↦ ?_
  have chain : fderiv ℂ (fun w ↦ PointFn.ofSection s _ (φ (g w))) v₀ =
      fderiv ℂ (fun w ↦ PointFn.ofSection s _ (φ w)) (g v₀) ∘L g' :=
    ((hφ (isRegularOn_ofSection s) hU).right.differentiableAt.hasFDerivAt.comp v₀ hg).fderiv
  simp [chain]

/-- `φ` is constant to first order in the direction `v` iff the following holds for every open `U`
containing `φ w₀` and every section `s` over `U`: the derivative of `s ∘ φ` at `w₀` vanishes in the
direction `v`. -/
lemma isFirstOrderConst_iff {v : P} :
    IsFirstOrderConst φ w₀ v ↔ ∀ (U : X.Opens) (s : Γ(X, U)), LandsIn (φ w₀) U →
      fderiv ℂ (fun w : P ↦ PointFn.ofSection s (CommRingCat.of ℂ) (φ w)) w₀ v = 0 := by
  simp_all [isRegularOn_ofSection _ _, IsJet, LandsIn.comp, algebraMap_eq_inl,
    TrivSqZeroExt.ext_iff]

end JetCalculus

end Existence
