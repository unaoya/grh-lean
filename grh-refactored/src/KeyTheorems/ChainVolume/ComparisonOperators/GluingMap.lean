module

public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.GluedForms
public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.CartanProductGauge
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.ClassSumCombinations
public import KeyTheorems.ChainVolume.ComparisonOperators.FirstFactorPairings
public import KeyTheorems.Exchange.DefiniteSpace.CarrierCharacters
public import KeyTheorems.Exchange.DefiniteSpace.CarrierIndices
public import AutomorphicTheory.ThetaLift.DescentPair.RallisOperator
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.WeylValueSpace
public import Representations.DiscreteSeries.UnitaryLieActions.SchurOrthogonality
public import Representations.SchurModule.YoungDiagram.General.DeterminantProducts.StackedDeterminant

/-!
# Gluing maps and adjoint periods

The linear gluing map from tuples on the second factor and the expression for its adjoint in theta periods.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField DiscreteSeries MatrixAlgebra NumberFields SchurModule ThetaLift UnitaryGroups Weil

@[expose] public section


open ThetaLift

open Exchange

open Exchange

open ThetaLift.Rows Rows ThetaLift.Rows

open _root_.Exchange (FirstFactorIndex firstFactorChar firstFactorChar_eq firstFactorCharExp_eq)

noncomputable section

namespace ThetaLift
namespace Rows
namespace DividedSplitting
open ThetaLift.Rows.DividedSplitting
end DividedSplitting
end Rows
end ThetaLift

namespace UnitaryGroups
namespace Space

open Finset Fintype MeasureTheory

/-- The integral of a weighted sum of right translates of automorphic functions is
the sum of their integrals with the multiplicity of the translating family. -/
lemma integral_sum_const_mul_comp_mul_right
    {E n I J : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Fintype I] [Fintype J] {s : n → ℤˣ} (V : Space E n s)
    (f : I → G E s → ℂ) (a : I → ℂ) (x : J → G E s)
    (h_rat : ∀ i, V.Γ.FixesLeft (f i)) (h_cont : ∀ i, Continuous (f i))
    (h_int : ∀ i, Integrable (f i) V.quotMeasure) :
    ∫ g, (∑ ij : I × J, a ij.1 * f ij.1 (g * x ij.2)) ∂V.quotMeasure =
      ∑ i, a i * Nat.card J * ∫ g, f i g ∂V.quotMeasure := by
  have h_translate (i : I) (j : J) :
      ∫ g, f i (g * x j) ∂V.quotMeasure = ∫ g, f i g ∂V.quotMeasure ∧
        Integrable (fun g ↦ f i (g * x j)) V.quotMeasure :=
    (V.integral_comp_mul_right (x j) (h_rat i) (h_cont i)).imp_right
      fun h ↦ h.mpr (h_int i)
  rw [integral_finsetSum _ fun ij _ ↦ (h_translate ij.1 ij.2).2.const_mul (a ij.1)]
  simp only [integral_const_mul, h_translate]
  simp [sum_prod_type (α₂ := J), mul_assoc, mul_left_comm (Fintype.card J : ℂ)]

end Space
end UnitaryGroups

namespace ThetaLift
namespace Rows
open ThetaLift.Rows
open ThetaLift.Rows Rows

open Finset

/-- Multiplying a rapidly decreasing automorphic function by a finite sum
of standard-space theta kernels preserves rapid decrease and automorphy. -/
lemma mul_sum_modKernelStdSpace_mem_rapidAutomorphicForm
    {E r m I : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype m] [DecidableEq m] [Fintype I]
    {s : r → ℤˣ} (S : Space E r s) (a b : AutChar E) (𝔪 : Modulus E)
    {e : NumberField.InfinitePlace E → ℤ} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (hb : b.HasWeight e ψ) (hψ : ∀ w : FinPlace E, w ∉ 𝔪.places → ψ w = 1)
    {F : G E s → ℂ} (hF : F ∈ S.RapidAutomorphicForm)
    (Ψ : Matrix m r 𝔪.ResidueRing → ℂ)
    (Q : I → MvPolynomial (NumberField.InfinitePlace E × m × r) ℂ) (x : I → Gf E m) :
    (fun g ↦ F g * ∑ i, modKernelStdSpace S a b 𝔪 Ψ (Q i) g (x i)) ∈
      S.RapidAutomorphicForm := by
  simp only [mul_sum, ← Finset.sum_fn]
  exact S.RapidAutomorphicForm.toSubmodule.sum_mem fun i _ ↦
    mul_modKernel_mem_rapidAutomorphicForm hb hψ hF Ψ (Q i) (1, x i)

end Rows
end ThetaLift

namespace ThetaLift
namespace Rows
open ThetaLift.Rows
section  -- declarations of `ThetaLift.Rows.DividedSplitting`
open ThetaLift.Rows.DividedSplitting
open ThetaLift.Rows Rows
open ThetaLift.Rows.DividedSplitting

open Finset Fintype Matrix Sum ComplexConjugate LinearMap
open AutomorphicForm.Rows MatrixAlgebra.Rows SchurModule.Rows ThetaLift.Rows UnitaryGroups.Rows Weil.Rows

/-- The map `ζ ↦ c • ∑ i, ∑ h, V.productForm (L i) (h, q i) (y i h) (ζ i)`
is the scaled class sum at the levels `J i`. This abbreviation allows the class sum
to use the evaluation lemmas for `scaledSumOfClassMaps` directly. -/
abbrev _root_.ThetaLift.Rows.DividedSplitting.scaledClassSumOfProductForms
    {E r n N m a I : Type} [Field E] [CMType E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m] [Fintype I]
    {O : DescentPair E r n} {z : r ↪ m} (V : ThetaLift.Rows.DividedSplitting N m a O z)
    (J : I → Subgroup (Gf E N)) [∀ i, IsLevel (J i)]
    (L : I → ThetaLift.Rows.DividedLattice O) (q : I → Gf E m) (c : ℂ)
    (y : I → Gf E N → WeylValueSpace N O.colsPlus) :
    (PiLp 2 (fun _ : I ↦ WeylValueSpace m O.colsMinus)) →ₗ[ℂ] O.FormV :=
  scaledSumOfClassMaps J c (fun i h ↦
    V.productForm (L i) (h, q i) (y i h) ∘ₗ
      PiLp.projₗ (𝕜 := ℂ) 2 (fun _ ↦ WeylValueSpace m O.colsMinus) i)

/-- The map `ζ ↦ d • ∑ (i, j), ∑ h, V.productForm (L i) (h, x j) (φ i h) (ζ (i, j))`
glues the tuple on the second factor to the prescribed first factors.
The inner class sum is at the level fixing the rows of `V.stackOverGenScalar (M i)`. -/
def _root_.ThetaLift.Rows.DividedSplitting.classProductMap
    {E r n N m a I J : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m] [Fintype a]
    [Fintype I] [Fintype J]
    {O : DescentPair E r n} {z : r ↪ m} (V : DividedSplitting N m a O z)
    (d : ℂ) (M : I → Matrix a N O.chosenModulusSq.ResidueRing) (L : I → DividedLattice O)
    (x : J → Gf E m) (φ : I → Gf E N → WeylIndex N O.colsPlus → ℂ) :
    (PiLp 2 (fun _ : I × J ↦ WeylValueSpace m O.colsMinus)) →ₗ[ℂ] O.FormV :=
  V.scaledClassSumOfProductForms
    (fun p : I × J ↦ rowFixingLevel O.toLevelPlaces (V.stackOverGenScalar (M p.1)) V.fixedEmb)
    (fun p ↦ L p.1) (fun p ↦ x p.2) d (fun p ↦ φ p.1)

/-- `V.classProductMap d M L x φ ζ` evaluates each product on its own tuple component before
taking the class sums. -/
lemma _root_.ThetaLift.Rows.DividedSplitting.classProductMap_apply
    {E r n N m a I J : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m] [Fintype a]
    [Fintype I] [Fintype J]
    {O : DescentPair E r n} {z : r ↪ m} (V : DividedSplitting N m a O z)
    (d : ℂ) (M : I → Matrix a N O.chosenModulusSq.ResidueRing) (L : I → DividedLattice O)
    (x : J → Gf E m) (φ : I → Gf E N → WeylIndex N O.colsPlus → ℂ)
    (ζ : PiLp 2 (fun _ : I × J ↦ WeylValueSpace m O.colsMinus)) :
    V.classProductMap d M L x φ ζ =
      d • ∑ p : I × J,
        stdClassSum (rowFixingLevel O.toLevelPlaces (V.stackOverGenScalar (M p.1)) V.fixedEmb)
          fun h ↦ V.productForm (L p.1) (h, x p.2) (φ p.1 h) (ζ p) := by
  simp only [classProductMap, scaledClassSumOfProductForms, scaledSumOfClassMaps_apply]
  rfl

/-- The upper-block projection satisfies `fromCols 1 0 * V.stackOverGenScalar X = X`. -/
lemma _root_.ThetaLift.Rows.DividedSplitting.fromCols_one_zero_mul_stackOverGenScalar
    {E r n N m a : Type} [Field E] [CMType E]
    [Fintype r] [DecidableEq r] [Fintype n]
    [Fintype N] [DecidableEq N] [Fintype m] [Fintype a] [DecidableEq a]
    {O : DescentPair E r n} {z : r ↪ m} (V : DividedSplitting N m a O z)
    (X : Matrix a N O.chosenModulusSq.ResidueRing) :
    fromCols 1 0 * V.stackOverGenScalar X = X := by
  calc
    _ = (1 : Matrix a a O.chosenModulusSq.ResidueRing) * X := by
      simpa only [stackOverGenScalar, Matrix.zero_mul, add_zero]
        using! Matrix.fromCols_mul_fromRows
          (1 : Matrix a a O.chosenModulusSq.ResidueRing) 0 X
          (O.genResidue • (1 : Matrix N N O.chosenModulusSq.ResidueRing))
    _ = X := Matrix.one_mul X

open scoped Classical in
/-- The conjugated descent of a scaled sum of class products is a sum of products
of the first-factor class series and the second-factor kernels. -/
lemma _root_.ThetaLift.Rows.DividedSplitting.conj_normalizedDescent_smul_sum_productForm
    {E r n N m a I J : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m] [Fintype a]
    [Fintype I] [Fintype J]
    {O : DescentPair E r n} {z : r ↪ m} (V : DividedSplitting N m a O z)
    (g : G E O.signs) (d : ℝ)
    (M : I → Matrix a N O.chosenModulusSq.ResidueRing) (L : I → DividedLattice O)
    (hL : ∀ i, V.HasBlockNormalisation (M i) (L i))
    {b b' : AutChar E} (hb : b * b' = O.charV)
    (x : J → Gf E m) (φ : I → Gf E N → WeylIndex N O.colsPlus → ℂ)
    (η : I × J → WeylIndex m O.colsMinus → ℂ) :
    let formAt (p : I × J) :=
      stdClassSum (rowFixingLevel O.toLevelPlaces (V.stackOverGenScalar (M p.1)) V.fixedEmb)
        fun h : Gf E N ↦ V.productForm (L p.1) (h, x p.2) (φ p.1 h) (η p)
    let f (i : I) (u : V.congruenceGroup) :=
      kernelClassSum O b (V.stackOverGenScalar (M i)) V.fixedEmb
        (fun h : Gf E N ↦ star (φ i h)) (g * (liftMod u.val).val)
    let K (p : I × J) (u : V.congruenceGroup) :=
      O.secondFactorKernel b' z (g * (liftMod u.val).val) (x p.2) (star (η p))
    conj (O.normalizedDescent ((d : ℂ) • ∑ p, formAt p) g) =
      ∑ i, ∑ u, (d : ℂ) * (L i).weilScalar * (f i u * ∑ j, K (i, j) u) := by
  intro formAt f K
  have h_term (p : I × J) :
      O.normalizedDescent (formAt p) g =
        conj ((L p.1).weilScalar * ∑ u, f p.1 u * K p u) :=
    V.normalizedDescent_stdClassSum_productForm (hL p.1) hb (x p.2) (φ p.1) (η p) g
  simp only [map_smul, map_sum, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    h_term, map_mul, Complex.conj_ofReal, Complex.conj_conj,
    sum_prod_type (α₂ := J), mul_sum, mul_assoc]
  exact sum_congr rfl fun i _ ↦ sum_comm

set_option backward.isDefEq.respectTransparency false in
/-- The adjoint of a scaled family of class sums of product forms pairs by the
Weyl inner products of those product values with the form at the glued points. -/
lemma _root_.ThetaLift.Rows.DividedSplitting.inner_adjoint_scaledSumOfClassMaps_productForm
    {E r n N m a I J : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m]
    [Fintype I] [Fintype J]
    {O : DescentPair E r n} {z : r ↪ m} (V : DividedSplitting N m a O z)
    [Module.Finite ℂ O.FormV]
    (K : I → Subgroup (Gf E N)) [∀ i, IsLevel (K i)]
    (d : ℝ) (L : I → DividedLattice O)
    (x : J → Gf E m) (φ : I → Gf E N → WeylIndex N O.colsPlus → ℂ)
    (Ξ : O.FormV) (η : PiLp 2 (fun _ : I × J ↦ WeylValueSpace m O.colsMinus)) :
    let G := scaledSumOfClassMaps (fun p : I × J ↦ K p.1) (d : ℂ)
      (fun p h ↦ V.productForm (L p.1) (h, x p.2) (φ p.1 h) ∘ₗ
        PiLp.projₗ (𝕜 := ℂ) 2 (fun _ ↦ WeylValueSpace m O.colsMinus) p)
    inner ℂ η (G.adjoint Ξ) = (d : ℂ) * ∑ i, ∑ c, stdClassSum (K i) fun h ↦
      gramForm (cartanProduct V.ε 1 (φ i h) (η (i, c))) (Ξ (U.block V.ε (h, x c) * (L i).point)) := by
  dsimp only
  rw [LinearMap.adjoint_inner_right, scaledSumOfClassMaps_apply, inner_smul_left, Complex.conj_ofReal,
    sum_inner, sum_prod_type]
  refine congrArg _ (sum_congr rfl fun i _ ↦ sum_congr rfl fun c _ ↦ ?_)
  rw [← innerSLFlip_apply_apply, map_classSum]
  simp only [innerSLFlip_apply_apply, LinearMap.comp_apply, DividedSplitting.productForm_apply,
    inner_classForm, apply_eq_evalForm]
  rfl

/-- A principal-level form satisfies `y (g * (liftMod u.val).val) = y g` for
`u : V.congruenceGroup`, since the lift reduces to `1` at the chosen places. -/
lemma _root_.ThetaLift.Rows.DividedSplitting.apply_mul_liftMod_congruenceGroup
    {E r n N m a : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m] [Fintype a]
    {O : DescentPair E r n} {z : r ↪ m} (V : DividedSplitting N m a O z)
    {l : NumberField.InfinitePlace E → r → ℤ} (y : O.PrincipalFormW l)
    (u : V.congruenceGroup) (g : G E O.signs) :
    y.val (g * (liftMod u.val).val) = y.val g := by
  have h_level : (liftMod u.val : Gf E r) ∈ levelOf O.chosenPlace ⊥ :=
    mem_levelOf.2 ⟨(liftMod u.val).prop, funext (V.reduceAt_liftMod_congruenceGroup u)⟩
  exact Space.mem_levelSpace_formRep_iff.1 y.property _ h_level g

open MeasureTheory in
open scoped Classical in
/-- Pairing a theta lift with the adjoint of a scaled family of
class-product maps sums the integrals of the two factor kernels. The order
of the congruence group is the multiplicity of the right translates. -/
lemma _root_.ThetaLift.Rows.DividedSplitting.inner_adjoint_scaledSumOfClassMaps_thetaLift
    {E r n N m a I J : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Nonempty r] [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m] [Fintype a]
    [Fintype I] [Fintype J]
    {O : DescentPair E r n} {z : r ↪ m} (V : DividedSplitting N m a O z)
    [Module.Finite ℂ O.FormV] {l : NumberField.InfinitePlace E → r → ℤ}
    (d : ℝ) (M : I → Matrix a N O.chosenModulusSq.ResidueRing) (L : I → DividedLattice O)
    (hL : ∀ i, V.HasBlockNormalisation (M i) (L i))
    {b b' : AutChar E} (hb : b * b' = O.charV)
    (x : J → Gf E m) (φ : I → Gf E N → WeylIndex N O.colsPlus → ℂ)
    (η : PiLp 2 (fun _ : I × J ↦ WeylValueSpace m O.colsMinus))
    (h_fit : O.FitsParams l) (y : O.FormW l)
    (h_y : ∀ (u : V.congruenceGroup) (g : G E O.signs), y (g * (liftMod u.val).val) = y g) :
    let Gmap := V.classProductMap (d : ℂ) M L x φ
    let f (i : I) (g : G E O.signs) :=
      kernelClassSum O b (V.stackOverGenScalar (M i)) V.fixedEmb (fun h ↦ star (φ i h)) g *
        ∑ c : J, O.secondFactorKernel b' z g (x c) (star (η (i, c)))
    (∀ i, (fun g ↦ y g * f i g) ∈ O.W.RapidAutomorphicForm) →
      inner ℂ η (Gmap.adjoint (O.thetaLift h_fit y)) =
        ∑ i, (d : ℂ) * (L i).weilScalar * Nat.card V.congruenceGroup *
          ∫ g, y g * f i g ∂O.W.quotMeasure := by
  intro Gmap f h_rapid
  have h_point (g : G E O.signs) :
      y g * conj (O.normalizedDescent (Gmap η) g) =
        ∑ iu : I × V.congruenceGroup, (d : ℂ) * (L iu.1).weilScalar *
          (y (g * (liftMod iu.2.val).val) * f iu.1 (g * (liftMod iu.2.val).val)) := by
    have h_desc :
        conj (O.normalizedDescent (Gmap η) g) =
          ∑ i, ∑ u : V.congruenceGroup, (d : ℂ) * (L i).weilScalar *
            f i (g * (liftMod u.val).val) := by
      simp only [Gmap, classProductMap_apply]
      exact V.conj_normalizedDescent_smul_sum_productForm g d M L hL hb x φ η
    rw [h_desc, sum_prod_type (α₂ := V.congruenceGroup)]
    simp only [h_y, mul_sum]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun u _ ↦ ?_
    ring
  rw [adjoint_inner_right, ← inner_conj_symm]
  calc
    _ = conj (O.W.petersson y (O.normalizedDescent (Gmap η))) :=
      congrArg (starRingEnd ℂ) (O.inner_thetaLift h_fit y (Gmap η))
    _ = ∫ g, y g * conj (O.normalizedDescent (Gmap η) g) ∂O.W.quotMeasure := by
      rw [Space.conj_petersson]
      simp only [Space.petersson, mul_comm]
    _ = _ := by
      rw [funext h_point]
      exact O.W.integral_sum_const_mul_comp_mul_right (fun i g ↦ y g * f i g)
        (fun i ↦ (d : ℂ) * (L i).weilScalar) (fun u : V.congruenceGroup ↦ (liftMod u.val).val)
        (fun i ↦ (h_rapid i).1.2) (fun i ↦ (h_rapid i).1.1)
        (fun i ↦ (h_rapid i).2.integrable (h_rapid i).1.1)

open MeasureTheory in
open scoped Classical in
/-- The pairing `⟪η, Gmap.adjoint (O.thetaLiftAtPrincipalLevel h_fit y)⟫_ℂ` is the sum
of the two-factor kernel integrals. Principal level gives invariance under the
congruence group, and cuspidality and the tame character conditions give rapid decay. -/
lemma _root_.ThetaLift.Rows.DividedSplitting.inner_adjoint_scaledSumOfClassMaps_thetaLift_of_hasWeight
    {E r n N m a I J : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Nonempty r] [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m] [Fintype a]
    [Fintype I] [Fintype J]
    {O : DescentPair E r n} {z : r ↪ m} (V : DividedSplitting N m a O z)
    [Module.Finite ℂ O.FormV] {l : NumberField.InfinitePlace E → r → ℤ}
    (d : ℝ) (M : I → Matrix a N O.chosenModulusSq.ResidueRing) (L : I → DividedLattice O)
    (hL : ∀ i, V.HasBlockNormalisation (M i) (L i))
    {b b' : AutChar E} (hb : b * b' = O.charV)
    {e e' : NumberField.InfinitePlace E → ℤ} {ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (h_first : b.HasWeight e O.tamePart) (h_second : b'.HasWeight e' ψ')
    (h_support : ∀ w : FinPlace E, w ∉ O.chosenModulusSq.places → ψ' w = 1)
    (x : J → Gf E m) (φ : I → Gf E N → WeylIndex N O.colsPlus → ℂ)
    (η : PiLp 2 (fun _ : I × J ↦ WeylValueSpace m O.colsMinus))
    (h_fit : O.FitsParams l) (y : O.PrincipalFormW l) {B : ℕ}
    (h_cusp : IsCuspKernel B (FormKernel.ofHC l O.signs)) :
    let Gmap := V.classProductMap (d : ℂ) M L x φ
    let f (i : I) (g : G E O.signs) :=
      kernelClassSum O b (V.stackOverGenScalar (M i)) V.fixedEmb (fun h ↦ star (φ i h)) g *
        ∑ c : J, O.secondFactorKernel b' z g (x c) (star (η (i, c)))
    inner ℂ η (Gmap.adjoint (O.thetaLiftAtPrincipalLevel h_fit y)) =
        ∑ i, (d : ℂ) * (L i).weilScalar * Nat.card V.congruenceGroup *
          ∫ g, y.val g * f i g ∂O.W.quotMeasure := by
  intro Gmap f
  refine V.inner_adjoint_scaledSumOfClassMaps_thetaLift d M L hL hb x φ η h_fit y.val
    (V.apply_mul_liftMod_congruenceGroup y) (fun i ↦ ?_)
  have h_y_rapid := y.val.prop.mem_rapidAutomorphicForm h_cusp
  have h_first_rapid := mul_kernelClassSum_mem_rapidAutomorphicForm O b h_first
    (V.stackOverGenScalar (M i)) V.fixedEmb (fun h ↦ star (φ i h)) h_y_rapid
  have h_rapid := ThetaLift.Rows.mul_sum_modKernelStdSpace_mem_rapidAutomorphicForm
    O.W O.charW b' O.chosenModulusSq h_second h_support h_first_rapid
    (Pi.single (inclMatrix O.chosenModulusSq.ResidueRing z) 1)
    (fun c ↦ letterPoly O.signs O.numbering (-1) O.colsMinus (star (η (i, c)))) x
  simpa only [f, DescentPair.secondFactorKernel_apply, Pi.mul_def, mul_assoc] using h_rapid

section GluingPeriodFactor

variable {E r n N m a : Type} [Field E] [CMType E] [WeilData E]
  [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
  [Fintype N] [Fintype m]
  {O : DescentPair E r n} {z : r ↪ m} (V : DividedSplitting N m a O z)

/-- The coefficient `d * c_γ * #J̄¹ * A` of a glued period, with lattice scalar
`c_γ = L.weilScalar`, congruence group `J̄¹ = V.congruenceGroup`, and first-factor scale `A`. -/
def _root_.ThetaLift.Rows.DividedSplitting.gluingPeriodFactor (d : ℝ) (L : DividedLattice O) (A : ℂ) : ℂ :=
  (d : ℂ) * L.weilScalar * Nat.card V.congruenceGroup * A

/-- The glued period coefficient is nonzero if `d ≠ 0` and `A ≠ 0`. -/
lemma _root_.ThetaLift.Rows.DividedSplitting.gluingPeriodFactor_ne_zero {d : ℝ} (hd : d ≠ 0) (L : DividedLattice O)
    {A : ℂ} (hA : A ≠ 0) : V.gluingPeriodFactor d L A ≠ 0 := by
  have h_card : Nat.card V.congruenceGroup ≠ 0 := Nat.card_pos.ne'
  simp [gluingPeriodFactor, DividedLattice.weilScalar, hd, hA, h_card]

end GluingPeriodFactor

open MeasureTheory in
open scoped Classical in
/-- If the unscaled class series satisfies `c * F i g = trace i g`, the adjoint pairing
`c * ⟪η, Gmap.adjoint (O.thetaLiftAtPrincipalLevel h_fit y)⟫_ℂ` is the sum of integrals
against the trace and the second-factor kernel. The first-factor vector used by `Gmap`
is `star (A • φ i h)`, so the trace has coefficient `V.gluingPeriodFactor d (L i) A`. -/
lemma _root_.ThetaLift.Rows.DividedSplitting.mul_inner_adjoint_scaledSumOfClassMaps_thetaLift_of_kernelClassSum_eq
    {E r n N m a I J : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Nonempty r] [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m] [Fintype a]
    [Fintype I] [Fintype J]
    {O : DescentPair E r n} {z : r ↪ m} (V : DividedSplitting N m a O z)
    [Module.Finite ℂ O.FormV] {l : NumberField.InfinitePlace E → r → ℤ}
    (d : ℝ) (M : I → Matrix a N O.chosenModulusSq.ResidueRing) (L : I → DividedLattice O)
    (hL : ∀ i, V.HasBlockNormalisation (M i) (L i))
    {b b' : AutChar E} (hb : b * b' = O.charV)
    {e e' : NumberField.InfinitePlace E → ℤ} {ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (h_first : b.HasWeight e O.tamePart) (h_second : b'.HasWeight e' ψ')
    (h_support : ∀ w : FinPlace E, w ∉ O.chosenModulusSq.places → ψ' w = 1)
    (x : J → Gf E m) (φ : I → Gf E N → WeylIndex N O.colsPlus → ℂ)
    (η : PiLp 2 (fun _ : I × J ↦ WeylValueSpace m O.colsMinus))
    (h_fit : O.FitsParams l) (y : O.PrincipalFormW l) {B : ℕ}
    (h_cusp : IsCuspKernel B (FormKernel.ofHC l O.signs))
    (c A : ℂ) (trace : I → G E O.signs → ℂ) :
    let ψ (i : I) (h : Gf E N) := star (A • φ i h)
    let Gmap := V.classProductMap (d : ℂ) M L x ψ
    let F (i : I) (g : G E O.signs) :=
      kernelClassSum O b (V.stackOverGenScalar (M i)) V.fixedEmb (φ i) g
    let K (i : I) (g : G E O.signs) :=
      ∑ j : J, O.secondFactorKernel b' z g (x j) (star (η (i, j)))
    (∀ i g, c * F i g = trace i g) →
      c * inner ℂ η (Gmap.adjoint (O.thetaLiftAtPrincipalLevel h_fit y)) =
        ∑ i, V.gluingPeriodFactor d (L i) A *
          ∫ g, y.val g * trace i g * K i g ∂O.W.quotMeasure := by
  intro ψ Gmap F K h_trace
  let Fₐ (i : I) (g : G E O.signs) :=
    kernelClassSum O b (V.stackOverGenScalar (M i)) V.fixedEmb (fun h ↦ star (ψ i h)) g
  have h_scaled (i : I) (g : G E O.signs) : c * Fₐ i g = A * trace i g := calc
    _ = c * (A * F i g) := by
      simp only [Fₐ, ψ, F, star_star, kernelClassSum_smul]
    _ = A * (c * F i g) := mul_left_comm _ _ _
    _ = _ := congrArg (A * ·) (h_trace i g)
  have h_int : inner ℂ η (Gmap.adjoint (O.thetaLiftAtPrincipalLevel h_fit y)) =
      ∑ i, (d : ℂ) * (L i).weilScalar * Nat.card V.congruenceGroup *
        ∫ g, y.val g * (Fₐ i g * K i g) ∂O.W.quotMeasure :=
    V.inner_adjoint_scaledSumOfClassMaps_thetaLift_of_hasWeight d M L hL hb
      h_first h_second h_support x ψ η h_fit y h_cusp
  simp only [gluingPeriodFactor]
  rw [h_int, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm, ← integral_const_mul c, mul_assoc _ A, ← integral_const_mul A]
  refine congrArg _ (integral_congr_ae (.of_forall fun g ↦ ?_))
  linear_combination y.val g * K i g * h_scaled i g

end
end Rows
end ThetaLift

namespace Exchange

open Fintype WeilData

/-- If the chain length is even, the two splitting-character powers of the
factors multiply to the rank twist for the sum. -/
lemma firstFactorChar_mul_upsilonU1_zpow_eq_rankTwist
    {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
    (χ : AutChar E) {r m k t : ℕ} (j : ℕ) (hk : 0 < k)
    (h_rank : card n = r + t) (hr : r + 1 = k + m) (hm : Even m) :
    firstFactorChar χ t k j * upsilonU1 ^ ((m : ℤ) / 2 - j) = rankTwist χ n := by
  have h_exp : (firstFactorCharExp t k j : ℤ) + ((m : ℤ) / 2 - j) =
      ((r + t) / 2 : ℕ) := by
    obtain ⟨l, hl⟩ := hm
    simp only [firstFactorCharExp_eq, Nat.cast_add, Int.natCast_ediv, Nat.cast_ofNat,
      Nat.cast_sub (by omega : 1 ≤ t + k)] at *
    omega
  rw [firstFactorChar_eq, rankTwist, h_rank, mul_assoc, ← zpow_natCast, ← zpow_add,
    h_exp, zpow_natCast]

end Exchange
open MeasureTheory in
/-- A glued period is orthogonal to `Z` if the kernels paired with the adjoint of
`Z` vanish at each integration point. The period pairing is a sum of weighted
integrals of those kernel pairings. -/
theorem _root_.LinearMap.apply_mem_orthogonal_of_adjoint_kernelPairing_eq_zero
    {X I U V : Type} [MeasurableSpace X] [Fintype I]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    (G : U →ₗ[ℂ] V) {Z : Submodule ℂ V} {p : U}
    (μ : MeasureTheory.Measure X) (value : X → ℂ) (trace : I → X → ℂ)
    (pairing : I → U → X → ℂ) (a : I → ℂ)
    (h_period : ∀ ζ, inner ℂ ζ p = ∑ i, a i *
      ∫ x, value x * trace i x * pairing i ζ x ∂μ)
    (h_kernel : ∀ ξ ∈ Z, ∀ i x, pairing i (G.adjoint ξ) x = 0) :
    G p ∈ Zᗮ := by
  intro ξ hξ
  rw [← G.adjoint_inner_left p ξ, h_period]
  simp [h_kernel ξ hξ]

end
