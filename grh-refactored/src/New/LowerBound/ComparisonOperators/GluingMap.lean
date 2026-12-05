module

public import New.ThetaLift.SingleLifts.DescentPairOfData
public import New.LowerBound.ComparisonOperators.FirstFactorPairings
public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.GluedForms
public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.CartanProductGauge
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.ClassSumCombinations

/-!
# Gluing maps and adjoint periods

The linear gluing map from tuples on the second factor and the expression for its adjoint in theta periods.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open _root_.Exchange (FirstFactorIndex)

open _root_.Exchange (firstFactorChar firstFactorChar_eq firstFactorCharExp_eq)

noncomputable section

namespace UnitaryGroups.Space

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

end UnitaryGroups.Space

namespace ThetaLift.Rows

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

end ThetaLift.Rows

namespace New.Rows.DividedSplitting

open Finset Fintype Matrix Sum ComplexConjugate LinearMap
open AutomorphicForm.Rows MatrixAlgebra.Rows SchurModule.Rows ThetaLift.Rows UnitaryGroups.Rows Weil.Rows

open scoped Classical in
/-- The conjugated descent of a scaled sum of class products is a sum of products
of the first-factor class series and the second-factor kernels. -/
lemma conj_normalizedDescent_smul_sum_productForm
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
      modKernelStdSpace O.W O.charW b' O.chosenModulusSq
        (Pi.single (inclMatrix O.chosenModulusSq.ResidueRing z) 1)
        (letterPoly O.signs O.numbering (-1) O.colsMinus (star (η p)))
        (g * (liftMod u.val).val) (x p.2)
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
lemma inner_adjoint_scaledSumOfClassMaps_productForm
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

/-- A principal-level form is fixed under the lifts of elements of the
splitting's congruence group, since those lifts reduce to `1` at the chosen places. -/
lemma apply_mul_liftMod_congruenceGroup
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
lemma inner_adjoint_scaledSumOfClassMaps_thetaLift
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
    let Gmap := scaledSumOfClassMaps
      (fun p : I × J ↦ rowFixingLevel O.toLevelPlaces (V.stackOverGenScalar (M p.1)) V.fixedEmb)
      (d : ℂ) (fun p h ↦ V.productForm (L p.1) (h, x p.2) (φ p.1 h) ∘ₗ
        PiLp.projₗ (𝕜 := ℂ) 2 (fun _ ↦ WeylValueSpace m O.colsMinus) p)
    let f (i : I) (g : G E O.signs) :=
      kernelClassSum O b (V.stackOverGenScalar (M i)) V.fixedEmb (fun h ↦ star (φ i h)) g *
        ∑ c : J, modKernelStdSpace O.W O.charW b' O.chosenModulusSq
          (Pi.single (inclMatrix O.chosenModulusSq.ResidueRing z) 1)
          (letterPoly O.signs O.numbering (-1) O.colsMinus (star (η (i, c)))) g (x c)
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
      simp only [Gmap, scaledSumOfClassMaps_apply]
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
/-- The adjoint pairing with a theta lift is the sum of the two-factor kernel
integrals. The tame parts of the splitting characters ensure that the products
of the rapidly decreasing input form and the two theta factors are automorphic
and rapidly decreasing. -/
lemma inner_adjoint_scaledSumOfClassMaps_thetaLift_of_hasWeight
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
    (h_fit : O.FitsParams l) (y : O.FormW l)
    (h_y : ∀ (u : V.congruenceGroup) (g : G E O.signs), y (g * (liftMod u.val).val) = y g)
    (h_y_rapid : (y : G E O.signs → ℂ) ∈ O.W.RapidAutomorphicForm) :
    let Gmap := scaledSumOfClassMaps
      (fun p : I × J ↦ rowFixingLevel O.toLevelPlaces (V.stackOverGenScalar (M p.1)) V.fixedEmb)
      (d : ℂ) (fun p h ↦ V.productForm (L p.1) (h, x p.2) (φ p.1 h) ∘ₗ
        PiLp.projₗ (𝕜 := ℂ) 2 (fun _ ↦ WeylValueSpace m O.colsMinus) p)
    let f (i : I) (g : G E O.signs) :=
      kernelClassSum O b (V.stackOverGenScalar (M i)) V.fixedEmb (fun h ↦ star (φ i h)) g *
        ∑ c : J, modKernelStdSpace O.W O.charW b' O.chosenModulusSq
          (Pi.single (inclMatrix O.chosenModulusSq.ResidueRing z) 1)
          (letterPoly O.signs O.numbering (-1) O.colsMinus (star (η (i, c)))) g (x c)
    inner ℂ η (Gmap.adjoint (O.thetaLift h_fit y)) =
        ∑ i, (d : ℂ) * (L i).weilScalar * Nat.card V.congruenceGroup *
          ∫ g, y g * f i g ∂O.W.quotMeasure := by
  intro Gmap f
  refine V.inner_adjoint_scaledSumOfClassMaps_thetaLift d M L hL hb x φ η h_fit y h_y
    (fun i ↦ ?_)
  have h_first_rapid := mul_kernelClassSum_mem_rapidAutomorphicForm O b h_first
    (V.stackOverGenScalar (M i)) V.fixedEmb (fun h ↦ star (φ i h)) h_y_rapid
  have h_rapid := ThetaLift.Rows.mul_sum_modKernelStdSpace_mem_rapidAutomorphicForm
    O.W O.charW b' O.chosenModulusSq h_second h_support h_first_rapid
    (Pi.single (inclMatrix O.chosenModulusSq.ResidueRing z) 1)
    (fun c ↦ letterPoly O.signs O.numbering (-1) O.colsMinus (star (η (i, c)))) x
  simpa only [Pi.mul_def, mul_assoc] using h_rapid

open MeasureTheory in
open scoped Classical in
/-- If a scalar multiple of the first-factor class sum is `A * trace i`,
the scaled adjoint pairing is the integral against that trace and the
second-factor kernel. -/
lemma mul_inner_adjoint_scaledSumOfClassMaps_thetaLift_of_kernelClassSum_eq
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
    (h_fit : O.FitsParams l) (y : O.FormW l)
    (h_y : ∀ (u : V.congruenceGroup) (g : G E O.signs), y (g * (liftMod u.val).val) = y g)
    (h_y_rapid : (y : G E O.signs → ℂ) ∈ O.W.RapidAutomorphicForm)
    (c A : ℂ) (trace : I → G E O.signs → ℂ) :
    let Gmap := scaledSumOfClassMaps
      (fun p : I × J ↦ rowFixingLevel O.toLevelPlaces (V.stackOverGenScalar (M p.1)) V.fixedEmb)
      (d : ℂ) (fun p h ↦ V.productForm (L p.1) (h, x p.2) (φ p.1 h) ∘ₗ
        PiLp.projₗ (𝕜 := ℂ) 2 (fun _ ↦ WeylValueSpace m O.colsMinus) p)
    let F (i : I) (g : G E O.signs) :=
      kernelClassSum O b (V.stackOverGenScalar (M i)) V.fixedEmb (fun h ↦ star (φ i h)) g
    let K (i : I) (g : G E O.signs) :=
      ∑ j : J, modKernelStdSpace O.W O.charW b' O.chosenModulusSq
        (Pi.single (inclMatrix O.chosenModulusSq.ResidueRing z) 1)
        (letterPoly O.signs O.numbering (-1) O.colsMinus (star (η (i, j)))) g (x j)
    (∀ i g, c * F i g = A * trace i g) →
      c * inner ℂ η (Gmap.adjoint (O.thetaLift h_fit y)) =
        ∑ i, (d : ℂ) * (L i).weilScalar * Nat.card V.congruenceGroup * A *
          ∫ g, y g * trace i g * K i g ∂O.W.quotMeasure := by
  intro Gmap F K h_trace
  have h_int : inner ℂ η (Gmap.adjoint (O.thetaLift h_fit y)) =
      ∑ i, (d : ℂ) * (L i).weilScalar * Nat.card V.congruenceGroup *
        ∫ g, y g * (F i g * K i g) ∂O.W.quotMeasure :=
    V.inner_adjoint_scaledSumOfClassMaps_thetaLift_of_hasWeight d M L hL hb
      h_first h_second h_support x φ η h_fit y h_y h_y_rapid
  rw [h_int, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm, ← integral_const_mul c, mul_assoc _ A, ← integral_const_mul A]
  refine congrArg _ (integral_congr_ae (.of_forall fun g ↦ ?_))
  linear_combination y g * K i g * h_trace i g

end New.Rows.DividedSplitting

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

namespace New.Rows
open AutomorphicForm.Rows MatrixAlgebra.Rows SchurModule.Rows ThetaLift.Rows UnitaryGroups.Rows Weil.Rows

open Finset Real ComplexConjugate Data WeilData Submodule Function.Embedding MeasureTheory

open LinearMap Fintype LevelPlaces DescentPair

variable {P : Parameters} {D : Data P} (j : D.LiftIndex)

variable (ϑ : (ClassField.Twist D.E (D.M * D.N)))
variable (L : GluingLattices j)

/-! ### The gluing map and the slices of lifts -/

set_option backward.isDefEq.respectTransparency false in
/-- The gluing map `glue_ϑ`. For `ζ` in the copy `i` of the forms on `V°` it is `M ^ l₁` times the
sum, over the classes `h` of level `J_Λ` and `h°` of level `J (ϖ²)`, of the forms supported on the
class of `(h, h°) 𝗀` formed from the product vector `φ″ (h) · ζ (h°)` (`productForm`). Here `𝗀`
is the matrix of `glueLattice j ϑ L i`, `M = D.M`, and `l₁` is
`DividedSplitting.denominatorExponent`, the exponent that repays the denominators of `𝗀`. -/
def glue (bases : (Exchange.ShortRowBases D.m D.piM)) : FormTuple j →ₗ[ℂ] (D.descentPair ϑ j).FormV :=
  scaledSumOfClassMaps (fun b : (Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2)) × (Exchange.SecondFactorClasses D.RowIndex D.m D.t D.r D.piM) ↦ gluingLevel j ϑ b.1.1)
    (D.M ^ (splittingV j ϑ).denominatorExponent : ℂ)
    (fun b h ↦ (splittingV j ϑ).productForm (glueLattice j ϑ L b.1) (h, b.2.out)
      (firstFactor (bases := bases) j ϑ b.1 h) ∘ₗ PiLp.projₗ (𝕜 := ℂ) 2 (fun _ ↦ WeylValueSpace (Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r) (D.descentPair ϑ j).colsMinus) b)

/-- The product forms in the class sums of the gluing map. -/
lemma glue_apply (bases : (Exchange.ShortRowBases D.m D.piM)) (ζ : FormTuple j) :
    glue (bases := bases) j ϑ L ζ = (D.M ^ (splittingV j ϑ).denominatorExponent : ℂ) •
      ∑ b : (Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2)) × (Exchange.SecondFactorClasses D.RowIndex D.m D.t D.r D.piM),
        stdClassSum (gluingLevel j ϑ b.1.1) fun h : Gf D.E (FirstFactorIndex D.RowIndex D.m j) ↦
          (splittingV j ϑ).productForm (glueLattice j ϑ L b.1) (h, b.2.out)
            (firstFactor (bases := bases) j ϑ b.1 h) (ζ b) := by
  simp only [glue, scaledSumOfClassMaps_apply]
  rfl

end New.Rows

end
