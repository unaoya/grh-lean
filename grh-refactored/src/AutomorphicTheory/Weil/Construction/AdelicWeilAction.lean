module

public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.RationalPoints
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.RationalCoordinates
public import AutomorphicTheory.Weil.Construction.FiniteCocycle
public import AutomorphicTheory.Weil.Fock.Basic
public import NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings

/-!
# The adelic Weil action and its local operators

The real and finite Heisenberg data combine to give the action on the adelic model. The local
operators are obtained from this action by integration or Heisenberg translation.

## Relation to the literature

Source: undetermined.
-/

open Analysis ClassField CyclotomicTower Existence MatrixAlgebra NumberFields UnitaryGroups Weil

@[expose] public section


noncomputable section

namespace Weil

/-! ## The adelic Heisenberg datum as sum of its real and finite parts -/

section AdelicSum

open NumberField Matrix WeilData Fock Finset Fintype Prod Complex stdLattice Real

variable (E : Type*) [Field E] [CMType E] [WeilArithmeticData E]
  {n : Type*} [Fintype n] [DecidableEq n] (s : n → ℤˣ)

/-- At an infinite place `w`, the component κ_w of the idele κ = `scaleIdele E` satisfies
conj κ_w · κ_w · 2π Im(Φ_w ȷ) = 1, where `Φ w` is the embedding of the CM type at `w` and ȷ is the
element `j` of the Weil data. -/
lemma WeilData.conj_scaleIdele_mul (w : InfinitePlace E) :
    starRingEnd ℂ ((scaleIdele E).val.1 w) * (scaleIdele E).val.1 w * (2 * π * (Φ w j).im) = 1 := by
  -- `scaleIdele` is real at `w`, the inverse square root of `2 * π * (Φ w j).im > 0`.
  simpa [val_scaleIdele_fst, field, ← ofReal_pow, pi_pos, im_pos, le_of_lt] using (im_pos w).ne'

open scoped Classical in
/-- The isomorphism (y,z) ↦ κ·(y,z), κ = `scaleIdele E`, from complex coordinates y (indexed by
pairs (infinite place, index)) times finite adelic vectors z onto 𝔸^n. Along it the bicharacter β of
`adelicHeisenberg E s` and `CyclotomicTower.vacuumFn` are the products of the real ones, for the signs
`realSigns E s`, and the finite ones. -/
def adelicSum :
    (adelicHeisenberg E s).OrthogonalSum (realHeisenberg (realSigns E s))
      (stdLattice.finHeisenberg E n)
      vacuumFn where
  -- Join the archimedean and the finite coordinates into adeles, and scale by `scaleIdele`.
  equiv.toAddEquiv :=
    { toFun y i := scaleIdele E * (fun w ↦ y.1 (w, i), y.2 i)
      invFun x := (fun p ↦ ((scaleIdele E)⁻¹ * x p.2).1 p.1, fun i ↦ ((scaleIdele E)⁻¹ * x i).2)
      left_inv y := by simp [-fst_mul, -snd_mul]
      right_inv x := by simp [-fst_mul, -snd_mul]
      map_add' x y := by simp [funext_iff, ← mul_add, -fst_mul, -snd_mul] }
  beta_equiv x y := by
    have conj_j (σ : E →+* ℂ) : -σ j = starRingEnd ℂ (σ j) := by
      simpa [star_j] using map_star_complex σ j
    -- Both sides are a complex exponential times a value of `ψf`. At an infinite place `w`,
    -- `Φ w j` is purely imaginary, and `conj_scaleIdele_mul` cancels `2π Im (Φ w j)` against
    -- `|scaleIdele|²`.
    simp [adelicHeisenberg, realHeisenberg, stdLattice.finHeisenberg, stdAddChar, fourierChar,
      stdForm, signMatrix,
      ← sum_sub_distrib, map_ofNat, ← sum_neg_distrib, re_eq_add_conj, sum_mul, mul_sum, dotProduct,
      mulVec_diagonal, fst_sum, snd_sum, val_scaleIdele_snd, sum_prod_type, sum_div, half,
      selfDualAddChar_apply]
    grind [conj_scaleIdele_mul, im_eq_sub_conj, I_sq]
  vac_equiv y := by
    -- Both sides vanish unless `y.2` is integral; the Gaussians agree by `conj_scaleIdele_mul`.
    simp [vacuumFn, finVac, realVac, neg_div, mul_pow, ← conj_mul', mem_stdLattice,
      ↓sum_prod_type_right, val_scaleIdele_snd, mul_sum, dotProduct, sum_div, half,
        selfDualAddChar_apply]
    grind [conj_scaleIdele_mul, stdLattice.traceOneAdele]

variable {E s}

/-- Along `Weil.adelicSum` the matrix of `g` acts on the complex coordinates by the block diagonal
matrix `blockU g.1` of its infinite components `g.1 w`, and on the finite adelic vector by its
finite component `g.2`. -/
lemma adeleMatrix_mulVec_adelicSum (g : G E s) (y : (InfinitePlace E × n → ℂ) × (n → 𝔸f E)) :
    g.adeleMatrix *ᵥ (adelicSum E s).equiv y =
      (adelicSum E s).equiv ((blockU g.1).val.val *ᵥ y.1, g.2.val.val *ᵥ y.2) := by
  -- The first case is at the infinite places, the second is the finite component.
  ext <;> simp [adelicSum, mulVec, mul_left_comm, blockDiagonal, dotProduct, fst_sum, snd_sum,
    sum_prod_type, mul_sum]

end AdelicSum

/-!
## Multiplier, vacuum measure and action of the adelic unitary group

* `Weil.weilMultiplier`: the multiplier `Δ`, the product of the real ones `Weil.Fock.realMultiplier`
  and the finite one `Weil.finMultiplier`.
* `Weil.vacuumMeasure`, `Weil.isVacuum_vacuumFn`: a Haar measure on `𝔸 ^ n` for which
  `CyclotomicTower.vacuumFn` is a vacuum.
* `Weil.adelicAction`: the action of `UnitaryGroups.G E s` by matrices, with multiplier `Δ`.
-/

section AdelicAction

open Matrix MeasureTheory Measure U NumberField Fock Heisenberg G

section Arithmetic

variable {E : Type*} [Field E] [CMType E] [WeilArithmeticData E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (g : G E s)

/-- The multiplier Δ(g) = Δ_f(g_f) ∏_w conj(det d_w) of an element g of the adelic unitary group
`G E s`: the product runs over the infinite places w, d_w is the block of g_w on the coordinates of
sign −1, and Δ_f is `Weil.finMultiplier`, the multiplier of the action `finAction` on finite adelic
vectors. -/
def weilMultiplier : ℂ := (∏ w : InfinitePlace E, realMultiplier (g.1 w)) * finMultiplier g.2

/-- The Haar measure on 𝔸^n that is the image of the product of `Analysis.Fock.normalizedVolume` and
`Weil.latticeMeasure` under the isomorphism `Weil.adelicSum` from real and finite coordinates. The
isomorphism does not depend on the signs, so the signs `1` are used. -/
def vacuumMeasure : Measure (n → 𝔸 E) :=
  ((normalizedVolume (InfinitePlace E × n)).prod (latticeMeasure E n)).map (adelicSum E 1).equiv

/-- The product Haar measure remains Haar under the map `(adelicSum E 1).equiv`. -/
instance instIsAddHaarMeasureForall𝔸VacuumMeasure : (vacuumMeasure (E := E) (n := n)).IsAddHaarMeasure :=
  let μ := normalizedVolume (InfinitePlace E × n)
  let ν := latticeMeasure E n
  letI : (μ.prod ν).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure μ ν
  (adelicSum E (n := n) 1).equiv.isAddHaarMeasure_map (μ.prod ν)

/-- The function `CyclotomicTower.vacuumFn` (Gaussian at infinity times twisted lattice indicator at finite
places) is a vacuum, in the sense of `Weil.Heisenberg.IsVacuum`, for the bicharacter β of signs s and
the measure `Weil.vacuumMeasure`: it is the product of a real and a finite vacuum. -/
instance isVacuum_vacuumFn : (adelicHeisenberg E s).IsVacuum vacuumMeasure vacuumFn :=
  (adelicSum E s).isVacuum

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] (g : G E s)

/-- The adelic unitary group `G E s` acts on 𝔸^n through `G.toUnitary`, by its matrix. -/
instance : DistribMulAction (G E s) (n → 𝔸 E) := .compHom _ toUnitary.toMonoidHom

@[simp]
lemma smul_eq_adeleMatrix_mulVec (x : n → 𝔸 E) : g • x = g.adeleMatrix *ᵥ x := rfl

instance : ContinuousSMul (G E s) (n → 𝔸 E) := by
  refine ⟨?_⟩
  simp
  fun_prop

end

/-- The multiplier of `g⁻¹` is the complex conjugate of the multiplier of `g`. -/
lemma weilMultiplier_inv : weilMultiplier g⁻¹ = starRingEnd ℂ (weilMultiplier g) := by
  simp [Weil.weilMultiplier, realMultiplier, finMultiplier_inv, ← principalMinor_coe_inv]

/-- The continuous, β- and measure-preserving action of the adelic unitary group on 𝔸^n by matrices.
Its multiplier is `Weil.weilMultiplier`. The finite action `A` with multiplier
`finMultiplier` supplies the finite part of the cocycle identity. -/
@[simps Δ]
def adelicActionOfFiniteAction
    (A : (stdLattice.finHeisenberg E n).MultiplierAction (latticeMeasure E n)
      stdLattice.finVac (Gf E n))
    (hΔ : A.Δ = finMultiplier) :
    (adelicHeisenberg E s).MultiplierAction vacuumMeasure vacuumFn (G E s) where
  Δ := Weil.weilMultiplier
  beta_smul := by simp [adelicHeisenberg, adeleMatrix, ↓form_mulVec_mulVec]
  measurePreserving g :=
    -- Along `adelicSum` the action is the product of the real and the finite action.
    MeasurePreserving.of_semiconj ⟨by fun_prop, rfl⟩
      (MeasurePreserving.prod ((realAction (realSigns E s)).measurePreserving (blockU g.1))
        (A.measurePreserving g.2))
      (fun y ↦ (adeleMatrix_mulVec_adelicSum g y).symm) (by fun_prop)
  continuous_delta := by
    have h_fin : Continuous (finMultiplier : Gf E n → ℂ) := hΔ ▸ A.continuous_delta
    exact Continuous.mul (by fun_prop [realMultiplier]) h_fin.snd'
  Δ_one := by simp [Weil.weilMultiplier, realMultiplier, finMultiplier_eq_one_of_mem]
  Δ_inv := weilMultiplier_inv
  cocycle g h := by
    -- Multiply the cocycle identities of the real and of the finite action. Along `adelicSum` the
    -- double integral is the product of the real and the finite one.
    have h_fin := A.cocycle g.2 h.2
    rw [hΔ] at h_fin
    have h_mul := congr_arg₂ (· * ·)
      ((realAction (realSigns E s)).cocycle (blockU g.1) (blockU h.1)) h_fin
    simpa only [Weil.weilMultiplier, ← realMultiplier_blockU, ← map_mul, ← map_inv,
      smul_eq_adeleMatrix_mulVec, ← map_add, OrthogonalSum.beta_equiv, realAction,
      (adelicSum E s).integral_eq_integral_prod, adeleMatrix_mulVec_adelicSum,
        OrthogonalSum.vac_equiv,
      ← integral_prod_mul, mul_mul_mul_comm _ _ (_ * _), mul_mul_mul_comm _ (realVac _),
      mul_mul_mul_comm _ (realMultiplier _)] using! h_mul.trans (one_mul 1)

end Arithmetic

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (g : G E s)

/-- The adelic action with the finite cocycle supplied by a primitive 5040th root. -/
@[simps (rhsMd := .default) Δ]
def adelicAction : (adelicHeisenberg E s).MultiplierAction vacuumMeasure vacuumFn (G E s) :=
  adelicActionOfFiniteAction finActionOfPrimitiveRoot rfl

/-- The multiplier `weilMultiplier g` = Δ_f(g_f) ∏_w conj(det d_w) of `g` in the adelic unitary
group `G E s` does not vanish. Here w runs over the infinite places, d_w is the block of g_w on the
coordinates of sign −1, and Δ_f = `finMultiplier`. It is a factor of the left side of the cocycle
identity. -/
lemma weilMultiplier_ne_zero : weilMultiplier g ≠ 0 := by
  intro h_zero
  simpa [adelicAction_Δ, h_zero] using (adelicAction (s := s)).cocycle g g

end AdelicAction

end Weil

/-! ## The space 𝒮(V) and its operators -/

namespace Weil

open NumberField Matrix WeilData Filter Finset Heisenberg Fock IsVacuum Space Equiv Circle
  Complex
open scoped Classical

section ArithmeticModel

variable {E : Type*} [Field E] [CMType E] [WeilArithmeticData E]
  {n : Type _} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} (V : Space E n s) (x y : n → 𝔸 E)

/-- The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
under the L¹ norm; it depends only on the signs of V. -/
def 𝒮 (_ : Space E n s) : Type _ := Model (adelicHeisenberg E s)
  deriving NormedAddCommGroup, NormedSpace ℂ, CompleteSpace

section  -- declarations of `UnitaryGroups.Space`
open UnitaryGroups.Space

/-- The Heisenberg representation y ↦ ϱ(y) of (𝔸^n, β) on the Banach space 𝒮(V). -/
def _root_.UnitaryGroups.Space.heisenbergRep : (adelicHeisenberg E s).Rep (𝒮 V) := IsVacuum.heisenbergRep

/-- The Heisenberg operator of an adelic vector `y` on `𝒮 V`. -/
abbrev _root_.UnitaryGroups.Space.ϱ : 𝒮 V →L[ℂ] 𝒮 V := V.heisenbergRep.ρ y

/-- The representation `ω(g)c = Δ(g) ∫ c(y) ϱ(gy) vac dy` obtained from a
finite action `A` with multiplier `finMultiplier`. -/
def _root_.UnitaryGroups.Space.omegaWithFiniteAction
    (A : (stdLattice.finHeisenberg E n).MultiplierAction (latticeMeasure E n)
      stdLattice.finVac (Gf E n))
    (hΔ : A.Δ = finMultiplier) : G E s →* 𝒮 V →L[ℂ] 𝒮 V :=
  weilRep (adelicActionOfFiniteAction A hΔ)

/-- The bounded sesquilinear form ⟨c, c′⟩ = ∫ c̄ c′ over 𝔸^n on 𝒮(V), on the underlying integrable
functions, conjugate-linear in the first variable. -/
def _root_.UnitaryGroups.Space.dataInner : 𝒮 V →L⋆[ℂ] 𝒮 V →L[ℂ] ℂ := modelInner

/-- The Heisenberg operators `ϱ x` keep the inner product. -/
lemma _root_.UnitaryGroups.Space.dataInner_rho (f f' : 𝒮 V) : V.dataInner (V.ϱ x f) (V.ϱ x f') = V.dataInner f f' :=
  modelInner_heisenbergOp ..

/-- The vacuum: the function e (Gaussian times twisted lattice indicator) as an element of 𝒮(V). -/
def _root_.UnitaryGroups.Space.vacElem : 𝒮 V := IsVacuum.vacElem

end

/-! ### Real and finite coordinates -/

/-- The additive map from complex vectors indexed by pairs (infinite place τ, coordinate i) to 𝔸^n
that multiplies the coordinates at τ by (2π Im τ(ȷ))^(−1/2), ȷ being the element `j` of the Weil
data, and puts zero at the finite places. -/
def realVec : (InfinitePlace E × n → ℂ) →+ n → 𝔸 E :=
  AddMonoidHom.mk' (fun y i ↦ ((scaleIdele E).1.1 * fun w ↦ y (w, i), 0)) <| by
    simp [mul_add, funext_iff]

/-- The archimedean part of an adelic vector y in Fock coordinates: the complex numbers (2π Im
τ(ȷ))^{1/2}·y_{i,τ}, indexed by infinite places τ and coordinates i. -/
def realCoord (p : InfinitePlace E × n) : ℂ := (y p.2).1 p.1 / (scaleIdele E).val.1 p.1

omit [Fintype n] [DecidableEq n] in
/-- The coordinate at `(τ, i)` is the real component of `y i` at `τ` divided by the scale idele
at `τ`. -/
@[simp]
lemma realCoord_apply (p : InfinitePlace E × n) :
    realCoord y p = (y p.2).1 p.1 / (scaleIdele E).val.1 p.1 := rfl

/-- For an adelic vector y, the finite adelic vector with coordinates α⁻¹ times the finite part
of y_i, α the finite idele of the Weil data. -/
abbrev finCoord (i : n) : 𝔸f E := α⁻¹.val * (y i).2

/-- The adelic vector with finite part αx (α the finite idele of the Weil data) and zero real part,
for a finite adelic vector x. -/
def finVec (x : n → 𝔸f E) (i : n) : (InfinitePlace E → ℂ) × 𝔸f E := ((0, α.val * x i) : 𝔸 E)

omit [Fintype n] [DecidableEq n] in
/-- The infinite component of the embedded finite vector is zero. -/
@[simp]
lemma finVec_apply_fst (x : n → 𝔸f E) (i : n) : (finVec x i).1 = 0 := rfl

omit [Fintype n] [DecidableEq n] in
/-- The finite component of the embedded vector at `i` is `α.val * x i`. -/
@[simp]
lemma finVec_apply_snd (x : n → 𝔸f E) (i : n) : (finVec x i).2 = α.val * x i := rfl

omit [Fintype n] [DecidableEq n] in
/-- An adelic vector `y` is the real vector of its archimedean coordinates plus its finite part. -/
lemma realVec_realCoord_add : realVec (realCoord y) + (fun i : n ↦ (0, (y i).2)) = y := by
  -- The real part is `κ * (y / κ)` with `κ = scaleIdele E`, and `κ ≠ 0` at every infinite place.
  have h_ne (w : InfinitePlace E) : (scaleIdele E).val.1 w ≠ 0 := by
    grind [conj_scaleIdele_mul]
  ext <;> simp [realVec, realCoord_apply, mul_div_cancel₀ _ (h_ne _)]

/-- Along `adelicSum`, real coordinates `y` with zero finite part give the adelic vector
`realVec y`. -/
@[simp]
lemma adelicSum_real_eq_realVec (s : n → ℤˣ) (y : InfinitePlace E × n → ℂ) :
    (adelicSum E (n := n) s).equiv (y, 0) = realVec y := by
  ext i <;> simp [adelicSum, realVec]

/-- The coercion to `ℂ` of a finite product of elements of the circle is the product of their
coercions. -/
lemma _root_.Circle.coe_prod {ι : Type*} (t : Finset ι) (f : ι → Circle) :
    ((∏ i ∈ t, f i : Circle) : ℂ) = ∏ i ∈ t, (f i : ℂ) :=
  map_prod Circle.coeHom f t

/-- The bicharacter `β` of the adelic Heisenberg datum of signs `s` is the product, over the
coordinates `i`, of the bicharacters of the lines of sign `s i`. -/
lemma adelicHeisenberg_beta_eq_prod :
    (adelicHeisenberg E s).β x y =
      ∏ i : n,
        (adelicHeisenberg E fun _ : Unit ↦ s i).β (fun _ : Unit ↦ x i) fun _ : Unit ↦ y i := by
  -- The character `stdAddChar E` turns the sum over coordinates into a product.
  simp [adelicHeisenberg, stdForm, dotProduct, mulVec_diagonal, mul_sum, AddChar.map_sum_eq_prod,
    Circle.coe_prod]

omit [DecidableEq n] in
/-- The vacuum function of `𝔸^n` is the product, over the coordinates, of the vacuum functions of
the lines. -/
lemma vacuumFn_eq_prod : vacuumFn x = ∏ i : n, vacuumFn fun _ : Unit ↦ x i := by
  -- The indicator, the Gaussian and the character `ψf E` each factor over the coordinates.
  simp [vacuumFn, prod_ite_zero, ← Complex.exp_sum, mul_sum,
    prod_mul_distrib, AddChar.map_sum_eq_prod, Circle.coe_prod]

end ArithmeticModel

end Weil
namespace UnitaryGroups.Space
open Weil
open NumberField Matrix WeilData Filter Finset Heisenberg Fock IsVacuum Space Equiv Circle
  Complex
open scoped Classical

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s)

/-- The Weil representation: the homomorphism from the adelic unitary group to the bounded operators
on 𝒮(V), ω(g)c = Δ(g) ∫ c(y) ϱ(gy) vac dy, where Δ is `Weil.weilMultiplier`. -/
def ω : G E s →* 𝒮 V →L[ℂ] 𝒮 V := weilRep adelicAction

end UnitaryGroups.Space
namespace Weil
open NumberField Matrix WeilData Filter Finset Heisenberg Fock IsVacuum Space Equiv Circle
  Complex
open scoped Classical

end Weil

/-! ## Laws of the Weil representation -/

namespace Weil
end Weil
namespace UnitaryGroups.Space
open Weil

open Matrix ComplexConjugate Heisenberg.IsVacuum

variable {E : Type _} [Field E] [CMType E] [WeilData E]
  {n : Type _} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} (V : Space E n s) (g : G E s) (x y : n → 𝔸 E) (f f' : 𝒮 V)

/-- Superposition: a bounded linear map `T` from `𝒮 V` to a complex Banach space is determined by
its values on the translates ϱ(y) vac of the vacuum `vacElem`. Specifically, `T f` = ∫ ⟨ϱ(y) vac, f⟩
T(ϱ(y) vac) dy, where ⟨·,·⟩ is `dataInner` and the integral over y ∈ 𝔸^n is taken against
`vacuumMeasure`. That measure is the Haar measure on 𝔸^n given by the product of the normalized
volume on the real coordinates and the lattice measure on the finite coordinates. -/
private lemma map_eq_integral_dataInner {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] (T : 𝒮 V →L[ℂ] Y) :
    T f = ∫ y : n → 𝔸 E, V.dataInner (V.ϱ y V.vacElem) f • T (V.ϱ y V.vacElem) ∂vacuumMeasure := by
  refine (map_eq_integral f T).trans ?_
  congr with y : 1
  exact congrArg (· • T (V.ϱ y V.vacElem)) (modelInner_heisenbergOp_vacElem y f).symm

/-- The Weil representation `(g, f) ↦ ω(g) f` is jointly continuous. -/
@[fun_prop]
lemma continuous_omega : Continuous fun p : G E s × 𝒮 V ↦ V.ω p.1 p.2 := continuous_weilRep ..

/-- The Weil operators intertwine the Heisenberg operators: ω(g)ϱ(x)f = ϱ(gx)ω(g)f for g in G, x
an adelic vector and f in 𝒮(V). -/
lemma omega_rho : V.ω g (V.ϱ x f) = V.ϱ (g.adeleMatrix *ᵥ x) (V.ω g f) := weilRep_heisenbergOp ..

/-- The Weil operators `ω g` keep the inner product. -/
lemma dataInner_omega : V.dataInner (V.ω g f) (V.ω g f') = V.dataInner f f' := modelInner_weilRep ..

/-- The inner product is definite: `⟨f, f⟩ = 0` forces `f = 0`. -/
lemma eq_zero_of_dataInner_self {f : 𝒮 V} : V.dataInner f f = 0 → f = 0 :=
  eq_zero_of_modelInner_self

/-- The vacuum has inner square one. -/
lemma dataInner_vacElem_vacElem : V.dataInner V.vacElem V.vacElem = 1 := by
  -- Pairing with the vacuum evaluates the vacuum function at `0`, where it is `1`.
  have h_eval : V.dataInner V.vacElem V.vacElem =
      (Heisenberg.IsVacuum.vacElem : Model (adelicHeisenberg E s)) 0 := modelInner_vacElem ..
  simp [h_eval, vacuumFn]

/-- The Heisenberg matrix coefficient of `vacElem` at `y` is the vacuum function `CyclotomicTower.vacuumFn` at
`y`. -/
lemma dataInner_vacElem_rho_vacElem : V.dataInner V.vacElem (V.ϱ y V.vacElem) = vacuumFn y := by
  -- Conjugating swaps the arguments, the reproducing property gives the value of the vacuum
  -- function at `y`, and that function is real. `erw`: the rewrites must see through `V.dataInner`,
  -- `V.ϱ` and `V.vacElem`.
  erw [← conj_modelInner, modelInner_heisenbergOp_vacElem, (adelicSum E s).isVacuum.conj_apply]

/-- For a hermitian space `V` over a CM field `E` with Weil data, and `g` in the adelic unitary
group `G E s`, let `vacElem` be the vacuum vector of `𝒮 V` (a Gaussian times a twisted lattice
indicator). The matrix coefficient ⟨vac, ω(g) vac⟩ (`dataInner`, conjugate-linear in the first
variable) equals (conj Δ(g))⁻¹. Here Δ(g) = Δ_f(g_f) ∏_w conj(det d_w) is the multiplier
`Weil.weilMultiplier`, with d_w the block of g_w on the coordinates of sign −1. -/
lemma dataInner_vacElem_omega_vacElem :
    V.dataInner V.vacElem (V.ω g V.vacElem) = (conj (weilMultiplier g))⁻¹ := by
  -- Pairing with the vacuum evaluates `ω g vacElem` at `0`.
  have h_eval : V.dataInner V.vacElem (V.ω g V.vacElem) =
      weilRep adelicAction g Heisenberg.IsVacuum.vacElem 0 := modelInner_vacElem ..
  rw [h_eval]
  exact eq_inv_of_mul_eq_one_right (conj_delta_mul_weilRep_vacElem adelicAction g)

/-- The operator norm of `ω g` is at most the norm of the vacuum times `|Δ g|`. -/
lemma norm_omega_le : ‖V.ω g‖ ≤ ‖V.vacElem‖ * ‖weilMultiplier g‖ :=
  norm_weilRep_le adelicAction g

/-- For `g` in the adelic unitary group, the inner product `dataInner` of ω(g) vac with its
translate ϱ(y) ω(g) vac is `vacuumFn` evaluated at the adelic vector g⁻¹y. `vacuumFn` is the adelic
vacuum function: for x it is exp(−π ∑_{i,τ} Im(τȷ)|x_{i,τ}|²) · ψ_f(½c₀ȷ x_f*x_f) when the finite
part x_f lies in αÔ^n, and 0 otherwise. -/
lemma dataInner_omega_vacElem_rho :
    V.dataInner (V.ω g V.vacElem) (V.ϱ y (V.ω g V.vacElem)) = vacuumFn (g⁻¹.adeleMatrix *ᵥ y) := by
  have h_move : V.ϱ y (V.ω g V.vacElem) = V.ω g (V.ϱ (g⁻¹.adeleMatrix *ᵥ y) V.vacElem) := by
    rw [omega_rho, mulVec_mulVec, ← G.adeleMatrix_mul, mul_inv_cancel, G.adeleMatrix_one,
      one_mulVec]
  rw [h_move, dataInner_omega, dataInner_vacElem_rho_vacElem]

/-- The inner product of the vacuum moved by `h` with its image under `ω g` is the inverse of the
conjugate of the multiplier of `h⁻¹ g h`. -/
lemma dataInner_omega_vacElem_omega (h : G E s) :
    V.dataInner (V.ω h V.vacElem) (V.ω g (V.ω h V.vacElem)) =
      (conj (weilMultiplier (h⁻¹ * g * h)))⁻¹ := by
  have h_move : V.ω g (V.ω h V.vacElem) = V.ω h (V.ω (h⁻¹ * g * h) V.vacElem) := by
    simp [← mul_apply_eq_comp, ← map_mul, mul_assoc]
  rw [h_move, dataInner_omega, dataInner_vacElem_omega_vacElem]

/-- Two bounded linear maps from `𝒮 V` to a complex Banach space that agree on `ω g (ϱ y vacElem)`
for one `g` and all adelic `y` are equal. -/
lemma ext_of_vacElem {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {T T' : 𝒮 V →L[ℂ] Y}
    (h_eq : ∀ y : n → 𝔸 E, T (V.ω g (V.ϱ y V.vacElem)) = T' (V.ω g (V.ϱ y V.vacElem))) :
    T = T' := by
  -- After composing with `ω g` the two maps agree on the translates of the vacuum, hence
  -- everywhere by superposition.
  have h_comp : T ∘L V.ω g = T' ∘L V.ω g := by
    ext f
    simp only [V.map_eq_integral_dataInner f (T ∘L V.ω g),
      V.map_eq_integral_dataInner f (T' ∘L V.ω g), ContinuousLinearMap.comp_apply, h_eq]
  ext f
  have h_inverse : V.ω g (V.ω g⁻¹ f) = f := by
    simp [← mul_apply_eq_comp, ← map_mul]
  have h_apply : T (V.ω g (V.ω g⁻¹ f)) = T' (V.ω g (V.ω g⁻¹ f)) :=
    DFunLike.congr_fun h_comp (V.ω g⁻¹ f)
  rwa [h_inverse] at h_apply

end UnitaryGroups.Space
namespace Weil
end Weil

namespace Weil
end Weil
namespace UnitaryGroups.Space
open Weil

open NumberField Matrix WeilData Filter Finset Heisenberg Fock IsVacuum Space Equiv Circle
  Complex
open scoped Classical

variable {E : Type*} [Field E] [CMType E] [WeilArithmeticData E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s)

/-! ### Local operators -/

/-- The bounded bilinear map (v, f) ↦ v ⊗ f = ∫ v(y) ϱ(y)f dy, for v in the Fock space, f in
𝒮(V), y over real vectors in Fock coordinates. -/
def integrated : Model (realHeisenberg (realSigns E s)) →L[ℂ] 𝒮 V →L[ℂ] 𝒮 V :=
  (V.heisenbergRep.left (adelicSum E s)).integrated

/-- For a finite adelic vector x, the operator ϱ_f(x) = ψ(½c₀ȷαᾱ x*x) ϱ(αx) on 𝒮(V), α the finite
idele of the Weil data, where c₀ = `traceOneAdele` is integral with c₀ + c̄₀ = 1. The scalar is
`semichar x`; with it these operators represent the lattice Ô^n. -/
def finHeisenbergOp (x : n → 𝔸f E) : 𝒮 V →L[ℂ] 𝒮 V := stdLattice.semichar x • V.ϱ (finVec x)

/-- For a set S of finite places, the operator P^S on 𝒮(V): the mean over y in Ô^n of
`UnitaryGroups.Space.finHeisenbergOp` at the part of y above S ∪ S̄. -/
def projOn (S : Set (FinPlace E)) : 𝒮 V →L[ℂ] 𝒮 V :=
  strongIntegral ((latticeMeasure E n).restrict (stdLattice E n)) fun y ↦
    V.finHeisenbergOp (idem S.conjClosure • y)

/-- The real vacuum projection: the bounded operator f ↦ ∫ exp(−|y|²/2) ϱ(y)f dy on 𝒮(V), y over
real vectors in Fock coordinates with measure `Analysis.Fock.normalizedVolume`. -/
abbrev projReal : 𝒮 V →L[ℂ] 𝒮 V := V.integrated Fock.vacVector

end UnitaryGroups.Space
namespace Weil
end Weil

end
