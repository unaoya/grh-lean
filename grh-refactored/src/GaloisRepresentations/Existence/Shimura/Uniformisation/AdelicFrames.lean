module

public import Representations.UnitaryGroups.Adelic.Unitary.StrongApproximation
public import GaloisRepresentations.Existence.Cohomology.Etale.Basic
public import Foundations.Analysis.General.Measure.HaarModulus
public import AutomorphicTheory.ThetaFunction.Shimura.ComplexTheta.AppellHumbertData
public import NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings
public import NumberTheory.NumberFields.Adelic.AdelicMatrixSpaces.MatrixConstructions
public import NumberTheory.NumberFields.Adelic.AdelicMatrixSpaces.AdelicTorsion
public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.SignedFrames

/-!
# Adelic frames over a CM field, torsion classes, period lattices and period maps

This file develops the linear algebra over a CM field `E` used to count points. `NumberFields.CMBase E` fixes
a CM type `Φ` and a base infinite place `v₀`, where the signature condition is imposed.
`NumberFields.AdelicTorsion E n` is `(𝔸f E / Ô E)ⁿ`, an adelic model of `(E / 𝓞 E)ⁿ`. Here `𝔸f E` is the ring
of finite adeles and `Ô E` the ring of integral finite adeles. `NumberFields.Variety.torsionClass` is the
class map. Adelic frames give lattices of rational vectors in `(E ⊗ ℝ)ⁿ`, which are shown to be
discrete and full. A complex matrix gives a complex structure on this space.

## Main definitions and results

* `UnitaryGroups.Variety.IsFrameFor β x`: `xᴴ β x` is a scalar matrix `ε • 1` with `ε` a unit of `Ẑ = Ô ℚ`.
* `UnitaryGroups.Variety.IsSignedFrame x J`: `x` is a frame of some `β` that is positive definite at every
  infinite place other than `v₀`, with `β J` positive definite at `v₀`.
* `Existence.Variety.ModuliPoint`: points `(x, J, P)` at infinite level, with the action
  `Existence.Variety.ModuliPoint.act` and the isomorphisms `Existence.Variety.ModuliPoint.IsLevelIso` at a level
  `K`.
* `Existence.Variety.IsPeriodMap`: a map onto a complex vector space that carries the complex structure
  `i J` at `v₀` and `i` at the other infinite places to multiplication by `i`.
* `NumberFields.Variety.exists_matrix_torsionClass_eq`: an `𝓞 E`-linear map `Eⁿ → AdelicTorsion E n` is
  `y ↦ torsionClass (h y)` for an adelic matrix `h`, found by compactness of `Ô`.

Notions from other files:
* `𝔸f E`, `Ô E`: the finite adeles of `E` and the integral ones (the product of the completions of
  `𝓞 E`); `finAdeleIncl ℚ E` maps the finite adeles of `ℚ` into those of `E`.
* `NumberFields.CMType E`: a CM type, a complex embedding `Φ w` for every infinite place `w` of `E`;
  `FinComplexSpace V`: `V` is a finite-dimensional complex vector space with its topology.

## Relation to the literature

Known; see `GaloisRepresentations.Existence.Shimura.Uniformisation.AppellHumbert` and `GaloisRepresentations.Existence.Shimura.IntegralModel.TowerExistence`
for sources.
-/

open Analysis Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

/-!
## Points at infinite level, period lattices and period maps

The dictionary between adelic data and complex tori.
-/

section ModuliPoint

open NumberField Matrix

namespace Existence.Variety
open FormalSeries.Variety NumberFields.Variety UnitaryGroups.Variety

variable (E n : Type) [Field E] [CMBase E] [Fintype n] [DecidableEq n]

/-! ### The real space and points at infinite level -/

/-- A complex point at infinite level: a finite adelic matrix `frame` (written `x` in the comments),
a complex matrix `reflection` (written `J` in the comments) that satisfies the signature condition
`UnitaryGroups.Variety.IsSignedFrame` at `v₀` together with `x`, and marked vectors `markedPoint i` (written
`P i` in the comments) in `(E ⊗ ℝ)ⁿ`. -/
structure ModuliPoint (ν : ℕ) where
  /-- The finite adelic matrix `x`, which gives the lattice `Eⁿ ∩ x Ôⁿ`. -/
  frame : GL n (𝔸f E)
  /-- The complex matrix `J`, which gives the complex structure at the place `v₀`. -/
  reflection : Matrix n n ℂ
  /-- The marked points, given by representatives in `(E ⊗ ℝ)ⁿ`. -/
  markedPoint : Fin ν → RealVectors E n
  /-- `(x, J)` is a signed frame: `x` is a frame for some matrix `β` over `E` with `Φ_{v₀}(β) J` and
  all `Φ_v(β)`, `v ≠ v₀`, positive definite. -/
  isSignedFrame : IsSignedFrame frame reflection
  /-- `J` is a reflection: `1` on a line and `-1` on a complement. -/
  isReflection : IsReflection reflection

variable {E n} {V : Type} [FinComplexSpace.{0} V] (ℓ : Matrix n n ℂ)
  (Q : RealVectors E n ≃L[ℝ] V) {ν : ℕ} (K : Subgroup (GL n (𝔸f E))) (z : GL n E)
  (a b : ModuliPoint E n ν)

/-- `Q` is a period map for the complex matrix `ℓ`: it carries the real endomorphism of
`(E ⊗ ℝ)ⁿ` given by `i ℓ` at the place `v₀` and by `i` at the other infinite places to
multiplication by `i` on `V`. -/
def IsPeriodMap : Prop :=
  ∀ w : RealVectors E n,
    Q (Complex.I • fun (i : n) (v : InfinitePlace E) ↦
        ((if v = v₀ then ℓ else 1) *ᵥ fun j : n ↦ w j v) i) =
      Complex.I • Q w

/-! ### The action on points and isomorphisms at a level -/

/-- The action on a point `a = (x, J, P)` of an adelic similitude `g` and of integers `α i` of
`E`: the result is `(x g, J, α i • P i)`, where `α i` acts on `(E ⊗ ℝ)ⁿ` through the CM type. -/
def ModuliPoint.act (g : GUPlus E n) (α : Fin ν → 𝓞 E := 1) : ModuliPoint E n ν where
  frame := a.frame * g
  reflection := a.reflection
  markedPoint i := cmEmbedding (α i).val • a.markedPoint i
  isSignedFrame := by
    -- `g` is a similitude, and the rational matrix `1` leaves `x` and `J` unchanged
    obtain ⟨hg_GU, -⟩ := mem_GUPlus_iff.mp g.prop
    simpa [ratConj] using a.isSignedFrame.mul 1 hg_GU
  isReflection := a.isReflection

/-- The matrix `z` in `GL n E` is an isomorphism from `a = (x, J, P)` to `b = (x', J', P')` at
level `K`: `x'⁻¹ z x` lies in `K`, `z J z⁻¹ = J'` through `Φ v₀`, and `z (P i) - P' i` lies in
the lattice of `x'`. -/
@[mk_iff]
structure ModuliPoint.IsLevelIso where
  /-- With `x`, `x'` the adelic matrices of `a` and `b`, the matrix `x'⁻¹ z x` lies in `K`. -/
  mem_level : b.frame⁻¹ * toFinGL z * a.frame ∈ (K : Subgroup (GL n (𝔸f E)))
  /-- `z` conjugates the reflection of `a` to that of `b`: `z J z⁻¹ = J'`, through `Φ v₀`. -/
  reflection_eq : ratConj z a.reflection = b.reflection
  /-- `z` carries each marked point of `a` to that of `b`, modulo the lattice of `x'`. -/
  sub_mem_lattice (i : Fin ν) : realVecAction z (a.markedPoint i) - b.markedPoint i ∈ frameLattice
    b.frame

end Existence.Variety

end ModuliPoint


/-!
## Period maps: dimension, conjugation and complex multiplication

Linear algebra of a period map `Q : (E ⊗ ℝ)ⁿ ≃ V`, a real isomorphism from
`NumberFields.Variety.RealVectors E n` onto a complex vector space.

* `Existence.Variety.IsPeriodMap.ratConj_eq`: a complex linear map induced by `z ∈ GL n E` conjugates the
  two complex structures.
-/

section PeriodMultiplication

open Matrix NumberField Module Fintype

namespace Existence.Variety
open FormalSeries.Variety NumberFields.Variety UnitaryGroups.Variety

variable (E : Type _) (n : Type) [Field E] [CMBase E] [Fintype n]

/-- The complex vector space `ℂ ^ (n − 1)` (`n` the number of indices), which contains the parameter
domains of the families of periods. -/
abbrev BallBase : Type := Fin (card n - 1) → ℂ

/-- The complex vector space `ℂ × ℂ ^ (n − 1) × ∏_v ℂ ^ n`, the product over the infinite places
`v` of `E` other than `v₀`. -/
abbrev BallFibre : Type _ := (ℂ × BallBase n) × ({v : InfinitePlace E // v ≠ v₀} → n → ℂ)

variable {E n} [DecidableEq n] {V V' : Type} [FinComplexSpace V] [FinComplexSpace V']
  {ℓ : Matrix n n ℂ} {Q : RealVectors E n ≃L[ℝ] V}

lemma smul_eq_re_smul_add_im_smul (a : ℂ) (z : V) : a • z = a.re • z + a.im • Complex.I • z := by
  match_scalars
  simp

omit [DecidableEq n] in
/-- If `(E ⊗ ℝ)ⁿ` is isomorphic over `ℝ` to the complex vector space `V`, the complex dimension of
`V` is `abelianDim E n`, the number of indices times the number of infinite places of `E`. -/
lemma finrank_eq_abelianDim (Q : RealVectors E n ≃L[ℝ] V) : finrank ℂ V = abelianDim E n := by
  -- Compare real dimensions: `2 dim_ℂ V` and `2` for each index and infinite place.
  have h_real : 2 * finrank ℂ V = card n * (card (InfinitePlace E) * 2) := by
    simpa [finrank_real_of_complex, finrank_pi_fintype] using Q.symm.finrank_eq
  rw [abelianDim]
  linarith

/-- `finrank_eq_abelianDim` for a period map `Q`, for dot notation; only the real isomorphism is
used. -/
lemma IsPeriodMap.finrank_eq_abelianDim (_hQ : IsPeriodMap ℓ Q) : finrank ℂ V = abelianDim E n :=
  Existence.Variety.finrank_eq_abelianDim Q

/-- Let `Q` and `R` be period maps for the matrices `ℓ` and `J` (hypotheses `hQ`, `hR`). If a
complex linear map `F` corresponds under them to a matrix `z ∈ GL n E` (hypothesis `hF`), then
`z ℓ z⁻¹ = J` at `v₀`. -/
lemma IsPeriodMap.ratConj_eq (hQ : IsPeriodMap ℓ Q) {J : Matrix n n ℂ}
    {R : RealVectors E n ≃L[ℝ] V'} (hR : IsPeriodMap J R) {z : GL n E} (F : V →ₗ[ℂ] V')
    (hF : ∀ w : RealVectors E n, F (Q w) = R (realVecAction z w)) :
    ratConj z ℓ = J := by
  -- It suffices to show `z * ℓ = J * z` at `v₀`, tested on a vector `u`.
  refine (z.map _).mul_inv_eq_iff_eq_mul.mpr (ext_iff_mulVec.mpr fun u ↦ ?_)
  -- Apply `R.symm ∘ F` to the period equation of `Q` at the vector that is `u` at every place, and
  -- read off the component at `v₀`. By `hF` the left side is `i z ℓ u`; by `ℂ`-linearity of `F`,
  -- `hF` and `hR` the right side is `i J z u`.
  have h_period := congrArg (fun (y : V) (i : n) ↦ R.symm (F y) i v₀) (hQ fun k : n ↦ u k • 1)
  simpa [hF, ← hR _, funext_iff] using h_period

/-- Multiplication by `c ∈ E ⊗ ℝ` (a complex number `c v` at each infinite place `v`), carried to
`V` by the period map `Q`, as a complex linear map; this is a ring homomorphism in `c`. -/
@[simps! apply_apply]
noncomputable def IsPeriodMap.complexMul (h : IsPeriodMap ℓ Q) :
    (InfinitePlace E → ℂ) →+* V →L[ℂ] V where
  toFun c :=
    { Q.arrowCongr Q (c • 1) with
      map_smul' a := by
        -- The map is real linear. By `h`, `I` corresponds under `Q` to matrices acting place by
        -- place, and these commute with the scalars `c v`.
        simp [Q.surjective.forall, ← h _, ← Q.symm.injective.eq_iff, smul_eq_re_smul_add_im_smul a,
          funext_iff,
          mulVec_apply_eq_sum, Finset.mul_sum, mul_left_comm] }
  map_one' := by simp [DFunLike.ext_iff]
  map_mul' := by simp [mul_smul, DFunLike.ext_iff]
  map_zero' := by simp [DFunLike.ext_iff]
  map_add' := by simp [add_smul, DFunLike.ext_iff]

end Existence.Variety

end PeriodMultiplication

/-! ## Linear maps to the adelic torsion module -/

end
