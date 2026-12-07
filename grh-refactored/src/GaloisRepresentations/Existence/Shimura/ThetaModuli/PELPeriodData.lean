module

public import GaloisRepresentations.Existence.Shimura.AbelianScheme.Basic
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.FlatClosure
public import GaloisRepresentations.Existence.Shimura.ThetaNormality.NormalGeneration
public import GaloisRepresentations.Existence.Shimura.Uniformisation.AdelicFrames
public import GaloisRepresentations.Existence.General.Geometry.PicardGroup

/-!
# PEL period data and the adelic Riemann form

Set up good places, adelic characters and the Riemann form of a polarised period map.

## Relation to the literature

Source: variant of known. G. Shimura, *On analytic families of polarized abelian varieties and automorphic functions* (1963). The PEL objects here are described by their complex uniformisations.
-/

open Analysis Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

namespace Existence.ThetaTori
end Existence.ThetaTori

@[expose] public section

noncomputable section

/-!
## PEL data, good primes and the class laws of a line bundle

* `Existence.PEL.IsGoodAt`: the ideals of `𝓞 E` at which the data are good.

`star` is complex conjugation, and `Existence.Pic` is written additively.
-/

namespace Existence

open NumberField Variety Submodule ThetaNull

variable {E : Type} [Field E] [CMBase E] {m : Type} [Fintype m]

open FormalSeries.Variety NumberFields.Variety UnitaryGroups.Variety in
/-- For ξ in E and vectors x, y of finite adeles of E, the finite adele ξ·∑ᵢ ȳᵢxᵢ. -/
def Variety.xiForm {E : Type} [Field E] [NumberField E] [IsCMField E]
    (ξ : E) (x y : m → 𝔸f E) : 𝔸f E := algebraMap E (𝔸f E) ξ * star y ⬝ᵥ x

variable (E)

open FormalSeries.Variety NumberFields.Variety UnitaryGroups.Variety in
/-- `r = c̄ c + 3 + ∑ₗ āₗ aₗ` in `𝓞 E` for some `r - 3` integers `aₗ` of `E` that span `𝓞 E` over
`ℤ`: the norm of `c` and the norms of the `aₗ` add up to `r - 3`. -/
def Variety.HasPadding (E : Type) [Field E] [NumberField E] [IsCMField E]
    (r : ℕ) (c : 𝓞 E) : Prop :=
  ∃ a : Fin (r - 3) → 𝓞 E,
    span ℤ (Set.range a) = ⊤ ∧ star c * c + 3 + ∑ l : Fin (r - 3), star (a l) * a l = r

/-- PEL data over the CM field `E`. (a) An integer `β` with `star β = 1 - β` and a level `𝔑` (field
`level`) with `𝔑 ≠ 0`. (b) An element `ξ` of `E`, which gives the pairing `ψf (ξ zᴴ y)` on vectors
with `rank` coordinates; the group `T` (field `dualTorsion`) of classes that pair trivially with all
integral vectors has odd order, and the subgroup `lagrangian` is its own annihilator and contains
the `r`-torsion. (c) Natural numbers `r` (field `paddedNorm`) with `r ≥ 3` and `i` (field
`exponentBound`) with a degree bound (`isCutDegree`), a bound by the level (`mem_torsionBy_level`)
and paddings of `1` and `β` to `r`. (d) Conditions on the images of `ξ` and `β` under the embeddings
of the CM type. The number `rank` of coordinates is not zero. -/
structure PEL where
  /-- An integer β of E with β̄ = 1 - β (field `star_beta`). -/
  β : 𝓞 E
  /-- The level 𝔑, an integer of E. -/
  level : 𝓞 E
  /-- The element ξ of E that defines the form tr(ξ yᴴ x). -/
  ξ : E
  /-- The number of coordinates of the vectors. -/
  rank : ℕ
  /-- The natural number r to which the norms are padded. -/
  paddedNorm : ℕ
  /-- The bound i on the exponents j of the degrees r ^ j that have to be read. -/
  exponentBound : ℕ
  /-- The group T of classes that pair trivially with all integral vectors (field
  `mem_dualTorsion`). -/
  dualTorsion : AddSubgroup (AdelicTorsion E (Fin rank))
  /-- A Lagrangian subgroup L of the torsion module. -/
  lagrangian : AddSubgroup (AdelicTorsion E (Fin rank))
  /-- The conjugate of β is 1 - β. -/
  star_beta : star β = 1 - β
  /-- The number r is at least 3. -/
  three_le_paddedNorm : 3 ≤ paddedNorm
  /-- The level is not zero. -/
  level_ne_zero : level ≠ 0
  /-- A monomial ideal in variables indexed by T that leaves at most `thetaRanks T r j` monomials of
  degree r ^ j for all j ≤ i does so for all j. Here `thetaRanks T r j` is the integer square root
  of the number of y with r ^ j • y ∈ T. -/
  isCutDegree : IsCutDegree dualTorsion exponentBound paddedNorm (thetaRanks dualTorsion paddedNorm)
  /-- The level 𝔑 kills every y with r ^ j • y in T for some j ≤ i. -/
  mem_torsionBy_level (j : ℕ) (hj : j ≤ exponentBound) (y : AdelicTorsion E (Fin rank))
    (hy : paddedNorm ^ j • y ∈ dualTorsion) :
    y ∈ torsionBy (𝓞 E) (AdelicTorsion E (Fin rank)) level
  /-- The group T has odd order (in particular it is finite). -/
  odd_card : Odd (Nat.card dualTorsion)
  /-- The class of y lies in T exactly when ψ_f(ξ zᴴ y) = 1 for every integral vector z. -/
  mem_dualTorsion (y : Fin rank → 𝔸f E) :
    torsionClass y ∈ dualTorsion ↔ ∀ z : Fin rank → 𝔸f E,
      torsionClass z = 0 → ψf E (xiForm ξ y z) = 1
  /-- L is its own annihilator: the class of y lies in L exactly when ψ_f(ξ zᴴ y) = 1 for every z
  whose class lies in L. -/
  mem_lagrangian (y : Fin rank → 𝔸f E) :
    torsionClass y ∈ lagrangian ↔
      ∀ z : Fin rank → 𝔸f E, torsionClass z ∈ lagrangian → ψf E (xiForm ξ y z) = 1
  /-- L contains the r-torsion. -/
  torsion_mem_lagrangian (s : AdelicTorsion E (Fin rank)) (hs : paddedNorm • s = 0) : s ∈ lagrangian
  /-- r is 1 + 3 plus the norms ā a of r - 3 integers that span the integers of E over ℤ. -/
  hasPadding_one : HasPadding E paddedNorm 1
  /-- r is β̄ β + 3 plus the norms ā a of r - 3 integers that span the integers of E over ℤ. -/
  hasPadding_beta : HasPadding E paddedNorm β
  /-- The rank is not zero. -/
  nonempty : Nonempty (Fin rank)
  /-- Under each embedding of the CM type, ξ has positive imaginary part. -/
  xi_im_pos (v : InfinitePlace E) : 0 < (Φ v ξ).im
  /-- Under each embedding of the CM type, ξ has real part zero. -/
  xi_re_eq_zero (v : InfinitePlace E) : (Φ v ξ).re = 0
  /-- Away from the base place v₀, the embedding takes β to the image of β̄ at v₀. -/
  emb_beta_eq_of_ne (v : InfinitePlace E) (hv : v ≠ v₀) : Φ v (β : E) = Φ v₀ (star (β : E))
  /-- At the base place, β and β̄ have different images. -/
  emb_star_beta_ne : Φ v₀ (star (β : E)) ≠ Φ v₀ (β : E)

namespace PEL

variable {E} (D : PEL E)

/-- Under each embedding of the CM type, `ξ` lies on the positive imaginary axis. -/
lemma xi_im_pos_and_re_eq_zero (v : InfinitePlace E) : 0 < (Φ v D.ξ).im ∧ (Φ v D.ξ).re = 0 :=
  ⟨D.xi_im_pos v, D.xi_re_eq_zero v⟩

/-- The index type `Fin D.rank` of the coordinates. -/
abbrev Index : Type := Fin D.rank

/-- The `𝓞 E`-submodule of classes in the torsion module killed by the level `𝔑`. -/
def levelTorsion : Submodule (𝓞 E) (AdelicTorsion E D.Index) :=
  torsionBy (𝓞 E) (AdelicTorsion E D.Index) D.level

/-- Every class in `T` is killed by the level `𝔑` (the case `j = 0` of `mem_torsionBy_level`). -/
lemma dualTorsion_le_levelTorsion : D.dualTorsion ≤ D.levelTorsion.toAddSubgroup :=
  fun y hy ↦ D.mem_torsionBy_level 0 (Nat.zero_le D.exponentBound) y (by simpa using hy)

attribute [instance] nonempty

/-- `T` is finite, as its order is odd and so nonzero. -/
instance : Finite D.dualTorsion := Nat.finite_of_card_ne_zero D.odd_card.pos.ne'

/-- The data `D` are good at the ideal `w` of `𝓞 E` when the following hold. Neither `r` nor the
order of `T` lies in `w`. There are a prime number `p` in `w` and an integer `b` congruent to `β`
modulo `w` such that `β - b` and `star β - b` are coprime. The ideal of `𝔑` and `w` times the ideal
of `p` and `star β - b` together generate the unit ideal. Some finite place `v ≠ w` contains both
`p` and `β - b`. -/
def IsGoodAt (w : Ideal (𝓞 E)) : Prop :=
  -- (a) `w` contains neither `r` nor the order of `T`
  (↑D.paddedNorm ∉ w ∧ ↑(Nat.card D.dualTorsion) ∉ w) ∧
  -- (b) `w` contains a prime number `p` and `β - b`, `b` an integer
  ∃ (p : ℕ) (b : ℤ),
    Nat.Prime p ∧ ↑p ∈ w ∧ D.β - (b : ℤ) ∈ w ∧
    -- (c) `β - b` is coprime to its conjugate
    IsCoprime (D.β - b) (star D.β - b) ∧
    -- (d) the level is coprime to the product of `w` and the ideal `(p, star β - b)`
    Ideal.span {D.level} ⊔ w * Ideal.span {↑p, star D.β - b} = ⊤ ∧
    -- (e) a nonzero prime other than `w` also contains `p` and `β - b`
    ∃ v : FinPlace E, v ≠ w ∧ ↑p ∈ v.asIdeal ∧ D.β - b ∈ v.asIdeal

/-- The laws of a class `c` in the Picard group of `A`, for all points `x`, `y` of `A` with values
in a scheme `T` over `S`: (a) the parallelogram law `Existence.Pic.ParallelogramLaw`; (b)
`⟨β x, y⟩ = ⟨x, (1 - β) y⟩` for the pairing `Existence.Pic.pairing`, where `1 - β = star β`; (c) the
pull-back of `c` along `y` is `⟨β y, y⟩` plus its pull-back along `0` (`x` plays no part here). -/
def HasClassLaws {S : AlgebraicGeometry.Scheme} {A : CategoryTheory.Over S} [AddObj (S := S) A]
    [ModuleObj (𝓞 E) A] (c : Pic A.left) : Prop :=
  -- (a) the parallelogram law
  c.ParallelogramLaw ∧
  ∀ ⦃T : CategoryTheory.Over S⦄ (x y : T ⟶ A),
    -- (b) `1 - β`, the conjugate of `β`, is adjoint to `β`
    c.pairing (D.β • x) y = c.pairing x ((1 - D.β) • y) ∧
    -- (c) the pairing determines the class up to its value at `0`
    c.atPoint y = c.pairing (D.β • y) y + c.atPoint 0

end PEL

end Existence

/-!
## The Riemann form on rational vectors and its adelic character value

* `Existence.Variety.polarisationForm`: the form `(y, z) ↦ Σ_v 2 Re(Φ_v(ξ) z_vᴴ Φ_v(β) y_v)`.
-/

section RiemannFormAdelic

open Matrix FourierTransform Finset AddChar

namespace Existence.Variety
open FormalSeries.Variety NumberFields.Variety UnitaryGroups.Variety

variable {E : Type} [Field E] [CMBase E] (D : PEL E)

/-- For a matrix β over E, the real bilinear form (y, z) ↦ Σ_v 2 Re(Φ_v(ξ)·z_vᴴ Φ_v(β) y_v) on
(E ⊗ ℝ)ⁿ, with ξ from the datum D: a map
`RealVectors E D.Index →ₗ[ℝ] RealVectors E D.Index →ₗ[ℝ] ℝ`. -/
noncomputable def polarisationForm (β : Matrix D.Index D.Index E) :
    RealVectors E D.Index →ₗ[ℝ] RealVectors E D.Index →ₗ[ℝ] ℝ := by
  apply LinearMap.mk₂ ℝ fun y z : RealVectors E D.Index ↦
    ∑ v, 2 * (Φ v D.ξ * star (z · v) ⬝ᵥ β.map (Φ v) *ᵥ (y · v)).re
  -- Real bilinearity: expand the matrix products into sums and compare term by term.
  all_goals
    simp [mulVec, dotProduct, mul_sum, -sum_sub_distrib, ← sum_add_distrib]
    grind

open Existence.ThetaTori ThetaFunction.ThetaTori in
/-- A polarised period map for the frame `g` and the matrix `ℓ`: a period map Q = `realEquiv` onto
`V`, a matrix β = `formMatrix` over `E` with gᴴ β g a scalar unit of Ẑ, and a form
B = `automorphyForm` with symmetric real part whose Riemann form is positive and pulls back under Q
to `Existence.Variety.polarisationForm D formMatrix`. -/
structure _root_.Existence.ThetaTori.PeriodMap (g : GL D.Index (𝔸f E)) (ℓ : Matrix D.Index D.Index ℂ)
    (V : Type) [FinComplexSpace V] where
  /-- The matrix over E of the form that polarises the torus. -/
  formMatrix : Matrix D.Index D.Index E
  /-- The period map, a real linear isomorphism from (E ⊗ ℝ)ⁿ onto V. -/
  realEquiv : RealVectors E D.Index ≃L[ℝ] V
  /-- The form in the factor of automorphy on the period lattice `classLattice g ⊥ realEquiv`: real
  linear in the first variable, complex linear in the second. -/
  automorphyForm : ThetaTori.LatticeForm (classLattice g ⊥ realEquiv)
  /-- g is a frame for β: gᴴ β g is a scalar unit of Ẑ. -/
  isFrameFor : IsFrameFor formMatrix g
  /-- Q is complex linear for the structure that is i ℓ at v₀ and i at the other places. -/
  isPeriodMap : IsPeriodMap ℓ realEquiv
  /-- The real part of B is symmetric. -/
  re_symm (u v : V) : (automorphyForm u v).re = (automorphyForm v u).re
  /-- Through Q, the Riemann form of B is the trace form tr(ξ zᴴ β y) on (E ⊗ ℝ)ⁿ. -/
  riemannForm_eq (y z : RealVectors E D.Index) :
      automorphyForm.riemannForm (realEquiv y) (realEquiv z) = polarisationForm D formMatrix y z
  /-- The Riemann form of B is positive: its value at (u, i u) is positive for u ≠ 0. -/
  isPosRiemann : IsPosRiemann automorphyForm

variable {D : PEL E} {β : Matrix D.Index D.Index E} {g : GL D.Index (𝔸f E)}

/-- For a unit ν of `NumberFields.Ô ℚ` and a finite adele a of E, `NumberFields.ψf` is trivial at ν·a exactly when it
is trivial at a. So multiplying by a unit of Ẑ does not change the kernel of `NumberFields.ψf`. -/
lemma ψf_unit_mul_eq_one_iff (ν : (Ô ℚ)ˣ) {a : 𝔸f E} :
    ψf E (finAdeleIncl ℚ E ν * a) = 1 ↔ ψf E a = 1 := by
  -- The integers are dense in `Ô ℚ`, and `ψf E (n * a) = ψf E a ^ n` for an integer `n`. So the
  -- kernel of `ψf E` is stable under `Ô ℚ`; apply this to `ν` and to `ν⁻¹`.
  have h_mul_eq_one (c : Ô ℚ) {b : 𝔸f E} (hb : ψf E b = 1) :
      ψf E (finAdeleIncl ℚ E c * b) = 1 := by
    refine denseRange_algebraMap_Ô.eq (f := fun x : Ô ℚ ↦ ψf E (finAdeleIncl ℚ E x * b)) (g := 1) ?_
      (x := c)
    -- On the integers: `ψf E (n • b) = ψf E b ^ n = 1`.
    have h_int : ∀ n : ℤ, ψf E (n • b) = 1 := fun n ↦ by rw [map_zsmul_eq_zpow, hb, _root_.one_zpow]
    simp [← zsmul_eq_mul, reindex_equiv Rat.ringOfIntegersEquiv.symm, h_int]
  have h_cancel : finAdeleIncl ℚ E (ν⁻¹ : (Ô ℚ)ˣ) * (finAdeleIncl ℚ E ν * a) = a := by
    simp [← mul_assoc, ← map_mul, ← Subring.coe_mul]
  refine ⟨fun h_unit ↦ ?_, h_mul_eq_one ν⟩
  rw [← h_cancel]
  exact h_mul_eq_one (ν⁻¹ : (Ô ℚ)ˣ) h_unit

/-- On rational vectors y, z in Eⁿ, `Existence.Variety.polarisationForm D β` is the trace from E to ℚ of
ξ·zᴴβy. Here ξ comes from the datum D. -/
@[simp]
lemma polarisationForm_toRealVectors (y z : D.Index → E) :
    polarisationForm D β (toRealVectors y) (toRealVectors z) =
      Algebra.trace ℚ E (D.ξ * star z ⬝ᵥ β *ᵥ y) := by
  simp [polarisationForm, trace_eq_sum_Φ, mulVec, dotProduct]

private lemma frameCoords_eq_mulVec (y : D.Index → E) :
    frameCoords g y = (g⁻¹).val *ᵥ (algebraMap E (𝔸f E) ∘ y) :=
  rfl

/-- If `gᴴ β g = a • 1` for a finite adele `a` of `E`, then for rational vectors `y, z` in `Eⁿ` the
value of `𝐞` at `polarisationForm D β y z`, that is exp(2πi Tr_{E/ℚ}(ξ zᴴ β y)), is
ψ_f(a ξ (g⁻¹z)ᴴ (g⁻¹y)). Here ξ comes from the datum `D`. -/
lemma fourierChar_polarisationForm {a : 𝔸f E}
    (h_gram : g.valᴴ * β.map (algebraMap E (𝔸f E)) * g.val = a • 1) (y z : D.Index → E) :
    𝐞 (polarisationForm D β (toRealVectors y) (toRealVectors z)) =
      ψf E (a * xiForm D.ξ (frameCoords g y) (frameCoords g z)) := by
  -- Both sides are values of `ψf E`; compare their arguments in the finite adeles.
  rw [polarisationForm_toRealVectors, ← ψf_coe]
  congr 1
  -- By `h_gram`, the adelic matrix of `β` is `a • (g⁻¹ᴴ * g⁻¹)`.
  have h_beta : β.map (algebraMap E (𝔸f E)) = a • ((g⁻¹).valᴴ * (g⁻¹).val) := by
    rw [← gram_inv_of_gram_eq h_gram]
    simp
  calc algebraMap E (𝔸f E) (D.ξ * star z ⬝ᵥ β *ᵥ y)
      = algebraMap E (𝔸f E) D.ξ * star (algebraMap E (𝔸f E) ∘ z) ⬝ᵥ
          β.map (algebraMap E (𝔸f E)) *ᵥ (algebraMap E (𝔸f E) ∘ y) := by
        simp [dotProduct, RingHom.map_mulVec]
    _ = a * (algebraMap E (𝔸f E) D.ξ * star (algebraMap E (𝔸f E) ∘ z) ⬝ᵥ
          ((g⁻¹).valᴴ * (g⁻¹).val) *ᵥ (algebraMap E (𝔸f E) ∘ y)) := by
        simp [h_beta, smul_mulVec, mul_left_comm a]
    _ = a * xiForm D.ξ (frameCoords g y) (frameCoords g z) := by
        rw [xiForm, frameCoords_eq_mulVec, frameCoords_eq_mulVec, star_mulVec_dotProduct,
          mulVec_mulVec]

end Existence.Variety

end RiemannFormAdelic
