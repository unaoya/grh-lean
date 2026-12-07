module

public import AutomorphicTheory.ThetaLift.EdgePairs.FiniteZeroTermLattice
public import NumberTheory.NumberFields.Adelic.Adeles.AdelicPairSplitCore
public import Foundations.LinearAlgebra.General.LinearAlgebra.HermiteAlgorithm
public import AutomorphicTheory.Weil.DualPair.TwoEdges
public import AutomorphicTheory.Weil.DualPairIntegrals.AdaptedSplitting
public import AutomorphicTheory.ThetaLift.Weil.Periods.ConstantTerm
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicLeviRadical
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicSplitting

/-!
# Finite zero terms and vacuum vectors

The finite zero-term lattice supplies the lattice of finite coordinates. This file computes the
vacuum value, support and phases for finite translates of the vacuum.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

namespace UnitaryGroups.Space
end UnitaryGroups.Space
namespace UnitaryGroups.Space.Splitting
end UnitaryGroups.Space.Splitting
namespace ThetaLift.Seesaw
end ThetaLift.Seesaw
namespace ThetaLift.Seesaw.GradeZeroPart
end ThetaLift.Seesaw.GradeZeroPart

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift.Seesaw
open AutomorphicForm.Seesaw Weil.Seesaw

/-!
## The finite part of the zero term and the support of its translates

* `ThetaLift.Seesaw.zeroTermFinAt_mem_finitePart`, `ThetaLift.Seesaw.zeroTermAt_rho_integrated_eq`:
  `zeroTermFinAt D g` preserves the finite parts and computes `D.zeroTerm` on pure tensors.
* `ThetaLift.Seesaw.zeroTermFin_finHeisenbergOp_add_spec`: its values on the finite translates of the
  vacuum.
* `ThetaLift.Seesaw.mem_zeroTermLattice_iff_selfDualAddChar`,
  `ThetaLift.Seesaw.zeroTermVacuumScale_spec`: the lattice `ThetaLift.Seesaw.zeroTermLattice D` is
  unimodular, and the value at the vacuum is a multiple of a sum of translates of the vacuum by
  vectors of this lattice.

`V.integrated v f` is the tensor of a real Fock vector `v` with `f`, `V.finHeisenbergOp x` the
Heisenberg operator of a finite adelic vector `x`, `V.finitePart` the span of the
`V.finHeisenbergOp x`-translates of the vacuum, and `Weil.stdLattice` the standard lattice `Ô ^ n`.
-/

section FiniteZeroTerm

open Matrix Prod Space Splitting stdLattice Fock

variable {E n n₀ p : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n₀]
  [DecidableEq n₀] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : Space E n s}
  {V₀ : Space E n₀ s₀} [WeilData E]

/-- Number pairs by applying the natural-number pairing to the two supplied index numbers. -/
def productIndexNumber {a b : Type*} (u : a ↪ ℕ) (v : b ↪ ℕ) : (a × b) ↪ ℕ :=
  (u.prodMap v).trans Nat.pairEquiv.toEmbedding

/-- Number the two summands by even and odd numbers, respectively. -/
def sumIndexNumber {a b : Type*} (u : a ↪ ℕ) (v : b ↪ ℕ) : (a ⊕ b) ↪ ℕ :=
  (u.sumMap v).trans ⟨Sum.elim (2 * ·) (fun n ↦ 2 * n + 1), by
    intro x y h
    rcases x with x | x <;> rcases y with y | y <;> simp at h ⊢ <;> omega⟩

/-- The two sign vectors of an adapted frame have equal negative counts. -/
lemma adaptedFrame_negCount_eq (D : V.Splitting V₀ p) :
    Exchange.negCount (hyperbolicSigns p ⊕ᵥ s₀) = Exchange.negCount s := by
  obtain ⟨e, he⟩ := D.exists_adaptedIndexEquiv
  exact Fintype.card_congr (e.subtypeEquiv fun i ↦ by
    rw [← congrFun he i]
    rfl)

lemma adaptedFrame_card_eq (D : V.Splitting V₀ p) :
    Fintype.card ((p ⊕ p) ⊕ n₀) = Fintype.card n := by
  obtain ⟨e, -⟩ := D.exists_adaptedIndexEquiv
  exact Fintype.card_congr e

/-- Form the adapted point by matching the signs in the supplied coordinate orders. -/
noncomputable def orderedZeroTermPoint (D : V.Splitting V₀ p) (ambient : n ↪ ℕ)
    (isotropic : p ↪ ℕ) (remainder : n₀ ↪ ℕ) : G E s :=
  let source := sumIndexNumber (sumIndexNumber isotropic isotropic) remainder
  letI := LinearOrder.lift' source source.injective
  letI := LinearOrder.lift' ambient ambient.injective
  let e := equivOfNegCountEq (adaptedFrame_card_eq D) (adaptedFrame_negCount_eq D)
  D.adaptedPoint 1 e
    (equivOfNegCountEq_spec (adaptedFrame_card_eq D) (adaptedFrame_negCount_eq D))

/-- The adapted point formed using the coordinate orders has the desired splitting at `1`. -/
lemma orderedZeroTermPoint_isAdapted (D : V.Splitting V₀ p) (ambient : n ↪ ℕ)
    (isotropic : p ↪ ℕ) (remainder : n₀ ↪ ℕ) :
    D.IsAdapted (orderedZeroTermPoint D ambient isotropic remainder) 1 := by
  unfold orderedZeroTermPoint
  exact (D.adaptedPoint_spec 1 _ _).1

attribute [local simp] zeroTermFinAt

/-- At an adapted point the finite zero term is nonzero on the Weil translate of the vacuum. -/
private lemma zeroTermFinAt_omega_vacElem_ne_zero (D : V.Splitting V₀ p) (g : G E s)
    (hg : D.IsAdapted g 1) : zeroTermFinAt D g (V.ω (1, g.2) V.vacElem) ≠ 0 := by
  -- At `ω (1, g_f) vacElem` it is the zero term of `ω g vacElem`, a nonzero multiple of the vacuum.
  let c := D.sliceVacuumCoefficient g
  have hc_ne := hg.sliceVacuumCoefficient_ne_zero
  have hc := hg.sliceVacuumCoefficient_spec 0
  intro h_zero
  have h_value : zeroTermFinAt D g (V.ω (1, g.2) V.vacElem) = c • V₀.vacElem := by
    rw [zeroTermFinAt_eq D g, rep_apply_apply, ← slice_zero]
    simp [mk_one_one, hc, c, vacuumFn]
  have h_vac : V₀.vacElem = 0 := (smul_eq_zero.1 (h_value.symm.trans h_zero)).resolve_left hc_ne
  simpa [h_vac] using V₀.dataInner_vacElem_vacElem

unseal finitePart in
/-- Let `D` be a splitting of `V` over `V₀`, with isotropic frame `k` indexed by `p`. The finite
part `zeroTermFinAt D g : 𝒮 V → 𝒮 V₀` of the zero term along `k` sends `V.finitePart`, the span of the
finite Heisenberg translates of the vacuum, into `V₀.finitePart`. -/
lemma zeroTermFinAt_mem_finitePart (D : V.Splitting V₀ p) (g : G E s) (hg : D.IsAdapted g 1) {f : 𝒮 V} (hf : f ∈ V.finitePart) :
    zeroTermFinAt D g f ∈ V₀.finitePart := by
  -- For the adapted point `g`, the mixed model of `ω g vacElem` is a multiple of `vacElem`. So the
  -- zero term of `ω g` of a finite translate of `vacElem` is a multiple of such a translate.
  have hc := hg.sliceVacuumCoefficient_spec
  have h_translate (x : n → 𝔸f E) :
      D.zeroTerm (V.ω g (V.finHeisenbergOp x V.vacElem)) ∈ V₀.finitePart := by
    simp only [finHeisenbergOp, _root_.smul_apply, map_smul, omega_rho, mulVec_finVec, ← slice_zero,
      isMixedLaw_slice, hc]
    exact Submodule.smul_mem _ _ <| Submodule.smul_mem _ _ <| Submodule.smul_mem _ _ <|
      rho_finVec_mem_finitePart _ vacElem_mem_finitePart
  have h_le : V.finitePart ≤ V₀.finitePart.comap (D.zeroTerm ∘L V.ω g).toLinearMap := by
    simpa [finitePart, Submodule.span_le, Set.range_subset_iff] using h_translate
  rw [zeroTermFinAt_eq D g, projReal_eq_self_of_mem_finitePart (omega_mem_finitePart _ hf)]
  exact h_le (omega_mem_finitePart _ hf)

open UnitaryGroups.Space UnitaryGroups.Space.Splitting in
/-- The finite part of the embedding of `V₀` in `V`, in the coordinates of the lattices. -/
noncomputable abbrev _root_.UnitaryGroups.Space.Splitting.iFin (D : V.Splitting V₀ p) :
    Matrix n n₀ (𝔸f E) :=
  D.iAdelic.map snd

/-- The lattice `L'` of `V₀ = I^⊥ / I`: the image of `L ∩ I^⊥`, where `L` is the standard lattice
of `V` and `I` is spanned by the columns of `k = D.isotropicBasisFin`. A vector of `I^⊥` is written
`i w + k b` with `i = D.iFin`, and `w` is its class. -/
noncomputable def zeroTermLattice (D : V.Splitting V₀ p) : AddSubgroup (n₀ → 𝔸f E) where
  carrier := {w : n₀ → 𝔸f E |
    ∃ b : p → 𝔸f E, D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b ∈ stdLattice E n}
  add_mem' := fun ⟨b, hb⟩ ⟨b', hb'⟩ ↦
    ⟨b + b', by simpa [mulVec_add, add_add_add_comm] using add_mem hb hb'⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨b, hb⟩ ↦ ⟨-b, by simpa [mulVec_neg, add_comm] using neg_mem hb⟩

section

omit [WeilData E]

/-- With `g = 1`, `t = 1` and no component `a` along the dual frame `l`, `D.finFrameVector` is
`D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b`, the finite vector `i w + k b`. -/
private lemma finFrameVector_zero (D : V.Splitting V₀ p) (w : n₀ → 𝔸f E) (b : p → 𝔸f E) :
    D.finFrameVector 1 1 0 w b = D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b := by
  simp [finFrameVector, frameAt, fromCols_map, iFin, isotropicBasisFin, add_comm]

/-- For the vector `D.finFrameVector 1 1 a w b = l a + i w + k b`, the coordinates `a` along the
dual frame `l` and `w` along `V₀` are its products with the columns of `k = D.isotropicBasisFin` and
of `i = D.iFin`. -/
private lemma conjTranspose_isotropicBasisFin_iFin_mulVec_finFrameVector (D : V.Splitting V₀ p)
    (a b : p → 𝔸f E) (w : n₀ → 𝔸f E) :
    D.isotropicBasisFinᴴ *ᵥ D.finFrameVector 1 1 a w b = a ∧
      D.iFinᴴ *ᵥ D.finFrameVector 1 1 a w b = w := by
  have h_coord : ((D.frameAt 1 1).map snd)ᴴ *ᵥ D.finFrameVector 1 1 a w b = b ⊕ᵥ a ⊕ᵥ w :=
    D.adjoint_mulVec_finFrameVector 1 1 a w b
  generalize D.finFrameVector 1 1 a w b = z at h_coord ⊢
  obtain ⟨⟨-, h_dual⟩, h_class⟩ :
      ((D.lAdelic.map snd)ᴴ *ᵥ z = b ∧ D.isotropicBasisFinᴴ *ᵥ z = a) ∧ D.iFinᴴ *ᵥ z = w := by
    simpa [frameAt, fromCols_map, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      Sum.elim_eq_iff] using h_coord
  exact ⟨h_dual, h_class⟩

/-- A vector orthogonal to the isotropic frame is recovered from its residual and isotropic
coordinates. -/
private lemma eq_iFin_add_isotropicBasisFin_of_mulVec_eq_zero (D : V.Splitting V₀ p)
    {z : n → 𝔸f E} (hz : D.isotropicBasisFinᴴ *ᵥ z = 0) :
    z = D.iFin *ᵥ D.finFrameResidualCoord 1 1 z +
      D.isotropicBasisFin *ᵥ D.finFrameIsotropicCoord 1 1 z := by
  have h_frame := D.eq_finFrameVector 1 1 z
  have h_dual : D.finFrameDualCoord 1 1 z = 0 := by
    rw [h_frame] at hz
    exact ((conjTranspose_isotropicBasisFin_iFin_mulVec_finFrameVector D _ _ _).1).symm.trans hz
  rw [h_dual, finFrameVector_zero] at h_frame
  exact h_frame

end

/-- The lattice component of a vacuum translate and the two components of its orthogonal
part. -/
noncomputable def zeroTermFinVacuumComponents (D : V.Splitting V₀ p)
    (rows : List n) (cols : List p) (hr : ∀ i, i ∈ rows) (hc : ∀ i, i ∈ cols)
    (hn : cols.Nodup) (y : n → 𝔸f E) : (n → 𝔸f E) × (n₀ → 𝔸f E) × (p → 𝔸f E) :=
  let l := zeroTermFinLatticeComponent D rows cols hr hc hn 1 1 (by simp) y
  (l, D.finFrameResidualCoord 1 1 (y - l), D.finFrameIsotropicCoord 1 1 (y - l))

/-- The components of a translate with nonzero vacuum zero term recover that translate. -/
private lemma zeroTermFinVacuumComponents_spec (D : V.Splitting V₀ p) (gₐ : G E s)
    (rows : List n) (cols : List p) (hr : ∀ i, i ∈ rows) (hc : ∀ i, i ∈ cols)
    (hn : cols.Nodup) {y : n → 𝔸f E}
    (h_ne : zeroTermFinAt D gₐ (V.finHeisenbergOp y V.vacElem) ≠ 0) :
    let f := zeroTermFinVacuumComponents D rows cols hr hc hn y
    f.1 ∈ stdLattice E n ∧ y = D.iFin *ᵥ f.2.1 + D.isotropicBasisFin *ᵥ f.2.2 + f.1 := by
  let l := zeroTermFinLatticeComponent D rows cols hr hc hn 1 1 (by simp) y
  have h_period (x : n → 𝔸f E) (hx : x ∈ stdLattice E n) :
      V.finHeisenbergOp ((1 : Matrix n n (𝔸f E)) *ᵥ x) V.vacElem = V.vacElem := by
    rw [one_mulVec, finHeisenbergOp_vacElem hx]
  obtain ⟨hl, h_perp⟩ := zeroTermFinAtLatticeComponent_spec
    D gₐ rows cols hr hc hn 1 1 h_ne (by simp) h_period
  change l ∈ stdLattice E n at hl
  have h_zero : D.isotropicBasisFinᴴ *ᵥ (y - l) = 0 := by simpa [isotropicBasisFin] using h_perp
  have h_z := eq_iFin_add_isotropicBasisFin_of_mulVec_eq_zero D h_zero
  refine ⟨hl, ?_⟩
  change y = D.iFin *ᵥ D.finFrameResidualCoord 1 1 (y - l) +
    D.isotropicBasisFin *ᵥ D.finFrameIsotropicCoord 1 1 (y - l) + l
  rw [← h_z, sub_add_cancel]

/-- The central character factor of a lattice shift of the finite vacuum.
Extracted from the Heisenberg multiplication law. -/
def vacuumShiftPhase (x l : n → 𝔸f E) : ℂ :=
  selfDualAddChar E (star traceOneAdele * star l ⬝ᵥ x)

/-- The translates of the vacuum under the finite Heisenberg operators of `x` and of `x + l`, with
`l` in the standard lattice `Ô ^ n`, agree up to a root of unity. -/
lemma finHeisenbergOp_add_vacElem_spec (W : Space E n s) (x : n → 𝔸f E) {l : n → 𝔸f E}
    (hl : l ∈ stdLattice E n) :
    IsOfFinOrder (vacuumShiftPhase x l) ∧
      W.finHeisenbergOp x W.vacElem = vacuumShiftPhase x l • W.finHeisenbergOp (x + l) W.vacElem := by
  -- `selfDualAddChar E` is a multiplicative shift of `ψf E`, so its values have finite order.
  unfold vacuumShiftPhase
  refine ⟨isOfFinOrder_ψf _, ?_⟩
  rw [← W.finHeisenbergOp_finHeisenbergOp, finHeisenbergOp_vacElem hl]

/-- For `y = i w + k b + l` with `l` in the standard lattice, `i = D.iFin` and
`k = D.isotropicBasisFin`, the finite zero term of the vacuum translated by `y` is a root of unity
times the translate by `w` of the finite zero term of the vacuum. -/
private lemma zeroTermFin_finHeisenbergOp_add_spec (D : V.Splitting V₀ p) (gₐ : G E s) (w : n₀ → 𝔸f E)
    (b : p → 𝔸f E) {l : n → 𝔸f E} (hl : l ∈ stdLattice E n) :
    let ζ := vacuumShiftPhase (D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b + l) (-l)
    IsOfFinOrder ζ ∧
      zeroTermFinAt D gₐ (V.finHeisenbergOp (D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b + l) V.vacElem) =
        ζ • V₀.finHeisenbergOp w (zeroTermFinAt D gₐ V.vacElem) := by
  dsimp only
  obtain ⟨hζ, h_shift⟩ := finHeisenbergOp_add_vacElem_spec V
    (D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b + l) (neg_mem hl)
  refine ⟨hζ, ?_⟩
  rw [h_shift, add_neg_cancel_right, map_smul,
    zeroTermFinAt_finHeisenbergOp_finFrameVector D gₐ b (finFrameVector_zero D w b).symm]

/-- The finite part `zeroTermFinAt D g` of the zero term along a splitting `D` does not vanish at the
vacuum `V.vacElem`. -/
lemma zeroTermFin_vacElem_ne_zero (D : V.Splitting V₀ p) (gₐ : G E s) (hgₐ : D.IsAdapted gₐ 1) : zeroTermFinAt D gₐ V.vacElem ≠ 0 := by
  -- Otherwise it would vanish on all finite translates of the vacuum, which span the finite part.
  intro h_zero
  have h_translate (y : n → 𝔸f E) : zeroTermFinAt D gₐ (V.finHeisenbergOp y V.vacElem) = 0 := by
    by_contra h_ne
    obtain ⟨rows, -, hr⟩ := ValuationPairOps.exists_fullOrder n
    obtain ⟨cols, hn, hc⟩ := ValuationPairOps.exists_fullOrder p
    let f := zeroTermFinVacuumComponents D rows cols hr hc hn y
    obtain ⟨hl, heq⟩ := zeroTermFinVacuumComponents_spec D gₐ rows cols hr hc hn h_ne
    obtain ⟨-, hζ⟩ := zeroTermFin_finHeisenbergOp_add_spec D gₐ f.2.1 f.2.2 hl
    rw [← heq] at hζ
    simp [-zeroTermFinAt, hζ, h_zero] at h_ne
  have h_le : V.finitePart ≤ LinearMap.ker (zeroTermFinAt D gₐ).toLinearMap := by
    simpa [finitePart, Submodule.span_le, Set.range_subset_iff] using h_translate
  exact zeroTermFinAt_omega_vacElem_ne_zero D gₐ hgₐ
    (h_le (omega_mem_finitePart _ vacElem_mem_finitePart))

/-- For a splitting `D` of `V` over `V₀`, the translations by vectors of the lattice
`zeroTermLattice D` of `V₀` fix the value of the finite zero term `zeroTermFinAt D g` at the vacuum. -/
private lemma finHeisenbergOp_zeroTermFin_vacElem (D : V.Splitting V₀ p) (gₐ : G E s) {x : n₀ → 𝔸f E}
    (hx : x ∈ zeroTermLattice D) :
    V₀.finHeisenbergOp x (zeroTermFinAt D gₐ V.vacElem) = zeroTermFinAt D gₐ V.vacElem := by
  obtain ⟨b, hb⟩ := hx
  rw [← zeroTermFinAt_finHeisenbergOp_finFrameVector D gₐ b (finFrameVector_zero D x b).symm,
    finHeisenbergOp_vacElem hb]

/-- Scalar of the finite Weil operator on the vacuum in the lattice translate basis. -/
noncomputable def omegaVacuumScale (g : Gf E n) : ℂ := finMultiplier g / ‖finMultiplier g‖ ^ 2

/-- Let `W` be a hermitian space over `E` with a point, `s` the signs of its form at the infinite
places, and let `g` be in `Gf E n`, the finite adelic unitary group. Thus `(1, g)` is the adelic
point with trivial infinite part and `W.ω (1, g)` is its Weil operator. Let `Λ = Ô ^ n` be the
standard lattice and let the `r a` be representatives of `g Λ` modulo `g Λ ∩ Λ`. Then this operator
sends the vacuum to a nonzero multiple of the sum of the finite Heisenberg translates of the vacuum
by the `r a`. -/
private lemma omegaVacuumScale_spec (W : Space E n s) {g : Gf E n} {R : Type*} [Fintype R]
    {r : R → n → 𝔸f E}
    (hr_mem : ∀ a : R, r a ∈ (stdLattice E n).map (DistribSMul.toAddMonoidHom (n → 𝔸f E) g))
    (hr_rep : ∀ z ∈ (stdLattice E n).map (DistribSMul.toAddMonoidHom (n → 𝔸f E) g),
      ∃! a : R, z - r a ∈ stdLattice E n) :
    omegaVacuumScale g ≠ 0 ∧ W.ω (1, g) W.vacElem = omegaVacuumScale g • ∑ a : R, W.finHeisenbergOp (r a) W.vacElem := by
  -- Write `r a = g (x a)`. The `x a` represent `Λ` modulo `H = Λ ∩ g⁻¹ Λ`.
  let H : AddSubgroup (stdLattice E n) :=
    ((stdLattice E n).comap g.val.val.mulVecLin).addSubgroupOf (stdLattice E n)
  have h_mem (a : R) : g⁻¹ • r a ∈ stdLattice E n := by
    obtain ⟨v, hv, h⟩ := hr_mem a
    change g • v = r a at h
    simpa [← h] using hv
  let x (a : R) : stdLattice E n := ⟨g⁻¹ • r a, h_mem a⟩
  have hx (a : R) : g.val.val *ᵥ (x a).val = r a :=
    smul_inv_smul g _
  have h_class (a : R) (z : stdLattice E n) :
      (x a : stdLattice E n ⧸ H) = z ↔ g.val.val *ᵥ z.val - r a ∈ stdLattice E n := by
    rw [QuotientAddGroup.eq, ← hx, ← mulVec_sub, sub_eq_neg_add]
    rfl
  have h_bij : Function.Bijective fun a : R ↦ (x a : stdLattice E n ⧸ H) := by
    refine (Function.bijective_iff_existsUnique _).2 fun q ↦ ?_
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
    simp only [h_class]
    exact hr_rep _ ⟨z, z.property, rfl⟩
  refine ⟨by simp [omegaVacuumScale, finMultiplier_ne_zero], ?_⟩
  rw [omega_vacElem_sum, ← finsum_comp _ h_bij, finsum_eq_sum_of_fintype]
  simp [W.finHeisenbergOp_mulVec_out_vacElem (x := x _) rfl, hx, omegaVacuumScale]

section

omit [WeilData E]

/-- Let `i = D.iFin` be the embedding of `V₀` and `k = D.isotropicBasisFin` the isotropic frame. For
`B = i g + k c` with `g` unitary, the adjoint of `B` sends `i w + k b` to `g⁻¹ w`. -/
private lemma conjTranspose_mulVec_iFin_add_isotropicBasisFin {D : V.Splitting V₀ p} {g : Gf E n₀}
  {c : Matrix p n₀ (𝔸f E)}
    {B : Matrix n n₀ (𝔸f E)} (hB_def : B = D.iFin * (g : Matrix n₀ n₀ (𝔸f E)) + D.isotropicBasisFin
      * c)
    (w : n₀ → 𝔸f E) (b : p → 𝔸f E) :
    Bᴴ *ᵥ (D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b) = (↑g⁻¹ : Matrix n₀ n₀ (𝔸f E)) *ᵥ w := by
  obtain ⟨h_perp, h_class⟩ : D.isotropicBasisFinᴴ *ᵥ D.finFrameVector 1 1 0 w b = 0 ∧
      D.iFinᴴ *ᵥ D.finFrameVector 1 1 0 w b = w :=
        conjTranspose_isotropicBasisFin_iFin_mulVec_finFrameVector D 0 b w
  rw [← finFrameVector_zero, hB_def, U.inv_val_eq_conjTranspose]
  simp [add_mulVec, ← mulVec_mulVec, h_perp, h_class]

/-- Let `D` be a splitting of `V` over `V₀`, with finite parts `i = D.iFin` of the embedding of `V₀`
and `k = D.isotropicBasisFin` of the isotropic frame. If `g` is unitary and `B = i g + k c` has
entries in `Ô`, then `zeroTermLattice D` contains `g Ô ^ n₀`. -/
lemma map_stdLattice_le_zeroTermLattice {D : V.Splitting V₀ p} {g : Gf E n₀}
    {c : Matrix p n₀ (𝔸f E)} {B : Matrix n n₀ (𝔸f E)}
    (hB_def : B = D.iFin * (g : Matrix n₀ n₀ (𝔸f E)) + D.isotropicBasisFin * c)
      (hB : IsIntMatrix (Ô E) B) :
    (stdLattice E n₀).map (DistribSMul.toAddMonoidHom (n₀ → 𝔸f E) g) ≤ zeroTermLattice D := by
  -- For `x` integral, `B x` is a lattice vector of class `g x`.
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨c *ᵥ x, ?_⟩
  change D.iFin *ᵥ (g : Matrix n₀ n₀ (𝔸f E)) *ᵥ x + D.isotropicBasisFin *ᵥ c *ᵥ x ∈ stdLattice E n
  rw [mulVec_mulVec, mulVec_mulVec, ← add_mulVec, ← hB_def]
  exact hB.mulVec hx

/-- Let `D` be a splitting of `V` over `V₀`, with finite parts `i = D.iFin` of the embedding of `V₀`
and `k = D.isotropicBasisFin` of the isotropic frame. The lattice `zeroTermLattice D` consists of
the `w` with `i w + k b ∈ Ô ^ n` for some `b`. If `g` is unitary and `B = i g + k c` has entries in
`Ô`, then this lattice is `g Ô ^ n₀`: a vector `w` lies in it if and only if `g⁻¹ w ∈ Ô ^ n₀`. -/
private lemma mem_zeroTermLattice_iff {D : V.Splitting V₀ p} {g : Gf E n₀} {c : Matrix p n₀ (𝔸f E)}
    {B : Matrix n n₀ (𝔸f E)} (hB_def : B = D.iFin * (g : Matrix n₀ n₀ (𝔸f E)) + D.isotropicBasisFin
      * c)
    (hB : IsIntMatrix (Ô E) B) {w : n₀ → 𝔸f E} :
    w ∈ zeroTermLattice D ↔ (↑g⁻¹ : Matrix n₀ n₀ (𝔸f E)) *ᵥ w ∈ stdLattice E n₀ := by
  constructor
  · -- The integral matrix `Bᴴ` sends a lattice vector of class `w` to `g⁻¹ w`.
    rintro ⟨b, hb⟩
    rw [← conjTranspose_mulVec_iFin_add_isotropicBasisFin hB_def w b]
    exact hB.conjTranspose.mulVec hb
  · exact fun hx ↦ map_stdLattice_le_zeroTermLattice hB_def hB ⟨_, hx, smul_inv_smul g w⟩

end

/-- The finite radical correction to the middle block of the inverse adapted frame. -/
def adaptedZeroTermCorrection (c : Matrix n₀ p (𝔸 E)) (g : G E s₀) :
    Matrix p n₀ (𝔸f E) :=
  (cᴴ * stdForm E s₀ * g.adeleMatrix).map snd

/-- The middle block of the inverse adapted frame is integral. The radical correction and the
finite part of the Levi factor give its two summands. -/
private lemma isIntMatrix_iFin_mul_add_adaptedZeroTermCorrection (D : V.Splitting V₀ p)
    {c : Matrix n₀ p (𝔸 E)} {b : Matrix p p (𝔸 E)} {a : GL p (𝔸 E)}
    {g : G E s₀} {h : G E s} (h_adapted : D.IsAdapted h 1)
    (h_one : 1 = D.radicalElement c b * D.levi (a, g) * h) :
    IsIntMatrix (Ô E) (D.iFin * (g.2 : Matrix n₀ n₀ (𝔸f E)) +
      D.isotropicBasisFin * adaptedZeroTermCorrection c g) := by
  have h_inv : D.radicalElement c b * D.levi (a, g) = h⁻¹ := eq_inv_of_mul_eq_one_left h_one.symm
  set c' : Matrix p n₀ (𝔸 E) := cᴴ * stdForm E s₀ * g.adeleMatrix with hc'
  have h_col : h⁻¹.adeleMatrix * D.iAdelic = D.iAdelic * g.adeleMatrix + D.kAdelic * c' := by
    rw [← h_inv, G.adeleMatrix_mul, Matrix.mul_assoc, levi_mul_iAdelic,
      ← Matrix.mul_assoc, radicalElement_mul_iAdelic, Matrix.add_mul, hc',
        Matrix.mul_assoc D.kAdelic]
  intro i j
  have h_entry : (D.iFin * (g.2 : Matrix n₀ n₀ (𝔸f E)) + D.isotropicBasisFin * c'.map snd) i j =
      ((h⁻¹.adeleMatrix * D.iAdelic) i j).2 := by
    rw [h_col]
    simp [Matrix.mul_apply, Prod.snd_sum]
  change (D.iFin * (g.2 : Matrix n₀ n₀ (𝔸f E)) + D.isotropicBasisFin * c'.map snd) i j ∈ Ô E
  simpa [h_entry, frameAt, Matrix.mul_fromCols] using h_adapted.2 i (Sum.inr j)

omit [WeilData E] in
/-- An integral frame identifies the zero-term lattice with the image of the standard lattice. -/
private lemma zeroTermLattice_eq_map_of_intFrame {D : V.Splitting V₀ p} {g : Gf E n₀}
    {c : Matrix p n₀ (𝔸f E)}
    (hB : IsIntMatrix (Ô E) (D.iFin * (g : Matrix n₀ n₀ (𝔸f E)) + D.isotropicBasisFin * c)) :
    zeroTermLattice D = (stdLattice E n₀).map (DistribSMul.toAddMonoidHom (n₀ → 𝔸f E) g) :=
  le_antisymm (fun w hw ↦ ⟨g⁻¹ • w, (mem_zeroTermLattice_iff rfl hB).1 hw,
    smul_inv_smul g w⟩) (map_stdLattice_le_zeroTermLattice rfl hB)

/-- For a finite point `g` of the unitary group, the image `g Ô ^ n` of the standard lattice is its
own dual: it consists of the `w` with `selfDualAddChar E (x* w) = 1` for all `x` in it. Here
`selfDualAddChar E` is the character of the finite adeles for which `Ô` is self-dual. -/
private lemma mem_map_stdLattice_iff_selfDualAddChar (g : Gf E n) {w : n → 𝔸f E} :
    w ∈ (stdLattice E n).map (DistribSMul.toAddMonoidHom (n → 𝔸f E) g) ↔
      ∀ x ∈ (stdLattice E n).map (DistribSMul.toAddMonoidHom (n → 𝔸f E) g),
        selfDualAddChar E (star x ⬝ᵥ w) = 1 := by
  -- The standard lattice is its own dual, and `g` keeps the pairing.
  obtain ⟨v, rfl⟩ : ∃ v : n → 𝔸f E, g • v = w := MulAction.surjective g w
  have h_dot (y : n → 𝔸f E) : star (g • y) ⬝ᵥ g • v = star y ⬝ᵥ v := by
    change star ((g : Matrix n n (𝔸f E)) *ᵥ y) ⬝ᵥ (g : Matrix n n (𝔸f E)) *ᵥ v = star y ⬝ᵥ v
    simp [star_mulVec, ← dotProduct_mulVec, ← U.inv_val_eq_conjTranspose]
  have h_mem : g • v ∈ (stdLattice E n).map (DistribSMul.toAddMonoidHom (n → 𝔸f E) g) ↔
      v ∈ stdLattice E n :=
    AddSubgroup.mem_map_iff_mem (MulAction.injective g)
  rw [h_mem, mem_stdLattice_iff_selfDualAddChar]
  simp [h_dot]

/-- The lattice `L' = zeroTermLattice D` is unimodular: it consists of the `w` with
`selfDualAddChar E (x* w) = 1` for all `x` in `L'`. -/
private lemma mem_zeroTermLattice_iff_selfDualAddChar (D : V.Splitting V₀ p) {w : n₀ → 𝔸f E} :
    w ∈ zeroTermLattice D ↔ ∀ x ∈ zeroTermLattice D, selfDualAddChar E (star x ⬝ᵥ w) = 1 := by
  obtain ⟨c, b, a, g, h, h_adapted, h_one⟩ := D.exists_eq_radicalElement_mul_levi_mul_isAdapted 1
  have h_frame := isIntMatrix_iFin_mul_add_adaptedZeroTermCorrection D h_adapted h_one
  have h_map := zeroTermLattice_eq_map_of_intFrame h_frame
  simpa only [h_map] using mem_map_stdLattice_iff_selfDualAddChar g.2

/-- If `L' = zeroTermLattice D` contains the image of the standard lattice under a unitary element,
the two lattices are equal, because each is its own dual. -/
lemma zeroTermLattice_eq_map_of_le (D : V.Splitting V₀ p) {g : Gf E n₀}
    (h_le : (stdLattice E n₀).map (DistribSMul.toAddMonoidHom (n₀ → 𝔸f E) g) ≤
      zeroTermLattice D) :
    zeroTermLattice D = (stdLattice E n₀).map (DistribSMul.toAddMonoidHom (n₀ → 𝔸f E) g) :=
  le_antisymm (fun _ hw ↦ (mem_map_stdLattice_iff_selfDualAddChar g).2 fun x hx ↦
    (mem_zeroTermLattice_iff_selfDualAddChar D).1 hw x (h_le hx)) h_le

/-- For `g` unitary and `Λ` the standard lattice, `g Λ ∩ Λ` has finite index in `g Λ`. -/
lemma relIndex_map_stdLattice_ne_zero (g : Gf E n) :
    (stdLattice E n).relIndex
      ((stdLattice E n).map (DistribSMul.toAddMonoidHom (n → 𝔸f E) g)) ≠ 0 := by
  -- The index is the squared norm of the nonzero number `finMultiplier g`.
  intro h_zero
  have h_norm : ‖finMultiplier g‖ ^ 2 = (stdLattice E n).relIndex
      ((stdLattice E n).map (DistribSMul.toAddMonoidHom (n → 𝔸f E) g)) := by
    rw [norm_finMultiplier_sq, AddSubgroup.relIndex_comap]
    rfl
  simp [h_zero, finMultiplier_ne_zero] at h_norm

/-- The finite zero-term coefficient in the lattice translates of the vacuum. -/
noncomputable def zeroTermVacuumScale (D : V.Splitting V₀ p) (gₐ : G E s) (g : Gf E n₀) : ℂ :=
  omegaVacuumCoefficient g (zeroTermFinAt D gₐ V.vacElem) * omegaVacuumScale g

/-- Let `D` be a splitting of `V` over `V₀`, with embedding `i = D.iFin` and isotropic frame
`k = D.isotropicBasisFin`. Let `L' = zeroTermLattice D` be the lattice of the `w` with
`i w + k b ∈ Ô ^ n` for some `b`, and let the `r a` be representatives of `L'` modulo `L' ∩ Ô ^ n₀`.
Then `zeroTermFinAt D g` sends the vacuum of `V` to a nonzero multiple of the sum of the finite
Heisenberg translates of the vacuum of `V₀` by the `r a`. -/
lemma zeroTermVacuumScale_spec (D : V.Splitting V₀ p) (gₐ : G E s)
    (hgₐ : D.IsAdapted gₐ 1) (g : Gf E n₀)
    (hg : zeroTermLattice D = (stdLattice E n₀).map (DistribSMul.toAddMonoidHom (n₀ → 𝔸f E) g))
    {R : Type*} [Fintype R] {r : R → n₀ → 𝔸f E} (hr_mem : ∀ a : R, r a ∈ zeroTermLattice D)
    (hr_rep : ∀ z ∈ zeroTermLattice D, ∃! a : R, z - r a ∈ stdLattice E n₀) :
    zeroTermVacuumScale D gₐ g ≠ 0 ∧ zeroTermFinAt D gₐ V.vacElem =
      zeroTermVacuumScale D gₐ g • ∑ a : R, V₀.finHeisenbergOp (r a) V₀.vacElem := by
  -- A vector fixed by the translations by `L' = g L°` is a multiple of `ω g` of the vacuum.
  let C := omegaVacuumCoefficient g (zeroTermFinAt D gₐ V.vacElem)
  have hC : zeroTermFinAt D gₐ V.vacElem = C • V₀.ω (1, g) V₀.vacElem :=
    omegaVacuumCoefficient_spec (zeroTermFinAt_mem_finitePart D gₐ hgₐ vacElem_mem_finitePart) fun x hx ↦
      finHeisenbergOp_zeroTermFin_vacElem D gₐ (hg.ge ⟨x, hx, rfl⟩)
  have hC_ne : C ≠ 0 := fun hC_zero ↦ zeroTermFin_vacElem_ne_zero D gₐ hgₐ (by rw [hC, hC_zero, zero_smul])
  rw [hg] at hr_mem hr_rep
  obtain ⟨hc_ne, hc⟩ := omegaVacuumScale_spec V₀ hr_mem hr_rep
  refine ⟨mul_ne_zero hC_ne hc_ne, ?_⟩
  change _ = (C * omegaVacuumScale g) • _
  rw [hC, hc, mul_smul]

open scoped Classical in
/-- The phase for a finite vacuum translate under the zero term. The two character factors
come from shifting the input and output by their respective lattice vectors. -/
noncomputable def zeroTermFinVacuumPhase (D : V.Splitting V₀ p) (gₐ : G E s) (g : Gf E n₀)
    (B : Matrix n n₀ (𝔸f E)) (rows : List n) (cols : List p)
    (hr : ∀ i, i ∈ rows) (hc : ∀ i, i ∈ cols) (hn : cols.Nodup) (y : n → 𝔸f E) : ℂ :=
  if zeroTermFinAt D gₐ (V.finHeisenbergOp y V.vacElem) = 0 then 0 else
    let f := zeroTermFinVacuumComponents D rows cols hr hc hn y
    let x := g.val.val *ᵥ Bᴴ *ᵥ f.1
    vacuumShiftPhase y (-f.1) * selfDualAddChar E (star traceOneAdele * star x ⬝ᵥ f.2.1)

/-- An integral lifting matrix gives the zero term by the lattice-shift phase and a translate of
the zero term of the vacuum. -/
lemma zeroTermFinVacuumPhase_spec {D : V.Splitting V₀ p} (gₐ : G E s) {g : Gf E n₀}
    {c : Matrix p n₀ (𝔸f E)} {B : Matrix n n₀ (𝔸f E)}
    (hB_def : B = D.iFin * (g : Matrix n₀ n₀ (𝔸f E)) + D.isotropicBasisFin * c)
    (hB : IsIntMatrix (Ô E) B) (rows : List n) (cols : List p)
    (hr : ∀ i, i ∈ rows) (hc : ∀ i, i ∈ cols) (hn : cols.Nodup) (y : n → 𝔸f E) :
    let ζ := zeroTermFinVacuumPhase D gₐ g B rows cols hr hc hn y
    (ζ = 0 ∨ IsOfFinOrder ζ) ∧ zeroTermFinAt D gₐ (V.finHeisenbergOp y V.vacElem) =
      ζ • V₀.finHeisenbergOp (g.val.val *ᵥ Bᴴ *ᵥ y) (zeroTermFinAt D gₐ V.vacElem) := by
  dsimp only
  by_cases h_zero : zeroTermFinAt D gₐ (V.finHeisenbergOp y V.vacElem) = 0
  · rw [zeroTermFinVacuumPhase, ite_eq_left h_zero, h_zero]
    exact ⟨Or.inl rfl, (zero_smul ℂ _).symm⟩
  rw [zeroTermFinVacuumPhase, ite_eq_right h_zero]
  let f := zeroTermFinVacuumComponents D rows cols hr hc hn y
  let x := g.val.val *ᵥ Bᴴ *ᵥ f.1
  obtain ⟨hl, h_eq⟩ := zeroTermFinVacuumComponents_spec D gₐ rows cols hr hc hn h_zero
  obtain ⟨hζ, h_class⟩ := zeroTermFin_finHeisenbergOp_add_spec D gₐ f.2.1 f.2.2 hl
  change y = D.iFin *ᵥ f.2.1 + D.isotropicBasisFin *ᵥ f.2.2 + f.1 at h_eq
  rw [← h_eq] at h_class hζ
  -- The projected vectors differ by the image of the lattice component of the input.
  have hx : x ∈ zeroTermLattice D := by
    have h_int : Bᴴ *ᵥ f.1 ∈ stdLattice E n₀ := hB.conjTranspose.mulVec hl
    simpa [x, mem_zeroTermLattice_iff hB_def hB] using h_int
  have h_sum : g.val.val *ᵥ Bᴴ *ᵥ y = f.2.1 + x := by
    conv_lhs => rw [h_eq]
    rw [mulVec_add, conjTranspose_mulVec_iFin_add_isotropicBasisFin hB_def, mulVec_add]
    simp [x]
  refine ⟨Or.inr (hζ.mul (isOfFinOrder_ψf _)), ?_⟩
  rw [h_class, h_sum, mul_smul, ← V₀.finHeisenbergOp_finHeisenbergOp,
    finHeisenbergOp_zeroTermFin_vacElem D gₐ hx]

end FiniteZeroTerm

end ThetaLift.Seesaw

end
