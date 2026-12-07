module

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
# Finite zero terms and lattice components

At an adapted point the finite part of a zero term carries Heisenberg translation
along the isotropic frame to the corresponding translation on the reduced space.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

namespace UnitaryGroups.Space
end UnitaryGroups.Space
namespace UnitaryGroups.Space.Splitting
end UnitaryGroups.Space.Splitting

@[expose] public section

open Weil


open Exchange

noncomputable section

namespace ThetaLift.Seesaw
open AutomorphicForm.Seesaw Weil.Seesaw

section FiniteZeroTerm

open Matrix Prod Space Splitting stdLattice Fock

variable {E n n₀ p : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n₀]
  [DecidableEq n₀] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : Space E n s}
  {V₀ : Space E n₀ s₀} [WeilData E]

/-- The finite part of the zero term evaluated at the Fock vacuum transported by `g`. -/
@[local simp]
noncomputable def zeroTermFinAt (D : V.Splitting V₀ p) (g : G E s) : 𝒮 V →L[ℂ] 𝒮 V₀ :=
  D.zeroTerm ∘L V.integrated (realWeil (blockU g.1) Fock.vacVector)

/-- The finite evaluation undoes the finite part of `g`, projects on the real vacuum, applies
the Weil operator and takes the zero term. -/
lemma zeroTermFinAt_eq (D : V.Splitting V₀ p) (g : G E s) (f : 𝒮 V) :
    zeroTermFinAt D g f = D.zeroTerm (V.ω g (V.projReal (V.ω (1, g⁻¹.2) f))) := by
  simp [zeroTermFinAt, omega_integrated, rep_apply_apply, mk_one_one]

/-- The real Fock factor is obtained by translating, transporting by the inverse
archimedean point, and applying the bounded map of the splitting. -/
noncomputable def zeroTermRealFactor (D : V.Splitting V₀ p) (g : G E s)
    (y : n → 𝔸 E) (v : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E s))) :
    Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E s₀)) :=
  D.vacuumPreservingFockSlice g 1 (realWeil (blockU g⁻¹.1) (rhoIntegratedVector y v))

/-- The real factor and the finite evaluation at the same point give the zero term
of a translated pure tensor. -/
lemma zeroTermAt_rho_integrated_eq (D : V.Splitting V₀ p) (g : G E s) (hg : D.IsAdapted g 1)
    (y : n → 𝔸 E) (v : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E s))) (f : 𝒮 V) :
    D.zeroTerm (V.ϱ y (V.integrated v f)) =
      V₀.integrated (zeroTermRealFactor D g y v)
        (zeroTermFinAt D g (V.finHeisenbergOp (finCoord y) f)) := by
  let w := rhoIntegratedVector y v
  have h_integrated_eq_omega (F : 𝒮 V) :
      V.integrated w F = V.ω g (V.integrated (realWeil (blockU g⁻¹.1) w) (V.ω (1, g⁻¹.2) F)) := by
    rw [← V.omega_integrated]
    simp [rep_apply_apply]
  rw [V.rhoIntegratedVector_spec, h_integrated_eq_omega, zeroTermFinAt_eq D g, ← slice_zero,
    hg.vacuumPreservingFockSlice_spec D.isMixedLaw_slice]
  rfl

/-- Let `D` be a splitting of `V` over `V₀`, with isotropic frame `k`, dual frame `l` and embedding
`i` of `V₀`. In `D.finFrameVector g t a w b` the frame is moved by `g` and `t`; with both equal to
`1` and `a = 0` it is the vector `z = i w + k b`. Then `zeroTermFinAt D g`, the finite part of the zero
term along `k`, carries translation of `V` by `z` to translation of `V₀` by `w`. -/
lemma zeroTermFinAt_finHeisenbergOp_finFrameVector (D : V.Splitting V₀ p) (g : G E s) (b : p → 𝔸f E)
    {z : n → 𝔸f E} {w : n₀ → 𝔸f E} (hz : z = D.finFrameVector 1 1 0 w b) (f : 𝒮 V) :
    zeroTermFinAt D g (V.finHeisenbergOp z f) = V₀.finHeisenbergOp w (zeroTermFinAt D g f) := by
  have h_char : semichar z = semichar w := by simp [semichar, hz, star_dot_finFrameVector]
  have h_real (v : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E s))) :
      V.integrated v (V.ϱ (finVec z) f) = V.ϱ (finVec z) (V.integrated v f) :=
    (V.rho_integrated v f fun _ ↦ rfl).symm
  -- The law of the mixed model, where `z` has coordinates `w`, `b` and `0` in the frame.
  have h_law (f' : 𝒮 V) : D.zeroTerm (V.ϱ (finVec z) f') = V₀.ϱ (finVec w) (D.zeroTerm f') := by
    simp [hz, ← slice_zero, frameAt, finFrameVector, ← RingHom.coe_snd, fromCols_map,
      mulVec_finVec, mulVec_add, ← Matrix.map_mul]
  simp [finHeisenbergOp, zeroTermFinAt, h_char, h_real, h_law]

/-- The integral-lattice component of the translate. -/
noncomputable def zeroTermFinLatticeComponent (D : V.Splitting V₀ p)
    (rows : List n) (cols : List p) (hr : ∀ i, i ∈ rows) (hc : ∀ i, i ∈ cols)
    (hn : cols.Nodup) (M M' : Matrix n n (𝔸f E)) (hM : M * M'ᴴ = 1)
    (y : n → 𝔸f E) : n → 𝔸f E :=
  let k := D.kAdelic.map snd
  let X := M'ᴴ * k
  let L₀ := D.kCoord.map snd * M
  have h_left : L₀ * X = 1 := by
    simp [X, L₀, k, ← M.mul_assoc, hM, ← RingHom.coe_snd, Matrix.mul_assoc, ← Matrix.map_mul]
  let split := ValuationPairOps.finAdele (E := E)
  let t := split.primitiveMultiplier rows cols hr hc hn X L₀ h_left
  let L := split.primitiveLeftInverse rows cols X
  Lᴴ *ᵥ (star t.val *ᵥ kᴴ *ᵥ y)

/-- Let `D` be a splitting of `V`, `k = D.kAdelic.map snd` the finite part of its isotropic frame
and `k^⊥` the kernel of `kᴴ`. Let `M * M'ᴴ = 1` and let `f` be fixed by the finite Heisenberg
operators of all `M x` with `x` in the standard lattice `Ô ^ n`. If `zeroTermFinAt D g`, the finite part
of the zero term along `k`, does not vanish at the translate of `f` by `y`, then
the computed component lies in the lattice and subtracting it gives an orthogonal vector. -/
lemma zeroTermFinAtLatticeComponent_spec (D : V.Splitting V₀ p) (g : G E s)
    (rows : List n) (cols : List p) (hr : ∀ i, i ∈ rows) (hc : ∀ i, i ∈ cols)
    (hn : cols.Nodup) (M M' : Matrix n n (𝔸f E))
    {f : 𝒮 V} {y : n → 𝔸f E} (h_ne : zeroTermFinAt D g (V.finHeisenbergOp y f) ≠ 0)
    (hM : M * M'ᴴ = 1)
    (hf : ∀ x ∈ stdLattice E n, V.finHeisenbergOp (M *ᵥ x) f = f) :
    let l := zeroTermFinLatticeComponent D rows cols hr hc hn M M' hM y
    l ∈ stdLattice E n ∧ (D.kAdelic.map snd)ᴴ *ᵥ (y - M' *ᵥ l) = 0 := by
  -- Rescale the isotropic frame `k` by `t` so that `M'ᴴ * k * t` is integral with an integral left
  -- inverse `L`. Then `v = (k * t)ᴴ *ᵥ y` is integral, and `l = Lᴴ *ᵥ v` works.
  set k : Matrix n p (𝔸f E) := D.kAdelic.map snd with hk
  have h_left : D.kCoord.map snd * M * (M'ᴴ * k) = 1 := by
    simp [hk, ← M.mul_assoc, hM, ← RingHom.coe_snd, Matrix.mul_assoc, ← Matrix.map_mul]
  let split := ValuationPairOps.finAdele (E := E)
  let t := split.primitiveMultiplier rows cols hr hc hn (M'ᴴ * k) (D.kCoord.map snd * M) h_left
  let L := split.primitiveLeftInverse rows cols (M'ᴴ * k)
  obtain ⟨-, h_int, hL, h_inv⟩ :=
    split.primitiveMultiplier_leftInverse_spec rows cols hr hc hn _ _ h_left
  set v : p → 𝔸f E := star t.val *ᵥ kᴴ *ᵥ y with hv
  change Lᴴ *ᵥ v ∈ stdLattice E n ∧ kᴴ *ᵥ (y - M' *ᵥ (Lᴴ *ᵥ v)) = 0
  have hv_mem : v ∈ stdLattice E p := by
    -- The lattice is its own dual: it suffices that `selfDualAddChar E (star x ⬝ᵥ v) = 1` for
    -- integral `x`.
    refine mem_stdLattice_iff_selfDualAddChar.2 fun x hx ↦ ?_
    -- The isotropic vector `z` is a period of `f` and of `zeroTermFinAt D g`, so its commutator with
    -- `y` fixes the nonzero vector `zeroTermFinAt D g (V.finHeisenbergOp y f)`.
    set z : n → 𝔸f E := k *ᵥ t.val *ᵥ x with hz
    have h_period : V.finHeisenbergOp z f = f := by
      simpa [hz, ← M.mul_assoc, hM] using hf _ (h_int.mulVec hx)
    have hz_frame : z = D.finFrameVector 1 1 0 0 (t.val *ᵥ x) := by
      simp [hz, hk, frameAt, finFrameVector, fromCols_map]
    have h_zeroTermFin_invariant (f' : 𝒮 V) :
        zeroTermFinAt D g (V.finHeisenbergOp z f') = zeroTermFinAt D g f' := by
      rw [zeroTermFinAt_finHeisenbergOp_finFrameVector D g _ hz_frame]
      simp [finHeisenbergOp, semichar]
    have h_comm : V.finHeisenbergOp y f = selfDualAddChar E (star z ⬝ᵥ y) • V.finHeisenbergOp z
      (V.finHeisenbergOp y f) := by
      rw [← V.finHeisenbergOp_comm, h_period]
    have h_dot : star x ⬝ᵥ v = star z ⬝ᵥ y := by
      simp [hv, hz, star_mulVec, ← dotProduct_mulVec, star_eq_conjTranspose]
    have h_fixed : selfDualAddChar E (star x ⬝ᵥ v) • zeroTermFinAt D g (V.finHeisenbergOp y f) =
        (1 : ℂ) • zeroTermFinAt D g (V.finHeisenbergOp y f) := by
      rw [h_dot, one_smul]
      conv_rhs => rw [h_comm, map_smul, h_zeroTermFin_invariant]
    exact smul_left_injective ℂ h_ne h_fixed
  have h_solve : star t.val *ᵥ kᴴ *ᵥ M' *ᵥ Lᴴ *ᵥ v = v := by
    have h_adjoint : star t.val * (kᴴ * (M' * Lᴴ)) = 1 := by
      simpa [Matrix.mul_assoc, star_eq_conjTranspose] using congrArg conjTranspose h_inv
    simp only [mulVec_mulVec, h_adjoint, one_mulVec]
  refine ⟨hL.conjTranspose.mulVec hv_mem,
    mulVec_injective_of_isUnit t.isUnit.star ?_⟩
  simp only [mulVec_sub, ← hv, h_solve, sub_self, mulVec_zero]

open UnitaryGroups.Space UnitaryGroups.Space.Splitting in
/-- The finite part of the isotropic frame, in the coordinates of the lattice. Its columns span the
isotropic subspace `I`. -/
noncomputable abbrev _root_.UnitaryGroups.Space.Splitting.isotropicBasisFin (D : V.Splitting V₀ p) :
    Matrix n p (𝔸f E) :=
  D.kAdelic.map snd

end FiniteZeroTerm

end ThetaLift.Seesaw

end
