module

public import AutomorphicTheory.ThetaLift.Weil.WeightedCutSums
public import AutomorphicTheory.Weil.DualPair.TwoEdges
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains

/-!
# Tensors of finite theta data at adelic level classes

Evaluate the data of the paired lifts at representatives of the finite adelic
level classes and take their tensor product. Constancy on level classes gives
the same tensor at any tuple of representatives.

## Relation to the literature

Source: undetermined.
-/

open ClassField MatrixAlgebra NumberFields UnitaryGroups Weil
open scoped TensorProduct

@[expose] public section


open Exchange

namespace ThetaLift.Seesaw

open TensorChain

section Pair

variable {E ι ι' ι'' n n' n'' : Type} [Field E] [CMType E] [WeilData E]
  [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype ι''] [DecidableEq ι'']
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype n''] [DecidableEq n'']
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ}
  {δ : n → ℤˣ} {δ' : n' → ℤˣ} {δ'' : n'' → ℤˣ}
  {V : Space E ι ε} {V' : Space E ι' ε'} {V'' : Space E ι'' ε''}
  {U : Space E n δ} {U' : Space E n' δ'} {U'' : Space E n'' δ''}

open Weil.Seesaw

/-- Translate the finite data along the two edges by the Weil actions, join the
translated data and evaluate on the reduced pair of edges. -/
noncomputable def evaluatedPairDatum
    (L : 𝒮 (V'.hom (flipSum V V'')) →ₗ[ℂ]
      (U.hom U').finitePart ⊗[ℂ] (U'.hom U'').finitePart)
    (a b : AutChar E) (g : Gf E ι × Gf E ι' × Gf E ι'')
    (f : (V.hom V').finitePart) (f' : (V'.hom V'').finitePart) :
    (U.hom U').finitePart ⊗[ℂ] (U'.hom U'').finitePart :=
  L (arrowProduct (liftWeilFin a (g.1, g.2.1) f).val (liftWeilFin b g.2 f').val)

/-- Changing the three representatives by a right action fixes the evaluation
when it fixes the two edge data. -/
theorem evaluatedPairDatum_mul_of_fixed
    (L : 𝒮 (V'.hom (flipSum V V'')) →ₗ[ℂ]
      (U.hom U').finitePart ⊗[ℂ] (U'.hom U'').finitePart)
    (a b : AutChar E) (g u : Gf E ι × Gf E ι' × Gf E ι'')
    (f : (V.hom V').finitePart) (f' : (V'.hom V'').finitePart)
    (hf : liftWeilFin a (u.1, u.2.1) f = f)
    (hf' : liftWeilFin b u.2 f' = f') :
    evaluatedPairDatum L a b (g * u) f f' = evaluatedPairDatum L a b g f f' := by
  simp only [evaluatedPairDatum, Prod.fst_mul, Prod.snd_mul, ← Prod.mk_mul_mk, map_mul,
    Module.End.mul_apply, hf, hf']

/-- If a conjugate fixes the second datum, its action on the translated pair
evaluation fixes the second tensor factor. The evaluation intertwines the
given lower and upper points. -/
theorem evaluatedPairDatum_map_right_of_conj_fixed
    (L : 𝒮 (V'.hom (flipSum V V'')) →ₗ[ℂ]
      (U.hom U').finitePart ⊗[ℂ] (U'.hom U'').finitePart)
    (a b : AutChar E) (g : Gf E ι × Gf E ι' × Gf E ι'')
    (z : Gf E ι'') (u : Gf E n'')
    (f : (V.hom V').finitePart) (f' : (V'.hom V'').finitePart)
    (hfix : liftWeilFin b (1, g.2.2⁻¹ * (z * g.2.2)) f' = f')
    (hEval : ∀ (v : (V.hom V').finitePart) (v' : (V'.hom V'').finitePart),
      L (arrowProduct v.val (liftWeilFin b (1, z) v').val) =
        TensorProduct.map .id (liftWeilFin b (1, u)) (L (arrowProduct v.val v'.val))) :
    TensorProduct.map .id (liftWeilFin b (1, u)) (evaluatedPairDatum L a b g f f') =
      evaluatedPairDatum L a b g f f' := by
  let v := liftWeilFin a (g.1, g.2.1) f
  let v' := liftWeilFin b g.2 f'
  have h_translate : liftWeilFin b (1, z) v' = v' := by
    have h_conj : (1, z) * g.2 = g.2 * (1, g.2.2⁻¹ * (z * g.2.2)) := by
      apply Prod.ext <;> simp only [Prod.fst_mul, Prod.snd_mul, one_mul, mul_one, mul_inv_cancel_left]
    dsimp only [v']
    rw [← Module.End.mul_apply, ← map_mul, h_conj, map_mul, Module.End.mul_apply, hfix]
  change TensorProduct.map .id (liftWeilFin b (1, u)) (L (arrowProduct v.val v'.val)) =
    L (arrowProduct v.val v'.val)
  rw [← hEval v v', h_translate]

end Pair

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {Y X : ℕ → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {ε : ∀ i, X i → ℤˣ}
  (V : ∀ i, Space E (X i) (ε i)) (J : ∀ i, Subgroup (Gf E (Y i)))

/-- Tensor the finite data of the paired lifts on the spaces `V`, evaluated at
representatives of the adelic classes modulo the levels `J`. The former standard
name `evaluatedTensor` described this evaluation for the standard seesaw tower. -/
noncomputable def evaluatedTensorAtLevelClasses
    (datum : (∀ i, Gf E (Y i)) → ∀ j,
      ((V (2 * j)).hom (V (2 * j + 1))).finitePart ⊗[ℂ]
        ((V (2 * j + 1)).hom (V (2 * j + 2))).finitePart)
    (r : ℕ) (c : ∀ i, Gf E (Y i) ⧸ J i) :
    TensorChain (fun j ↦ ((V (2 * j)).hom (V (2 * j + 1))).finitePart ⊗[ℂ]
      ((V (2 * j + 1)).hom (V (2 * j + 2))).finitePart) r :=
  pure (datum (fun i ↦ (c i).out)) r

/-- When the data agree on tuples of representatives of the same level classes,
the tensor can be evaluated at the given representatives. -/
theorem evaluatedTensorAtLevelClasses_mk
    (datum : (∀ i, Gf E (Y i)) → ∀ j,
      ((V (2 * j)).hom (V (2 * j + 1))).finitePart ⊗[ℂ]
        ((V (2 * j + 1)).hom (V (2 * j + 2))).finitePart)
    (hDatum : ∀ y y' : ∀ i, Gf E (Y i), (∀ i, (y i : Gf E (Y i) ⧸ J i) = (y' i : Gf E (Y i) ⧸ J i)) →
      datum y' = datum y)
    (r : ℕ) (y : ∀ i, Gf E (Y i)) :
    evaluatedTensorAtLevelClasses V J datum r (fun i ↦ ↑(y i)) = pure (datum y) r := by
  unfold evaluatedTensorAtLevelClasses
  rw [hDatum y _ (fun i ↦ (QuotientGroup.out_eq' (y i : Gf E (Y i) ⧸ J i)).symm)]

/-- Evaluate the paired theta data at the adelic level classes in the finite cut
and sum the resulting tensors, weighting each class by the inverse of its multiplicity.
This gives the tensor of finite Schwartz data for the seesaw. -/
noncomputable def seesawDatum
    (datum : (∀ i, Gf E (Y i)) → ∀ j,
      ((V (2 * j)).hom (V (2 * j + 1))).finitePart ⊗[ℂ]
        ((V (2 * j + 1)).hom (V (2 * j + 2))).finitePart)
    (r : ℕ)
    (points : ∀ i, i < 2 * r → Finset (Gf E (Y i) ⧸ J i))
    (μ : ∀ i, i < 2 * r → Gf E (Y i) ⧸ J i → ℕ) :
    TensorChain (fun j ↦ ((V (2 * j)).hom (V (2 * j + 1))).finitePart ⊗[ℂ]
      ((V (2 * j + 1)).hom (V (2 * j + 2))).finitePart) r :=
  weightedCutSum (fun i ↦ ↑(1 : Gf E (Y i))) points μ (2 * r) le_rfl
    (evaluatedTensorAtLevelClasses V J datum r)

end ThetaLift.Seesaw
