module

public import NumberTheory.NumberFields.Adelic.Adeles.Modulus
public import Foundations.Analysis.General.Analysis.FiniteFourier
public import AutomorphicTheory.Weil.Construction.FiniteMultiplier
public import AutomorphicTheory.Weil.Construction.FiniteHeisenbergVacuum

/-!
# Primitive additive characters of residue rings

A modulus of a CM field reduces its integral finite adeles to a finite ring. Scaling the
self-dual additive character by the inverse of the modulus generator gives the primitive
additive character of this residue ring.

## Relation to the literature

Source: undetermined.

The construction specializes `Analysis.exists_primitive_residue_addChar` to the integral finite
adeles and their self-dual additive character.
-/

open Analysis ClassField CyclotomicTower Existence MatrixAlgebra NumberFields UnitaryGroups Weil

@[expose] public section


noncomputable section

namespace Weil
end Weil
namespace NumberFields.Modulus
open Weil

open NumberField stdLattice

variable {E : Type _} [Field E] [CMType E] (𝔪 : Modulus E) (x : Ô E) [WeilData E]

/-! ### The primitive character modulo `𝔪` -/

/-- Let 𝔪 be a modulus of the CM field E, where E carries Weil data. There is a primitive additive
character ψ′ of the residue ring `𝔪.ResidueRing` = O_E/𝔪 with ψ′(x mod 𝔪) = ψ₀(t⁻¹x) for all `x` in
`Ô E`. Here `t = 𝔪.generator` is the chosen finite idele generating 𝔪 in `Ô E`, and ψ₀ is the
character `selfDualAddChar E` of the finite adeles, z ↦ ψ_f(ȷαᾱz), built from the Weil data, for
which `Ô E` is self-dual. -/
lemma exists_isPrimitive_addChar :
    ∃ ψ' : AddChar 𝔪.ResidueRing ℂ, ψ'.IsPrimitive ∧
      ∀ x : Ô E, ψ' (𝔪.reduction x) = selfDualAddChar E (𝔪.generator⁻¹.val * x) :=
  exists_primitive_residue_addChar
    ⟨𝔪.reduction_surjective, 𝔪.reduction_eq_zero_iff_generator_inv_mul_mem⟩
    forall_selfDualAddChar_mul_eq_one_iff

/-- The character ψ′ of `𝔪.ResidueRing` with ψ′(x mod 𝔪) = ψ₀(t⁻¹x) for `x` in `Ô E`, where
`t = 𝔪.generator` (`NumberFields.Modulus.primAddChar_reduction`). It is primitive
(`NumberFields.Modulus.isPrimitive_primAddChar`) because `Ô E` is self-dual for ψ₀
(`forall_selfDualAddChar_mul_eq_one_iff`). -/
noncomputable def primAddChar : AddChar 𝔪.ResidueRing ℂ := 𝔪.exists_isPrimitive_addChar.choose

/-- For a modulus 𝔪 of the CM field E with Weil data, the character ψ′ = `𝔪.primAddChar` of O_E/𝔪
satisfies ψ′(x mod 𝔪) = ψ₀(t⁻¹x) for `x` in `Ô E`. Here `t = 𝔪.generator` is the chosen finite idele
generating 𝔪 in `Ô E`, and ψ₀ = `selfDualAddChar E` is the character z ↦ ψ_f(ȷαᾱz) of the finite
adeles given by the Weil data. -/
@[simp]
lemma primAddChar_reduction :
    𝔪.primAddChar (𝔪.reduction x) = selfDualAddChar E (𝔪.generator⁻¹ * x) :=
  𝔪.exists_isPrimitive_addChar.choose_spec.right x

/-- The additive character ψ′ = `NumberFields.Modulus.primAddChar` of O_E/𝔪 is primitive: for every nonzero a
in O_E/𝔪, the character x ↦ ψ′(ax) is nontrivial. -/
lemma isPrimitive_primAddChar : 𝔪.primAddChar.IsPrimitive :=
  𝔪.exists_isPrimitive_addChar.choose_spec.left

end NumberFields.Modulus
namespace Weil
end Weil
