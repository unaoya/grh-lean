module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import NumberTheory.ProductFormula.ProductFormula

/-! # Integral forms at every p-adic place -/

open NumberFields ProductFormula UnitaryGroups

@[expose] public section


noncomputable section

namespace AutomorphicForm

/-- The forms in a subspace of `S` whose gauge at the identity is at most one
for each prime and complex p-adic place. -/
def integralFormsAtEveryPlace {E n : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {κ : NumberField.InfinitePlace E → ℕ → ℕ}
    {e : NumberField.InfinitePlace E → ℤ} (S : Submodule ℂ (AlgForm n κ e))
    (M : Submodule ℂ S) : Set M :=
  {φ : M | ∀ ι : PrimePadicIso,
    letI := ι.place
    (φ : S) ∈ (IntegralFormAt S 1).comap (S.subtype.restrictScalars embValRing)}

/-- A form integral at every place belongs to the integral lattice at `ι`. -/
lemma integralFormsAtEveryPlace_subset_at {E n : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {κ : NumberField.InfinitePlace E → ℕ → ℕ}
    {e : NumberField.InfinitePlace E → ℤ} (S : Submodule ℂ (AlgForm n κ e))
    (M : Submodule ℂ S) (ι : PrimePadicIso) :
    letI := ι.place
    integralFormsAtEveryPlace S M ⊆
      (((IntegralFormAt S 1).comap (S.subtype.restrictScalars embValRing)).comap
        (M.subtype.restrictScalars embValRing) : Set M) :=
  fun _ h ↦ h ι

end AutomorphicForm

end
