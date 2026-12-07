module

public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleCompletions
public import Foundations.LinearAlgebra.General.Groups.CongruenceSubgroups

/-!
# Local reduction and residue data for finite adelic matrices

A local element reduces to zero outside the local integers. A family of local residue matrices
defines a function on finite adelic matrices supported on those integral at the family of places.
-/

open MatrixAlgebra NumberFields

@[expose] public section

noncomputable section

open Matrix IsLocalRing Valued NumberField

namespace UnitaryGroups

section
variable {E : Type*} [Field E] [NumberField E] {w : FinPlace E}

/-- The map from E_w to the residue field at w that reduces integral elements and sends all
others to 0. -/
def residueOrZero (x : LocField w) : ResField w :=
  if h : v x ≤ 1 then residue (LocInt w) ⟨x, h⟩ else 0

end

section
variable {n n' ι : Type*} {E : Type*} [Field E] [NumberField E]

open scoped Classical in
/-- For a family of places `w i` of E, the function on finite adelic matrices x
(given as vectors on index pairs) equal to f of the family of the reductions of x at the places
`w i` if x is integral at all of them, and 0 otherwise. -/
def residueDatum (w : ι → FinPlace E) (f : ((i : ι) → Matrix n' n (ResField (w i))) → ℂ)
    (x : n' × n → 𝔸f E) : ℂ :=
  if ∀ (i : ι) (p : n' × n), x p (w i) ∈ LocInt (w i) then
    f fun i ↦ (vecToMatrix x : Matrix n' n (𝔸f E)).map (residueOrZero ∘ evalAt (w i))
  else 0

end

end UnitaryGroups
