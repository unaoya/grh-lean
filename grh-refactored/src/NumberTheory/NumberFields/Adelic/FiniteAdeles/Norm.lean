module

public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleCompletions
public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleMaps

/-!
# Algebra norm of finite adeles

The finite adeles `𝔸f L` form a finite free module over `𝔸f K`.
The map `adeleNorm K L : 𝔸f L →* 𝔸f K` is the corresponding algebra norm.
-/

open Analysis MatrixAlgebra NumberFields

@[expose] public section

noncomputable section

open Module Algebra NumberField Units

namespace NumberFields

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

instance : Free (𝔸f K) (𝔸f L) := .of_basis (adeleBasis (finBasis K L))

instance : Module.Finite (𝔸f K) (𝔸f L) := .of_basis (adeleBasis (finBasis K L))

/-- For an extension L/K of number fields, the algebra norm from the finite adeles of L to the
finite adeles of K, as a multiplicative map. -/
noncomputable abbrev adeleNorm : 𝔸f L →* 𝔸f K := Algebra.norm (S := 𝔸f L) (𝔸f K)

end NumberFields

end
