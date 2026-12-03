module

public import GaloisRepresentations.Existence.General.Algebra.FunctorConstructions

/-! # Underlying modules and scalar extension of commutative algebra functors -/

open Existence MatrixAlgebra

@[expose] public section

noncomputable section

namespace Existence.Variety

open CategoryTheory Functor CommAlgCat TensorProduct

variable {C : Type 1} [Category C] {S : Type} [CommRing S]
  (T : Type) [CommRing T] [Algebra S T]

/-- For a functor Φ to commutative S-algebras, the functor of underlying S-modules. -/
abbrev asModules (Φ : C ⥤ CommAlg S) : C ⥤ ModuleCat S :=
  Φ ⋙ forget₂ (CommAlg S) (AlgCat S) ⋙ forget₂ (AlgCat S) (ModuleCat S)

/-- Base change along S → T: the functor B ↦ T ⊗_S B from commutative S-algebras to commutative
T-algebras. -/
def algBaseChange : CommAlg S ⥤ CommAlg T where
  obj A := CommAlgCat.of T (T ⊗[S] A)
  map f := CommAlgCat.ofHom (Algebra.TensorProduct.lTensor T f.1)

end Existence.Variety

end
