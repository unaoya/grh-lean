module

public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import AutomorphicTheory.Weil.DualPair.LevelModulus

/-!
# Inclusion data for a pair of hermitian spaces
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Weil


open Exchange

open Exchange

noncomputable section

namespace ThetaLift

open Matrix Fock stdLevel

variable {E n n' : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {t : n' → ℤˣ}
  (S : Space E n s) (T : Space E n' t) (𝔪 : Modulus E) (incl : n ↪ n')

/-- The finite vacuum with the inclusion matrix selected modulo `𝔪`. -/
def inclusionPointDatum : (S.hom T).finitePart :=
  delta% vacuumDatum S T 𝔪 (Pi.single (inclMatrix 𝔪.ResidueRing incl) 1)

/-- A pair of integral points whose residues intertwine the inclusion acts on its datum by
the splitting character of the pair. -/
lemma pairWeil_inclusionPointDatum_eq_smul {a b : AutChar E}
    {k : stdLevel E n} {k' : stdLevel E n'} {I : Type*} [Fintype I] {w : I → FinPlace E}
    (hw : w.Injective) (h𝔪 : 𝔪.ideal = ∏ i, (w i).asIdeal)
    (h_incl : ∀ i, (stdLevel.reduceAt (w i) k').val * inclMatrix (ResField (w i)) incl =
      inclMatrix (ResField (w i)) incl * (stdLevel.reduceAt (w i) k).val) :
    pairWeil S T a b ((1, k.val), 1, k'.val) (inclusionPointDatum S T 𝔪 incl) =
      pairChar (s := s) (s' := t) a b ((1, k.val), 1, k'.val) •
        (inclusionPointDatum S T 𝔪 incl : 𝒮 (S.hom T)) := by
  have h_comm : (𝔪.reductionGL k').val * inclMatrix 𝔪.ResidueRing incl =
      inclMatrix 𝔪.ResidueRing incl * (𝔪.reductionGL k).val := by
    refine (Modulus.matrix_eq_iff_map_modulusResidue_eq hw h𝔪).2 fun i ↦ ?_
    simpa [map_inclMatrix] using h_incl i
  have h_fix : inclMatrix 𝔪.ResidueRing incl =
      (𝔪.reductionGL k')⁻¹.val * inclMatrix 𝔪.ResidueRing incl * (𝔪.reductionGL k).val := by
    rw [Matrix.mul_assoc, ← h_comm]
    simp [← Matrix.mul_assoc]
  change pairWeil S T a b _ (vacuumDatum S T 𝔪 _) = _ • (vacuumDatum S T 𝔪 _ : 𝒮 (S.hom T))
  rw [show (vacuumDatum S T 𝔪 (Pi.single (inclMatrix 𝔪.ResidueRing incl) 1) :
      𝒮 (S.hom T)) = modDatum S T 𝔪 (Pi.single (inclMatrix 𝔪.ResidueRing incl) 1) vacVector
      from (modDatum_vacVector S T _).symm]
  exact Exchange.pairWeil_modDatum_single k k' h_fix

end ThetaLift

end
