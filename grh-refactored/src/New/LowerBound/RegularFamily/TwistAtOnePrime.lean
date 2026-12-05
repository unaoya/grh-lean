module

public import New.ThetaLift.SingleLifts.DescentPairOfData
public import New.LowerBound.RegularFamily.ProjectionForLifts
public import New.LowerBound.RegularFamily.MainSummands
public import New.LowerBound.RegularFamily.Twisting.TwistingTheorem
public import New.ThetaLift.PairLifts.CentralAction
public import New.LowerBound.RegularFamily.LocalExponents

/-!
# Coprimality of the norm of a good twist

Auxiliary support at one power gives a prime-to-`p` common modulus.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

open New Selmer Submodule Data GaloisRep Polynomial Multiset Finset Real

/-- One power of a multi-fold twist with auxiliary support suffices to prove
coprimality of the common norm and the distinguished prime. -/
lemma GoodTwists.Selmer.coprime_normQ_of_powTwist_isAuxiliary
    {E : Type} [Field E] [CMType E] [EmbeddedNumberField E]
    {p level m : ℕ} [NeZero (p * level)] (τ : ClassField.MFoldTwist E level m)
    (j : Set.Icc 1 m)
    (h_aux : GoodTwists.IsAuxiliary (GoodTwists.Selmer.badPlaces E (p * level)) (τ.powTwist j).Q) :
    p.Coprime τ.normQ :=
  (GoodTwists.Selmer.coprime_prod_q_of_isAuxiliary h_aux).1
