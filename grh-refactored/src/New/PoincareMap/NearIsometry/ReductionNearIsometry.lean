module

public import New.ThetaLift.SecondMoment.ParamWOrdering
public import New.PoincareMap.NearIsometry.SecondMomentNearIsometry
public import New.YoungDiagram.RegularParameters.AuxiliaryFormsRegularParameters
public import New.PoincareMap.SecondMoment.BadTypes
public import New.AutomorphicForm.GoodFormMultiplicities
public import Lib.Adelic.TraceFormula.CuspidalComparison
public import Lib.Adelic.TraceFormula.CuspidalType
public import New.ThetaLift.GoodLifts.LiftHeckePolynomials
public import New.PoincareMap.SecondMoment.Moments
public import New.PoincareMap.Abstract.HilbertSchmidt
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
public import New.PoincareMap.RemainingTerms.Schur.Size.SecondMomentSize
public import New.PoincareMap.RemainingTerms.SquareExpansion
public import New.PoincareMap.PoincareSeries.SeriesPeriod

/-!
# Positivity of the target dimension

The near isometry from the source gives a positive target dimension.
-/

@[expose] public section

noncomputable section

namespace New.Data

open Submodule Module Real Finset LevelPlaces.LevelForm Parameters

variable {P : Parameters} (D : Data P)

lemma targetDim_pos : 0 < D.targetDim := D.finrank_targetForm_ne_zero.pos

end New.Data

end
