module

public import New.PoincareMap.NearIsometry.SecondMomentNearIsometry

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
