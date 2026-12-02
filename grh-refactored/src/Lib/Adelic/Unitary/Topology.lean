module

public import Lib.General.Groups.CongruenceSubgroups
public import Lib.General.Topology

/-! # Polish and locally compact topology on the complex unitary group -/

@[expose] public section

namespace New

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] (J : Matrix n n ℂ)

instance : PolishSpace (U J) where

instance : LocallyCompactSpace (U J) := inferInstance

end New
