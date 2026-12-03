module

public import Foundations.LinearAlgebra.General.Groups.CongruenceSubgroups
public import Foundations.LinearAlgebra.General.Topology

/-! # Polish and locally compact topology on the complex unitary group -/

open MatrixAlgebra

@[expose] public section

namespace MatrixAlgebra

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] (J : Matrix n n ℂ)

instance : PolishSpace (U J) where

instance : LocallyCompactSpace (U J) := inferInstance

end MatrixAlgebra
