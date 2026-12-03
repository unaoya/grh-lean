module

import Foundations.LinearAlgebra.General.LinearAlgebra.HermiteAlgorithm
import Foundations.LinearAlgebra.General.LinearAlgebra.SmithAlgorithm
public meta import Foundations.LinearAlgebra.General.LinearAlgebra.HermiteAlgorithm
public meta import Foundations.LinearAlgebra.General.LinearAlgebra.SmithAlgorithm
public meta import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Basic

/-! # Executable examples of ordered elimination over finite rings -/

namespace MatrixAlgebra.ValuationPairOps

open Matrix

/-- The candidates with switch zero or one, in increasing order of residues. -/
private def residueTriples (q : ℕ) [NeZero q] : List (ZMod q × ZMod q × ZMod q) :=
  let entries := (List.finRange q).map (ZMod.finEquiv q)
  ([0, 1] : List (ZMod q)).flatMap fun e ↦ entries.flatMap fun x ↦ entries.map (e, x, ·)

/-- The finite coefficient operation in the ring of residues modulo four. -/
private def splitFour : ValuationPairOps (⊤ : Subring (ZMod 4)) :=
  ofSearch (residueTriples 4) (by decide)

/-- The finite coefficient operation in the ring of residues modulo nine. -/
private def splitNine : ValuationPairOps (⊤ : Subring (ZMod 9)) :=
  ofSearch (residueTriples 9) (by decide)

/-- A square matrix with a nonunit first entry and a unit in the other row. -/
private def twoByTwo : Matrix (Fin 2) (Fin 2) (ZMod 4) :=
  !![2, 1; 3, 2]

/-- info: true -/
#guard_msgs in
#eval decide (((splitFour.hermiteFin (Function.Embedding.refl (Fin 2)) twoByTwo
  (fun i ↦ i.val)).2) 1 0 = 0)

/-- info: true -/
#guard_msgs in
#eval
  let f := splitFour.smithFin 2 twoByTwo
  (smithEntries 2).all fun (i, j) ↦ decide (f.product i j = twoByTwo i j)

/-- A matrix over the product of two rings with zero divisors. -/
private def threeByThree : Matrix (Fin 3) (Fin 3) (ZMod 4 × ZMod 9) :=
  !![(1, 3), (0, 0), (0, 0); (2, 1), (2, 3), (0, 0); (0, 0), (0, 0), (0, 0)]

example : ((splitFour.prodTop splitNine) ((1 : ZMod 4), (3 : ZMod 9)) (2, 1)).e.val =
    (0, 1) := by decide

/-- info: true -/
#guard_msgs in
#eval
  let f := (splitFour.prodTop splitNine).smithFin 3 threeByThree
  (smithEntries 3).all fun (i, j) ↦ decide (f.product i j = threeByThree i j)

end MatrixAlgebra.ValuationPairOps
