# 前の版に対応の無い新しいモジュールの行き先（依存を見て手で決めた）
FILL = {
 "New.LinearAlgebra.TruncatedColength":"B7", "New.LinearAlgebra.MinorNorm":"B7",
 "New.ProductFormula.CoordinateMinors":"B7", "New.ProductFormula.CoordinateGram":"B7",
 "New.LinearAlgebra.TraceEigenspaceProjection":"A1",
 "New.ThetaLift.Chains.ScaledLiftPairing":"D15", "New.ThetaLift.DescentPair.RallisOperator":"D15",
 "New.AutomorphicForm.General.SphericalHeckeAtSplitPlace":"D12", "New.AutomorphicForm.General.TraceTupleIdempotent":"D12",
 "New.AutomorphicForm.General.SphericalHeckeAction":"D12",
 "New.HeckeColength.TruncatedEdgeColength":"F18b",
 "New.ThetaLift.LowerRow.BlockResidueLevel":"E16e", "New.ThetaLift.LowerRow.InclusionPointDatum":"E16e",
 "New.LowerBound.TheoremC":"H22", "New.UpperBound.Divisibility.SourceMinorCoordinates":"H22",
 "New.UpperBound.ProjectedPoincareMinors":"H22", "New.UpperBound.Divisibility.ExceptionalPrimes.SourceValueColength":"H22",
 "New.UpperBound.ProjectedPoincareLocalBounds":"H22", "New.UpperBound.Divisibility.LevelPrime.LevelPrimeMinorCoordinates":"H22",
}
# レーンが下へ動かしたのに、多数決では前の行き先（Shimura = G20）が残ったモジュール。レーンの置き場所に合わせる（依存を見て確かめた）
LANE = {
 "Lib.General.NumberTheory.CMBase":"B4",
 "Lib.Adelic.UnitaryArithmetic.SignedFrames":"C9",
 "Lib.Adelic.UnitaryArithmetic.ClassStabilisers":"C9",
}
# レーンが動かしたファイルの残り（前の案では上書きの対象でなかった宣言）を、レーンの置き場所に合わせる。(イ) は増えない（確かめた）
LANE.update({
 "Lib.Adelic.AdelicMatrixSpaces.AdelicTorsion":"B4",
 "Lib.Adelic.Adeles.Modulus":"B4",
 "Lib.GaloisRep.QuadraticDescent.GrunwaldSteps":"G21",
})
