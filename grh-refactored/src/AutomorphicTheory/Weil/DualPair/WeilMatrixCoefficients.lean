module

public import AutomorphicTheory.Weil.DualPair.Defs

/-! # Matrix coefficients of the Weil representation -/

open Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

namespace Weil.SiegelWeil
end Weil.SiegelWeil

@[expose] public section


namespace Weil.SiegelWeil
open UnitaryGroups.SiegelWeil

open Space

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ} {S : Space E n s} {T : Space E m t}

/-- The matrix coefficient `g ↦ ⟨f', ω(g, 1) f⟩` of the twisted Weil representation
`ω = pairWeil S T 1 b`. The argument `f'` defaults to `f`: `weilMatrixCoeff b f` is the function
`g ↦ weilMatrixCoeff b f f g`. -/
noncomputable abbrev weilMatrixCoeff (b : AutChar E) (f : 𝒮 (S.hom T)) (f' : 𝒮 (S.hom T) := f) (g : G E s) : ℂ :=
  dataInner (S.hom T) f' (pairWeil S T 1 b (g, 1) f)

end Weil.SiegelWeil

end
