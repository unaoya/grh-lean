module

public import AutomorphicTheory.ThetaLift.Weil.Lift
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.Cuspidality
public import AutomorphicTheory.Weil.DiscreteSeries.Theta.BlockRule
public import AutomorphicTheory.Weil.DiscreteSeries.Theta.LocalCorrespondence
public import AutomorphicTheory.Weil.DualPair.ThetaLiftConvergence

section Lift

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

namespace AutomorphicForm.ThetaKernel
end AutomorphicForm.ThetaKernel

@[expose] public section

open Weil

open Exchange

open PoincareMap

noncomputable section

section Staircase

open Finset Function Fin Equiv Fintype

end Staircase

namespace ThetaLift

section Edge

open NumberField MeasureTheory Matrix ComplexConjugate MvPolynomial Fock Fintype Norms.L2Operator
  Complex CompactlySupported Set Heisenberg.IsVacuum

variable {E n n' ι : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype ι] [DecidableEq ι]
  {s : n → ℤˣ} {t : n' → ℤˣ} (γ γ' : InfinitePlace E → ℤ) (l : InfinitePlace E → n → ℤ)
  (l' : InfinitePlace E → n' → ℤ) {η : ι → ℤˣ}
  (Ω : GInf E s × GInf E t → fockSpace (realSigns E η) →L[ℂ] fockSpace (realSigns E η))
  (e : GInf E s → ℂ) (e' : GInf E t → ℂ) (Φ : fockSpace (realSigns E η))

variable {γ γ' l l'}

section Correspond

omit [CMType E] [WeilData E]

section

omit [DecidableEq n] [DecidableEq n']

/-- If `l`, `l'` correspond for the signs `s`, `t` and the weights `γ`, `γ'`, then `-l`, `-l'`
correspond for the signs `-s`, `t` and the weights `card n - γ`, `card n' - γ'`. -/
theorem ParamsCorrespond.neg (h_corr : ParamsCorrespond γ γ' l l' s t) :
    ParamsCorrespond (card n - γ ·) (card n' - γ' ·) (-l) (-l') (-s) t := fun w ↦ (h_corr w).neg

end

end Correspond

end Edge

end ThetaLift

end
end

end Lift
