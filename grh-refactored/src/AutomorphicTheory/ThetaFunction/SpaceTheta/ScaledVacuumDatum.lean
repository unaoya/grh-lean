module

public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import AutomorphicTheory.Weil.DualPair.KernelLaws

/-! # The integral scale of a vacuum datum -/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section


namespace ThetaFunction
end ThetaFunction
namespace CyclotomicTower.Parameters
open ThetaFunction

open NumberField Fintype Ideal Seesaw Function

variable {P : Parameters} {s : ℕ}
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {𝔪 : Modulus (E P s)} {Ψ : Matrix n' n 𝔪.ResidueRing → ℂ}

/-- The vacuum datum of `Ψ`, scaled by `P.vacuumScale s ^ |n' × n|`, is the operator `schrodingerOp`
of the space of `n' × n` matrices, for the lift of `Ψ` at the places of `𝔪`, applied to
`intVacuum`. -/
lemma vacuumScale_pow_smul_vacuumDatum (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) :
    P.vacuumScale s ^ card (n' × n) •
        (vacuumDatum (stdSpace (E P s) n) (stdSpace (E P s) n') 𝔪 Ψ).val =
      ((stdSpace (E P s) n).hom (stdSpace (E P s) n')).schrodingerOp 𝔪.places
        (𝔪.liftFn fun x : n' × n → 𝔪.ResidueRing ↦ Ψ (vecToMatrix x))
        (intVacuum ((stdSpace (E P s) n).hom (stdSpace (E P s) n'))) := by
  simp [intVacuum, comp_def, vacuumDatum]

end CyclotomicTower.Parameters
namespace ThetaFunction
end ThetaFunction
