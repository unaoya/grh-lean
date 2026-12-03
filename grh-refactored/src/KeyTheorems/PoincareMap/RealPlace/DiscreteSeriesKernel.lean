module

public import KeyTheorems.PoincareMap.DiscreteSeries.Bessel.SchurBound
public import Representations.DiscreteSeries.Character.FormalDegree
public import KeyTheorems.PoincareMap.RealPlace.Average

/-!
# The discrete-series kernel on Bessel coordinates

Convolution by the discrete-series coefficient transports to coordinatewise
convolution by the discrete-series kernel on the unitary group with a sign frame.

## Relation to the literature

Source: new. Transport of the discrete-series convolution to the Bessel coordinates, shown for this
proof.
-/

open Analysis ClassField DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

namespace PoincareMap

open MeasureTheory Matrix DiscreteSeries

/-- Let `l` be a parameter of large gap, with coefficient `c_l` on G₁ and formal degree `deg`. If a
Bessel function `F` is fixed by convolution with `deg * c_l`, then each coordinate of `F` is fixed
by right convolution with the kernel `l.dsKernel`, carried over from `USign ε` by the frame. -/
lemma IsBesselFunction.integral_dsKernel_mul_eq_of_convolve_eq {𝔰 : Shape}
    {ε : 𝔰.BesselIndex → ℤˣ} [SignFrame 𝔰.J₁ ε] [IsHermitianInvolution 𝔰.J₁] {I : Type}
    [Fintype I] [DecidableEq I] {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}
    {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBesselFunction rep F) {l : HCParam ε} {A : ℕ}
    (h_gap : l.HasLargeGap A)
    (hF_fix : convolve F (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) = F)
    (y : 𝔰.G₁) (j : I) :
    ∫ g : USign ε, l.dsKernel g * F (y * frameEquiv.symm g) j = F y j := by
  have h_ker : IsIdempotentKernel fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g :=
    isIdempotentKernel_dsCoeffInFrame h_gap
  have h_inv (g : 𝔰.G₁) :
      l.formalDegree * l.dsCoeffInFrame g⁻¹ = l.dsKernel (frameEquiv g) :=
    (h_ker.apply_inv g).trans (by simp [HCParam.dsKernel, HCParam.dsCoeffInFrame])
  calc ∫ g : USign ε, l.dsKernel g * F (y * frameEquiv.symm g) j
      = ∫ g : 𝔰.G₁, ((l.formalDegree * l.dsCoeffInFrame g⁻¹) • F (y * g)) j := by
        simp [← integral_comp_frameEquiv (J := 𝔰.J₁), h_inv]
    _ = convolve F (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) y j :=
        (eval_integral_piLp (hF.integrable_smul h_ker.integrable.comp_inv y).eval_piLp j).symm
    _ = F y j := by rw [hF_fix]

end PoincareMap
