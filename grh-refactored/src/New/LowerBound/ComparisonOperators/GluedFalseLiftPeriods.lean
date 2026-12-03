module

public import New.ThetaLift.SingleLifts.DescentPairOfData
public import New.LowerBound.ComparisonOperators.GluingMap

/-!
# Periods of glued forms against false lifts

The hyperplane sums and local vanishing used to show orthogonality to the false lifts.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open FiniteGL

noncomputable section

namespace New.Rows
open AutomorphicForm.Rows MatrixAlgebra.Rows SchurModule.Rows ThetaLift.Rows UnitaryGroups.Rows Weil.Rows

open Finset Real ComplexConjugate Data WeilData Submodule Function.Embedding MeasureTheory

open LinearMap Fintype LevelPlaces DescentPair

variable {P : Parameters} {D : Data P} (j : D.LiftIndex)

variable (ϑ : D.Twist)
variable (L : GluingLattices j)

/-! ### Periods of false lifts -/

open scoped Classical in
/-- Let `Ξ` be a form on `V_j`, for the pair `W_j, V_j` at the twist `ϑ` (`descentPair ϑ j`), in the
image of the idempotent `D.e₀` of the group algebra of `∏ GL_r (k_w)` over the residue fields `k_w`
of the chosen places `w`. Let `v` give a vector in `k_w ^ r` at each chosen place, not `0` at the
place `i`. Then `Ξ` is killed by the pure tensor of the elements `∑ χ_w (det h)⁻¹ h`, summed over
the invertible `h = 1 + u vᵀ` (`hyperplaneSum`), where `χ_w` is the residue character `tamePart`. -/
lemma hyperplaneSum_apply_eq_zero {Ξ : (D.descentPair ϑ j).FormV}
    (hΞ : Ξ ∈ (groupAlgAction (D.descentPair ϑ j) D.e₀).range) (i : (D.descentPair ϑ j).ChosenIndex)
    (v : ∀ k : (D.descentPair ϑ j).ChosenIndex,
      D.RowIndex → ResField ((D.descentPair ϑ j).chosenPlace k)) (hv : v i ≠ 0) :
    (D.descentPair ϑ j).formAction.asAlgebraHom
      (piTensorElem fun k : (D.descentPair ϑ j).ChosenIndex ↦
        hyperplaneSum ((D.descentPair ϑ j).tamePart ((D.descentPair ϑ j).chosenPlace k)) (v k)) Ξ =
          0 := by
  obtain ⟨x, rfl⟩ := hΞ
  have h_mem : D.piM ∈ (D.chosenPlace i).asIdeal := by
    obtain ⟨k, w, h_mem, -⟩ := i
    exact h_mem
  have h_tame : ϑ.tamePart (D.chosenPlace i) = 1 := ϑ.tamePart_eq_one _ fun h_mem_Q ↦ by
    obtain ⟨-, h_notMem, -⟩ := D.normQ_mem_and_notMem_of_mem_Q ϑ (.inl h_mem_Q)
    exact h_notMem h_mem
  set T : MonoidAlgebra ℂ ((D.descentPair ϑ j).ChosenGL D.RowIndex) := piTensorElem fun k ↦
    hyperplaneSum ((D.descentPair ϑ j).tamePart ((D.descentPair ϑ j).chosenPlace k)) (v k)
  let e₀ : MonoidAlgebra ℂ ((D.descentPair ϑ j).ChosenGL D.RowIndex) := D.e₀
  have h_kill : T * e₀ = 0 :=
    D.hyperplaneSum_mul_e₀ (x := fun k ↦ hyperplaneSum
      ((D.descentPair ϑ j).tamePart ((D.descentPair ϑ j).chosenPlace k)) (v k))
      i (D.chiMLocal_zpow_mul_pow_eq_one j h_tame) hv rfl
  let ρ := (D.descentPair ϑ j).formAction.asAlgebraHom
  calc ρ T (ρ e₀ x) = ρ (T * e₀) x := (LinearMap.congr_fun (map_mul ρ T e₀) x).symm
    _ = 0 := by rw [h_kill, map_zero, LinearMap.zero_apply]

/-- Let `Ξ` be a form on `V_j`, for the pair `W_j, V_j` at the twist `ϑ` (`descentPair ϑ j`). If `Ξ`
lies in the image of the idempotent `D.e₀` and is orthogonal to the theta lifts `D.goodLift ϑ j y`
of all good forms `y` on `W_j` (principal level, in the image of `D.e₀`), then its descent
`normalizedDescent Ξ`, the function on `U(W_j)` that pairs `Ξ` with the theta kernel, vanishes. -/
lemma normalizedDescent_eq_zero_of_mem_orthogonal {Ξ : (D.descentPair ϑ j).FormV}
    (hΞ : Ξ ∈ (groupAlgAction (D.descentPair ϑ j) D.e₀).range)
    (h_orth : Ξ ∈ (D.goodLift ϑ j).rangeᗮ) : (D.descentPair ϑ j).normalizedDescent Ξ = 0 := by
  -- For every `y`, `⟨Θ y, Ξ⟩ = ⟨Θ y, e₀ Ξ⟩ = ⟨e₀ Θ y, Ξ⟩`, and `e₀ Θ y` is the lift of a good form.
  have h_fix : (D.descentPair ϑ j).groupAlgAction D.e₀ Ξ = Ξ :=
    (D.isCentralProj_e₀.1.map _).mem_range_iff.1 hΞ
  refine (D.normalizedDescent_eq_zero_iff ϑ Ξ).2 fun y ↦ ?_
  have h_lift : (D.descentPair ϑ j).groupAlgAction D.e₀ (D.singleLift ϑ j y) ∈
    (D.goodLift ϑ j).range :=
    ⟨⟨_, _, rfl⟩, singleLift_asAlgebraHom ..⟩
  calc _ = inner ℂ (D.singleLift ϑ j y) ((D.descentPair ϑ j).groupAlgAction D.e₀ Ξ) := by rw [h_fix]
    _ = inner ℂ ((D.descentPair ϑ j).groupAlgAction D.e₀ (D.singleLift ϑ j y)) Ξ :=
        (innerAt_groupAlgAction _ D.isCentralProj_e₀ ..).symm
    _ = 0 := h_orth _ h_lift

/-- For the pair `descentPair ϑ j`, its `tamePart` is not `1` at any place `twistPlace i`, that is,
at any place of its set `Q`. -/
lemma tamePart_twistPlace_ne_one (i : (D.descentPair ϑ j).TwistIndex) :
    (D.descentPair ϑ j).tamePart ((D.descentPair ϑ j).twistPlace i) ≠ 1 :=
  (liftTamePart_eq_of_mem_Q ..).trans_ne (ϑ.tamePart_ne_one _ i.2)

-- Keeps definitional checks from unfolding the finite sums.
/-- For the false lift `Ξ`, the slice sum `∑ c, ⟪y · θ°(g, c.out), Ξ((h, c.out) 𝗀)⟫` is zero,
with the pairing taken in the Weyl module. Let `w` be a split place (`star w ≠ w`) off the level of the pair
`descentPair ϑ j`, and let `Ξ` be a false lift at `w`: a form on `V_j = V″ ⊕ V°` in the image of the
projection `e₀` that is killed by the Hecke polynomial operator at `w` and is orthogonal to the
lifts of good forms. Here `h` is a finite point of `U(V″)`, `y` has weight `μ⁺` (`colsPlus`) on `V″`,
and `g` is a point of `U(W_j)`. The sum uses the representatives `c.out` of the classes of `U(V°)`,
and the product with `y` is `cartanProduct`. The vector `θ°`, the conjugate of `kernelVector`, is
the theta kernel of
`W_j, V°` of weight `μ⁻` (`colsMinus`), any datum `Ψ` modulo `ϖ²` (`ϖ = D.piM`) and any character
`b`, and `𝗀 = L.point` is the matrix of a lattice `L` between `ϖ 𝒪ⁿ` and `𝒪ⁿ`. -/
lemma sum_slice_eq_zero_of_mem_falseLiftsAt {w : FinPlace D.E} {hw : star w ≠ w}
    {hS : w ∉ (D.descentPair ϑ j).places.conjClosure} {Ξ : (D.descentPair ϑ j).FormV}
    (hΞ : Ξ ∈ (D.descentPair ϑ j).falseLiftsAt hw hS D.e₀ (D.goodLift ϑ j).rangeᗮ)
    (L : DividedLattice (D.descentPair ϑ j)) (h : Gf D.E (FirstFactorIndex j))
    (y : WeylIndex (FirstFactorIndex j) (D.descentPair ϑ j).colsPlus → ℂ) (b : AutChar D.E)
    (Ψ : Matrix D.SecondFactorIndex D.RowIndex (D.descentPair ϑ j).chosenModulusSq.ResidueRing → ℂ)
    (g : G D.E (D.signsW j)) :
    ∑ c : D.SecondFactorClasses, gramForm
      (cartanProduct (splittingV j ϑ).ε 1 y (star (kernelVector (D.descentPair ϑ j) b
        (D.descentPair ϑ j).chosenModulusSq Ψ (D.descentPair ϑ j).colsMinus g c.out)))
      (Ξ (U.block (splittingV j ϑ).ε (h, c.out) * L.point)) = 0 := by
  classical
  obtain ⟨⟨hΞ_range, hΞ_ker⟩, hΞ_orth⟩ := hΞ
  have h_gap : 2 * card D.RowIndex + 2 * card (FirstFactorIndex j) + 3 < card
    (D.RowIndex ⊕ Fin D.t) := by
    rw [D.card_rowIndex_sum_fin, D.card_rowIndex, card_firstFactorIndex]
    grind [D.hundred_mul_m_add_nine_lt_k, D.r_add_one, D.t_eq_five_mul_r]
  -- Periods of false lifts vanish, here for the point `(h, h°) 𝗀`, the map `ζ ↦ y · ζ` and the
  -- level `J (ϖ²)`, which fixes the pairing, as its conjugate by `𝗀` fixes `Ξ`.
  have h_period : stdClassSum (principalLevel D.SecondFactorIndex (D.piM ^ 2))
      (fun h' : Gf D.E D.SecondFactorIndex ↦ inner ℂ ((splittingV j ϑ).productForm L (h, h') y
        (star (kernelVector (D.descentPair ϑ j) b (D.descentPair ϑ j).chosenModulusSq Ψ
          (D.descentPair ϑ j).colsMinus g h'))) Ξ) = 0 :=
    (splittingV j ϑ).stdClassSum_inner_productForm_eq_zero (D.fitsParams_descentPair ϑ j)
      (tamePart_twistPlace_ne_one j ϑ) (hyperplaneSum_apply_eq_zero j ϑ hΞ_range)
      (normalizedDescent_eq_zero_of_mem_orthogonal j ϑ hΞ_range hΞ_orth) hΞ_ker h_gap
      D.ideal_untwistedModulus_eq_span L h y b Ψ g
  -- The level `J (ϖ²)` on `V°` is sufficiently small, so the class sum is a plain sum.
  have h_small (h' : Gf D.E D.SecondFactorIndex) :
      classAut stdRatPoints (principalLevel D.SecondFactorIndex (D.piM ^ 2)) h' = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel (D.principalLevel_le_chosenLevel ⟨_, sq _⟩)
      (by grind [card_secondFactorIndex_le D, D.six_mul_r_le_n, D.t_eq_five_mul_r]) h'
  -- The inner product with a form supported on one class is the pairing with the value there.
  simpa [↓h_small, classSum, ↓ finsum_eq_sum_of_fintype, DividedSplitting.productForm,
    inner_classForm] using! h_period

set_option backward.isDefEq.respectTransparency false in
/-- Let `Ξ` be a false lift on `V_j` at a split place `w` off the level of `descentPair ϑ j`: a form
in the image of `D.e₀` that is killed by the Hecke polynomial operator at `w` and is orthogonal to
the lifts of good forms. The adjoint of the gluing map `glue j ϑ L` takes `Ξ` to a tuple of forms on
`V°`, one for each choice `i`, given by values at the classes `c`. Each of them has pairing `0` with
the theta kernel `θ° (g, ·)` of `W_j, V°` at every `g` in `U(W_j)`. -/
lemma thetaKernelPairing_adjoint_glue_eq_zero (bases : D.ShortRowBases) {w : FinPlace D.E} {hw : star w ≠ w}
    {hS : w ∉ (D.descentPair ϑ j).places.conjClosure} {Ξ : (D.descentPair ϑ j).FormV}
    (hΞ : Ξ ∈ (D.descentPair ϑ j).falseLiftsAt hw hS D.e₀ (D.goodLift ϑ j).rangeᗮ)
    (i : ChoiceIndex j) (g : G D.E (D.signsW j)) :
    thetaKernelPairing j (fun c : D.SecondFactorClasses ↦ (glue (bases := bases) j ϑ L).adjoint Ξ (i, c)) g = 0 := by
  classical
  -- The conjugate of the value is the product of the period with the tuple `η` of the values of
  -- `θ° (g, ·)` in the copy `i`, and the period is a sum of slices of `Ξ`.
  let θ (c : D.SecondFactorClasses) : SecondFactorFormValues j :=
    star ∘ kernelVector (untwistedDescentPair j) (upsilonU1 ^ (D.m / 2 - j : ℤ))
      (D.untwistedModulus 2) (Pi.single (inclMatrix _ inl) 1) (untwistedDescentPair j).colsMinus g
      c.out
  let η : FormTuple j := .toLp 2 (Function.uncurry (Pi.single i θ))
  have hη (i' : ChoiceIndex j) (c : D.SecondFactorClasses) :
      η (i', c) = if i' = i then θ c else 0 := by
    simp [η, Pi.single_apply, ite_apply]
  have h_slice (i' : ChoiceIndex j) (h : Gf D.E (FirstFactorIndex j)) :
      ∑ c : D.SecondFactorClasses,
        gramForm (cartanProduct (splittingV j ϑ).ε 1 (firstFactor (bases := bases) j ϑ i' h) (η (i', c)))
          (Ξ (U.block (splittingV j ϑ).ε (h, c.out) * (glueLattice j ϑ L i').point)) = 0 := by
    by_cases hi : i' = i
    · simp only [hη, ite_eq_left hi]
      exact sum_slice_eq_zero_of_mem_falseLiftsAt j ϑ hΞ (glueLattice j ϑ L i') h _ _ _ g
    · simp [hη, hi]
  refine star_eq_zero.1 ?_
  calc star (thetaKernelPairing j (fun c ↦ (glue (bases := bases) j ϑ L).adjoint Ξ (i, c)) g)
      = ∑ c, inner ℂ (θ c) ((glue (bases := bases) j ϑ L).adjoint Ξ (i, c)) :=
        star_thetaKernelPairing_eq_sum_inner j _ g
    _ = ∑ i', ∑ c, inner ℂ (η (i', c)) ((glue (bases := bases) j ϑ L).adjoint Ξ (i', c)) := by
        rw [Fintype.sum_eq_single i (by simp +contextual [hη])]
        simp [hη]
    _ = inner ℂ η ((glue (bases := bases) j ϑ L).adjoint Ξ) := by
        rw [PiLp.inner_apply, sum_prod_type (α₂ := D.SecondFactorClasses)]
    _ = 0 := by
        rw [inner_adjoint_glue]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i' _ ↦ ?_)
        simp only [classSum, finsum_eq_sum_of_fintype]
        rw [sum_comm]
        refine Finset.sum_eq_zero fun h _ ↦ ?_
        rw [← smul_sum, h_slice, smul_zero]

end New.Rows

end
