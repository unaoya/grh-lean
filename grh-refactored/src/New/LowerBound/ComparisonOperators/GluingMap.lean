module

public import New.ThetaLift.SingleLifts.DescentPairOfData
public import New.LowerBound.ComparisonOperators.FirstFactorPairings

/-!
# Gluing maps and adjoint periods

The linear gluing map from tuples on the second factor and the expression for its adjoint in theta periods.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Rows
open AutomorphicForm.Rows MatrixAlgebra.Rows SchurModule.Rows ThetaLift.Rows UnitaryGroups.Rows Weil.Rows

open Finset Real ComplexConjugate Data WeilData Submodule Function.Embedding MeasureTheory

open LinearMap Fintype LevelPlaces DescentPair

variable {P : Parameters} {D : Data P} (j : D.LiftIndex)

variable (ϑ : D.Twist)
variable (L : GluingLattices j)
variable (hL : ∀ s, (splittingV j 1).IsGlued s (L s))

/-! ### The gluing map and the slices of lifts -/

/-- The class sum on the first factor for a fixed row choice and class on the second factor. -/
def gluingClassSum (bases : D.ShortRowBases) (ζ : FormTuple j)
    (b : ChoiceIndex j × D.SecondFactorClasses) : (D.descentPair ϑ j).FormV :=
  stdClassSum (gluingLevel j ϑ b.1.1) fun h : Gf D.E (FirstFactorIndex j) ↦
    (splittingV j ϑ).productForm (glueLattice j ϑ L b.1) (h, b.2.out)
      (firstFactor (bases := bases) j ϑ b.1 h) (ζ b)

set_option backward.isDefEq.respectTransparency false in
/-- The gluing map `glue_ϑ`. For `ζ` in the copy `i` of the forms on `V°` it is `M ^ l₁` times the
sum, over the classes `h` of level `J_Λ` and `h°` of level `J (ϖ²)`, of the forms supported on the
class of `(h, h°) 𝗀` formed from the product vector `φ″ (h) · ζ (h°)` (`productForm`). Here `𝗀`
is the matrix of `glueLattice j ϑ L i`, `M = D.M`, and `l₁` is
`DividedSplitting.denominatorExponent`, the exponent that repays the denominators of `𝗀`. -/
def glue (bases : D.ShortRowBases) : FormTuple j →ₗ[ℂ] (D.descentPair ϑ j).FormV where
  toFun ζ := (D.M ^ (splittingV j ϑ).denominatorExponent : ℂ) •
    ∑ b, gluingClassSum j ϑ L bases ζ b
  map_add' := by
    simp [gluingClassSum, ↓classAut_gluingLevel_eq_bot, classSum, ↓finsum_eq_sum_of_fintype,
      sum_add_distrib]
  map_smul' a := by
    simp [gluingClassSum, ↓classAut_gluingLevel_eq_bot, smul_comm a, ← smul_sum, classSum,
      ↓finsum_eq_sum_of_fintype]

/-- The value of the gluing map as the sum of its first-factor class sums. -/
lemma glue_eq_sum_gluingClassSum (bases : D.ShortRowBases) (ζ : FormTuple j) :
    glue (bases := bases) j ϑ L ζ = (D.M ^ (splittingV j ϑ).denominatorExponent : ℂ) •
      ∑ b, gluingClassSum j ϑ L bases ζ b :=
  rfl

/-- The product forms in the class sums of the gluing map. -/
lemma glue_apply (bases : D.ShortRowBases) (ζ : FormTuple j) :
    glue (bases := bases) j ϑ L ζ = (D.M ^ (splittingV j ϑ).denominatorExponent : ℂ) •
      ∑ b : ChoiceIndex j × D.SecondFactorClasses,
        stdClassSum (gluingLevel j ϑ b.1.1) fun h : Gf D.E (FirstFactorIndex j) ↦
          (splittingV j ϑ).productForm (glueLattice j ϑ L b.1) (h, b.2.out)
            (firstFactor (bases := bases) j ϑ b.1 h) (ζ b) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The pairing `⟪ζ, (glue j ϑ L).adjoint φ⟫` is a sum of slices. Let `φ` be a form on
`V_j = V″ ⊕ V°` and `ζ` a tuple of forms on `V°`. The pairing is `M ^ l₁`
(`M = D.M`, `l₁ = denominatorExponent`) times the sum, over the choices `i` with matrix `Λ = i.1`,
the classes `c` of `U(V°)` with representative `h° = c.out` and the classes `h` of `U(V″)` of level
`J_Λ = gluingLevel j ϑ Λ` (`stdClassSum`), of `⟨φ″ (h) · ζ (i, c), φ ((h, h°) 𝗀)⟩` (`gramForm`).
Here `φ″ = firstFactor j ϑ i`, `ε` splits the basis of `V_j` into those of `V″` and `V°`, the
product of vectors is `cartanProduct ε 1`, the point `(h, h°)` is the block matrix
`U.block ε (h, h°)`, and `𝗀` is the matrix of the lattice `glueLattice j ϑ L i`. -/
lemma inner_adjoint_glue (bases : D.ShortRowBases) (φ : (D.descentPair ϑ j).FormV) (ζ : FormTuple j) :
    inner ℂ ζ ((glue (bases := bases) j ϑ L).adjoint φ) =
      D.M ^ (splittingV j ϑ).denominatorExponent * ∑ i : ChoiceIndex j, ∑ c : D.SecondFactorClasses,
        stdClassSum (gluingLevel j ϑ i.1) fun h : Gf D.E (FirstFactorIndex j) ↦
          gramForm (cartanProduct (splittingV j ϑ).ε 1 (firstFactor (bases := bases) j ϑ i h) (ζ (i, c)))
            (φ (U.block (splittingV j ϑ).ε (h, c.out) * (glueLattice j ϑ L i).point)) := by
  rw [adjoint_inner_right, glue_eq_sum_gluingClassSum, inner_smul_left, map_pow, map_natCast,
    sum_inner, sum_prod_type]
  refine congrArg _ (sum_congr rfl fun i _ ↦ sum_congr rfl fun c _ ↦ ?_)
  rw [gluingClassSum, ← innerSLFlip_apply_apply, map_classSum]
  simp only [innerSLFlip_apply_apply, DividedSplitting.productForm_apply, inner_classForm,
    apply_eq_evalForm]
  rfl

/-- The character of the lift to `V_j = V″ ⊕ V°`: the product of `ν″ = firstFactorChar` and
`ν° = ν_η ^ (m / 2 - j)` is the character `charV` of `descentPair ϑ j`. All are characters of
`U(1)`, and `ν_η = upsilonU1` is the restriction of the character `υ` to the norm-one ideles. -/
lemma firstFactorChar_mul_upsilonU1_zpow :
    firstFactorChar ϑ j * upsilonU1 ^ (D.m / 2 - j : ℤ) = (D.descentPair ϑ j).charV := by
  -- `m` is even and `k - 1 = r - m`
  have h_exp : (j + (5 * D.r + D.k - 1) / 2 + (D.m / 2 - j) : ℤ) = (D.r + 5 * D.r) / 2 := by
    grind [D.m_eq_two_mul_varrho_add_two, D.r_add_one]
  have t_eq : D.t = 5 * D.r := D.t_eq_five_mul_r
  simp [firstFactorChar_eq, firstFactorCharExp_eq, rankTwist, mul_assoc, ← zpow_natCast, ← zpow_add, t_eq,
    D.card_rowIndex, h_exp]
  -- what remains, `D.liftChar = μ`, is the definition of `descentPair`
  rfl

/-- A good form on `W_j` is invariant under the lifts `liftMod 𝗎` of the elements `𝗎` of the group
`J̄¹` (`congruenceGroup`) of matrices modulo `ϖ²` that are `1` modulo `ϖ`, since these lifts lie in
the level `J (ϖ)` that fixes it. -/
lemma goodForm_mul_liftMod_congruenceGroup (y : D.GoodForm (D.spaceW j))
    (u : (splittingV j 1).congruenceGroup) (g : G D.E (D.signsW j)) :
    (y : G D.E (D.signsW j) → ℂ) (g * (1, (liftMod u.val : Gf D.E D.RowIndex))) =
      (y : G D.E (D.signsW j) → ℂ) g := by
  have h_level : (liftMod u.val : Gf D.E D.RowIndex) ∈ levelOf D.chosenPlace ⊥ :=
    mem_levelOf.2 ⟨(liftMod u.val).prop,
      funext ((splittingV j 1).reduceAt_liftMod_congruenceGroup u)⟩
  exact Space.mem_levelSpace_formRep_iff.1 (y : D.PrincipalForm (D.spaceW j)).prop _ h_level g

open scoped Classical in
include hL in
/-- The descent to `U(W_j)` of the form `glue j ϑ L ζ` on `V_j` glued from a tuple `ζ` of forms on
`V°` at the twist `ϑ`. Its conjugate at `g` is the sum, over the choices `i` and the matrices `u`
modulo `ϖ²` that are `1` modulo `ϖ` (`congruenceGroup`), of `M ^ l₁ c Ξ_i (g u) ⟨ζ_i, θ° (g u, ·)⟩`.
Here `M = D.M`, `l₁ = denominatorExponent`, `c` is the scalar `weilScalar` of the lattice of `i`,
`Ξ_i` is the theta series `firstFactorPairing j ϑ i`, the last factor is the pairing
`thetaKernelPairing` of the copy `i` of `ζ` with the theta kernel `θ°` of `W_j, V°`, and `g u` is
`g` times the lift `liftMod u`. -/
lemma conj_normalizedDescent_glue (bases : D.ShortRowBases) (ϑ' : D.Twist) (ζ : FormTuple j) (g : G D.E (D.signsW j)) :
    conj ((D.descentPair ϑ j).normalizedDescent (glue (bases := bases) j ϑ L ζ) g) =
      ∑ i : ChoiceIndex j, ∑ u : (splittingV j ϑ').congruenceGroup,
        D.M ^ (splittingV j ϑ').denominatorExponent * (glueLattice j ϑ' L i).weilScalar *
          (firstFactorPairing (bases := bases) j ϑ i *
            thetaKernelPairing j fun c : D.SecondFactorClasses ↦ ζ (i, c))
              (g * (1, (liftMod u.val : Gf D.E D.RowIndex))) := by
  -- The descent of one term of `glue ζ` is a sum over `u` of products of two kernels.
  let gu (u : (splittingV j ϑ').congruenceGroup) : G D.E (D.signsW j) :=
    g * (1, (liftMod u.val : Gf D.E D.RowIndex))
  let θ (b : ChoiceIndex j × D.SecondFactorClasses) (g' : G D.E (D.signsW j)) : ℂ :=
    modKernelStdSpace (D.spaceW j) (untwistedDescentPair j).charW (upsilonU1 ^ (D.m / 2 - j : ℤ))
      (D.untwistedModulus 2) (Pi.single (inclMatrix (D.untwistedModulus 2).ResidueRing .inl) 1)
      (letterPoly (D.signsW j) (untwistedDescentPair j).numbering (-1)
        (untwistedDescentPair j).colsMinus (star (ζ b))) g' b.2.out
  have h_term (b : ChoiceIndex j × D.SecondFactorClasses) :
      (D.descentPair ϑ j).normalizedDescent (gluingClassSum j ϑ L bases ζ b) g =
        conj ((glueLattice j ϑ' L b.1).weilScalar *
          ∑ u, firstFactorPairing (bases := bases) j ϑ b.1 (gu u) * θ b (gu u)) :=
    (splittingV j ϑ).normalizedDescent_stdClassSum_productForm (isGlued_glueLattice j ϑ hL b.1)
      (firstFactorChar_mul_upsilonU1_zpow j ϑ) b.2.out (firstFactor (bases := bases) j ϑ b.1) (ζ b) g
  have h_pairing (i : ChoiceIndex j) (g' : G D.E (D.signsW j)) :
      thetaKernelPairing j (fun c ↦ ζ (i, c)) g' = ∑ c, θ (i, c) g' := rfl
  have h_descent : (D.descentPair ϑ j).normalizedDescent (glue (bases := bases) j ϑ L ζ) g =
      (D.M ^ (splittingV j ϑ').denominatorExponent : ℂ) *
        ∑ b, (D.descentPair ϑ j).normalizedDescent (gluingClassSum j ϑ L bases ζ b) g := by
    rw [glue_eq_sum_gluingClassSum, map_smul, map_sum]
    exact congrArg (fun z : ℂ ↦ (D.M ^ (splittingV j ϑ').denominatorExponent : ℂ) * z)
      (Finset.sum_apply g univ fun b ↦
        (D.descentPair ϑ j).normalizedDescent (gluingClassSum j ϑ L bases ζ b))
  simp only [h_descent, h_term, h_pairing, Pi.mul_apply, mul_sum, map_sum, map_mul,
    map_pow, map_natCast, Complex.conj_conj, sum_prod_type (α₂ := D.SecondFactorClasses), mul_assoc]
  exact sum_congr rfl fun i _ ↦ sum_comm

/-- Let `y` be a good form on `W_j`, `D.goodLift ϑ j y` its theta lift to `V_j` at the twist `ϑ`,
and `ζ` a tuple of forms on `V°`. The inner product of `ζ` with the adjoint of the gluing map
`glue j ϑ L` at the lift is the integral, over `U(W_j)` modulo its rational points (`quotMeasure`), of
`y` against the conjugate of the descent `normalizedDescent` of `glue j ϑ L ζ`, its pairing with the
theta kernel. -/
lemma inner_adjoint_glue_goodLift_eq_integral (bases : D.ShortRowBases) (y : D.GoodForm (D.spaceW j)) (ζ : FormTuple j) :
    inner ℂ ζ ((glue (bases := bases) j ϑ L).adjoint (D.goodLift ϑ j y)) =
      ∫ g : G D.E (D.signsW j), (y : G D.E (D.signsW j) → ℂ) g *
        conj ((D.descentPair ϑ j).normalizedDescent (glue (bases := bases) j ϑ L ζ) g) ∂(D.spaceW j).quotMeasure := by
  -- The lift of `y` is `∫ y(g) θ(g, ·) dg`, and `⟨θ(g, ·), glue ζ⟩` is the descent of `glue ζ`.
  set μ : Measure (G D.E (D.signsW j)) := (D.spaceW j).quotMeasure
  let θ (g : G D.E (D.signsW j)) : (D.descentPair ϑ j).FormV :=
    (D.descentPair ϑ j).vectorKernelForm g
  have h_lift : D.goodLift ϑ j y = ∫ g, (y : G D.E (D.signsW j) → ℂ) g • θ g ∂μ :=
    D.singleLift_eq_integral ϑ y.val
  have h_integrable : Integrable (fun g ↦ (y : G D.E (D.signsW j) → ℂ) g • θ g) μ :=
    (D.descentPair ϑ j).integrable_smul_vectorKernelForm (D.fitsParams_descentPair ϑ j) y.val.val
  have h_descent (g : G D.E (D.signsW j)) :
      (D.descentPair ϑ j).normalizedDescent (glue (bases := bases) j ϑ L ζ) g = inner ℂ (θ g) (glue (bases := bases) j ϑ L ζ) :=
    (D.descentPair ϑ j).normalizedDescent_eq_inner_vectorKernelForm (glue (bases := bases) j ϑ L ζ) g
  rw [adjoint_inner_right, h_lift, ← integral_inner h_integrable]
  simp [h_descent, inner_smul_right]

/-- The product of a good form `y` on `W_j`, the series `Ξ_i = firstFactorPairing j ϑ i` and the
pairing `⟨ζ, θ° (g, ·)⟩` (`thetaKernelPairing`) is a rapidly decreasing automorphic function. -/
lemma mul_mul_thetaKernelPairing_mem_rapidAutomorphicForm (bases : D.ShortRowBases) (y : D.GoodForm (D.spaceW j))
    (i : ChoiceIndex j) (ζ : D.SecondFactorClasses → SecondFactorFormValues j) :
    (y : G D.E (D.signsW j) → ℂ) * firstFactorPairing (bases := bases) j ϑ i * thetaKernelPairing j ζ ∈
      (D.spaceW j).RapidAutomorphicForm := by
  -- the pairing is a finite sum of theta kernels
  simp only [funext (thetaKernelPairing_apply j ζ), secondFactorThetaKernel_apply,
    ← Finset.sum_fn, Finset.mul_sum]
  exact (D.spaceW j).RapidAutomorphicForm.toSubmodule.sum_mem fun c _ ↦
    mul_modKernel_mem_rapidAutomorphicForm (hasWeight_upsilonU1_zpow _) (by simp)
      (mul_firstFactorPairing_mem_rapidAutomorphicForm (bases := bases) j ϑ y i) _ _ (1, c.out)

include hL in
/-- Let `y` be a good form on `W_j`, `D.goodLift ϑ j y` its theta lift to `V_j` at the twist `ϑ`,
and `ζ` a tuple of forms on `V°` with one copy `ζ_i` for each choice `i`. The inner product of `ζ`
with the adjoint of the gluing map `glue j ϑ L` at the lift is the sum over `i` of
`M ^ l₁ c #J̄¹ ∫ y (g) Ξ_i (g) ⟨ζ_i, θ° (g, ·)⟩ dg`. Here `M = D.M` is the principal level,
`l₁ = denominatorExponent`, `c` is the scalar `weilScalar` of the lattice of `i` and `J̄¹`
(`congruenceGroup`) the group of matrices modulo `ϖ²` that are `1` modulo `ϖ`, all taken at the
trivial twist `1`. The series `Ξ_i` is `firstFactorPairing j ϑ i`, `thetaKernelPairing` pairs with
the theta kernel `θ°` of `W_j, V°`, and `quotMeasure` integrates over the quotient of `U(W_j)` by
its rational points. -/
lemma inner_adjoint_glue_goodLift_eq_sum_integral (bases : D.ShortRowBases) (y : D.GoodForm (D.spaceW j))
    (ζ : FormTuple j) :
    inner ℂ ζ ((glue (bases := bases) j ϑ L).adjoint (D.goodLift ϑ j y)) =
      ∑ i : ChoiceIndex j, D.M ^ (splittingV j 1).denominatorExponent *
        (glueLattice j 1 L i).weilScalar *
        Nat.card (splittingV j 1).congruenceGroup *
        ∫ g : G D.E (D.signsW j),
          (y : G D.E (D.signsW j) → ℂ) g * firstFactorPairing (bases := bases) j ϑ i g *
            thetaKernelPairing j (fun c : D.SecondFactorClasses ↦ ζ (i, c)) g
              ∂(D.spaceW j).quotMeasure := by
  classical
  -- Write the theta integral of `glue j ϑ L ζ` against `y` as a sum over `i` and `𝗎 ∈ J̄¹` of
  -- translates of `a i * f i`. Translation does not change the integral, so both sides are the
  -- sum of `a i * ∫ f i` over all `i` and all `𝗎`.
  let V := splittingV j 1
  set μ : Measure (G D.E (D.signsW j)) := (D.spaceW j).quotMeasure
  let f (i : ChoiceIndex j) : G D.E (D.signsW j) → ℂ :=
    (y : G D.E (D.signsW j) → ℂ) * firstFactorPairing (bases := bases) j ϑ i * thetaKernelPairing j fun c ↦ ζ (i, c)
  let a (i : ChoiceIndex j) : ℂ := D.M ^ V.denominatorExponent * (glueLattice j 1 L i).weilScalar
  -- the point `(1, 𝗎)` of `U(W_j)` given by the lift of `𝗎 ∈ J̄¹`
  let k (u : V.congruenceGroup) : G D.E (D.signsW j) := (1, (liftMod u.val : Gf D.E D.RowIndex))
  -- The measure is invariant under right translation, so all `𝗎` give the same integral.
  have h_same (i : ChoiceIndex j) (u : V.congruenceGroup) :
      ∫ g, f i (g * k u) ∂μ = ∫ g, f i g ∂μ ∧ Integrable (fun g ↦ f i (g * k u)) μ := by
    obtain ⟨⟨h_cont, h_rat⟩, h_rapid⟩ :=
      mul_mul_thetaKernelPairing_mem_rapidAutomorphicForm (bases := bases) j ϑ y i fun c ↦ ζ (i, c)
    exact (Space.integral_comp_mul_right (V := D.spaceW j) (liftMod u.val) h_rat h_cont).imp_right
      fun ⟨_, h_integrable⟩ ↦ h_integrable (h_rapid.integrable h_cont)
  -- Expand the descent of the glued form; the form `y` is invariant under the points `k u`.
  have h_point (g : G D.E (D.signsW j)) :
      (y : G D.E (D.signsW j) → ℂ) g * conj ((D.descentPair ϑ j).normalizedDescent (glue (bases := bases) j ϑ L ζ) g) =
      ∑ x : ChoiceIndex j × V.congruenceGroup, a x.1 * f x.1 (g * k x.2) := by
    rw [conj_normalizedDescent_glue (bases := bases) j ϑ L hL 1, sum_prod_type (α₂ := V.congruenceGroup)]
    simp only [a, f, k, V, Pi.mul_apply, goodForm_mul_liftMod_congruenceGroup j y, mul_sum,
      mul_assoc, mul_left_comm ((y : G D.E (D.signsW j) → ℂ) g)]
  calc inner ℂ ζ ((glue (bases := bases) j ϑ L).adjoint (D.goodLift ϑ j y))
      = ∫ g, (y : G D.E (D.signsW j) → ℂ) g *
          conj ((D.descentPair ϑ j).normalizedDescent (glue (bases := bases) j ϑ L ζ) g) ∂μ :=
        inner_adjoint_glue_goodLift_eq_integral (bases := bases) j ϑ L y ζ
    _ = ∑ x : ChoiceIndex j × V.congruenceGroup, a x.1 * ∫ g, f x.1 g ∂μ := by
        rw [funext h_point, integral_finsetSum _ fun x _ ↦ (h_same ..).2.const_mul (a x.1)]
        simp only [integral_const_mul, h_same]
    _ = ∑ i : ChoiceIndex j, a i * Nat.card V.congruenceGroup * ∫ g, f i g ∂μ := by
        simp [sum_prod_type (α₂ := V.congruenceGroup), mul_assoc,
          mul_left_comm (Fintype.card _ : ℂ)]
    _ = _ := by simp only [a, f, V, Pi.mul_apply]

end New.Rows

end
