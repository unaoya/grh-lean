module

public import KeyTheorems.ChainVolume.ChainDeterminants.GridTriangleData
public import KeyTheorems.ChainVolume.ChainDeterminants.GridTriangleModuli
public import KeyTheorems.ChainVolume.GridPaths.GridLevelFactors
public import KeyTheorems.Exchange.Squares
public import Foundations.LinearAlgebra.WeightedTriangleChains
public import Representations.DiscreteSeries.YoungDiagram.Grids.CornerCounts
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.ModulusNormPowers
public import KeyTheorems.ChainVolume.ChainDeterminants.GridTriangleRankBounds
public import KeyTheorems.ChainVolume.ChainDeterminants.GridLiftAdjoints

/-!
# The triangle of grid lifts

The first-column adjoint fixes the descents along a row. The exchange identities
give the square laws, and the first-column Rallis formula supplies injectivity.
For the lower grid, the square coefficients have the indicated critical-value ratios.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField DiscreteSeries Fintype MatrixAlgebra NumberFields
  SchurModule ThetaLift UnitaryGroups Weil

@[expose] public section


open Weil

open ThetaLift

open ThetaLift.Exchange

open Exchange

open Rows

open Exchange ThetaLift.Exchange

noncomputable section

namespace MatrixAlgebra.Exchange

open ComplexInnerProductSpace

/-- Transport a common source subspace to each row. The first adjoint pairing
identifies the inverse image of the lift-descent composite with a Gram vector.
Closure of those vectors and triviality of their kernel give the two base
conditions in the triangle. -/
private lemma isTriangle_of_transported_firstAdjoints
    {I V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {F : ℕ → ℕ → Type} [∀ i n : ℕ, NormedAddCommGroup (F i n)]
    [∀ i n : ℕ, InnerProductSpace ℂ (F i n)]
    {m : ℕ} {w : I → ℕ → ℕ} {S : Submodule ℂ V}
    {a : I → ∀ i n : ℕ, F i n →ₗ[ℂ] F i (n + 1)}
    {d : I → ∀ i n : ℕ, F i (n + 1) →ₗ[ℂ] F (i + 1) n}
    (row : ∀ i : ℕ, V ≃ₗᵢ[ℂ] F i 0)
    (h_square : ∀ i n, i + (n + 1) < m → ∃ β : I → ℂ, SquareCommutes w a d i n β)
    (h_first : ∀ i < m, ∀ t : I, ∀ (y : V) (x : F i 1),
      ⟪x, a t i 0 (row i y)⟫ = ⟪d t i 0 x, row (i + 1) y⟫)
    (h_base : ∀ i < m, ∀ t : I, ∀ (y : S) (v : V),
      (∀ x : V, ⟪v, x⟫ = ⟪a t i 0 (row i y), a t i 0 (row i x)⟫) →
      v ∈ S ∧ (v = 0 → y = 0)) :
    IsTriangle m w a d (fun i ↦ (row i).toLinearIsometry.comp S.subtypeₗᵢ) := by
  have h_return (i : ℕ) (hi : i < m) (t : I) (y : S) :
      let v := (row (i + 1)).symm (d t i 0 (a t i 0 (row i y)))
      v ∈ S ∧ (v = 0 → y = 0) := by
    intro v
    apply h_base i hi t y
    intro x
    rw [← (row (i + 1)).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    exact (h_first i hi t x (a t i 0 (row i y))).symm
  refine ⟨h_square, fun i hi t y x ↦ h_first i hi t y x, fun i hi t y ↦ ?_, fun i hi t y hy ↦ ?_⟩
  · exact ⟨⟨_, (h_return i hi t y).1⟩, (row (i + 1)).apply_symm_apply _⟩
  · apply (h_return i hi t y).2
    change (row (i + 1)).symm (d t i 0 (a t i 0 (row i y))) = 0
    rw [show d t i 0 (a t i 0 (row i y)) = 0 from hy, map_zero]

open ComplexConjugate in
/-- Assemble a triangle from the pairings at its first edges and squares.
When moduli are specified, the same square coefficients give the commutation
law and the adjoint pairings give the second square law. -/
private lemma isTriangle_and_hasSquareModuli_of_inner
    {I V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {F : ℕ → ℕ → Type} [∀ i n : ℕ, NormedAddCommGroup (F i n)]
    [∀ i n : ℕ, InnerProductSpace ℂ (F i n)] {B : Type*} [CommMonoid B]
    {m : ℕ} {w : I → ℕ → ℕ} {S : Submodule ℂ V}
    {a : I → ∀ i n : ℕ, F i n →ₗ[ℂ] F i (n + 1)}
    {d : I → ∀ i n : ℕ, F i (n + 1) →ₗ[ℂ] F (i + 1) n}
    (row : ∀ i : ℕ, V ≃ₗᵢ[ℂ] F i 0)
    (h_first : ∀ i < m, ∀ t : I, ∀ (y : V) (x : F i 1),
      ⟪x, a t i 0 (row i y)⟫ = ⟪d t i 0 x, row (i + 1) y⟫)
    (h_base : ∀ i < m, ∀ t : I, ∀ (y : S) (v : V),
      (∀ x : V, ⟪v, x⟫ = ⟪a t i 0 (row i y), a t i 0 (row i x)⟫) →
      v ∈ S ∧ (v = 0 → y = 0))
    {hasModuli : Prop} {M : (I → ℂ) → B → Prop} {L : ℕ → ℕ → B} {A : B}
    (h_one : M 1 1)
    (h_mul : ∀ {c c' f f'}, M c f → M c' f' → M (c * c') (f * f'))
    (h_square : ∀ i n, i + (n + 1) < m → ∃ β : I → ℂ,
      (∀ t y x, w t n * ⟪x, a t (i + 1) n (d t i n y)⟫ =
        conj (β t)⁻¹ * w t (n + 2) * ⟪x, d t i (n + 1) (a t i (n + 1) y)⟫) ∧
      (hasModuli → M β (L (i + 1) (i + 1 + n + 1))))
    (adj : I → ∀ i n : ℕ, F i (n + 1 + 1) → F i (n + 1))
    (h_adj : ∀ i n, i + (n + 1) < m → ∀ t x y,
      ⟪a t i (n + 1) y, x⟫ = ⟪y, adj t i n x⟫)
    (h_adjoint : hasModuli → ∀ i n, i + (n + 1) < m → ∃ κ : I → ℂ, M κ A ∧
      ∀ t x y, ⟪d t i n (adj t i n x), y⟫ = κ t * ⟪d t i (n + 1) x, a t (i + 1) n y⟫) :
    IsTriangle m w a d (fun i ↦ (row i).toLinearIsometry.comp S.subtypeₗᵢ) ∧
      (hasModuli → HasSquareModuli m w M L A a d) := by
  have h_comm (i n : ℕ) (hi : i + (n + 1) < m) :
      ∃ β : I → ℂ, SquareCommutes w a d i n β ∧ (hasModuli → M β (L (i + 1) (i + 1 + n + 1))) := by
    obtain ⟨β, h_inner, h_modulus⟩ := h_square i n hi
    refine ⟨β, fun t y ↦ ext_inner_left ℂ fun x ↦ ?_, h_modulus⟩
    rw [inner_smul_right, inner_smul_right, div_eq_inv_mul, ← map_inv₀]
    exact h_inner t y x
  refine ⟨isTriangle_of_transported_firstAdjoints row
    (fun i n hi ↦ (h_comm i n hi).imp fun _ ↦ And.left) h_first h_base,
    fun h ↦ ⟨h_one, @h_mul, fun i n hi ↦ (h_comm i n hi).imp fun _ hβ ↦ ⟨hβ.2 h, hβ.1⟩, ?_⟩⟩
  intro i n hi
  obtain ⟨κ, hκ, h_pairing⟩ := h_adjoint h i n hi
  exact ⟨κ, hκ, fun t x ↦ ⟨adj t i n x, h_adj i n hi t x, h_pairing t x⟩⟩

end MatrixAlgebra.Exchange

namespace ClassField

/-- The squared norm of a square coefficient determines its stage quotient ratio and twist-norm exponent. -/
lemma CriticalPair.hasAbsUpToNormPower_of_quotient
    {E : Type} [Field E] [CMType E]
    {allowed : Set (FinPlace E)} {pointUpper : ℕ} {weightUpper : ℝ} {level m i n : ℕ}
    (p : CriticalPair E allowed pointUpper weightUpper) (liftCharacter : ℕ → AutChar E)
    (h_char : p.character = liftCharacter (i + n) / liftCharacter i) (h_z : p.z = pointUpper)
    (M : MFoldTwist E level m → Modulus E)
    (h_places : ∀ ϑ, (M ϑ).places = allowed ∪ ϑ.Q)
    (h_allowed : allowed.Finite) (h_disjoint : ∀ ϑ : MFoldTwist E level m,
      Disjoint allowed (ϑ.Q : Set (FinPlace E))) {C : ℝ} {β : MFoldTwist E level m → ℂ}
    (h_norm : ∀ ϑ, ‖β ϑ‖ ^ 2 = C * lValueProd (M ϑ).places
      (p.character * ϑ.toAutChar ^ n)⁻¹ p.z) :
    HasAbsUpToNormPower (fun ϑ ↦ ϑ.normQ) β
      (ThetaLift.quotientRatio liftCharacter allowed pointUpper i (i + n))
      ((pointUpper : ℤ) ^ 2) := by
  rw [funext (ThetaLift.quotientRatio_add_eq_lValueNormRatioProd liftCharacter p h_char h_z)]
  simpa only [h_z] using
    p.hasAbsUpToNormPower_of_norm_sq_eq_lValueProd n M h_places h_allowed h_disjoint h_norm

end ClassField

open MeasureTheory Matrix Complex ComplexConjugate Fintype LinearMap

namespace Exchange
open ThetaLift.Exchange
open ThetaLift.Exchange

/-- `iteratedNextDatum Ψ 0 = Ψ` and `iteratedNextDatum Ψ (n + 1) = nextDatum (iteratedNextDatum Ψ n)`
extend a datum by one block in each index at every step. -/
def iteratedNextDatum {R S B : Type} [CommRing R] [DecidableEq R] [Fintype R]
    [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B]
    (Ψ : Matrix (S ⊕ B) S R → ℂ) :
    ∀ n : ℕ, Matrix (BlockIndex S B (n + 1)) (BlockIndex S B n) R → ℂ :=
  Nat.rec Ψ fun _ ↦ nextDatum

end Exchange

namespace ThetaLift.Exchange

/-- An edge and its opposite admit adjoint finite data, with one real
convolver for the whole family. The original finite data may vary with the
modulus and the parameter. -/
private theorem IsEdgeFamily.exists_adjoint_finiteDatum
    {E N N' I : Type} [Field E] [CMType E] [WeilData E]
    [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N']
    {s : N → ℤˣ} {s' : N' → ℤˣ}
    {l : NumberField.InfinitePlace E → N → ℤ}
    {a : I → ∀ (K : Type) [Fintype K], AutChar E}
    {k' : Bool → GInf E s' → ℂ}
    {Φ Φ' : MvPolynomial (NumberField.InfinitePlace E × N' × N) ℂ}
    (h_edge : IsEdgeFamily a (kernelPair l s) k' false Φ)
    (h_neg : IsEdgeFamily (fun t : I ↦ oppositeChar (a t)) (kernelPair l (-s)) k' true Φ')
    (S : Space E N s) (T : Space E N' s') (M : I → Modulus E)
    (Ψ : ∀ t, Matrix N' N (M t).ResidueRing → ℂ) :
    ∃ Ψ' : ∀ t, Matrix N' N (M t).ResidueRing → ℂ,
      ∀ (t : I) (y : S.Form (typeKernel l s)) (x : T.Form (k' false)),
        inner ℂ x (modLift S T (a t) Φ (Ψ t) (typeKernel l s) (k' false) y) =
          inner ℂ (modTransposedLift S.neg T (oppositeChar (a t)) Φ' (Ψ' t)
            (k' false) (typeKernel l (-s)) x) (ThetaLift.formNegEquiv S l y) := by
  obtain ⟨α, hα⟩ := h_neg.exists_lift_eq_realConv (Φ.map (starRingEnd ℂ))
  exact ⟨fun t ↦ adjointThetaDatum S T (k' true) α (Ψ t),
    fun t ↦ h_edge.inner_modLift_eq_inner_modTransposedLift S T h_neg hα t (Ψ t)⟩

end ThetaLift.Exchange

namespace ThetaLift.Exchange

open AutomorphicForm.Rows Complex ComplexConjugate ComplexInnerProductSpace Finset LinearMap Matrix Modulus
  NumberField Space WeilData

private def formIsometryOfEq
    {E N : Type} [Field E] [CMType E] [Fintype N] [DecidableEq N]
    {s : N → ℤˣ} {S T : Space E N s} (h : S = T) (k : GInf E s → ℂ) :
    S.Form k ≃ₗᵢ[ℂ] T.Form k := by
  subst T
  exact LinearIsometryEquiv.refl ℂ _

private lemma inner_formIsometryOfEq
    {E N : Type} [Field E] [CMType E] [Fintype N] [DecidableEq N]
    {s : N → ℤˣ} {S T : Space E N s} (h : S = T) (e : GInf E s → ℂ) (x y : S.Form e) :
    ⟪formIsometryOfEq h e x, formIsometryOfEq h e y⟫ = ⟪x, y⟫ := by
  subst T
  rfl

private lemma formIsometryOfEq_modTransposedLift
    {E N N' : Type} [Field E] [CMType E] [WeilData E]
    [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N']
    {s : N → ℤˣ} {s' : N' → ℤˣ} {S T : Space E N s} (h : S = T)
    (U : Space E N' s') (a : ∀ (K : Type) [Fintype K], AutChar E)
    {M : Modulus E} (P : MvPolynomial (InfinitePlace E × N' × N) ℂ)
    (Ψ : Matrix N' N M.ResidueRing → ℂ) (e : GInf E s → ℂ) (e' : GInf E s' → ℂ)
    (x : U.Form e') :
    formIsometryOfEq h e (modTransposedLift S U a P Ψ e' e x) =
      modTransposedLift T U a P Ψ e' e x := by
  subst T
  rfl

private lemma formNegEquiv_transport_formRep
    {E N : Type} [Field E] [CMType E] [WeilData E] [Fintype N] [DecidableEq N]
    {s : N → ℤˣ} {S : Space E N s} {T : Space E N (-s)} (h : S.neg = T)
    (l : InfinitePlace E → N → ℤ) (g : Gf E N) (x : S.Form (FormKernel.ofHC l s)) :
    let step := Eq.ndrec (motive := fun U : Space E N (-s) ↦
      S.Form (FormKernel.ofHC l s) ≃ₗᵢ[ℂ] U.Form (FormKernel.ofHC l (-s))) (ThetaLift.formNegEquiv S l) h
    step (S.formRep (FormKernel.ofHC l s) g x) = T.formRep (FormKernel.ofHC l (-s)) g (step x) := by
  subst T
  exact ThetaLift.formNegEquiv_formRep S l g x

private lemma formIsometryOfEq_transport_formNegEquiv
    {E N : Type} [Field E] [CMType E] [WeilData E] [Fintype N] [DecidableEq N]
    {s : N → ℤˣ} {S : Space E N s} {T : Space E N (-s)} (h : S.neg = T)
    (l : InfinitePlace E → N → ℤ) (x : S.Form (FormKernel.ofHC l s)) :
    let step := Eq.ndrec (motive := fun U : Space E N (-s) ↦
      S.Form (FormKernel.ofHC l s) ≃ₗᵢ[ℂ] U.Form (FormKernel.ofHC l (-s))) (ThetaLift.formNegEquiv S l) h
    formIsometryOfEq h.symm (typeKernel l (-s)) (step x) = ThetaLift.formNegEquiv S l x := by
  subst T
  rfl

section Grid

attribute [local implicit_reducible] BlockIndex kernelPair

variable {E A J : Type} [Field E] [CMType E] [WeilData E]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype J] [Nonempty J]
  {r k t m halfGap level : ℕ} (number : A ≃ Fin r) (z : Bool)
  (weight : InfinitePlace E → ℕ) (base levelChar : AutChar E)
  {ω : ∀ w : FinPlace E, MulChar (ResField w) ℂ}

local notation "Twists" => MFoldTwist E level m
local notation "Node" => GridNodeIndex A t z 0
local notation "sgn" => (fun i n ↦ gridSignsAt number k t i z 0 n)
local notation "param" => gridTriangleParameter (k := k) (t := t) (halfGap := halfGap) number z weight
local notation "kernel" => (fun i n ↦ kernelPair (param i n) (sgn i n))
local notation "twist" => gridTriangleTwist z

variable (G : ∀ i n, Space E (GridNodeIndex A t z 0 n) (gridSignsAt number k t i z 0 n))
  (h_opposite : ∀ i, G (i + 1) 0 = (G i 0).neg)
  (corner : Subgroup (Gf E (GridNodeIndex A t z 0 0)))
  (v : J → FinPlace E) (depth : ℕ) [NeZero depth]
  (h_apart : ∀ ϑ : MFoldTwist E level m, IsConjApart (Sum.elim v (Subtype.val : ↥((gridTriangleTwist z ϑ).Q) → FinPlace E)))
  {allowed : Set (FinPlace E)} {weightUpper : ℝ}
  (pairs : Set.Icc 1 m → CriticalPair E allowed t weightUpper)

local notation "FormAt" => GridTriangleForm (k := k) (t := t) (halfGap := halfGap) number z weight G
local notation "levelPlaces" => (fun ϑ : Twists ↦ gridTriangleLevelPlaces z ϑ v (h_apart ϑ))
local notation "modAt" => (fun ϑ : Twists ↦ gridTriangleModulus z ϑ v (h_apart ϑ) depth)
local notation "horizontal" => (fun ϑ : Twists ↦
  gridTriangleLift (k := k) (t := t) (halfGap := halfGap) number z weight G
    base levelChar (Twist.toTameChar (MFoldTwist.toTwist ϑ)) (modAt ϑ))
local notation "glCard" => (fun ϑ : Twists ↦ gridTriangleGLCard (A := A) (t := t) (z := z) (modAt ϑ))
local notation "origin" => gridTriangleBase (k := k) (t := t) (halfGap := halfGap) number z weight G corner
local notation "row" => gridTriangleRowIsometry (k := k) (t := t) (halfGap := halfGap) number z weight G h_opposite
local notation "embed" => gridTriangleEmbed (k := k) (t := t) (halfGap := halfGap) number z weight G h_opposite corner
local notation "rightPoly" => gridTriangleRightPolynomial (k := k) (t := t) (halfGap := halfGap) number z weight
local notation "rightChar" => (fun (ϑ : Twists) i (K : Type) [Fintype K] ↦
  gridLiftChar base levelChar (2 * halfGap) (Twist.toTameChar (MFoldTwist.toTwist ϑ)) (!z) i (card K))
local notation "leftChar" => (fun (ϑ : Twists) i ↦ oppositeChar (rightChar ϑ i))
local notation "rightWeight" => (fun i n τ ↦ gridWeightAt (!z) (card (Node n)) (liftWeightAt (weight τ) halfGap (i + 1)))
local notation "leftWeight" => (fun i n τ ↦ card (Node n) - rightWeight i n τ)
local notation "quotient" => (fun (j : Set.Icc 1 m) (ϑ : Twists) ↦
  CriticalPair.character (pairs j) * MFoldTwist.toAutChar (twist ϑ) ^ Subtype.val j)
local notation "residueChar" => (fun (j : Set.Icc 1 m) (ϑ : Twists) ↦
  (Modulus.charOfTamePart (modAt ϑ) (CriticalPair.tamePart (pairs j) * MFoldTwist.tamePart (twist ϑ) ^ Subtype.val j))⁻¹)

local notation "NormLabel" => (Multiplicative ℤ × (Twists → ℝ))
local notation "isModulus" => (fun (c : Twists → ℂ) (b : NormLabel) ↦
  HasAbsUpToNormPower (fun ϑ : Twists ↦ TameChar.normQ (Twist.toTameChar (MFoldTwist.toTwist ϑ))) c (Prod.snd b) (Multiplicative.toAdd (Prod.fst b)))
local notation "liftChar" => untwistedLiftChar base levelChar (2 * halfGap)
local notation "squareLabel" => (fun i j ↦
  (Multiplicative.ofAdd ((t : ℤ) ^ 2), quotientRatio (levelModulus := level) (m := m) liftChar allowed t i j))
local notation "adjointLabel" => (Multiplicative.ofAdd ((t : ℤ) ^ 2), (1 : Twists → ℝ))

omit [Nonempty A] in
private theorem gridTriangleRowIsometry_formRep (i : ℕ) (g : Gf E (Node 0)) (x : FormAt 0 0) :
    row i ((G 0 0).formRep (kernel 0 0 false) g x) =
      (G i 0).formRep (kernel i 0 false) g (row i x) :=
  LinearIsometryEquiv.alongNat_intertwines
    (gridTriangleRowStep (k := k) (t := t) (halfGap := halfGap) number z weight G h_opposite)
    (fun j ↦ (G j 0).formRep (kernel j 0 false))
    (fun j ↦ formNegEquiv_transport_formRep (h_opposite j).symm (param j 0)) (i := i) (g := g) (x := x)

omit [Nonempty A] in
private theorem gridTriangleRowIsometry_opposite (i : ℕ) (x : FormAt 0 0) :
    formIsometryOfEq (h_opposite i) (typeKernel (param i 0) (-sgn i 0)) (row (i + 1) x) =
      ThetaLift.formNegEquiv (G i 0) (param i 0) (row i x) :=
  formIsometryOfEq_transport_formNegEquiv (h_opposite i).symm (param i 0) (row i x)

private theorem exists_gridTriangle
    (hk : 0 < k) (h_gap : k + t + 1 ≤ halfGap)
    (h_rank : r + 1 = k + m) (h_t : r + 6 ≤ t) (hr : Odd r) (ht : Odd t)
    (h_insert : ∀ n < m, 500 * (card (Node n) + card (Node (n + 1))) ^ 3 ≤ 2 * halfGap - t - 2)
    (h_zero : base.HasWeight (fun τ ↦ -(liftWeightAt (weight τ) halfGap 0 : ℤ)) 1)
    (h_weight : levelChar.HasWeight 0 ω)
    (h_principal : ∀ ϑ : Twists, (modAt ϑ).levelOfSubgroup (n := Node 0) ⊥ ≤ corner)
    (h_standard : corner ≤ stdLevel E (Node 0))
    (h_rallisTame : ∀ i < m, ∀ (ϑ : Twists) w, w ∉ (modAt ϑ).places →
      gridLiftTamePart ω ϑ.tamePart (!z) i w = 1)
    (h_quotWeight : ∀ (j : Set.Icc 1 m) τ, (pairs j).negWeight τ = j.val * (2 * halfGap))
    (h_quotTame : ∀ (j : Set.Icc 1 m) (ϑ : Twists),
      IsTameFor (modAt ϑ) (quotient j ϑ)⁻¹ (fun τ ↦ (pairs j).negWeight τ) (residueChar j ϑ))
    (h_character : ∀ i n (hn : n + 1 ≤ m) (ϑ : Twists)
      (p q K : Type) [Fintype p] [Fintype q] [Fintype K],
      card p + card q = card K → Even (card K) →
      rightChar ϑ (n + i + 1) p * leftChar ϑ i q =
        rankTwist (quotient ⟨n + 1, n.succ_pos, hn⟩ ϑ) K)
    (hasModuli : Prop) (h_lower : hasModuli → z = false) (h_depth : hasModuli → depth = 1)
    (h_chosen : hasModuli → Set.range v = allowed)
    (h_allowed : hasModuli → allowed.Finite)
    (h_quotPoint : hasModuli → ∀ j, (pairs j).z = t)
    (h_quotChar : hasModuli → ∀ j i, (pairs j).character = liftChar (i + j.val) / liftChar i)
    (h_disjoint : hasModuli → ∀ ϑ : Twists, Disjoint allowed (ϑ.Q : Set (FinPlace E))) :
    ∃ d : Twists → ∀ i n, FormAt i (n + 1) →ₗ[ℂ] FormAt (i + 1) n,
      IsTriangle (F := FormAt) (V := origin) m glCard horizontal d embed ∧
        (hasModuli → HasSquareModuli (F := FormAt) (B := NormLabel) m glCard isModulus squareLabel adjointLabel horizontal d) := by
  have node_nonempty (n : ℕ) : Nonempty (Node n) :=
    nonempty_gridNodeIndex_of_nonempty (inferInstance : Nonempty A) t z 0 n
  have right_hasWeight (ϑ : Twists) (j : ℕ) (K : Type) [Fintype K] :
      (rightChar ϑ j K).HasWeight
        (fun τ ↦ gridWeightAt (!z) (card K) (liftWeightAt (weight τ) halfGap (j + 1)))
        (gridLiftTamePart ω ϑ.tamePart (!z) j) := by
    have h_weightIndex (τ : InfinitePlace E) :
        liftWeightAt (weight τ) halfGap (j + 1) =
          liftWeightAt (weight τ) halfGap 0 + (j + 1) * (2 * halfGap) := by
      simp only [liftWeightAt, shiftedWeightAt]
      ring
    simpa only [h_weightIndex] using
      gridLiftChar_hasWeight h_zero h_weight (2 * halfGap) ϑ.toTwist.toTameChar (!z) j (card K)
  let Φ (i n : ℕ) : MvPolynomial (InfinitePlace E × Node (n + 1) × Node n) ℂ :=
    jointHarmonic (leftWeight i n) (leftWeight i (n + 1)) (-param (i + 1) n) (-param i (n + 1))
      (sgn (i + 1) n) (sgn i (n + 1))
  have h_leftParams (i n : ℕ) (h_lt : i + n < m) :
      ParamsCorrespond (leftWeight i n) (leftWeight i (n + 1))
        (-param (i + 1) n) (-param i (n + 1)) (sgn (i + 1) n) (sgn i (n + 1)) := by
    intro τ
    simp only [Pi.neg_apply]
    exact DiscreteSeries.isBlockRule_neg_grid_insert_first (weight := weight τ)
      number z hk h_gap h_rank hr ht h_lt (h_insert n (by omega))
  have h_leftPair (i n : ℕ) (h_lt : i + n < m) :
      IsEdgeFamily (fun ϑ : Twists ↦ leftChar ϑ i) (kernel (i + 1) n) (kernel i (n + 1)) true
        (Φ i n) := by
    have h := isEdgeFamily_of_paramsCorrespond (fun ϑ : Twists ↦ leftChar ϑ i) true
      (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (by simpa only [negIf] using! h_leftParams i n h_lt)
    simpa only [Φ, sub_eq_add_neg, Pi.neg_apply, negIf] using h
  let datum (ϑ : Twists) :=
    _root_.Exchange.iteratedNextDatum (R := (modAt ϑ).ResidueRing) (S := Node 0) (B := Fin (t - z.toNat))
  let descend (ϑ : Twists) (Ψ : Matrix (Node 1) (Node 0) (modAt ϑ).ResidueRing → ℂ)
      (i n : ℕ) : FormAt i (n + 1) →ₗ[ℂ] FormAt (i + 1) n :=
    modTransposedLift (G (i + 1) n) (G i (n + 1)) (leftChar ϑ i) (Φ i n) (datum ϑ Ψ n)
      (kernel i (n + 1) false) (kernel (i + 1) n false)
  let adjoint (ϑ : Twists) (i n : ℕ) : FormAt i (n + 1) → FormAt i n :=
    modLiftAdjoint (G i n) (G i (n + 1)) (rightChar ϑ (n + i)) (rightPoly i n)
      (pointDatum (modAt ϑ).ResidueRing) (kernel i n false) (kernel i (n + 1) false)
  have h_rightEdge (i n : ℕ) (h_lt : i + n < m) :=
    ThetaLift.isEdgeFamily_gridTriangle_right (n := n) (offset := i) number z
      h_zero h_weight (fun ϑ : Twists ↦ ϑ.toTameChar) hk h_gap h_rank hr ht (by omega) (h_insert n (by omega))
  have h_upperIndex (i n : ℕ) : n + 1 + i = n + i + 1 := by omega
  have h_lowerIndex (i n : ℕ) : n + (i + 1) = n + i + 1 := by omega
  have h_rightSquare (i n : ℕ) (hi : i + (n + 1) < m) := by
    have h_upper := h_rightEdge i (n + 1) hi
    have h_lowerEdge := h_rightEdge (i + 1) n (by omega)
    dsimp only at h_upper h_lowerEdge
    rw [h_upperIndex i n] at h_upper
    rw [h_lowerIndex i n] at h_lowerEdge
    exact And.intro h_upper h_lowerEdge
  have h_horizontalAdjoint (i n : ℕ) (h_lt : i + n < m)
      (ϑ : Twists) (x : FormAt i (n + 1)) (y : FormAt i n) :
      ⟪horizontal ϑ i n y, x⟫ = ⟪y, adjoint ϑ i n x⟫ :=
    (h_rightEdge i n h_lt).inner_modLift_adjoint (G i n) (G i (n + 1))
      (M := modAt ϑ) (pointDatum (modAt ϑ).ResidueRing) ϑ x y
  have h_base (i : ℕ) (hi : i < m) (ϑ : Twists) (y : origin) (x : FormAt 0 0)
      (hx : ∀ v' : FormAt 0 0, ⟪x, v'⟫ =
        ⟪horizontal ϑ i 0 (row i y), horizontal ϑ i 0 (row i v')⟫) :
      x ∈ origin ∧ (x = 0 → y = 0) := by
    have h_correspond : ParamsCorrespond
        (rightWeight (0 + i) 0) (rightWeight (0 + i) 1)
        (param i 0) (param i 1) (sgn i 0) (sgn i 1) := fun τ ↦
      DiscreteSeries.isBlockRule_grid_insert_last (weight := weight τ) number z hk h_gap h_rank
        hr ht m.zero_le (by omega) (.inr rfl) (h_insert 0 (by omega))
    have h_card : card A = r := by rw [Fintype.card_congr number, Fintype.card_fin]
    have h_rank' := two_mul_card_gridNodeIndex_zero_lt (I := A) t (by simpa only [h_card] using h_t) z
    have : Nonempty (levelPlaces ϑ).ChosenIndex := by
      change Nonempty J
      infer_instance
    have h_arrow := (h_rightEdge i 0 hi).isArrow_lift (G i 0) (G i 1)
      (pointDatum (modAt ϑ).ResidueRing) ϑ
    have h_unramified (w : FinPlace E) (hw : w ∉ (modAt ϑ).places) :
        gridLiftTamePart ω ϑ.tamePart (!z) (0 + i) w = 1 := by
      simpa only [zero_add] using h_rallisTame i hi ϑ w hw
    have h_rallis := ThetaLift.SiegelWeil.pointDatum_rallis_formula_on_levelSpace
      (R := G 0 0) (S := G i 0) (T := G i 1)
      (modulus := modAt ϑ)
      (a := rightChar ϑ (0 + i) (Node 0)) (b := rightChar ϑ (0 + i) (Node 1))
      (ψ := gridLiftTamePart ω ϑ.tamePart (!z) (0 + i))
      (ψ' := gridLiftTamePart ω ϑ.tamePart (!z) (0 + i))
      h_correspond.isEdge_jointHarmonic h_rank'
      (.inr ((levelPlaces ϑ).nonempty_levelModulus_places depth true))
      h_unramified h_arrow (row i)
      (gridTriangleRowIsometry_formRep (k := k) (t := t) (halfGap := halfGap) number z weight G h_opposite i)
      (h_principal ϑ) h_standard y.val y.prop
    obtain ⟨h_level, h_zeroBase⟩ := h_rallis.1 x hx
    exact ⟨h_level, fun h ↦ Subtype.ext (h_zeroBase h)⟩
  have h_firstData (i : ℕ) (hi : i < m) :
      ∃ q : ∀ ϑ : Twists, Matrix (Node 1) (Node 0) (modAt ϑ).ResidueRing → ℂ,
        ∀ (ϑ : Twists) (y : FormAt 0 0) (x : FormAt i 1),
          ⟪x, horizontal ϑ i 0 (row i y)⟫ = ⟪descend ϑ (q ϑ) i 0 x, row (i + 1) y⟫ := by
    have h_edge : IsEdgeFamily (fun ϑ : Twists ↦ rightChar ϑ (0 + i))
        (kernelPair (param i 0) (sgn i 0)) (kernel i 1) false (rightPoly i 0) :=
      h_rightEdge i 0 hi
    have h_oppositeKernel : kernel (i + 1) 0 = kernelPair (param i 0) (-sgn i 0) := rfl
    have h_oppositeEdge : IsEdgeFamily (fun ϑ : Twists ↦ oppositeChar (rightChar ϑ (0 + i)))
        (kernelPair (param i 0) (-sgn i 0)) (kernel i 1) true (Φ i 0) := by
      rw [← h_oppositeKernel]
      have h_char : (fun ϑ : Twists ↦ oppositeChar (rightChar ϑ (0 + i))) =
          (fun ϑ : Twists ↦ leftChar ϑ i) := by rw [zero_add]
      rw [h_char]
      with_unfolding_all exact h_leftPair i 0 hi
    let point : ∀ ϑ : Twists, Matrix (Node 1) (Node 0) (modAt ϑ).ResidueRing → ℂ :=
      fun ϑ ↦ pointDatum (modAt ϑ).ResidueRing
    obtain ⟨q, h_q⟩ := IsEdgeFamily.exists_adjoint_finiteDatum
      (E := E) (N := Node 0) (N' := Node 1) (I := Twists)
      (s := sgn i 0) (s' := sgn i 1) (l := param i 0) (k' := kernel i 1)
      (a := fun ϑ ↦ rightChar ϑ (0 + i)) (Φ := rightPoly i 0) (Φ' := Φ i 0)
      h_edge h_oppositeEdge (G i 0) (G i 1) modAt point
    refine ⟨q, fun ϑ y x ↦ ?_⟩
    let toOpposite := formIsometryOfEq (h_opposite i) (typeKernel (param i 0) (-sgn i 0))
    have h_descend :
        toOpposite (descend ϑ (q ϑ) i 0 x) =
          modTransposedLift (G i 0).neg (G i 1) (leftChar ϑ i) (Φ i 0) (q ϑ)
            (kernel i 1 false) (typeKernel (param i 0) (-sgn i 0)) x :=
      formIsometryOfEq_modTransposedLift (h_opposite i) (G i 1) (leftChar ϑ i)
        (Φ i 0) (q ϑ) (typeKernel (param i 0) (-sgn i 0)) (kernel i 1 false) x
    have h_row : toOpposite (row (i + 1) y) = ThetaLift.formNegEquiv (G i 0) (param i 0) (row i y) :=
      gridTriangleRowIsometry_opposite (k := k) (t := t) (halfGap := halfGap)
        number z weight G h_opposite i y
    have h_pair := inner_formIsometryOfEq (h_opposite i) (typeKernel (param i 0) (-sgn i 0))
      (descend ϑ (q ϑ) i 0 x) (row (i + 1) y)
    refine Eq.trans ?_ h_pair
    dsimp only [toOpposite] at h_descend h_row
    rw [h_descend, h_row]
    simpa only [gridTriangleLift, Nat.zero_add, Nat.reduceAdd, kernelPair, negIf, point] using!
      h_q ϑ (row i y) x
  choose! q h_first using h_firstData
  let d (ϑ : Twists) (i n : ℕ) := descend ϑ (q i ϑ) i n
  refine ⟨d, MatrixAlgebra.Exchange.isTriangle_and_hasSquareModuli_of_inner
    (F := FormAt) (V := FormAt 0 0) (S := origin) (m := m) (w := glCard)
    (a := horizontal) (d := d) (hasModuli := hasModuli) (M := isModulus) (L := squareLabel)
    (A := adjointLabel) row h_first h_base ⟨1, by simp⟩
    (fun hc hc' ↦ HasAbsUpToNormPower.mul_twistNorm hc hc') ?_
    (fun ϑ i n ↦ adjoint ϑ i (n + 1)) (fun i n hi ϑ ↦ h_horizontalAdjoint i (n + 1) hi ϑ) ?_⟩
  · intro i n hi
    let Ψ₀ := q i
    let dist : Set.Icc 1 m := ⟨n + 1, n.succ_pos, by omega⟩
    let ν := pairs dist
    have h_rankGap := card_add_block_le_two_mul_halfGap (halfGap := halfGap) number (Nat.le_of_add_right_le h_t) (by omega)
    have h_bounds := gridSquare_middle_bounds (k := k) number z i n h_t h_rankGap
    obtain ⟨h_upper, h_lowerEdge⟩ := h_rightSquare i n hi
    obtain ⟨h_rankMid, h_even⟩ := gridSquare_middle_rank (I := A) t z n
    have h_tame := h_quotTame dist
    simp only [h_quotWeight] at h_tame
    have h_laws := exists_inner_modTransposedLift_eq_of_isEdgeFamily
      (E := E) (I := Twists) (a := Node n) (n := Node (n + 1)) (b := Fin (t - z.toNat))
      (M := modAt)
      (kA := kernel (i + 1) n) (kN := kernel i (n + 1))
      (kAB := kernel (i + 1) (n + 1)) (kNB := kernel i (n + 1 + 1))
      (α := fun ϑ ↦ leftChar ϑ i) (liftCharacter := fun ϑ ↦ rightChar ϑ (n + i + 1))
      (Φ₀ := Φ i n) (Φ₁ := Φ i (n + 1))
      (G (i + 1) n) (G i (n + 1)) (G (i + 1) (n + 1)) (G i (n + 1 + 1))
      (h_leftPair i (n + 1) hi) h_upper h_lowerEdge (h_leftPair i n hi.le)
      (by rw [negCount_sumElim]; exact negCount_gridSignsAt_add number k t z i n)
      (t - z.toNat) h_rankMid h_bounds.1
      (μ := fun _ ↦ (((n + 1) * (2 * halfGap) : ℕ) : ℤ)) (fun _ ↦ h_bounds.2) h_tame
      (fun ϑ p q _ _ h_card ↦ by
        rw [inv_inv]
        exact h_character i n (by omega) ϑ p q (Node (n + 1) ⊕ (Node n ⊕ Fin (t - z.toNat)))
          (h_card.trans card_sum.symm) h_even)
    obtain ⟨C, β, h_norm, h_comm⟩ := h_laws
    refine ⟨β, fun ϑ y x ↦ ?_, fun h_mod ↦ ?_⟩
    · simpa only [gridTriangleGLCard, gridTriangleLift, gridTriangleRightPolynomial, map_inv₀,
        h_upperIndex i n, h_lowerIndex i n] using! h_comm ϑ (datum ϑ (Ψ₀ ϑ) n) y x
    · have hz := h_lower h_mod
      have he := h_depth h_mod
      subst z
      subst depth
      let lowMod (ϑ : Twists) := gridTriangleModulus false ϑ v (h_apart ϑ) 1
      have h_places (ϑ : Twists) : (lowMod ϑ).places = allowed ∪ ϑ.Q := by
        rw [Weil.Rows.places_levelModulus, Set.Sum.elim_range]
        change Set.range v ∪ Set.range (Subtype.val : ↥ϑ.Q → FinPlace E) = _
        rw [h_chosen h_mod, Subtype.range_coe]
      refine ν.hasAbsUpToNormPower_of_quotient liftChar (h_quotChar h_mod dist (i + 1))
        (h_quotPoint h_mod dist) lowMod h_places (h_allowed h_mod) (h_disjoint h_mod) (C := C) ?_
      simpa only [ν, h_quotPoint h_mod dist, gridTriangleTwist, Bool.toNat_false, Nat.sub_zero] using h_norm
  · intro h_mod i n hi
    let Ψ₀ := q i
    have hz := h_lower h_mod
    have he := h_depth h_mod
    subst z
    subst depth
    let lowNode := GridNodeIndex A t false 0
    let lowParam := gridTriangleParameter (k := k) (t := t) (halfGap := halfGap) number false weight
    let lowSign (i n : ℕ) := gridSignsAt number k t i false 0 n
    let lowKernel (i n : ℕ) := kernelPair (lowParam i n) (lowSign i n)
    let lowRightChar (ϑ : Twists) (j : ℕ) (K : Type) [Fintype K] :=
      gridLiftChar base levelChar (2 * halfGap) ϑ.toTameChar true j (card K)
    let lowLeftChar (ϑ : Twists) (i : ℕ) := oppositeChar (lowRightChar ϑ i)
    let lowLeftWeight (i n : ℕ) (τ : InfinitePlace E) :=
      (card (lowNode n) : ℤ) - gridWeightAt true (card (lowNode n)) (liftWeightAt (weight τ) halfGap (i + 1))
    let lowPlaces (ϑ : Twists) := gridTriangleLevelPlaces false ϑ v (h_apart ϑ)
    let lowQuotient (j : Set.Icc 1 m) (ϑ : Twists) := (pairs j).character * ϑ.toAutChar ^ j.val
    let lowResidue (j : Set.Icc 1 m) (ϑ : Twists) :=
      (((lowPlaces ϑ).levelModulus 1).charOfTamePart ((pairs j).tamePart * ϑ.tamePart ^ j.val))⁻¹
    let revPoly (j : ℕ) : MvPolynomial (InfinitePlace E × lowNode j × lowNode (j + 1)) ℂ :=
      jointHarmonic (lowLeftWeight i (j + 1)) (lowLeftWeight i j) (-lowParam i (j + 1)) (-lowParam (i + 1) j)
        (lowSign i (j + 1)) (lowSign (i + 1) j)
    have h_reverse (j : ℕ) (hj : i + j < m) :
        IsEdgeFamily (fun ϑ : Twists ↦ lowLeftChar ϑ i) (lowKernel i (j + 1)) (lowKernel (i + 1) j) true
          (revPoly j) := by
      have h := isEdgeFamily_of_paramsCorrespond
        (n := lowNode (j + 1)) (n' := lowNode j)
        (l := lowParam i (j + 1)) (l' := lowParam (i + 1) j)
        (s := lowSign i (j + 1)) (s' := lowSign (i + 1) j)
        (γ := lowLeftWeight i (j + 1)) (γ' := lowLeftWeight i j)
        (ψ := fun ϑ : Twists ↦ (gridLiftTamePart ω ϑ.tamePart true i)⁻¹)
        (fun ϑ : Twists ↦ lowLeftChar ϑ i) true
        (fun ϑ ↦ by
          simpa only [lowLeftChar, lowLeftWeight, sub_eq_add_neg, Pi.neg_apply, Bool.not_false] using
            @ThetaLift.oppositeChar_hasWeight E _ _ _ (lowRightChar ϑ i) (lowNode (j + 1)) _ _ _
              (right_hasWeight ϑ i (lowNode (j + 1))))
        (fun ϑ ↦ by
          simpa only [lowLeftChar, lowLeftWeight, sub_eq_add_neg, Pi.neg_apply, Bool.not_false] using
            @ThetaLift.oppositeChar_hasWeight E _ _ _ (lowRightChar ϑ i) (lowNode j) _ _ _
              (right_hasWeight ϑ i (lowNode j)))
        (by simpa only [negIf] using! (h_leftParams i j hj).symm)
      simpa only [revPoly, sub_eq_add_neg, Pi.neg_apply, negIf] using h
    let dist : Set.Icc 1 m := ⟨n + 1, n.succ_pos, by omega⟩
    let ν := pairs dist
    have h_tame := h_quotTame dist
    have h_primitive (ϑ : Twists) : IsPrimitiveMulChar (lowResidue dist ϑ) :=
      (lowPlaces ϑ).isPrimitiveMulChar_of_isTameFor (h_tame ϑ)
    simp only [h_quotWeight] at h_tame
    have h_rankGap := card_add_block_le_two_mul_halfGap (halfGap := halfGap) number (Nat.le_of_add_right_le h_t) (by omega)
    obtain ⟨h_ranks, h_signs, h_few, h_weights⟩ := gridSquare_outer_bounds (k := k) number false i n h_t h_rankGap
    obtain ⟨h_upperEdge, h_lowerEdge⟩ := h_rightSquare i n hi
    have h_even : Even (card (lowNode n ⊕ lowNode (n + 1 + 1))) := ⟨_, h_ranks.trans (two_mul _)⟩
    have h := exists_adjoint_comm_of_edges (E := E) (level := level) (m := m)
      (a := lowNode n) (b := Fin t) (χ := lowResidue dist)
      (ν := fun ϑ ↦ (lowQuotient dist ϑ)⁻¹) (μ := fun _ ↦ (((n + 1) * (2 * halfGap) : ℕ) : ℤ))
      (kA := lowKernel (i + 1) n) (kN := lowKernel i (n + 1))
      (kAB := lowKernel (i + 1) (n + 1)) (kNB := lowKernel i (n + 1 + 1))
      (α := fun ϑ ↦ lowLeftChar ϑ i) (β := fun ϑ ↦ lowRightChar ϑ (n + i + 1))
      (Φ₀ := revPoly n) (Φ₁ := revPoly (n + 1))
      (G (i + 1) n) (G i (n + 1)) (G (i + 1) (n + 1)) (G i (n + 1 + 1))
      v 1 h_apart
      (h_leftPair i n hi.le) (h_leftPair i (n + 1) hi) (h_reverse (n + 1) hi)
      h_lowerEdge h_upperEdge (h_reverse n hi.le)
      (by
        refine h_signs.trans ?_
        rw [negCount_sumElim, add_comm])
      h_few (fun _ ↦ h_weights) h_tame
      (fun ϑ p q _ _ h_card ↦ by
        rw [inv_inv]
        exact h_character i n (by omega) ϑ p q (lowNode n ⊕ lowNode (n + 1 + 1))
          (h_card.trans card_sum.symm) h_even)
      h_primitive
    obtain ⟨κ, hκ, h_adj⟩ := h
    refine ⟨κ, by simpa only [Fintype.card_fin] using! hκ, fun ϑ x y ↦ ?_⟩
    simpa only [gridTriangleLift, gridTriangleRightPolynomial, h_upperIndex i n, h_lowerIndex i n] using!
      h_adj ϑ (datum ϑ (Ψ₀ ϑ) n) x (adjoint ϑ i (n + 1) x)
        (fun v' ↦ by
          simpa only [gridTriangleLift, gridTriangleRightPolynomial, h_upperIndex i n] using!
            h_horizontalAdjoint i (n + 1) hi ϑ x v') y

/-- The grid lifts and their first-column adjoints form a triangle. The numerical
separation is the hypothesis for inserting a block at either end, and
`r + 6 ≤ t` supplies the rank inequality in the first-column Rallis formula. -/
theorem exists_isTriangle_of_grid
    (hk : 0 < k) (h_gap : k + t + 1 ≤ halfGap)
    (h_rank : r + 1 = k + m) (h_t : r + 6 ≤ t) (hr : Odd r) (ht : Odd t)
    (h_insert : ∀ n < m, 500 * (card (Node n) + card (Node (n + 1))) ^ 3 ≤ 2 * halfGap - t - 2)
    (h_zero : base.HasWeight (fun τ ↦ -(liftWeightAt (weight τ) halfGap 0 : ℤ)) 1)
    (h_weight : levelChar.HasWeight 0 ω)
    (h_principal : ∀ ϑ : Twists, (modAt ϑ).levelOfSubgroup (n := Node 0) ⊥ ≤ corner)
    (h_standard : corner ≤ stdLevel E (Node 0))
    (h_rallisTame : ∀ i < m, ∀ (ϑ : Twists) w, w ∉ (modAt ϑ).places →
      gridLiftTamePart ω ϑ.tamePart (!z) i w = 1)
    (h_quotWeight : ∀ (j : Set.Icc 1 m) τ, (pairs j).negWeight τ = j.val * (2 * halfGap))
    (h_quotTame : ∀ (j : Set.Icc 1 m) (ϑ : Twists),
      IsTameFor (modAt ϑ) (quotient j ϑ)⁻¹ (fun τ ↦ (pairs j).negWeight τ) (residueChar j ϑ))
    (h_character : ∀ i n (hn : n + 1 ≤ m) (ϑ : Twists)
      (p q K : Type) [Fintype p] [Fintype q] [Fintype K],
      card p + card q = card K → Even (card K) →
      rightChar ϑ (n + i + 1) p * leftChar ϑ i q =
        rankTwist (quotient ⟨n + 1, n.succ_pos, hn⟩ ϑ) K) :
    ∃ d : Twists → ∀ i n, FormAt i (n + 1) →ₗ[ℂ] FormAt (i + 1) n,
      IsTriangle (F := FormAt) (V := origin) m glCard horizontal d embed := by
  obtain ⟨d, h, -⟩ := exists_gridTriangle (number := number) (z := z) (weight := weight)
    (base := base) (levelChar := levelChar) (G := G) (h_opposite := h_opposite)
    (corner := corner) (v := v) (depth := depth) (h_apart := h_apart) (pairs := pairs)
    hk h_gap h_rank h_t hr ht h_insert h_zero h_weight
    h_principal h_standard h_rallisTame h_quotWeight h_quotTame h_character False
    False.elim False.elim False.elim False.elim False.elim False.elim False.elim
  exact ⟨d, h⟩

end Grid

section LowerGrid

variable {E A J : Type} [Field E] [CMType E] [WeilData E]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype J] [Nonempty J]
  {r k t m halfGap level : ℕ} (number : A ≃ Fin r)
  (weight : InfinitePlace E → ℕ) (base levelChar : AutChar E)
  {ω : ∀ w : FinPlace E, MulChar (ResField w) ℂ}

local notation "lowerTwists" => MFoldTwist E level m
local notation "lowerNode" => GridNodeIndex A t false 0

variable (G : ∀ i n, Space E (GridNodeIndex A t false 0 n) (gridSignsAt number k t i false 0 n))
  (h_opposite : ∀ i, G (i + 1) 0 = (G i 0).neg)
  (corner : Subgroup (Gf E (GridNodeIndex A t false 0 0)))
  (v : J → FinPlace E)
  (h_apart : ∀ ϑ : MFoldTwist E level m, IsConjApart (Sum.elim v (Subtype.val : ↥ϑ.Q → FinPlace E)))
  {allowed : Set (FinPlace E)} {weightUpper : ℝ}
  (pairs : Set.Icc 1 m → CriticalPair E allowed t weightUpper)

local notation "lowerFormAt" => GridTriangleForm (k := k) (t := t) (halfGap := halfGap) number false weight G
local notation "lowerModulus" => (fun ϑ : lowerTwists ↦ gridTriangleModulus false ϑ v (h_apart ϑ) 1)
local notation "lowerHorizontal" => (fun ϑ : lowerTwists ↦
  gridTriangleLift (k := k) (t := t) (halfGap := halfGap) number false weight G
    base levelChar (Twist.toTameChar (MFoldTwist.toTwist ϑ)) (lowerModulus ϑ))
local notation "lowerGlCard" => (fun ϑ : lowerTwists ↦ gridTriangleGLCard (A := A) (t := t) (z := false) (lowerModulus ϑ))
local notation "lowerOrigin" =>
  gridTriangleBase (k := k) (t := t) (halfGap := halfGap) number false weight G corner
local notation "lowerEmbed" => gridTriangleEmbed (k := k) (t := t) (halfGap := halfGap) number false weight G h_opposite corner
local notation "lowerRightChar" => (fun (ϑ : lowerTwists) i (K : Type) [Fintype K] ↦
  gridLiftChar base levelChar (2 * halfGap) (Twist.toTameChar (MFoldTwist.toTwist ϑ)) true i (card K))
local notation "lowerLeftChar" => (fun (ϑ : lowerTwists) i ↦ oppositeChar (lowerRightChar ϑ i))
local notation "lowerQuotient" => (fun (j : Set.Icc 1 m) (ϑ : lowerTwists) ↦
  CriticalPair.character (pairs j) * MFoldTwist.toAutChar ϑ ^ Subtype.val j)
local notation "lowerResidueChar" => (fun (j : Set.Icc 1 m) (ϑ : lowerTwists) ↦
  (Modulus.charOfTamePart (lowerModulus ϑ) (CriticalPair.tamePart (pairs j) * MFoldTwist.tamePart ϑ ^ Subtype.val j))⁻¹)

local notation "lowerNormLabel" => (Multiplicative ℤ × (lowerTwists → ℝ))
local notation "lowerIsModulus" => (fun (c : lowerTwists → ℂ) (b : lowerNormLabel) ↦
  HasAbsUpToNormPower (fun ϑ : lowerTwists ↦ TameChar.normQ (Twist.toTameChar (MFoldTwist.toTwist ϑ))) c (Prod.snd b) (Multiplicative.toAdd (Prod.fst b)))
local notation "lowerLiftChar" => untwistedLiftChar base levelChar (2 * halfGap)
local notation "lowerSquareLabel" => (fun i j ↦
  (Multiplicative.ofAdd ((t : ℤ) ^ 2), quotientRatio (levelModulus := level) (m := m) lowerLiftChar allowed t i j))
local notation "lowerAdjointLabel" => (Multiplicative.ofAdd ((t : ℤ) ^ 2), (1 : lowerTwists → ℝ))

/-- The lower grid has one descent family satisfying both the triangle laws and
the square moduli. The lowerQuotient pairs determine the commutation moduli, and
squarefree level and tameness give the modulus of the adjoint coefficient. -/
theorem exists_isTriangle_and_hasSquareModuli_of_lowerGrid
    (hk : 0 < k) (h_gap : k + t + 1 ≤ halfGap)
    (h_rank : r + 1 = k + m) (h_t : r + 6 ≤ t) (hr : Odd r) (ht : Odd t)
    (h_insert : ∀ n < m, 500 * (card (lowerNode n) + card (lowerNode (n + 1))) ^ 3 ≤ 2 * halfGap - t - 2)
    (h_zero : base.HasWeight (fun τ ↦ -(liftWeightAt (weight τ) halfGap 0 : ℤ)) 1)
    (h_weight : levelChar.HasWeight 0 ω)
    (h_principal : ∀ ϑ : lowerTwists, (lowerModulus ϑ).levelOfSubgroup (n := lowerNode 0) ⊥ ≤ corner)
    (h_standard : corner ≤ stdLevel E (lowerNode 0))
    (h_rallisTame : ∀ i < m, ∀ (ϑ : lowerTwists) w, w ∉ (lowerModulus ϑ).places →
      gridLiftTamePart ω ϑ.tamePart true i w = 1)
    (h_quotWeight : ∀ (j : Set.Icc 1 m) τ, (pairs j).negWeight τ = j.val * (2 * halfGap))
    (h_quotTame : ∀ (j : Set.Icc 1 m) (ϑ : lowerTwists),
      IsTameFor (lowerModulus ϑ) (lowerQuotient j ϑ)⁻¹ (fun τ ↦ (pairs j).negWeight τ) (lowerResidueChar j ϑ))
    (h_character : ∀ i n (hn : n + 1 ≤ m) (ϑ : lowerTwists)
      (p q K : Type) [Fintype p] [Fintype q] [Fintype K],
      card p + card q = card K → Even (card K) →
      lowerRightChar ϑ (n + i + 1) p * lowerLeftChar ϑ i q =
        rankTwist (lowerQuotient ⟨n + 1, n.succ_pos, hn⟩ ϑ) K)
    (h_chosen : Set.range v = allowed) (h_allowed : allowed.Finite)
    (h_quotPoint : ∀ j, (pairs j).z = t)
    (h_quotChar : ∀ j i, (pairs j).character = lowerLiftChar (i + j.val) / lowerLiftChar i)
    (h_disjoint : ∀ ϑ : lowerTwists, Disjoint allowed (ϑ.Q : Set (FinPlace E))) :
    ∃ d : lowerTwists → ∀ i n, lowerFormAt i (n + 1) →ₗ[ℂ] lowerFormAt (i + 1) n,
      IsTriangle (F := lowerFormAt) (V := lowerOrigin) m lowerGlCard lowerHorizontal d lowerEmbed ∧
        HasSquareModuli (F := lowerFormAt) (B := lowerNormLabel) m lowerGlCard lowerIsModulus lowerSquareLabel lowerAdjointLabel lowerHorizontal d := by
  obtain ⟨d, h_triangle, h_moduli⟩ := exists_gridTriangle (number := number) (z := false) (weight := weight)
    (base := base) (levelChar := levelChar) (G := G) (h_opposite := h_opposite)
    (corner := corner) (v := v) (depth := 1) (h_apart := h_apart) (pairs := pairs)
    hk h_gap h_rank h_t hr ht h_insert h_zero h_weight
    h_principal h_standard h_rallisTame h_quotWeight h_quotTame h_character True
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ h_chosen) (fun _ ↦ h_allowed)
    (fun _ ↦ h_quotPoint) (fun _ ↦ h_quotChar) (fun _ ↦ h_disjoint)
  exact ⟨d, h_triangle, h_moduli trivial⟩

end LowerGrid

end ThetaLift.Exchange

end
