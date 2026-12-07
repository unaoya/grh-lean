module

public import KeyTheorems.ChainVolume.ChainDeterminants.GridTriangleData
public import KeyTheorems.ChainVolume.ChainDeterminants.GridTriangleModuli
public import KeyTheorems.ChainVolume.GridPaths.GridLevelFactors
public import KeyTheorems.Exchange.Squares
public import Foundations.LinearAlgebra.WeightedTriangleChains
public import Representations.DiscreteSeries.YoungDiagram.Grids.CornerCounts
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.ModulusNormPowers

/-!
# Adjoints and square identities for grid lifts

The adjoints of the edge lifts and the inner product identities for their squares.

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

/-- Transfer the pairing around a commuting square to the opposite diagonal.
The descent and ascent are paired after translation on the lower row, which
the lower lift intertwines up to the scalar `η`. -/
private lemma inner_descent_eq_of_reversed_square
    {A B C T : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T]
    {L₀ : C →ₗ[ℂ] T} {L₁ : A →ₗ[ℂ] B} {D₀ : C →ₗ[ℂ] A} {D₁ : T →ₗ[ℂ] B}
    {A₀ : A →ₗ[ℂ] C} {A₁ : B →ₗ[ℂ] T} {R₀ : A → A} {R₁ : B → B}
    {c₀ γ η c₁ : ℂ} {x : T} {x' : C}
    (h_adj : ∀ v, ⟪L₀ v, x⟫ = ⟪v, x'⟫)
    (h_descent : ∀ u, ⟪D₀ x', u⟫ = c₀ * ⟪x', A₀ (R₀ u)⟫)
    (h_ascent : ∀ v, ⟪x, A₁ (R₁ v)⟫ = c₁ * ⟪D₁ x, v⟫)
    (h_comm : ∀ u, ⟪x, L₀ (A₀ u)⟫ = γ * ⟪x, A₁ (L₁ u)⟫)
    (h_shift : ∀ u, L₁ (R₀ u) = η • R₁ (L₁ u)) (y : A) :
    ⟪D₀ x', y⟫ = (c₀ * γ * η * c₁) * ⟪D₁ x, L₁ y⟫ := by
  calc
    ⟪D₀ x', y⟫ = c₀ * ⟪x', A₀ (R₀ y)⟫ := h_descent y
    _ = c₀ * ⟪x, L₀ (A₀ (R₀ y))⟫ := by
      rw [← inner_conj_symm x', ← h_adj, inner_conj_symm]
    _ = c₀ * (γ * ⟪x, A₁ (L₁ (R₀ y))⟫) := by rw [h_comm]
    _ = _ := by rw [h_shift, map_smul, inner_smul_right, h_ascent]; simp only [mul_assoc]

end MatrixAlgebra.Exchange

namespace ClassField

/-- Taking reciprocals reverses the modulus exponent when the other factor is one. -/
private lemma HasAbsUpToNormPower.inv_of_one
    {I : Type} {q : I → ℕ} {c : I → ℂ} {k : ℤ}
    (h : HasAbsUpToNormPower q c 1 k) : HasAbsUpToNormPower q c⁻¹ 1 (-k) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C⁻¹, fun i ↦ ?_⟩
  simp [hC, _root_.zpow_neg]
  rw [mul_comm]

/-- The exponents of the reversed square and of the two adjacent pairs
combine into the square of the increment in rank. -/
private lemma HasAbsUpToNormPower.mul_reversedSquare
    {E : Type} [Field E] [CMType E] {M m : ℕ}
    {c₀ γ η c₁ : MFoldTwist E M m → ℂ} (r t : ℤ) :
    let q : MFoldTwist E M m → ℕ := fun ϑ ↦ ϑ.normQ
    HasAbsUpToNormPower q c₀ 1 (-(r * (r + t))) →
    HasAbsUpToNormPower q γ 1 (-(t * (t + r * 2))) →
    (∀ i, ‖η i‖ = 1) →
    HasAbsUpToNormPower q c₁ 1 ((r + t) * (r + 2 * t)) →
    HasAbsUpToNormPower q (c₀ * γ * η * c₁) 1 (t ^ 2) := by
  intro q h₀ hγ hη h₁
  have hη' : HasAbsUpToNormPower q η 1 0 := ⟨1, by simp [hη]⟩
  have h_exp : -(r * (r + t)) + -(t * (t + r * 2)) + 0 + (r + t) * (r + 2 * t) = t ^ 2 := by
    ring
  simpa only [mul_one, h_exp] using ClassField.HasAbsUpToNormPower.mul_twistNorm
    (ClassField.HasAbsUpToNormPower.mul_twistNorm (ClassField.HasAbsUpToNormPower.mul_twistNorm h₀ hγ) hη') h₁

open Fintype in
/-- The reciprocal of a power of the residue-ring cardinality gives the
negative of that exponent in the norm of the twist modulus. -/
private lemma HasAbsUpToNormPower.of_norm_sq_mul_card_pow_eq_one
    {E T : Type} [Field E] [CMType E] (M : T → Modulus E) (q : T → ℕ) (a : ℕ)
    (h_card : ∀ i, card (M i).ResidueRing = a * q i) {c : T → ℂ} {k : ℕ}
    (h_norm : ∀ i, ‖c i‖ ^ 2 * card (M i).ResidueRing ^ k = 1) :
    HasAbsUpToNormPower q c 1 (-(k : ℤ)) := by
  refine HasAbsUpToNormPower.of_norm_sq_eq_mul_card_zpow M q a h_card 1 (-(k : ℤ)) fun i ↦ ?_
  rw [one_mul, _root_.zpow_neg, _root_.zpow_natCast]
  exact eq_inv_of_mul_eq_one_left (h_norm i)

open Fintype in
/-- The Fourier coefficient of the reversed square contributes the negative
of the matrix Gauss exponent. An exchange coefficient with constant squared
norm changes only the constant in the norm formula. -/
private lemma HasAbsUpToNormPower.squareLawFourierFactor_mul_div
    {E N T : Type} [Field E] [CMType E] [WeilData E]
    [Fintype N] [DecidableEq N] [Fintype T] [DecidableEq T] {level m : ℕ}
    (M : MFoldTwist E level m → Modulus E)
    (χ : ∀ ϑ, MulChar (M ϑ).ResidueRing ℂ)
    (h_primitive : ∀ ϑ, IsPrimitiveMulChar (χ ϑ))
    {a : ℕ} (h_card : ∀ ϑ, card (M ϑ).ResidueRing = a * ϑ.normQ)
    {c : MFoldTwist E level m → ℂ} {C : ℝ} (κ : ℂ) (h_norm : ∀ ϑ, ‖c ϑ‖ ^ 2 = C) :
    HasAbsUpToNormPower (fun ϑ ↦ ϑ.normQ)
      ((fun ϑ ↦ squareLawFourierFactor N T (M ϑ).primAddChar (χ ϑ)) * fun ϑ ↦ κ / c ϑ)
      1 (-((card T * (card T + card N * 2) : ℕ) : ℤ)) := by
  have h_gauss := HasAbsUpToNormPower.of_norm_sq_mul_card_pow_eq_one M _ _ h_card
    (fun ϑ ↦ (SquareLaw.squareLawFourierFactor_spec N T
      (M ϑ).isPrimitive_primAddChar (h_primitive ϑ)).1)
  have h_exchange : HasAbsUpToNormPower (fun ϑ ↦ ϑ.normQ) (fun ϑ ↦ κ / c ϑ) 1 0 :=
    ⟨‖κ‖ ^ 2 / C, by simp [h_norm, div_pow]⟩
  simpa only [mul_one, add_zero] using HasAbsUpToNormPower.mul_twistNorm h_gauss h_exchange

end ClassField

namespace Representation

/-- An intertwiner with a scalar factor at two group elements has the same factor
when the inverse actions are moved to opposite sides. -/
private lemma map_inv_apply_eq_smul_of_apply_map
    {G H V W : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ H W}
    {g : G} {h : H} {L : V →ₗ[ℂ] W} {c : ℂ}
    (h_apply : ∀ x, σ h (L x) = c • L (ρ g x)) (y : V) :
    L (ρ g⁻¹ y) = c • σ h⁻¹ (L y) := by
  apply (σ.apply_bijective h).injective
  rw [h_apply, map_smul, Representation.self_inv_apply, Representation.self_inv_apply]

end Representation

open MeasureTheory Matrix Complex ComplexConjugate Fintype LinearMap

namespace ThetaLift.Exchange

/-- `modLiftAdjoint S T a P Ψ e e' x = conjForm (modTransposedLift … (conjForm x))`
transposes the theta lift on the conjugate types `star e'` and `star e`. -/
def modLiftAdjoint {E N N' : Type} [Field E] [CMType E] [WeilData E]
    [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N']
    {s : N → ℤˣ} {s' : N' → ℤˣ} (S : Space E N s) (T : Space E N' s')
    (a : ∀ (K : Type) [Fintype K], AutChar E) {M : Modulus E}
    (P : MvPolynomial (NumberField.InfinitePlace E × N' × N) ℂ)
    (Ψ : Matrix N' N M.ResidueRing → ℂ) (e : GInf E s → ℂ) (e' : GInf E s' → ℂ)
    (x : T.Form e') : S.Form e :=
  conjForm (star_star e).symm
    (modTransposedLift S T a P Ψ (star e') (star e) (conjForm rfl x))

/-- Along an edge, `⟪Θ y, x⟫ = ⟪y, conjForm (Θᵗ (conjForm x))⟫`, where `Θᵗ` is the
transposed lift between the conjugate types. -/
lemma IsEdgeFamily.inner_modLift_adjoint
    {E N N' I : Type} [Field E] [CMType E] [WeilData E]
    [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N']
    {s : N → ℤˣ} {s' : N' → ℤˣ}
    {a : I → ∀ (K : Type) [Fintype K], AutChar E}
    {k : Bool → GInf E s → ℂ} {k' : Bool → GInf E s' → ℂ}
    {d : Bool} {P : MvPolynomial (NumberField.InfinitePlace E × N' × N) ℂ}
    (h : IsEdgeFamily a k k' d P) (S : Space E N s) (T : Space E N' s')
    {M : Modulus E} (Ψ : Matrix N' N M.ResidueRing → ℂ) (i : I)
    (x : T.Form (k' d)) (y : S.Form (k d)) :
    inner ℂ (modLift S T (a i) P Ψ (k d) (k' d) y) x =
      inner ℂ y (modLiftAdjoint S T (a i) P Ψ (k d) (k' d) x) := by
  have h_edge := h.isPairEdge
  exact (h_edge.isArrow_lift S T Ψ i).inner_formLift_adjoint
    (h_edge.isArrow_swap_star S T Ψ i) rfl (star_star (k d)).symm x y

/-- The two weighted inner products satisfy `left t = (conj (β t))⁻¹ * right t`,
with `‖β t‖ ^ 2 = C' * lValueProd (M t).places (ν t) gap` for a common real constant `C'`.
The four edge families give the square law. The far edge uses `nextDatum` of the near datum. -/
theorem exists_inner_modTransposedLift_eq_of_isEdgeFamily
    {E a n b I : Type} [Field E] [CMType E] [WeilData E]
    [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b]
    {sA : a → ℤˣ} {sN : n → ℤˣ} {sAB : a ⊕ b → ℤˣ} {sNB : n ⊕ b → ℤˣ}
    (A : Space E a sA) (N : Space E n sN) (AB : Space E (a ⊕ b) sAB)
    (NB : Space E (n ⊕ b) sNB)
    {kA : Bool → GInf E sA → ℂ} {kN : Bool → GInf E sN → ℂ}
    {kAB : Bool → GInf E sAB → ℂ} {kNB : Bool → GInf E sNB → ℂ}
    {M : I → Modulus E} {ν : I → AutChar E} {χ : ∀ i, MulChar (M i).ResidueRing ℂ}
    {α liftCharacter : I → ∀ (m : Type) [Fintype m], AutChar E}
    {Φ₀ : MvPolynomial (NumberField.InfinitePlace E × n × a) ℂ}
    {Φ₁ : MvPolynomial (NumberField.InfinitePlace E × (n ⊕ b) × (a ⊕ b)) ℂ}
    {P₀ : MvPolynomial (NumberField.InfinitePlace E × (a ⊕ b) × a) ℂ}
    {P₁ : MvPolynomial (NumberField.InfinitePlace E × (n ⊕ b) × n) ℂ}
    (h_leftTop : IsEdgeFamily α kAB kNB true Φ₁)
    (h_liftTop : IsEdgeFamily liftCharacter kN kNB false P₁)
    (h_liftBottom : IsEdgeFamily liftCharacter kA kAB false P₀)
    (h_leftBottom : IsEdgeFamily α kA kN true Φ₀)
    (h_signs : negCount (sN ⊕ᵥ sAB) = negCount sNB + negCount sA) (gap : ℕ)
    (h_rank : card (n ⊕ b) = card a + 2 * gap)
    (h_few_neg : 2 * negCount (sN ⊕ᵥ sAB) + 2 ≤ card (n ⊕ (a ⊕ b)))
    {μ : NumberField.InfinitePlace E → ℤ}
    (hμ : ∀ τ, card (n ⊕ (a ⊕ b)) ≤ 2 * μ τ + 2 * negCount (sN ⊕ᵥ sAB))
    (h_tame : ∀ i, IsTameFor (M i) (ν i) μ (χ i))
    (h_chars : ∀ (i : I) {p q : Type} [Fintype p] [Fintype q],
      card p + card q = card n + card (a ⊕ b) → liftCharacter i p * α i q = rankTwist (ν i)⁻¹ (n ⊕ (a ⊕ b))) :
    ∃ (C' : ℝ) (β : I → ℂ),
      (∀ i, ‖β i‖ ^ 2 = C' * lValueProd (M i).places (ν i) gap) ∧
      ∀ (i : I) (Ψ : Matrix n a (M i).ResidueRing → ℂ) (y : N.Form (kN false)) (x : AB.Form (kAB false)),
        card (GL a (M i).ResidueRing) * inner ℂ x
          (modLift A AB (liftCharacter i) P₀ (pointDatum (M i).ResidueRing) (kA false) (kAB false)
            (modTransposedLift A N (α i) Φ₀ Ψ (kN false) (kA false) y)) =
        (conj (β i))⁻¹ * card (GL (n ⊕ b) (M i).ResidueRing) * inner ℂ x
          (modTransposedLift AB NB (α i) Φ₁ (nextDatum Ψ) (kNB false) (kAB false)
            (modLift N NB (liftCharacter i) P₁ (pointDatum (M i).ResidueRing) (kN false) (kNB false) y)) := by
  obtain ⟨C, κ, h_square⟩ := _root_.Exchange.one_square_identity_of_isEdgeFamily A NB N AB
    h_leftTop h_liftTop h_liftBottom h_leftBottom swapFirstTwo h_signs gap h_rank h_few_neg hμ h_tame h_chars
  choose c _ hc h_law using h_square
  refine ⟨C / ‖κ‖ ^ 2, fun i ↦ conj (c i / κ), ?_, ?_⟩
  · intro i
    rw [RCLike.norm_conj, norm_div, div_pow, hc i, div_mul_eq_mul_div]
  · intro i Ψ y x
    rw [conj_conj, inv_div, modTransposedLift_eq_sum A N (α i) Φ₀ Ψ,
      modTransposedLift_eq_sum AB NB (α i) Φ₁ (nextDatum Ψ)]
    simpa [map_sum, map_smul, inner_sum, inner_smul_right, LinearMap.comp_apply, innerₛₗ_apply_apply] using!
      (h_law i y (innerₛₗ ℂ x)).sum_eq_nextDatum Ψ

/-- For a square with reversed edges, the four edge families give the
point-data comparison. Fourier transformation then multiplies the
coefficient by the matrix Gauss factor. -/
private theorem exists_inner_modTransposedLift_fourier_eq_of_isEdgeFamily
    {E a b I : Type} [Field E] [CMType E] [WeilData E]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {sA : a → ℤˣ} {sN sAB : a ⊕ b → ℤˣ} {sNB : (a ⊕ b) ⊕ b → ℤˣ}
    (A : Space E a sA) (N : Space E (a ⊕ b) sN) (AB : Space E (a ⊕ b) sAB)
    (NB : Space E ((a ⊕ b) ⊕ b) sNB)
    {kA : Bool → GInf E sA → ℂ} {kN : Bool → GInf E sN → ℂ}
    {kAB : Bool → GInf E sAB → ℂ} {kNB : Bool → GInf E sNB → ℂ}
    {M : I → Modulus E} {ν : I → AutChar E} {χ : ∀ i, MulChar (M i).ResidueRing ℂ}
    {α β : I → ∀ (m : Type) [Fintype m], AutChar E}
    {Φ₀ : MvPolynomial (NumberField.InfinitePlace E × a × (a ⊕ b)) ℂ}
    {Φ₁ : MvPolynomial (NumberField.InfinitePlace E × (a ⊕ b) × ((a ⊕ b) ⊕ b)) ℂ}
    {P₀ : MvPolynomial (NumberField.InfinitePlace E × (a ⊕ b) × a) ℂ}
    {P₁ : MvPolynomial (NumberField.InfinitePlace E × ((a ⊕ b) ⊕ b) × (a ⊕ b)) ℂ}
    (h_revTop : IsEdgeFamily α kNB kAB true Φ₁)
    (h_liftBottom : IsEdgeFamily β kA kAB false P₀)
    (h_liftTop : IsEdgeFamily β kN kNB false P₁)
    (h_revBottom : IsEdgeFamily α kN kA true Φ₀)
    (h_signs : negCount (sA ⊕ᵥ sNB) = negCount sAB + negCount sN)
    (h_few_neg : 2 * negCount (sA ⊕ᵥ sNB) + 2 ≤ card (a ⊕ ((a ⊕ b) ⊕ b)))
    {μ : NumberField.InfinitePlace E → ℤ}
    (hμ : ∀ τ, card (a ⊕ ((a ⊕ b) ⊕ b)) ≤ 2 * μ τ + 2 * negCount (sA ⊕ᵥ sNB))
    (h_tame : ∀ i, IsTameFor (M i) (ν i) μ (χ i))
    (h_chars : ∀ (i : I) {p q : Type} [Fintype p] [Fintype q],
      card p + card q = card a + card ((a ⊕ b) ⊕ b) → β i p * α i q = rankTwist (ν i)⁻¹ (a ⊕ ((a ⊕ b) ⊕ b)))
    (h_primitive : ∀ i, IsPrimitiveMulChar (χ i)) :
    ∃ (C : ℝ) (κ : ℂ), ∀ i : I, ∃ c : ℂ,
      ‖c‖ ^ 2 = C ∧
      ∀ (Ψ : Matrix (a ⊕ b) a (M i).ResidueRing → ℂ) (y : A.Form (kA false)) (x : NB.Form (kNB false)),
        inner ℂ x (modLift N NB (β i) P₁ (pointDatum (M i).ResidueRing) (kN false) (kNB false)
          (modTransposedLift N A (α i) Φ₀ (matrixFourier (M i).primAddChar (star Ψ)) (kA false) (kN false) y)) =
        squareLawFourierFactor a b (M i).primAddChar (χ i) * (κ / c) * inner ℂ x
          (modTransposedLift NB AB (α i) Φ₁ (matrixFourier (M i).primAddChar (star (nextDatum Ψ))) (kAB false) (kNB false)
            (modLift A AB (β i) P₀ (pointDatum (M i).ResidueRing) (kA false) (kAB false) y)) := by
  obtain ⟨C, κ, h_square⟩ := _root_.Exchange.one_square_identity_of_isEdgeFamily N AB A NB
    h_revTop h_liftBottom h_liftTop h_revBottom swapFirstTwo h_signs 0 rfl h_few_neg hμ h_tame h_chars
  refine ⟨C, κ, fun i ↦ ?_⟩
  obtain ⟨c, _, hc, h_law⟩ := h_square i
  have h_empty : lValueProd (M i).places (ν i) 0 = 1 := by simp [lValueProd]
  refine ⟨c, by simpa only [h_empty, mul_one] using hc, fun Ψ y x ↦ ?_⟩
  rw [modTransposedLift_eq_sum N A (α i) Φ₀ (matrixFourier (M i).primAddChar (star Ψ)),
      modTransposedLift_eq_sum NB AB (α i) Φ₁ (matrixFourier (M i).primAddChar (star (nextDatum Ψ)))]
  simpa [map_sum, map_smul, inner_sum, inner_smul_right, LinearMap.comp_apply, innerₛₗ_apply_apply] using!
    (SquareLaw.squareLawFourierFactor_spec a b (M i).isPrimitive_primAddChar (h_primitive i)).2 Ψ
      (h_law y (innerₛₗ ℂ x))

open Space ComplexInnerProductSpace in
/-- Right translation transfers the conjugate of the first form to the given
function in the Petersson pairing. Conjugating the resulting pairing gives
the scalar for the transposed lift. -/
private lemma inner_eq_of_conj_translate_and_petersson
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} {S : Space E n s} {e : GInf E s → ℂ}
    {f y : S.Form e} {u : Gf E n} {L : UnitaryGroups.G E s → ℂ} {c κ v : ℂ}
    (h_conj : ∀ g, conj (f.val g) = c * L (g * (1, u)))
    (h_trade : S.petersson (S.formRep e u⁻¹ y).val (star L) = κ * v) :
    ⟪f, y⟫ = c * conj κ * conj v := by
  let y' := S.formRep e u⁻¹ y
  calc
    ⟪f, y⟫ = ⟪S.formRep e u⁻¹ f, y'⟫ := (inner_formRep u⁻¹ f y).symm
    _ = c * S.petersson (star L) y'.val := by
      simp [inner_eq_petersson, petersson, formRep_apply, h_conj, mul_assoc, integral_const_mul,
        Prod.mk_one_one]
    _ = _ := by rw [← conj_petersson, h_trade, map_mul, mul_assoc]

open Space ComplexInnerProductSpace in
/-- Replace a conjugated function in the second Petersson argument by a scalar
multiple of a form. -/
private lemma inner_eq_inv_mul_of_conj_and_petersson
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} {S : Space E n s} {e : GInf E s → ℂ}
    {x A : S.Form e} {L : UnitaryGroups.G E s → ℂ} {c v : ℂ}
    (hc : c ≠ 0) (h_conj : ∀ g, conj (L g) = c * A.val g)
    (h_trade : S.petersson x.val (star L) = v) :
    ⟪x, A⟫ = c⁻¹ * v := by
  rw [eq_inv_mul_iff_mul_eq₀ hc]
  calc
    c * ⟪x, A⟫ = S.petersson x.val (star L) := by
      simp [inner_eq_petersson, petersson, h_conj, mul_left_comm _ c, integral_const_mul]
    _ = v := h_trade

open NumberField in
/-- Exchanging the two spaces conjugates the kernel and Fourier-transforms its
finite datum. For a level formed from a fixed family of places and the places
of a twist, the swap factor is nonzero and its squared norm has exponent
minus the product of the two ranks in the twist norm. -/
private lemma kernelSwapFactor_spec_of_twistPlaces
    {E I n m : Type} [Field E] [CMType E] [WeilData E] [Fintype I]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {s : n → ℤˣ} {t : m → ℤˣ} {level k : ℕ}
    (w : I → FinPlace E) (e : ℕ)
    (apart : ∀ v : MFoldTwist E level k,
      IsConjApart (Sum.elim w (Subtype.val : ↥v.Q → FinPlace E)))
    (S : Space E n s) (T : Space E m t) (a b : MFoldTwist E level k → AutChar E) :
    let M (v : MFoldTwist E level k) :=
      (LevelPlaces.ofFamilyAndFinset w v.Q (apart v)).levelModulus e
    let c (v : MFoldTwist E level k) := kernelSwapFactor (M v) S T (a v) (b v)
    ClassField.HasAbsUpToNormPower (fun v ↦ v.normQ) c 1 (-((card n * card m : ℕ) : ℤ)) ∧
      (∀ v, c v ≠ 0) ∧
      ∀ (v : MFoldTwist E level k) (Ψ : Matrix m n (M v).ResidueRing → ℂ)
        (Φ : MvPolynomial (InfinitePlace E × m × n) ℂ)
        (g : UnitaryGroups.G E s) (h : UnitaryGroups.G E t),
        conj (modKernel S T (a v) (b v) (M v) Ψ Φ g h) =
          c v * modKernel T S (b v) (a v) (M v)
            (matrixFourier (M v).primAddChar (star Ψ)) (flipPoly s t (Φ.map conj)) h
            (g * (1, (M v).flipScalar n)) := by
  intro M c
  have h (v : MFoldTwist E level k) := kernelSwapFactor_spec (M v) S T (a v) (b v)
  exact ⟨ClassField.HasAbsUpToNormPower.of_norm_sq_mul_card_pow_eq_one M (fun v ↦ v.normQ) _
      (fun v ↦ LevelPlaces.card_levelModulus_ofFamilyAndFinset w v.Q (apart v) e) (fun v ↦ (h v).1),
    fun v hv ↦ left_ne_zero_of_mul_eq_one (h v).1 (by change ‖c v‖ ^ 2 = 0; simp [hv]),
    fun v Ψ Φ g h' ↦ (h v).2 Ψ Φ g h'⟩

open NumberField ComplexInnerProductSpace in
/-- The finite Fourier transform and right translation identify the transposed lift
along an edge with the adjoint of the transposed lift along its reverse, up to
a scalar. Its norm exponent is minus the product of the ranks. -/
private lemma exists_inner_modTransposedLift_eq_of_reversed_edges
    {E I n m : Type} [Field E] [CMType E] [WeilData E] [Fintype I]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {s : n → ℤˣ} {t : m → ℤˣ} {level k : ℕ}
    (w : I → FinPlace E) (e : ℕ)
    (apart : ∀ v : MFoldTwist E level k,
      IsConjApart (Sum.elim w (Subtype.val : ↥v.Q → FinPlace E)))
    (S : Space E n s) (T : Space E m t)
    {a : MFoldTwist E level k → ∀ (q : Type) [Fintype q], AutChar E}
    {kS : Bool → GInf E s → ℂ} {kT : Bool → GInf E t → ℂ}
    {Φ : MvPolynomial (InfinitePlace E × m × n) ℂ}
    {Φ' : MvPolynomial (InfinitePlace E × n × m) ℂ}
    (hΦ : IsEdgeFamily a kS kT true Φ) (hΦ' : IsEdgeFamily a kT kS true Φ') :
    let M (v : MFoldTwist E level k) :=
      (LevelPlaces.ofFamilyAndFinset w v.Q (apart v)).levelModulus e
    ∃ c : MFoldTwist E level k → ℂ,
      HasAbsUpToNormPower (fun v ↦ v.normQ) c 1 (-((card n * card m : ℕ) : ℤ)) ∧
      ∀ (v : MFoldTwist E level k) (Ψ : Matrix m n (M v).ResidueRing → ℂ)
        (x : T.Form (kT false)) (y : S.Form (kS false)),
        ⟪modTransposedLift S T (a v) Φ Ψ (kT false) (kS false) x, y⟫ =
          c v * ⟪x, modTransposedLift T S (a v) Φ'
            (matrixFourier (M v).primAddChar (star Ψ)) (kS false) (kT false)
            (S.formRep (kS false) ((M v).flipScalar n)⁻¹ y)⟫ := by
  intro M
  let turn (v : MFoldTwist E level k) := kernelSwapFactor (M v) S T (a v n) (a v m)
  obtain ⟨h_turn_modulus, -, h_turn⟩ :=
    kernelSwapFactor_spec_of_twistPlaces w e apart S T (fun v ↦ a v n) (fun v ↦ a v m)
  let Q := flipPoly s t (Φ.map conj)
  obtain ⟨α, hα⟩ := hΦ'.exists_lift_eq_realConv Q
  let κ := star (realConvPeterssonFactor (kS true) α)
  have hκ := hΦ'.petersson_lift_eq_mul_inner_modTransposedLift_of_realConv Q hα
  have h_constant : HasAbsUpToNormPower (fun v : MFoldTwist E level k ↦ v.normQ)
      (fun _ ↦ conj κ) 1 0 := ⟨‖conj κ‖ ^ 2, by simp⟩
  refine ⟨turn * fun _ ↦ conj κ, ?_, fun v Ψ x y ↦ ?_⟩
  · simpa only [mul_one, add_zero] using HasAbsUpToNormPower.mul_twistNorm h_turn_modulus h_constant
  let u := (M v).flipScalar n
  let Ψ' := matrixFourier (M v).primAddChar (star Ψ)
  let y' := S.formRep (kS false) u⁻¹ y
  let L : UnitaryGroups.G E s → ℂ := Space.lift (pairThetaKer T S (a v m) (a v n))
    (modDatum T S (M v) Ψ' (Fock.polyVector _ Q)) (star x.val)
  have h_conj (g : UnitaryGroups.G E s) :
      conj ((modTransposedLift S T (a v) Φ Ψ (kT false) (kS false) x).val g) =
        turn v * L (g * (1, u)) := by
    refine (congrArg conj (hΦ.modTransposedLift_apply S T v Ψ x g)).trans ?_
    simp [L, Q, u, Ψ', turn, lift_modDatum_apply, ← integral_conj]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
    exact (congrArg (fun z ↦ z * conj (x.val h)) (h_turn v Ψ Φ g h)).trans (mul_assoc ..)
  have h_trade : S.petersson y'.val (star L) =
      κ * ⟪modTransposedLift T S (a v) Φ' Ψ' (kS false) (kT false) y', x⟫ :=
    hκ v T S (M v) Ψ' x y'
  simpa only [Pi.mul_apply, inner_conj_symm] using
    inner_eq_of_conj_translate_and_petersson h_conj h_trade

open NumberField ComplexInnerProductSpace in
/-- In the reverse direction, the Fourier-transformed lift after right translation
has Petersson pairing equal to a scalar times the original transposed pairing.
The norm exponent of the scalar is the product of the two ranks. -/
private lemma exists_inner_modReversedLift_eq_of_reversed_edges
    {E I n m : Type} [Field E] [CMType E] [WeilData E] [Fintype I]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {s : n → ℤˣ} {t : m → ℤˣ} {level k : ℕ}
    (w : I → FinPlace E) (e : ℕ)
    (apart : ∀ v : MFoldTwist E level k,
      IsConjApart (Sum.elim w (Subtype.val : ↥v.Q → FinPlace E)))
    (S : Space E n s) (T : Space E m t)
    {a : MFoldTwist E level k → ∀ (q : Type) [Fintype q], AutChar E}
    {kS : Bool → GInf E s → ℂ} {kT : Bool → GInf E t → ℂ}
    {Φ : MvPolynomial (InfinitePlace E × m × n) ℂ}
    {Φ' : MvPolynomial (InfinitePlace E × n × m) ℂ}
    (hΦ : IsEdgeFamily a kS kT true Φ) (hΦ' : IsEdgeFamily a kT kS true Φ') :
    let M (v : MFoldTwist E level k) :=
      (LevelPlaces.ofFamilyAndFinset w v.Q (apart v)).levelModulus e
    ∃ c : MFoldTwist E level k → ℂ,
      HasAbsUpToNormPower (fun v ↦ v.normQ) c 1 ((card n * card m : ℕ) : ℤ) ∧
      ∀ (v : MFoldTwist E level k) (Ψ : Matrix m n (M v).ResidueRing → ℂ)
        (x : T.Form (kT false)) (y : S.Form (kS false)),
        ⟪x, modTransposedLift T S (a v) Φ' (matrixFourier (M v).primAddChar (star Ψ))
          (kS false) (kT false) (S.formRep (kS false) ((M v).flipScalar n)⁻¹ y)⟫ =
          c v * ⟪modTransposedLift S T (a v) Φ Ψ (kT false) (kS false) x, y⟫ := by
  intro M
  let Q := flipPoly t s (Φ'.map conj)
  have hQ : flipPoly s t (MvPolynomial.map conj Q) = Φ' :=
    AdmissibleData.flipPoly_map_conj_involutive s t Φ'
  let turn (v : MFoldTwist E level k) := kernelSwapFactor (M v) S T (a v n) (a v m)
  obtain ⟨h_turn_modulus, h_turn_ne, h_turn⟩ :=
    kernelSwapFactor_spec_of_twistPlaces w e apart S T (fun v ↦ a v n) (fun v ↦ a v m)
  obtain ⟨α, hα⟩ := hΦ.exists_lift_eq_realConv Q
  let κ := star (realConvPeterssonFactor (kT true) α)
  have hκ := hΦ.petersson_lift_eq_mul_inner_modTransposedLift_of_realConv Q hα
  have h_inverse := HasAbsUpToNormPower.inv_of_one h_turn_modulus
  have h_constant : HasAbsUpToNormPower (fun v : MFoldTwist E level k ↦ v.normQ)
      (fun _ ↦ κ) 1 0 := ⟨‖κ‖ ^ 2, by simp⟩
  refine ⟨turn⁻¹ * fun _ ↦ κ, ?_, fun v Ψ x y ↦ ?_⟩
  · simpa only [mul_one, add_zero, neg_neg] using
      HasAbsUpToNormPower.mul_twistNorm h_inverse h_constant
  let u := (M v).flipScalar n
  let Ψ' := matrixFourier (M v).primAddChar (star Ψ)
  let A := modTransposedLift T S (a v) Φ' Ψ' (kS false) (kT false)
    (S.formRep (kS false) u⁻¹ y)
  let L : UnitaryGroups.G E t → ℂ := Space.lift (pairThetaKer S T (a v n) (a v m))
    (modDatum S T (M v) Ψ (Fock.polyVector _ Q)) (star y.val)
  have h_conj (h : UnitaryGroups.G E t) : conj (L h) = turn v * A.val h := by
    refine .trans ?_ (congrArg _ (hΦ'.modTransposedLift_formRep_inv_apply T S v Ψ' u y h).symm)
    simp [L, turn, u, Ψ', lift_modDatum_apply, ← integral_conj]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    have h_kernel := h_turn v Ψ Q g h
    rw [hQ] at h_kernel
    exact (congrArg (fun z ↦ z * y.val g) h_kernel).trans (mul_assoc ..)
  have h_trade : T.petersson x.val (star L) =
      κ * ⟪modTransposedLift S T (a v) Φ Ψ (kT false) (kS false) x, y⟫ :=
    hκ v S T (M v) Ψ y x
  simpa only [Pi.mul_apply, Pi.inv_apply, mul_assoc, A] using
    inner_eq_inv_mul_of_conj_and_petersson (show turn v ≠ 0 from h_turn_ne v) h_conj h_trade

open NumberField in
/-- A lift intertwines the inverse central translations with the scalar of the
pair character. The scalar has norm one at any modulus. -/
private lemma IsEdgeFamily.modLift_formRep_inv_flipScalar
    {E I n m : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {s : n → ℤˣ} {t : m → ℤˣ}
    (S : Space E n s) (T : Space E m t)
    {a : I → ∀ (q : Type) [Fintype q], AutChar E}
    {kS : Bool → GInf E s → ℂ} {kT : Bool → GInf E t → ℂ}
    {P : MvPolynomial (InfinitePlace E × m × n) ℂ}
    (h : IsEdgeFamily a kS kT false P)
    (v : I) {M : Modulus E} (Ψ : Matrix m n M.ResidueRing → ℂ) :
    let L := modLift S T (a v) P Ψ (kS false) (kT false)
    let η := pairChar (s := s) (s' := t) (a v n) (a v m)
      ((1, M.flipScalar n), 1, M.flipScalar m)
    ‖(η : ℂ)‖ = 1 ∧ ∀ y : S.Form (kS false),
      L (S.formRep (kS false) (M.flipScalar n)⁻¹ y) =
        (η : ℂ) • T.formRep (kT false) (M.flipScalar m)⁻¹ (L y) := by
  intro L η
  have h_arrow := h.isArrow_lift S T Ψ v
  have h_law (y : S.Form (kS false)) :
      T.formRep (kT false) (M.flipScalar m) (L y) =
        (η : ℂ) • L (S.formRep (kS false) (M.flipScalar n) y) :=
    h_arrow.formRep_formLift_of_eq_smul (pairWeil_flipScalar (𝔪 := M) ..) y
  exact ⟨Circle.norm_coe _, Representation.map_inv_apply_eq_smul_of_apply_map h_law⟩


open ComplexInnerProductSpace in
/-- Compute adjoint commutation from the six edge conditions and the modulus of
the twisted family. The rank increment gives the exponent of the coefficient
in the twist norm. -/
theorem exists_adjoint_comm_of_edges
    {E I a b : Type} [Field E] [CMType E] [WeilData E] [Fintype I]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {sA : a → ℤˣ} {sN sAB : a ⊕ b → ℤˣ} {sNB : (a ⊕ b) ⊕ b → ℤˣ}
    (A : Space E a sA) (N : Space E (a ⊕ b) sN) (AB : Space E (a ⊕ b) sAB)
    (NB : Space E ((a ⊕ b) ⊕ b) sNB)
    {kA : Bool → GInf E sA → ℂ} {kN : Bool → GInf E sN → ℂ}
    {kAB : Bool → GInf E sAB → ℂ} {kNB : Bool → GInf E sNB → ℂ}
    {level m : ℕ}
    (w : I → FinPlace E) (e : ℕ)
    (apart : ∀ ϑ : MFoldTwist E level m,
      IsConjApart (Sum.elim w (Subtype.val : ↥ϑ.Q → FinPlace E)))
    {ν : MFoldTwist E level m → AutChar E}
    {χ : ∀ ϑ : MFoldTwist E level m,
      MulChar ((LevelPlaces.ofFamilyAndFinset w ϑ.Q (apart ϑ)).levelModulus e).ResidueRing ℂ}
    {α β : MFoldTwist E level m → ∀ (n : Type) [Fintype n], AutChar E}
    {Φ₀ : MvPolynomial (NumberField.InfinitePlace E × a × (a ⊕ b)) ℂ}
    {Φ₁ : MvPolynomial (NumberField.InfinitePlace E × (a ⊕ b) × ((a ⊕ b) ⊕ b)) ℂ}
    {P₀ : MvPolynomial (NumberField.InfinitePlace E × (a ⊕ b) × a) ℂ}
    {P₁ : MvPolynomial (NumberField.InfinitePlace E × ((a ⊕ b) ⊕ b) × (a ⊕ b)) ℂ}
    {Q₀ : MvPolynomial (NumberField.InfinitePlace E × (a ⊕ b) × a) ℂ}
    {Q₁ : MvPolynomial (NumberField.InfinitePlace E × ((a ⊕ b) ⊕ b) × (a ⊕ b)) ℂ}
    (h_leftBottom : IsEdgeFamily α kA kN true Q₀)
    (h_leftTop : IsEdgeFamily α kAB kNB true Q₁)
    (h_revTop : IsEdgeFamily α kNB kAB true Φ₁)
    (h_liftBottom : IsEdgeFamily β kA kAB false P₀)
    (h_liftTop : IsEdgeFamily β kN kNB false P₁)
    (h_revBottom : IsEdgeFamily α kN kA true Φ₀)
    (h_signs : negCount (sA ⊕ᵥ sNB) = negCount sAB + negCount sN)
    (h_few_neg : 2 * negCount (sA ⊕ᵥ sNB) + 2 ≤ card (a ⊕ ((a ⊕ b) ⊕ b)))
    {μ : NumberField.InfinitePlace E → ℤ}
    (hμ : ∀ τ, card (a ⊕ ((a ⊕ b) ⊕ b)) ≤ 2 * μ τ + 2 * negCount (sA ⊕ᵥ sNB))
    (h_tame : ∀ i : MFoldTwist E level m,
      IsTameFor ((LevelPlaces.ofFamilyAndFinset w i.Q (apart i)).levelModulus e)
      (ν i) μ (χ i))
    (h_chars : ∀ (i : MFoldTwist E level m) {p q : Type} [Fintype p] [Fintype q],
      card p + card q = card a + card ((a ⊕ b) ⊕ b) → β i p * α i q = rankTwist (ν i)⁻¹ (a ⊕ ((a ⊕ b) ⊕ b)))
    (h_primitive : ∀ i, IsPrimitiveMulChar (χ i)) :
    let M (ϑ : MFoldTwist E level m) := (LevelPlaces.ofFamilyAndFinset w ϑ.Q (apart ϑ)).levelModulus e
    let D₀ ϑ (ψ : Matrix (a ⊕ b) a (M ϑ).ResidueRing → ℂ) :=
      modTransposedLift A N (α ϑ) Q₀ ψ (kN false) (kA false)
    let D₁ ϑ (ψ : Matrix (a ⊕ b) a (M ϑ).ResidueRing → ℂ) :=
      modTransposedLift AB NB (α ϑ) Q₁ (nextDatum ψ) (kNB false) (kAB false)
    let L₀ ϑ := modLift N NB (β ϑ) P₁ (pointDatum (M ϑ).ResidueRing) (kN false) (kNB false)
    let L₁ ϑ := modLift A AB (β ϑ) P₀ (pointDatum (M ϑ).ResidueRing) (kA false) (kAB false)
    ∃ κ : MFoldTwist E level m → ℂ,
      HasAbsUpToNormPower (fun ϑ ↦ ϑ.normQ) κ 1 ((card b : ℤ) ^ 2) ∧
      ∀ ϑ ψ x x', (∀ v, ⟪L₀ ϑ v, x⟫ = ⟪v, x'⟫) → ∀ y,
        ⟪D₀ ϑ ψ x', y⟫ = κ ϑ * ⟪D₁ ϑ ψ x, L₁ ϑ y⟫ := by
  intro M D₀ D₁ L₀ L₁
  obtain ⟨c₀, h₀, h_descent⟩ := exists_inner_modTransposedLift_eq_of_reversed_edges
    w e apart A N h_leftBottom h_revBottom
  obtain ⟨c₁, h₁, h_ascent⟩ := exists_inner_modReversedLift_eq_of_reversed_edges
    w e apart AB NB h_leftTop h_revTop
  let η (ϑ : MFoldTwist E level m) :=
    (pairChar (s := sA) (s' := sAB) (β ϑ a) (β ϑ (a ⊕ b))
      ((1, (M ϑ).flipScalar a), 1, (M ϑ).flipScalar (a ⊕ b)) : ℂ)
  have h_shift (ϑ : MFoldTwist E level m) :=
    h_liftBottom.modLift_formRep_inv_flipScalar A AB ϑ (pointDatum (M ϑ).ResidueRing)
  have h_card (ϑ : MFoldTwist E level m) :=
    LevelPlaces.card_levelModulus_ofFamilyAndFinset w ϑ.Q (apart ϑ) e
  have h_square := exists_inner_modTransposedLift_fourier_eq_of_isEdgeFamily
    (E := E) (a := a) (b := b) (I := MFoldTwist E level m) (M := M) (ν := ν) (χ := χ)
    (kA := kA) (kN := kN) (kAB := kAB) (kNB := kNB) (α := α) (β := β)
    (Φ₀ := Φ₀) (Φ₁ := Φ₁) (P₀ := P₀) (P₁ := P₁) (μ := μ)
    A N AB NB h_revTop h_liftBottom h_liftTop h_revBottom h_signs h_few_neg hμ h_tame h_chars h_primitive
  choose C κ c hc_norm h_comm using h_square
  let γ : MFoldTwist E level m → ℂ :=
    (fun ϑ ↦ squareLawFourierFactor a b (M ϑ).primAddChar (χ ϑ)) * fun ϑ ↦ κ / c ϑ
  have hγ := HasAbsUpToNormPower.squareLawFourierFactor_mul_div
    M χ h_primitive h_card (N := a) (T := b) κ hc_norm
  rw [card_sum] at h₀
  simp only [card_sum] at h₁
  push_cast at h₀ h₁ hγ
  have hr : (card a : ℤ) + card b + card b = card a + 2 * card b := by ring
  rw [hr] at h₁
  have hη (ϑ : MFoldTwist E level m) : ‖η ϑ‖ = 1 := (h_shift ϑ).1
  refine ⟨c₀ * γ * η * c₁, HasAbsUpToNormPower.mul_reversedSquare (card a) (card b) h₀ hγ hη h₁,
    fun ϑ ψ x x' h_adj y ↦ ?_⟩
  exact MatrixAlgebra.Exchange.inner_descent_eq_of_reversed_square
    (L₀ := L₀ ϑ) (L₁ := L₁ ϑ) (D₀ := D₀ ϑ ψ) (D₁ := D₁ ϑ ψ) (γ := γ ϑ)
    h_adj (h_descent ϑ ψ x') (h_ascent ϑ (nextDatum ψ) x)
    (fun u ↦ h_comm ϑ ψ u x) (h_shift ϑ).2 y

end ThetaLift.Exchange

end
