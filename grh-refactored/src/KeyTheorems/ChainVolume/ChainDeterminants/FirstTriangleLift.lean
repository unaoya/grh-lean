module

public import AutomorphicTheory.AutomorphicForm.General.SphericalHeckeAction
public import AutomorphicTheory.AutomorphicForm.General.StandardLevelBlocks
public import AutomorphicTheory.ThetaLift.SiegelWeil.RallisInner.SharpData
public import AutomorphicTheory.ThetaLift.Weil.OppositeSpaceLifts
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import KeyTheorems.Exchange.Squares.SquareLaw

/-!
# The first lift for a triangle of spaces

The point datum gives a sharp first lift and a Rallis formula for its Petersson pairing.
-/

open AutomorphicForm ClassField DiscreteSeries MatrixAlgebra NumberFields ThetaLift UnitaryGroups Weil

@[expose] public section


open Weil

open ThetaLift

open ThetaLift.Exchange

open Exchange

open Rows

open Exchange

noncomputable section

open MeasureTheory Matrix Complex ComplexConjugate Fintype LinearMap

namespace ThetaLift.SiegelWeil

/-- The coset pairing with the mass of the point datum over the residue ring. -/
def pointDatumCosetTerm
    {E n m : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {s : n → ℤˣ} {S : Space E n s} {e : GInf E s → ℂ}
    (modulus : Modulus E) (χ : AutChar E) (x y : S.Form e)
    (γ : Gf E n ⧸ localLevel n modulus.places.conjClosureᶜ) : ℂ :=
  cosetTerm (card m) χ modulus.places.conjClosureᶜ x y γ /
    card (m × n → modulus.ResidueRing)

/-- The Petersson factor for the chosen joint harmonic of two discrete series parameters. -/
def jointHarmonicPeterssonFactor
    {E n m : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (s : n → ℤˣ) {t : m → ℤˣ} (T : Space E m t)
    (γ γ' : NumberField.InfinitePlace E → ℤ)
    (l : NumberField.InfinitePlace E → n → ℤ)
    (l' : NumberField.InfinitePlace E → m → ℤ) : ℂ :=
  rallisPeterssonFactor T γ γ' (typeKernel l s) (jointHarmonic γ γ' l l' s t)

/-- The point datum on the inclusion matrix is sharp at the principal level. -/
lemma isSharp_pointDatum_addColumns
    {E n B : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype B] [DecidableEq B]
    {s : n → ℤˣ} {t : n ⊕ B → ℤˣ} (S : Space E n s) (T : Space E (n ⊕ B) t)
    (modulus : Modulus E) (b : AutChar E)
    (hplaces : (∀ i j : n, s i = s j) ∨ Nonempty modulus.places)
    {γ : NumberField.InfinitePlace E → ℤ}
    {ψ : ∀ w : FinPlace E, MulChar (ResField w) ℂ} [b.HasWeight γ ψ]
    (hψ : ∀ w : FinPlace E, w ∉ modulus.places → ψ w = 1) :
    IsSharp b modulus.places.conjClosure
      (vacuumDatum S T modulus (pointDatum modulus.ResidueRing)).val
      (modulus.levelOfSubgroup ⊥)
      (1 / card ((n ⊕ B) × n → modulus.ResidueRing) / card (GL n modulus.ResidueRing)) := by
  let M : Type := Matrix (n ⊕ B) n modulus.ResidueRing
  let x₀ : M := inclMatrix _ .inl
  let F : M → ℂ := Pi.single x₀ 1
  have h_left_inv (x : M) (hx : F x ≠ 0) : x₀ᵀ * x = 1 := by
    obtain rfl : x = x₀ := by simpa [F, Pi.single_apply] using hx
    exact inclMatrix_transpose_mul_self .inl
  have h_norm : star F ⬝ᵥ F = 1 := by simp [F]
  rw [← h_norm]
  exact isSharp_vacuumDatum_of_mul_eq_one T b hplaces x₀ᵀ h_left_inv hψ
    (h_norm.trans_ne one_ne_zero)

/-- Transport the point-datum Rallis formula along an equivariant isometry.
The determinant-pairing normalization uses the order of the residue general linear group. -/
theorem pointDatum_rallis_formula_of_isometric_transport
    {E n B : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype B] [DecidableEq B]
    {r s : n → ℤˣ} {t : n ⊕ B → ℤˣ}
    {R : Space E n r} {S : Space E n s} {T : Space E (n ⊕ B) t}
    {e₀ : GInf E r → ℂ} {e : GInf E s → ℂ} {e' : GInf E t → ℂ}
    {γ γ' : NumberField.InfinitePlace E → ℤ} {v : PairFock E s t}
    (h_edge : IsEdge (realPairWeil γ γ') e e' v) (h_rank : 2 * card n < card (n ⊕ B))
    {modulus : Modulus E} {a b : AutChar E}
    {ψ ψ' : ∀ w : FinPlace E, MulChar (ResField w) ℂ}
    [a.HasWeight γ ψ] [b.HasWeight γ' ψ']
    (hsharp : IsSharp b modulus.places.conjClosure
      (vacuumDatum S T modulus (pointDatum modulus.ResidueRing)).val
      (modulus.levelOfSubgroup ⊥)
      (1 / card ((n ⊕ B) × n → modulus.ResidueRing) / card (GL n modulus.ResidueRing)))
    (row : R.Form e₀ ≃ₗᵢ[ℂ] S.Form e)
    (h_row : ∀ g x, row (R.formRep e₀ g x) = S.formRep e g (row x))
    (y : R.Form e₀) (hy : HasLevel (row y).val (modulus.levelOfSubgroup ⊥)) :
    let L := formLift (pairThetaKer S T a b) e e'
      (modDatum S T modulus (pointDatum modulus.ResidueRing) v)
    (L (row y) = 0 → y = 0) ∧
    ∀ x : R.Form e₀,
      HasSum (fun q : Gf E n ⧸ localLevel n modulus.places.conjClosureᶜ ↦
        rallisPeterssonFactor T γ γ' e v * pointDatumCosetTerm (m := n ⊕ B) modulus b x y q)
        (card (GL n modulus.ResidueRing) * inner ℂ (L (row x)) (L (row y))) := by
  intro L
  obtain ⟨h_inj, h_sum⟩ :=
    (rallis_inner_product_cosetTerm_spec (S := S) (T := T) h_edge h_rank).2 a b hsharp (row y) hy
  refine ⟨fun h ↦ row.injective (by rw [map_zero]; exact h_inj h), fun x ↦ ?_⟩
  refine ((h_sum (row x)).mul_left (card (GL n modulus.ResidueRing) : ℂ)).congr_fun fun q ↦ ?_
  simp [pointDatumCosetTerm, cosetTerm, ← h_row, field]

end ThetaLift.SiegelWeil

namespace LinearIsometryEquiv

/-- Compose the successive isometries from the zeroth space to the indicated space. -/
def alongNat {X : ℕ → Type*} [∀ i, SeminormedAddCommGroup (X i)]
    [∀ i, NormedSpace ℂ (X i)] (step : ∀ i, X i ≃ₗᵢ[ℂ] X (i + 1)) :
    ∀ i, X 0 ≃ₗᵢ[ℂ] X i
  | 0 => LinearIsometryEquiv.refl ℂ (X 0)
  | i + 1 => (alongNat step i).trans (step i)

/-- If each step intertwines the group actions, then so does their composite. -/
theorem alongNat_intertwines {G : Type*} [Group G] {X : ℕ → Type*}
    [∀ i, SeminormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (step : ∀ i, X i ≃ₗᵢ[ℂ] X (i + 1)) (ρ : ∀ i, Representation ℂ G (X i))
    (hstep : ∀ i g x, step i (ρ i g x) = ρ (i + 1) g (step i x))
    {i : ℕ} {g : G} {x : X 0} :
    alongNat step i (ρ 0 g x) = ρ i g (alongNat step i x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change step i (alongNat step i (ρ 0 g x)) = ρ (i + 1) g (step i (alongNat step i x))
    rw [ih, hstep]

end LinearIsometryEquiv

namespace ThetaLift.Exchange

open AutomorphicForm.Rows Space Modulus

/-- The block extension of an integral point preserves the inclusion matrix
supporting the point datum. -/
theorem formRep_formLift_pointDatum_blockSumOne
    {E n B : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype B] [DecidableEq B]
    {s : n → ℤˣ} {t : n ⊕ B → ℤˣ} {S : Space E n s} {T : Space E (n ⊕ B) t}
    {modulus : Modulus E} {a b : AutChar E} {v : PairFock E s t}
    {e : GInf E s → ℂ} {e' : GInf E t → ℂ}
    (h_arrow : IsArrow (pairThetaKer S T a b) e e'
      (modDatum S T modulus (pointDatum modulus.ResidueRing) v))
    (u : stdLevel E n) :
    let g : Gf E (n ⊕ B) := U.blockSumOne (u.val, 1)
    let c := pairChar (s := s) (s' := t) a b ((1, u.val), (1, g))
    let L := formLift (pairThetaKer S T a b) e e'
      (modDatum S T modulus (pointDatum modulus.ResidueRing) v)
    ‖c‖ = 1 ∧ ∀ f : S.Form e, T.formRep e' g (L f) = c • L (S.formRep e u.val f) := by
  let ε := Equiv.refl (n ⊕ B)
  let g : stdLevel E (n ⊕ B) :=
    ⟨U.block ε (u.val, (1 : stdLevel E B).val), block_mem_stdLevel ε u (1 : stdLevel E B)⟩
  have hg : modulus.reductionGL g = blockGL (modulus.reductionGL u, (1 : GL B modulus.ResidueRing)) := by
    have reindex_eq (k : GL (n ⊕ B) modulus.ResidueRing) : reindexGL ε k = k :=
      Units.ext (Matrix.ext fun _ _ ↦ rfl)
    simpa only [g, Modulus.reductionGL, map_one, reindex_eq] using
      map_stdLevel_block modulus.reduction ε u (1 : stdLevel E B)
  let x₀ : Matrix (n ⊕ B) n modulus.ResidueRing := inclMatrix _ .inl
  have h_fix : x₀ = (modulus.reductionGL g)⁻¹.val * x₀ * (modulus.reductionGL u).val := by
    rw [hg, ← map_inv]
    simp [x₀, inclMatrix_inl, fromBlocks_mul_fromRows]
  exact ⟨Circle.norm_coe _, h_arrow.formRep_formLift_of_eq_smul
    (pairWeil_modDatum_single u g h_fix)⟩

end ThetaLift.Exchange

namespace AutomorphicForm

open ComplexInnerProductSpace

/-- The Gram pairing of a lift equivariant up to unit scalars preserves the level. -/
theorem mem_levelSpace_of_inner_eq_of_unitary_lift
    {G G' X Y : Type*} [Group G] [Group G']
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (ρ : Representation ℂ G X) (ρ' : Representation ℂ G' Y)
    (K : Subgroup G) (L : X → Y)
    (hρ : ∀ g x y, ⟪ρ g x, ρ g y⟫ = ⟪x, y⟫)
    (hρ' : ∀ g x y, ⟪ρ' g x, ρ' g y⟫ = ⟪x, y⟫)
    (h_move : ∀ u ∈ K, ∃ g : G', ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, ρ' g (L x) = c • L (ρ u x))
    {y v : X} (hy : y ∈ levelSpace ρ K) (hv : ∀ x, ⟪v, x⟫ = ⟪L y, L x⟫) :
    v ∈ levelSpace ρ K := by
  refine mem_levelSpace_iff_forall_apply_eq.mpr fun u hu ↦ ?_
  obtain ⟨g, c, hc, hL⟩ := h_move u hu
  have hy_fixed : ρ u y = y := mem_levelSpace_iff_forall_apply_eq.mp hy u hu
  refine ext_inner_right ℂ ((ρ.apply_bijective u).surjective.forall.mpr fun x ↦ ?_)
  calc
    ⟪ρ u v, ρ u x⟫ = ⟪L y, L x⟫ := by rw [hρ, hv]
    _ = ⟪c • L (ρ u y), c • L (ρ u x)⟫ := by rw [← hL, ← hL, hρ']
    _ = ⟪L y, L (ρ u x)⟫ := by
      simp [hy_fixed, mul_comm _ (conj c), ← mul_assoc, conj_mul', hc]
    _ = ⟪v, ρ u x⟫ := (hv _).symm

end AutomorphicForm

namespace ThetaLift.SiegelWeil

open ComplexInnerProductSpace Fock Fintype Modulus NumberField Space

/-- Rallis' point-datum formula at a subgroup between the principal and standard levels.
Integral points preserve the datum through the block extension, so the Gram form
restricts to the subgroup-fixed forms. -/
theorem pointDatum_rallis_formula_on_levelSpace
    {E n B : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype B] [DecidableEq B]
    {r s : n → ℤˣ} {t : n ⊕ B → ℤˣ}
    {R : Space E n r} {S : Space E n s} {T : Space E (n ⊕ B) t}
    {e₀ : GInf E r → ℂ} {e : GInf E s → ℂ} {e' : GInf E t → ℂ}
    {γ γ' : NumberField.InfinitePlace E → ℤ} {v : PairFock E s t}
    (h_edge : IsEdge (realPairWeil γ γ') e e' v) (h_rank : 2 * card n < card (n ⊕ B))
    {modulus : Modulus E} {a b : AutChar E}
    {ψ ψ' : ∀ w : FinPlace E, MulChar (ResField w) ℂ}
    [a.HasWeight γ ψ] [b.HasWeight γ' ψ']
    (h_places : (∀ i j : n, s i = s j) ∨ Nonempty modulus.places)
    (h_unramified : ∀ w : FinPlace E, w ∉ modulus.places → ψ' w = 1)
    (h_arrow : IsArrow (pairThetaKer S T a b) e e'
      (modDatum S T modulus (pointDatum modulus.ResidueRing) v))
    (row : R.Form e₀ ≃ₗᵢ[ℂ] S.Form e)
    (h_row : ∀ g x, row (R.formRep e₀ g x) = S.formRep e g (row x))
    {K : Subgroup (Gf E n)} (h_principal : modulus.levelOfSubgroup ⊥ ≤ K)
    (h_std : K ≤ stdLevel E n) (y : R.Form e₀)
    (hy : y ∈ NumberFields.levelSpace (R.formRep e₀) K) :
    let L := formLift (pairThetaKer S T a b) e e'
      (modDatum S T modulus (pointDatum modulus.ResidueRing) v)
    (∀ u : R.Form e₀,
      (∀ x : R.Form e₀, inner ℂ u x = inner ℂ (L (row y)) (L (row x))) →
      u ∈ NumberFields.levelSpace (R.formRep e₀) K ∧ (u = 0 → y = 0)) ∧
    ∀ x : R.Form e₀,
      HasSum (fun q : Gf E n ⧸ localLevel n modulus.places.conjClosureᶜ ↦
        rallisPeterssonFactor T γ γ' e v * pointDatumCosetTerm (m := n ⊕ B) modulus b x y q)
        (card (GL n modulus.ResidueRing) * inner ℂ (L (row x)) (L (row y))) := by
  intro L
  have h_level : HasLevel (row y).val (modulus.levelOfSubgroup ⊥) := by
    apply UnitaryGroups.Space.mem_levelSpace_formRep_iff.mp
    rw [AutomorphicForm.mem_levelSpace_iff_forall_apply_eq] at hy ⊢
    intro g hg
    rw [← h_row, hy g (h_principal hg)]
  have hsharp := isSharp_pointDatum_addColumns S T modulus b h_places h_unramified
  obtain ⟨h_injective, h_series⟩ :=
    pointDatum_rallis_formula_of_isometric_transport (a := a) h_edge h_rank hsharp row h_row y h_level
  let A (x : R.Form e₀) := L (row x)
  have h_move_level : ∀ u ∈ K, ∃ g : Gf E (n ⊕ B), ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ x : R.Form e₀, T.formRep e' g (A x) = c • A (R.formRep e₀ u x) := by
    intro u hu
    have h_law := ThetaLift.Exchange.formRep_formLift_pointDatum_blockSumOne h_arrow ⟨u, h_std hu⟩
    exact ⟨_, _, h_law.1, fun x ↦ (h_law.2 (row x)).trans (by dsimp [A]; rw [h_row])⟩
  refine ⟨fun u hu ↦ ⟨?_, ?_⟩, h_series⟩
  · exact AutomorphicForm.mem_levelSpace_of_inner_eq_of_unitary_lift (R.formRep e₀) (T.formRep e')
      K A (fun k x y ↦ inner_formRep k x y) (fun k x y ↦ inner_formRep k x y) h_move_level hy hu
  · intro h_zero
    apply h_injective
    rw [← inner_self_eq_zero (𝕜 := ℂ), ← hu, h_zero, inner_zero_left]

end ThetaLift.SiegelWeil

namespace UnitaryGroups

/-- Use the given level at the lower corner and the principal level at the upper corner. -/
def cornerLevel {E : Type} [Field E] [CMType E] {n : Bool → Type}
    [∀ z, Fintype (n z)] [∀ z, DecidableEq (n z)]
    (L : Subgroup (Gf E (n false))) (π : NumberField.RingOfIntegers E) :
    ∀ z, Subgroup (Gf E (n z))
  | false => L
  | true => principalLevel (n true) π

end UnitaryGroups

end
