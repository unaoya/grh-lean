module

public import New.YoungDiagram.Grids.CornerCounts
public import New.ThetaLift.SingleLifts.DescentPairOfData
public import AutomorphicTheory.AutomorphicForm.General.StandardLevelBlocks
public import AutomorphicTheory.ThetaLift.SiegelWeil.RallisInner.SharpData
public import AutomorphicTheory.ThetaLift.Weil.OppositeSpaceLifts
public import New.LowerBound.GridPaths.PathData

/-!
# Forms at the base of a triangle and the first-edge Rallis formula

The chosen level on the lower grid and the principal level on the upper grid specify the forms
at the base. Transport them along the opposite-space isometries to each row. The first lift on that
row is injective on these forms, and its inner product is given by the Rallis formula.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

open PoincareMap

noncomputable section

section TriangleArrows

open MeasureTheory Matrix Complex ComplexConjugate Fintype LinearMap

namespace ThetaLift.SiegelWeil

/-- The coset pairing with the mass of the point datum over the residue ring.
Formerly `New.Data.triangleRallisTerm`. -/
def pointDatumCosetTerm
    {E n m : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {s : n → ℤˣ} {S : Space E n s} {e : GInf E s → ℂ}
    (modulus : Modulus E) (χ : AutChar E) (x y : S.Form e)
    (γ : Gf E n ⧸ localLevel n modulus.places.conjClosureᶜ) : ℂ :=
  cosetTerm (card m) χ modulus.places.conjClosureᶜ x y γ /
    card (m × n → modulus.ResidueRing)

/-- The Petersson factor for the chosen joint harmonic of two discrete series parameters.
Formerly `New.Data.triangleFirstLiftRallisFactor`. -/
def jointHarmonicPeterssonFactor
    {E n m : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (s : n → ℤˣ) {t : m → ℤˣ} (T : Space E m t)
    (γ γ' : NumberField.InfinitePlace E → ℤ)
    (l : NumberField.InfinitePlace E → n → ℤ)
    (l' : NumberField.InfinitePlace E → m → ℤ) : ℂ :=
  rallisPeterssonFactor T γ γ' (typeKernel l s) (jointHarmonic γ γ' l l' s t)

/-- The point datum on the inclusion matrix is sharp at the principal level.
Formerly `New.Data.isSharp_pointDatum`. -/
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

/-- Compose the successive isometries from the zeroth space to the indicated space.
Formerly `New.Data.triangleNegEquiv` for the sequence of opposite spaces. -/
def alongNat {X : ℕ → Type*} [∀ i, SeminormedAddCommGroup (X i)]
    [∀ i, NormedSpace ℂ (X i)] (step : ∀ i, X i ≃ₗᵢ[ℂ] X (i + 1)) :
    ∀ i, X 0 ≃ₗᵢ[ℂ] X i
  | 0 => LinearIsometryEquiv.refl ℂ (X 0)
  | i + 1 => (alongNat step i).trans (step i)

/-- If each step intertwines the group actions, then so does their composite.
Formerly `New.Data.triangleNegEquiv_triangleRep` for the opposite-space isometries. -/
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

/-- An iterated intertwiner preserves invariance under subgroups of the original level.
Formerly the fixed-vector argument in `New.Data.hasLevel_triangleNegEquiv`. -/
theorem alongNat_mem_levelSpace {G : Type*} [Group G] {X : ℕ → Type*}
    [∀ i, SeminormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (step : ∀ i, X i ≃ₗᵢ[ℂ] X (i + 1)) (ρ : ∀ i, Representation ℂ G (X i))
    (hstep : ∀ i g x, step i (ρ i g x) = ρ (i + 1) g (step i x))
    {J K : Subgroup G} (hJK : J ≤ K) {i : ℕ} {x : X 0} (hx : x ∈ levelSpace (ρ 0) K) :
    alongNat step i x ∈ levelSpace (ρ i) J := by
  refine mem_levelSpace_iff_forall_apply_eq.mpr fun g hg ↦ ?_
  rw [← alongNat_intertwines step ρ hstep,
    mem_levelSpace_iff_forall_apply_eq.mp hx g (hJK hg)]

end LinearIsometryEquiv

namespace ThetaLift.Exchange

open AutomorphicForm.Rows Space Modulus

/-- The block extension of an integral point preserves the inclusion matrix
supporting the point datum. Formerly `New.Data.triangleFirstLiftPoint_spec`. -/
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

/-- The Gram pairing of a lift equivariant up to unit scalars preserves the level.
Formerly the fixed-vector argument in `New.Data.mem_triangleBase_of_inner_eq_inner_triangleFirstLift`. -/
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
restricts to the subgroup-fixed forms.
Formerly `New.Data.triangleFirstLiftRallis_spec` used the corner of the standard grid. -/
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

/-- Use the given level at the lower corner and the principal level at the upper corner.
Formerly `New.Data.triangleBaseLevel`. -/
def cornerLevel {E : Type} [Field E] [CMType E] {n : Bool → Type}
    [∀ z, Fintype (n z)] [∀ z, DecidableEq (n z)]
    (L : Subgroup (Gf E (n false))) (π : NumberField.RingOfIntegers E) :
    ∀ z, Subgroup (Gf E (n z))
  | false => L
  | true => principalLevel (n true) π

end UnitaryGroups

namespace New

open Rows Exchange WeilData Space Modulus SiegelWeil ComplexInnerProductSpace

variable {E N N' : Type} [Field E] [CMType E] [WeilData E] [Fintype N] [DecidableEq N] [Fintype N']
  [DecidableEq N'] {s : N → ℤˣ} {s' : N' → ℤˣ} (S : Space E N s) (T : Space E N' s') {I : Type*}

namespace Data

section Nodes

variable {P : Parameters} (D : Data P) (z : Bool) (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)) (i n : ℕ)

/-! ### The spaces and lifts of the triangle -/

/-- The space of forms on the hermitian space `D.gridSpace i z 0 n` at position `(i, n)` of the
triangle. Their type at infinity is `typeKernel`, the product over the infinite places of the
discrete series kernels, for `D.gridParam z i 0 n`, which is twice the discrete series parameter. -/
abbrev TriangleForm : Type :=
  (D.gridSpace i z 0 n).Form (FormKernel.ofHC (D.gridParam z i 0 n) (D.gridSigns z i 0 n))

/-- The action of the finite adelic unitary group by right translation on the forms at position
`(i, n)` of the triangle. -/
abbrev triangleRep : Representation ℂ (Gf D.E (D.GridIndex z 0 n)) (D.TriangleForm z i n) :=
  formRep (D.gridSpace i z 0 n) (typeKernel (D.gridParam z i 0 n) (D.gridSigns z i 0 n))

/-- The theta lift from the forms at position `(i, n)` of the triangle to those at `(i, n + 1)`,
for the twist `ϑ`. It adds the block `n + i + 1`. Its character `gridChar ϑ (!z) (n + i)` is the
character `liftChar` of index `n + i + 1`, twisted by `ϑ ^ (n + i + 1)` if `z` is false, times a
power of `upsilonU1`. Its polynomial at infinity `gridHarmonic` is the joint harmonic for the
weights of this character and the parameters of the two nodes, not negated (flag `false`). Its
finite datum is the point datum `Exchange.pointDatum` modulo `New.Data.triangleModulus`. -/
def triangleLift : D.TriangleForm z i n →ₗ[ℂ] D.TriangleForm z i (n + 1) :=
  modLift (D.gridSpace i z 0 n) (D.gridSpace i z 0 (n + 1))
    (D.gridChar ϑ (!z) (n + i))
    (D.gridHarmonic i false (!z) (n + i) z 0 n 0 (n + 1)) (pointDatum (triangleModulus z ϑ).ResidueRing)
    (typeKernel (D.gridParam z i 0 n) (D.gridSigns z i 0 n))
    (typeKernel (D.gridParam z i 0 (n + 1)) (D.gridSigns z i 0 (n + 1)))

/-- The space of forms at the base corner of the triangle that are fixed by the level
the corner level. -/
def triangleBase : Submodule ℂ (D.TriangleForm z 0 0) :=
  levelSpace (D.triangleRep z 0 0) ((UnitaryGroups.cornerLevel (n := fun z ↦ D.GridIndex z 0 0) D.chosenLevel D.gridLevelGen z))

/-! ### The first lift -/

end Nodes

/-! ## Standard data -/

/-- The two bounds for the corner level used by the point datum. -/
private lemma triangleCornerLevel_bounds {P : Parameters} (D : Data P) (z : Bool)
    (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) :
    let K := UnitaryGroups.cornerLevel (n := fun z ↦ D.GridIndex z 0 0) D.chosenLevel D.gridLevelGen z
    (triangleModulus z ϑ).levelOfSubgroup ⊥ ≤ K ∧ K ≤ stdLevel D.E (D.GridIndex z 0 0) := by
  intro K
  constructor
  · rintro _ ⟨u, hu_one : (triangleModulus z ϑ).reductionGL u = 1, rfl⟩
    cases z
    · have h_level : D.levelY ϑ 0 ≤ D.chosenLevel :=
        (D.levelPlaces ϑ).levelOf_le_chosen_of_eq_one (H := ⊥) fun _ hg i ↦
          congrFun (Subgroup.mem_bot.1 hg) (.inl i)
      exact h_level ⟨u, (LevelPlaces.ker_reductionGL_eq _).le hu_one, rfl⟩
    · exact (mem_principalLevel_iff gridModulus_one_ideal _).mpr hu_one
  · cases z
    · exact levelOf_le_stdLevel
    · exact principalLevel_le_stdLevel

/-- The finite character of the first edge is trivial outside the triangle modulus. -/
private lemma gridChar_tamePart_eq_one_off_triangleModulus {P : Parameters} (D : Data P) (z : Bool)
    (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) (i : ℕ)
    (w : FinPlace D.E) (hw : w ∉ (triangleModulus z ϑ).places) :
    ThetaLift.gridLiftTamePart D.chiMLocal ϑ.tamePart (!z) (0 + i) w = 1 := by
  simp only [Nat.zero_add]
  cases z
  · exact (D.descentPair (ϑ.pow (i + 1)) (i + 1)).tame_eq_one w fun hw' ↦
      hw (places_levelModulus.ge hw')
  · exact (D.descentPair ClassField.TameChar.one (i + 1)).tame_eq_one w fun hw' ↦
      hw (places_levelModulus.ge hw')

/-- Injectivity and inner product formula for the first lift after the row isometry, which copies a form
from the corner `(0, 0)` of the triangle `z` to `(i, 0)` and lifts it to `(i, 1)`. Here `i < D.m`,
the number of lifts of the data `D`. Let `C` be the Petersson factor of the joint harmonic. For every twist `ϑ` and every
form `y` at the corner fixed by the corner level (`triangleBase`) two statements hold. (a) If `v`
satisfies `⟪v, x⟫ = ⟪a y, a x⟫` for all `x`, then `v` lies in `triangleBase`, and `v = 0` implies
`y = 0`. (b) For every form `x` at the corner, the series of the terms `C * pointDatumCosetTerm …`,
multiples of `⟪x, g y⟫`, over the cosets of the finite points `g` modulo those
integral off `𝔪 = triangleModulus z ϑ` and its conjugate, converges to
`triangleGLCard z ϑ 0 * ⟪a x, a y⟫`; the first factor is the order of the general linear group of
the corner modulo `𝔪`. -/
theorem triangleFirstLiftRallis_spec {P : Parameters} (D : Data P) (z : Bool) (i : ℕ)
    (hi : i < D.m) :
    ∀ (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)) (y : D.triangleBase z),
      (∀ v : D.TriangleForm z 0 0,
        (∀ x : D.TriangleForm z 0 0, ⟪v, x⟫ = ⟪(D.triangleLift z ϑ i 0
          (LinearIsometryEquiv.alongNat (X := fun j ↦ D.TriangleForm z j 0)
            (fun j ↦ New.formNegEquiv (D.gridSpace j z 0 0) (D.gridParam z j 0 0)) i y)),
          (D.triangleLift z ϑ i 0
            (LinearIsometryEquiv.alongNat (X := fun j ↦ D.TriangleForm z j 0)
              (fun j ↦ New.formNegEquiv (D.gridSpace j z 0 0) (D.gridParam z j 0 0)) i x))⟫) →
          v ∈ D.triangleBase z ∧ (v = 0 → y = 0)) ∧
      ∀ x : D.TriangleForm z 0 0,
        HasSum (fun γ : Gf D.E (D.GridIndex z 0 0) ⧸
          localLevel (D.GridIndex z 0 0) (triangleModulus z ϑ).places.conjClosureᶜ ↦
        (jointHarmonicPeterssonFactor (D.gridSigns z i 0 0) (D.gridSpace i z 0 1)
            (D.gridWeight (!z) (0 + i) (D.GridIndex z 0 0))
            (D.gridWeight (!z) (0 + i) (D.GridIndex z 0 1))
            (D.gridParam z i 0 0) (D.gridParam z i 0 1)) *
          pointDatumCosetTerm (m := D.GridIndex z 0 1) (S := D.gridSpace 0 z 0 0)
            (e := typeKernel (D.gridParam z 0 0 0) (D.gridSigns z 0 0 0)) (triangleModulus z ϑ)
            (D.gridChar ϑ (!z) i (D.GridIndex z 0 1)) x y γ)
          (triangleGLCard z ϑ 0 * ⟪(D.triangleLift z ϑ i 0
            (LinearIsometryEquiv.alongNat (X := fun j ↦ D.TriangleForm z j 0)
              (fun j ↦ New.formNegEquiv (D.gridSpace j z 0 0) (D.gridParam z j 0 0)) i x)), (D.triangleLift z ϑ i 0
            (LinearIsometryEquiv.alongNat (X := fun j ↦ D.TriangleForm z j 0)
              (fun j ↦ New.formNegEquiv (D.gridSpace j z 0 0) (D.gridParam z j 0 0)) i y))⟫) := by
  intro ϑ y
  let row := LinearIsometryEquiv.alongNat (X := fun j ↦ D.TriangleForm z j 0)
    (fun j ↦ New.formNegEquiv (D.gridSpace j z 0 0) (D.gridParam z j 0 0)) i
  obtain ⟨h_principal, h_std⟩ := triangleCornerLevel_bounds D z ϑ
  have h_correspond := D.paramsCorrespond_grid_succ_right z i 0 0 D.m.zero_le (by omega) (.inr rfl)
  have h_rank := two_mul_card_gridNodeIndex_zero_lt (I := D.RowIndex) D.t
    (by simpa only [D.card_rowIndex] using D.r_add_six_le_t) z
  have h_arrow := (isEdgeFamily_of_paramsCorrespond
    (fun ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m ↦ D.gridChar ϑ (!z) (0 + i)) false
    (fun ϑ ↦ gridChar_hasWeight ϑ (!z) (0 + i) _)
    (fun ϑ ↦ gridChar_hasWeight ϑ (!z) (0 + i) _) h_correspond).isArrow_lift
      (D.gridSpace i z 0 0) (D.gridSpace i z 0 (0 + 1)) (pointDatum (triangleModulus z ϑ).ResidueRing) ϑ
  have h := pointDatum_rallis_formula_on_levelSpace
    (R := D.gridSpace 0 z 0 0) (S := D.gridSpace i z 0 0) (T := D.gridSpace i z 0 (0 + 1))
    (a := D.gridChar ϑ (!z) (0 + i) (D.GridIndex z 0 0))
    (b := D.gridChar ϑ (!z) (0 + i) (D.GridIndex z 0 (0 + 1)))
    h_correspond.isEdge_jointHarmonic h_rank
    (.inr ((D.levelPlaces (triangleTwist ϑ z)).nonempty_levelModulus_places (D.triangleExponent z) true))
    (gridChar_tamePart_eq_one_off_triangleModulus D z ϑ i)
    h_arrow row (fun g x ↦
      LinearIsometryEquiv.alongNat_intertwines (X := fun j ↦ D.TriangleForm z j 0)
        (fun j ↦ New.formNegEquiv (D.gridSpace j z 0 0) (D.gridParam z j 0 0))
        (fun j ↦ D.triangleRep z j 0)
        (fun j ↦ New.formNegEquiv_formRep (D.gridSpace j z 0 0) (D.gridParam z j 0 0))
        (i := i) (g := g) (x := x))
    h_principal h_std y.val y.prop
  refine ⟨fun v hv ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨hv_level, h_zero⟩ := h.1 v hv
    exact ⟨hv_level, fun hv_zero ↦ Subtype.ext (h_zero hv_zero)⟩
  · refine (h.2 x).congr_fun fun q ↦ ?_
    simp only [Nat.zero_add, jointHarmonicPeterssonFactor]
    rfl

end Data

end New

end TriangleArrows

end
