module

public import KeyTheorems.PoincareMap.RealPlace.LargeFunction
public import KeyTheorems.PoincareMap.Terms.Cutoffs.AmplitudeSums
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import Representations.UnitaryGroups.Weil.Periods.Grading

/-!
# The groups of a graded fitting space

The grading matches the standard frame, and the finite point is recovered from
the lattice basis by the specified scalar and integral change of basis. This
identification carries the adelic and rational groups to the corresponding
groups of the filling data.

## Main definitions and results

* `MatchesGradedSpace` gives the compatibility conditions.
* `stdPrincipalLevel` is the principal level at the chosen places.
* `adelicEquiv` and `finiteEquiv` are the group identifications.

## Relation to the literature

Source: new. Identification of the groups of a graded fitting space with those of the filling data,
shown for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

noncomputable section

section PoincareSeries

open MeasureTheory Matrix Complex Subgroup Finset PiLp

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

variable {E : Type} {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ}
  [Field E] [CMType E] [HasPrimitiveRoot5040 E] [signFrame : DiscreteSeries.UnitarySignFrame 𝔰 ε]

/-- The hermitian space V, with grading Y, fits the filling data S: the Bessel system of S at each
infinite place v has type (l v, kw v), Y is standardly indexed, and `typeKernel l ε` is an
idempotent kernel. The finite part of the point of V is a finite idele times `toBesselH 𝔰 ↑S.N η`
times `S.latticeBasis` times an integral matrix that reduces to 1 at the chosen places. The element
η is central. The finite idele `fitScale` and the basis change `fitChange` are supplied as arguments.
The former name `Fits` denoted the compatibility with the graded Hermitian space. -/
structure MatchesGradedSpace (S : BesselSeriesData E 𝔰) (V : Space E 𝔰.BesselIndex ε)
    (l : NumberField.InfinitePlace E → HCParam ε)
    (kw : NumberField.InfinitePlace E → ℕ → ℕ) (Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1))
    (η : Gf E 𝔰.κ) (fitScale : (𝔸f E)ˣ) (fitChange : GL 𝔰.BesselIndex (𝔸f E)) : Prop where
  /-- The Bessel system at each infinite place `v` has type `(l v, kw v)`. -/
  isDiscreteSeriesBessel (v : NumberField.InfinitePlace E) :
    IsDiscreteSeriesBessel (S.besselSystem v) (l v) (kw v)
  /-- The grading `Y` labels the basis of `V` in the standard way, by `besselIndexEquiv`. -/
  index_eq : Y.indexEquiv = 𝔰.besselIndexEquiv
  /-- The kernel `typeKernel l ε` is idempotent. -/
  isIdempotentKernel : IsIdempotentKernel (FormKernel.ofHC l ε)
  /-- The change of basis relative to the supplied scalar is integral and invertible. -/
  point_mem : fitChange ∈ intGL 𝔰.BesselIndex (Ô E)
  /-- The change of basis reduces to one at the chosen places. -/
  point_spec (i : Fin 2) (w : S.chosenPlaces i) :
    intGL.map (reduceAt w) ⟨fitChange, point_mem⟩ = 1
  /-- The finite point is recovered from the scaled basis and the supplied change. -/
  point_eq : V.xFin = fitScale • (toBesselH 𝔰 ↑S.N η).1 * S.latticeBasis * fitChange
  /-- The element η commutes with every element of the finite adelic unitary group on κ. -/
  central (a : Gf E 𝔰.κ) : Commute η a

/-- The principal level at the chosen places of S (integral matrices that reduce to 1 there), as an
open subgroup of the finite adelic unitary group in orthonormal local bases. -/
def stdPrincipalLevel (S : BesselSeriesData E 𝔰) : OpenSubgroup (Gf E 𝔰.BesselIndex) :=
  ⟨levelOf (fun w : Σ i : Fin 2, S.chosenPlaces i ↦ (w.2 : FinPlace E)) ⊥, isOpen_levelOf⟩

omit [HasPrimitiveRoot5040 E] in
/-- Identifies the residue group grouped by primes with the group indexed by the pairs of a
prime index and a chosen place above it. -/
def residueGLMulEquivChosenGL (S : BesselSeriesData E 𝔰) :
    S.ResidueGL ≃* (∀ w : Σ i : Fin 2, S.chosenPlaces i,
      GL 𝔰.BesselIndex (ResField (w.2 : FinPlace E))) :=
  { (Equiv.piCurry _).symm with
    map_mul' := fun _ _ ↦ rfl }

omit [HasPrimitiveRoot5040 E] in
/-- Evaluating the reindexed element at a chosen place gives its corresponding component. -/
lemma residueGLMulEquivChosenGL_apply (S : BesselSeriesData E 𝔰)
    (s : S.ResidueGL) (i : Fin 2) (w : S.chosenPlaces i) :
    S.residueGLMulEquivChosenGL s ⟨i, w⟩ = s i w := rfl

omit [HasPrimitiveRoot5040 E] in
/-- The factor `(vol J · ν) ^ (-1/2)` scaling the Poincaré map, with principal level `J` and
unipotent covolume `ν` supplied by the filling data. -/
def poincareScale (S : BesselSeriesData E 𝔰) : ℝ :=
  √(MeasureTheory.volume.real S.stdPrincipalLevel.carrier * S.unipotentCovolume)⁻¹

omit [HasPrimitiveRoot5040 E] in
/-- The scale of the Poincaré map is positive. -/
lemma poincareScale_pos (S : BesselSeriesData E 𝔰) : 0 < S.poincareScale := by
  let : IsLevel S.stdPrincipalLevel.toSubgroup :=
    inferInstanceAs (IsLevel (levelOf (n := 𝔰.BesselIndex) (fun w : Σ i : Fin 2, S.chosenPlaces i ↦
      (w.2 : FinPlace E)) ⊥))
  have h_vol : 0 < MeasureTheory.volume.real S.stdPrincipalLevel.carrier :=
    measureReal_pos_of_isLevel (K := S.stdPrincipalLevel.toSubgroup)
  exact Real.sqrt_pos.2 (inv_pos.2 (mul_pos h_vol S.unipotentCovolume_pos))

omit [HasPrimitiveRoot5040 E] in
/-- Pull back a representation of the chosen-place residue group to the group sorted by level
prime. -/
def levelRepresentation (S : BesselSeriesData E 𝔰) {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (ρ : Representation ℂ (∀ w : Σ i : Fin 2, S.chosenPlaces i,
      GL 𝔰.BesselIndex (ResField (w.2 : FinPlace E))) W) : Representation ℂ S.ResidueGL W :=
  .comp ρ S.residueGLMulEquivChosenGL.toMonoidHom

omit [HasPrimitiveRoot5040 E] in
/-- The pulled-back representation acts via the uncurried residue element. -/
@[simp] lemma levelRepresentation_apply (S : BesselSeriesData E 𝔰) {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (ρ : Representation ℂ (∀ w : Σ i : Fin 2, S.chosenPlaces i,
      GL 𝔰.BesselIndex (ResField (w.2 : FinPlace E))) W)
    (s : S.ResidueGL) : S.levelRepresentation ρ s = ρ (Sigma.uncurry s) := rfl

namespace MatchesGradedSpace

section Series

variable {S : BesselSeriesData E 𝔰} {V : Space E 𝔰.BesselIndex ε}
  {l : NumberField.InfinitePlace E → HCParam ε} {kw : NumberField.InfinitePlace E → ℕ → ℕ}
  {Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1)} {η : Gf E 𝔰.κ}
  {fitScale : (𝔸f E)ˣ} {fitChange : GL 𝔰.BesselIndex (𝔸f E)}

variable (X : S.MatchesGradedSpace V l kw Y η fitScale fitChange) (a : S.Classes × S.BesselCoord)
  (φ : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) (g : UnitaryGroups.G E ε)

/-! ### Identifying the groups of `V` and of `S` -/

section

omit [HasPrimitiveRoot5040 E]

/-- If V fits S, the Gram matrix of V is the rational Gram matrix of S. -/
theorem J_eq_ratGram (X : S.MatchesGradedSpace V l kw Y η fitScale fitChange) : V.J = S.ratGram := by
  -- Compare the two block matrices entry by entry; what is left is arithmetic of the indices.
  simp [Y.gram_eq, X.index_eq, ← ext_iff, gradedGram, Shape.besselIndexEquiv, splitGram, middleGram,
    Fin.rev, Matrix.one_apply, Nat.Prime.ne_zero]
  lia

/-- The isomorphism from the rational points of the unitary group of S onto the discrete
subgroup Γ of V, given by `UnitaryGroups.Space.ratEmbed`. -/
def ratEquiv : S.G E ≃* V.Γ :=
  MulEquiv.trans (MulEquiv.subgroupCongr (congrArg U X.J_eq_ratGram.symm))
    (V.ratEmbed.ofInjective V.ratEmbed_injective)

/-- The isomorphism, given by the point of V, from the standard adelic group of signs ε onto the
adelic points of the unitary group of S. -/
def adelicEquiv : UnitaryGroups.G E ε ≃* S.G (𝔸 E) :=
  V.toRatCoords.trans (MulEquiv.subgroupCongr (by simp [X.J_eq_ratGram, map_splitGram_ratMiddle]))

-- Keeps definitional checks from unfolding the finite sums.
/-- For γ a rational point of the unitary group of S, `X.adelicEquiv` applied to the image
`X.ratEquiv γ` of γ in Γ equals `S.ratToAdelic γ`, the diagonal embedding of γ into the adelic
group. -/
theorem adelicEquiv_ratEquiv (γ : S.G E) : X.adelicEquiv (X.ratEquiv γ) = S.ratToAdelic γ := by
  -- The conjugations by the point of `V` in `X.adelicEquiv` and in `X.ratEquiv` cancel.
  erw [V.toRatCoords.trans_apply, V.toRatCoords.apply_symm_apply]
  rfl

/-- Let the hermitian space V fit the filling data S, and let x_v be the component of the point
`V.x` at an infinite place v. Then x_vᴴ J x_v is the diagonal matrix of the signs ε, where J is the
Gram matrix of S over ℂ: ϱ hyperbolic pairs around the middle block `S.ratMiddle ℂ`. -/
theorem gram_map_evalInf_point
    (X : S.MatchesGradedSpace V l kw Y η fitScale fitChange) (v : NumberField.InfinitePlace E) :
    (GeneralLinearGroup.map (evalInf v) V.x).valᴴ * (S.ratMiddle ℂ).splitGram *
      (GeneralLinearGroup.map (evalInf v) V.x).val = signMatrix ε := by
  have h_map : (V.x.valᴴ * V.J.map toAdele * V.x.val).map (evalInf v) =
      (stdForm E ε).map (evalInf v) := by rw [V.gram_point]
  have h_star : V.x.valᴴ.map (evalInf v) = (V.x.val.map (evalInf v))ᴴ :=
    conjTranspose_map _ (by simp [Function.Semiconj])
  simpa [X.J_eq_ratGram, stdForm, signMatrix, mul_assoc, map_splitGram_ratMiddle, h_star]
    using h_map

/-- The homeomorphism from G_∞ onto ∏_v G₁, g_v ↦ d_v⁻¹x_v g_v signFrame⁻¹, with x the point of V,
d_v = `PoincareMap.BesselSeriesData.basisScaleGL` and signFrame the chosen unitary sign frame. -/
def realHomeomorph : (NumberField.InfinitePlace E → USign ε) ≃ₜ
    (NumberField.InfinitePlace E → U (𝔰.middleGram (1 : ℂ)).splitGram) :=
  -- At each place `v`, pass to `𝔰.G₁` by the frame `signFrame`, then multiply on the left by
  -- `(S.basisScaleGL v)⁻¹ * V.x * signFrame⁻¹`. Its three factors carry the form of `𝔰.G₁` in turn to that
  -- of `S`, to the diagonal form of signs `ε`, and back.
  Homeomorph.piCongrRight fun v ↦ DiscreteSeries.frameEquiv.symm.toHomeomorph.trans <|
    Homeomorph.mulLeft ⟨(S.basisScaleGL v)⁻¹ * GeneralLinearGroup.map (evalInf v) V.x * signFrame.matrix⁻¹,
      gram_mul_of_gram_eq
        (gram_mul_of_gram_eq (gram_inv_of_gram_eq
          (S.conjTranspose_basisScaleGL_mul_splitGram_mul v))
          (X.gram_map_evalInf_point v))
        (gram_inv_of_gram_eq signFrame.gram_eq)⟩

/-- The homeomorphism `X.realHomeomorph` turns left translation by g into left translation by the
infinite part of `X.adelicEquiv g`. -/
theorem realHomeomorph_mul (g' : UnitaryGroups.G E ε) :
    X.realHomeomorph (g * g').1 = S.adelicToInf (X.adelicEquiv g) * X.realHomeomorph g'.1 := by
  -- At each place both sides are products of the same change-of-basis matrices.
  ext v : 2
  have h_comp : (g.1 v).val = GeneralLinearGroup.map (evalInf v) (G.toUnitary g).val := rfl
  -- `X.adelicEquiv` is conjugation by the point of `V`, and `X.realHomeomorph` multiplies by `x`.
  let x : GL 𝔰.BesselIndex ℂ := (S.basisScaleGL v)⁻¹ * GeneralLinearGroup.map (evalInf v) V.x
  change x * signFrame.matrix⁻¹ * (signFrame.matrix * (g * g').1 v * signFrame.matrix⁻¹) =
    S.adelicToInf (X.adelicEquiv g) v * (x * signFrame.matrix⁻¹ * (signFrame.matrix * g'.1 v * signFrame.matrix⁻¹))
  simp [x, adelicToInf, adelicEquiv, U.map, U.conj, Space.toRatCoords, mul_assoc, h_comp]

/-- The isomorphism from the standard finite adelic unitary group onto that of S in the lattice
basis: conjugate by the finite point of V, change to the lattice basis, then conjugate by the
inverse of the image `PoincareMap.BesselSeriesData.inclHFin` of η, that is x ↦ ι(η)⁻¹ x ι(η). -/
def finiteEquiv : Gf E 𝔰.BesselIndex ≃* S.GFin :=
  (U.conj V.xFin (by simpa [X.J_eq_ratGram, mul_assoc, map_splitGram_ratMiddle] using
    V.gram_xFin)).trans (S.toLatticeBasis.trans (MulAut.conj (S.inclHFin η)⁻¹))

/-- On finite parts, `X.finiteEquiv` is the finite part of `X.adelicEquiv` in the lattice basis,
conjugated by the inverse of `S.inclHFin η`. -/
theorem finiteEquiv_eq_conj_adelicToFin :
    X.finiteEquiv g.2 = (S.inclHFin η)⁻¹ * S.adelicToFin (X.adelicEquiv g) * S.inclHFin η := by
  simp only [finiteEquiv, adelicToFin, MulEquiv.trans_apply, MulAut.conj_apply, inv_inv,
    MonoidHom.comp_apply, MonoidHom.coe_ofClass]
  congr 3
  ext : 2
  -- It remains to compare the matrices of the finite part in rational coordinates.
  show V.ratCoordMatrixFin g.2 = (V.ratCoordMatrix g).map Prod.snd
  exact V.ratCoordMatrixFin_snd g

/-- The given integral change of basis acts on finite points by conjugation. -/
theorem coe_finiteEquiv_eq_conj (k : Gf E 𝔰.BesselIndex) :
    (X.finiteEquiv k).val =
      fitChange * k * (fitChange)⁻¹ := by
  simp [finiteEquiv, inclHFin, BesselSeriesData.toLatticeBasis, U.conj, X.point_eq, Units.ext_iff, mul_assoc]

/-- The image of k under `PoincareMap.BesselSeriesData.MatchesGradedSpace.finiteEquiv` preserves the lattice of S if and only if k
is integral in the orthonormal local bases of V. -/
theorem finiteEquiv_mem_latticeStabilizer_iff {k : Gf E 𝔰.BesselIndex} :
    X.finiteEquiv k ∈ S.latticeStabilizer ↔ k ∈ stdLevel E 𝔰.BesselIndex := by
  let x : intGL 𝔰.BesselIndex (Ô E) := ⟨fitChange, X.point_mem⟩
  have h_conj : (X.finiteEquiv k).val = x.val * k.val * x.val⁻¹ := X.coe_finiteEquiv_eq_conj k
  change (X.finiteEquiv k).val ∈ intGL 𝔰.BesselIndex (Ô E) ↔ k.val ∈ intGL 𝔰.BesselIndex (Ô E)
  simp [h_conj, mul_mem_cancel_left, mul_mem_cancel_right]

/-- The image of k under `PoincareMap.BesselSeriesData.MatchesGradedSpace.finiteEquiv` lies in the lattice stabilizer
`PoincareMap.BesselSeriesData.latticeStabilizer` with reduction s if and only if k lies in the integral subgroup
`UnitaryGroups.stdLevel` with reduction s at the chosen places. Here s is a family of matrices over the
residue fields of these places. -/
theorem reduction_finiteEquiv_iff (k : Gf E 𝔰.BesselIndex) (s : S.ResidueGL) :
    (∃ h : X.finiteEquiv k ∈ S.latticeStabilizer, S.reduction ⟨X.finiteEquiv k, h⟩ = s) ↔
      ∃ h : k ∈ stdLevel E 𝔰.BesselIndex,
        stdLevel.reduceFamily (fun w : Σ i : Fin 2, S.chosenPlaces i ↦ (w.2 : FinPlace E)) ⟨k, h⟩ =
          Sigma.uncurry s := by
  let x : intGL 𝔰.BesselIndex (Ô E) := ⟨fitChange, X.point_mem⟩
  have hx_red (i : Fin 2) (w : S.chosenPlaces i) : intGL.map (reduceAt w) x = 1 :=
    X.point_spec i w
  have h_conj := X.coe_finiteEquiv_eq_conj
  -- Conjugation by `x` does not change the reduction at a chosen place.
  have h_red (h : X.finiteEquiv k ∈ S.latticeStabilizer) (h' : k ∈ stdLevel E 𝔰.BesselIndex)
      (i : Fin 2) (w : S.chosenPlaces i) :
      S.reduction ⟨X.finiteEquiv k, h⟩ i w =
        stdLevel.reduceFamily (fun w : Σ i, S.chosenPlaces i ↦ (w.2 : FinPlace E)) ⟨k, h'⟩
          ⟨i, w⟩ := by
    have h_int : (⟨X.finiteEquiv k, h⟩ : intGL 𝔰.BesselIndex (Ô E)) = x * ⟨k, h'⟩ * x⁻¹ :=
      Subtype.ext (h_conj k)
    -- Both reductions unfold to `intGL.map (reduceAt w)`, which sends `x` to 1.
    simpa [hx_red, mul_assoc] using! congrArg (intGL.map (reduceAt w)) h_int
  refine ⟨fun ⟨h, hs⟩ ↦ ⟨X.finiteEquiv_mem_latticeStabilizer_iff.1 h, ?_⟩,
    fun ⟨h, hs⟩ ↦ ⟨X.finiteEquiv_mem_latticeStabilizer_iff.2 h, ?_⟩⟩
  · exact funext fun ⟨i, w⟩ ↦ (h_red h _ i w).symm.trans (congrFun₂ hs i w)
  · exact funext₂ fun i w ↦ (h_red _ h i w).trans (congrFun hs ⟨i, w⟩)

/-- The reduction of the filling lattice stabiliser is onto at the chosen places of a fitting
graded space. -/
theorem reduction_surjective (X : S.MatchesGradedSpace V l kw Y η fitScale fitChange) :
    Function.Surjective S.reduction := by
  intro s
  let w (p : Σ i : Fin 2, S.chosenPlaces i) : FinPlace E := p.2.val
  let : IsConjApart w :=
    { injective := S.chosenPlaces_injective
      star_ne := fun i j h ↦ S.star_notMem_chosenPlaces (j := j.1) i.2.2 (h.symm ▸ j.2.2) }
  obtain ⟨k, -, hk⟩ := exists_reduceFamily_eq (w := w) (n := 𝔰.BesselIndex) (Sigma.uncurry s)
  obtain ⟨h_mem, h_reduction⟩ := (X.reduction_finiteEquiv_iff k.val s).2 ⟨k.property, hk⟩
  exact ⟨⟨X.finiteEquiv k.val, h_mem⟩, h_reduction⟩

/-- An element k lies in the principal level `S.stdPrincipalLevel`, taken in orthonormal local
bases, if and only if its image under `PoincareMap.BesselSeriesData.MatchesGradedSpace.finiteEquiv` lies in the principal level
`S.principalLevel`, taken in the lattice basis of S. -/
theorem mem_stdPrincipalLevel_iff {k : Gf E 𝔰.BesselIndex} :
    k ∈ S.stdPrincipalLevel ↔ X.finiteEquiv k ∈ S.principalLevel :=
  mem_levelOf.trans (by simp [principalLevel, reduction_finiteEquiv_iff])

end

end Series

end MatchesGradedSpace

end PoincareMap.BesselSeriesData

end PoincareSeries

end
