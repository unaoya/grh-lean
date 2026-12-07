module

public import GaloisRepresentations.Existence.Cohomology.ProperBaseChange.PlaceSpace
public import GaloisRepresentations.Existence.Cohomology.Etale.EllAdicCohomology
public import GaloisRepresentations.Existence.Cohomology.Etale.RelativeChains
public import GaloisRepresentations.Existence.General.Geometry.GeometricPoints
public import GaloisRepresentations.Existence.General.Geometry.PointsOfProperSchemes
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyAsExt
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyFunctoriality
public import GaloisRepresentations.Existence.Cohomology.Etale.TestCohomology
public import GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ProperFunctors

/-!
# Transfer along Galois coverings

Use transfer on cohomology for a Galois covering of a proper functor.

## Relation to the literature

Source: variant of known. Artin, SGA 4, Exp. XII (1973). The proper functors here are tested on rings.
-/

open ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge

namespace Existence.Variety
end Existence.Variety

@[expose] public section

/-! ## Transfer for Galois coverings -/

section Transfer

open CategoryTheory AlgebraicGeometry Fintype Set

attribute [local instance low] Fintype.ofFinite

open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety in
/-- Let `c : W ⟶ Y` be a Galois covering of proper `R`-schemes (`IsGaloisCovering`: `Δ` acts on `W`
over `Y` through `a`, `c` is onto, and `Δ` acts simply transitively on fibres over fields of
characteristic zero), and `Ω` the fixed algebraic closure of `ℚ` as an `R`-algebra. After base
change to `Ω` (`geomPoints`), `c` has dense image for locally constant `Λ`-valued coefficients. -/
lemma Existence.Variety.IsGaloisCovering.hasCohomDenseImage_geomPoints {R : CommRingCat}
    [Algebra R Ω] {W Y : Over (Spec R)} {c : W ⟶ Y} {Δ : FiniteGrp.{0}} {a : Δ →* End W}
    [IsProper W.hom] [IsProper Y.hom] (h : IsGaloisCovering c a) (Λ : Ab.{0}) :
    HasCohomDenseImage Λ ((geomPoints R Ω).map c) := by
  -- `W`, `Y` are proper, so it suffices that `c` is onto on geometric points.
  refine ((isProperOver_pointsToBase _).baseChange _).hasCohomDenseImage_of_surjective
    ((isProperOver_pointsToBase _).baseChange _) fun k _ _ ⟨⟨⟨y_pt⟩, ω⟩, hy⟩ ↦ ?_
  -- lift the scheme point `y_pt` of `Y` to a point `x` of `W`, and keep the map `ω` out of `Ω`
  obtain ⟨x, hx⟩ : ∃ x : Spec (CommRingCat.of k) ⟶ W.left, x ≫ c.left = y_pt :=
    exists_point_over _ (h.surjective.surj _)
  have h_over : x ≫ W.hom = y_pt ≫ Y.hom := by simp [← hx]
  have h_base : (pointsToBase W.hom).app (CommRingCat.of k) ⟨x⟩ =
      (pointsToBase Y.hom).app (CommRingCat.of k) ⟨y_pt⟩ :=
    congr(ULift.up (Spec.preimage $h_over))
  exact ⟨⟨(⟨x⟩, ω), h_base.trans hy⟩, Subtype.ext (Prod.ext (congrArg ULift.up hx) rfl)⟩

open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety in
/-- Let `c : W ⟶ Y` be a Galois covering of `R`-schemes with finite group `Δ` and `W` proper. After
base change to `Ω` (`geomPoints`), the pairs in `W ×_Y W` whose `Δ`-orbits agree up to a permutation
of `Δ` (`permutedPairs`) are dense, for locally constant `Λ`-valued coefficients. -/
lemma Existence.Variety.IsGaloisCovering.isCohomDense_permutedPairs {R : CommRingCat}
    [Algebra R Ω] {W Y : Over (Spec R)} {c : W ⟶ Y} {Δ : FiniteGrp.{0}} {a : Δ →* End W}
    [IsProper W.hom] (h : IsGaloisCovering c a) (Λ : Ab.{0}) :
    IsCohomDense (locConstCoeff Λ)
      (permutedPairs (fun g : Δ ↦ mapOnTests ((geomPoints R Ω).map (a g).asHom))
        (mapOnTests ((geomPoints R Ω).map c))) := by
  -- It suffices to treat points `x` in which the `g (x i)` keep the coincidences of the
  -- `g (z i)` for a geometric point `z` of `W ×_Y W`. Now `z 1 = d (z 0)` for some `d ∈ Δ`,
  -- so `g (z 1) = (g * d) (z 0)`, the same holds for `x`, and `· * d` permutes `Δ`.
  refine ((isProperOver_pointsToBase _).baseChange _).isCohomDense_of_coincidences
    (fun g : Fin 2 × Δ ↦
      cech.proj ((geomPoints R Ω).map c) 1 g.fst ≫ (geomPoints R Ω).map (a g.snd).asHom)
    fun {k} _ _ z B x hx ↦ ?_
  -- the scheme points `z₀ z₁` of `W` of the two components of `z`, which lie over one point of
  -- `Y` and carry the same map out of `Ω`
  set z₀ : Spec (CommRingCat.of k) ⟶ W.left := (z.val 0).val.fst.down
  set z₁ : Spec (CommRingCat.of k) ⟶ W.left := (z.val 1).val.fst.down
  have h_over : z₀ ≫ c.left = z₁ ≫ c.left := congr($(z.property 0 1).val.fst.down)
  have h_ω : (z.val 0).val.snd = (z.val 1).val.snd := congr($(z.property 0 1).val.snd)
  have h_charZero : CharZero k := (z.val 0).val.snd.down.hom.toAlgebra.charZero_of_charZero
  obtain ⟨d, hd, -⟩ : ∃! d : Δ, z₀ ≫ (a d).asHom.left = z₁ := h.torsor k z₀ z₁ h_over
  have h_mul (g : Δ) : z₀ ≫ (a (g * d)).asHom.left = z₁ ≫ (a g).asHom.left := by
    rw [map_mul, End.mul_asHom, Over.comp_left, ← Category.assoc, hd]
  refine ⟨Equiv.mulRight d, fun g ↦ ?_⟩
  -- at `z`, the maps indexed by `(0, g * d)` and `(1, g)` agree, hence also at `x`
  have h_z : ((geomPoints R Ω).map (a (g * d)).asHom).app _ (z.val 0) =
      ((geomPoints R Ω).map (a g).asHom).app _ (z.val 1) :=
    Subtype.ext (Prod.ext (congrArg ULift.up (h_mul g)) h_ω)
  exact (hx (0, g * d) (1, g) h_z).symm

open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety in
open TensorProduct in
/-- Let `c : W ⟶ Y` be a Galois covering of proper `R`-schemes with finite group `Δ` acting through
`a` (`IsGaloisCovering`: `Δ` acts over `Y`, `c` is onto, and `Δ` acts simply transitively on the
fibres over fields of characteristic zero), `Ω` the fixed algebraic closure of `ℚ` as an `R`-algebra
and `ℓ` a prime. Then pull-back along `c` on `ℓ`-adic cohomology `ellAdicCohom R Ω n` is (a)
injective, and (b) every class on `W` fixed by `Δ` lies in its image. -/
lemma Existence.Variety.ellAdicCohom.transfer {R : CommRingCat} [Algebra R.carrier Ω]
    {W Y : Over (Spec R)} {c : W ⟶ Y} {Δ : FiniteGrp.{0}} {a : Δ.toGrp →* End W} [IsProper W.hom]
    [IsProper Y.hom] (h : IsGaloisCovering c a) (ℓ : ℕ) [ThePrime ℓ] (n : ℕ) :
    Function.Injective ((ellAdicCohom (ℓ := ℓ) R Ω n).map c.op) ∧
    ∀ y : (ellAdicCohom (ℓ := ℓ) R Ω n).obj (Opposite.op W),
      (∀ g : Δ.toGrp, (ellAdicCohom (ℓ := ℓ) R Ω n).map (a g).asHom.op y = y) →
        y ∈ range ((ellAdicCohom (ℓ := ℓ) R Ω n).map c.op) := by
  -- On the free abelian functors of points, `exists_transfer_map` factors `c = m ≫ l` and
  -- `∑ g = m ≫ ν` with `ν ≫ c = |Δ| • l`. Two density conditions make `l^*` bijective; then
  -- `N = |Δ|⁻¹ ν^*` has `N ∘ c^* = l^*`, and `m^* ∘ N` is the average over `Δ`.
  -- each element of `Δ` acts over `Y`
  have h_comm (g : Δ.toGrp) :
      (geomPoints R Ω ⋙ onTests).map (a g).asHom ≫ (geomPoints R Ω ⋙ onTests).map c =
        (geomPoints R Ω ⋙ onTests).map c := by
    rw [← Functor.map_comp, h.comp_eq g]
  obtain ⟨Q, m, l, ν, h_ml, h_mν, h_νc, h_eqv⟩ := exists_transfer_map h_comm
  dsimp [ellAdicCohom] at *
  -- By `h_eqv`, `l` is an equivalence for `𝔽_ℓ`-coefficients, as two subfunctors are dense: the
  -- image of `c`, and the pairs in `W ×_Y W` whose `Δ`-orbits agree up to a permutation.
  have h_bij : Function.Bijective (ellAdicPull (ℓ := ℓ) n l) :=
    (h_eqv (locConstCoeff ⟨ZMod ℓ⟩) (h.hasCohomDenseImage_geomPoints _)
      (h.isCohomDense_permutedPairs _)).bijective_ellAdicPull
  let N : ℚ_[ℓ] ⊗[ℤ_[ℓ]] H (freeAb.obj (testIncl ⋙ (geomPoints R Ω).obj W)) ellAdicCoeff n →ₗ[ℚ_[ℓ]]
      ℚ_[ℓ] ⊗[ℤ_[ℓ]] H Q ellAdicCoeff n :=
    (card Δ : ℚ)⁻¹ • ellAdicPull n ν
  have h_left
      (x : ℚ_[ℓ] ⊗[ℤ_[ℓ]] H (freeAb.obj (testIncl ⋙ (geomPoints R Ω).obj Y)) ellAdicCoeff n) :
      N (ellAdicPull n (freeAb.map (mapOnTests ((geomPoints R Ω).map c))) x) =
        ellAdicPull n l x := by
    simp [N, ellAdicPull.comp, ← Nat.cast_smul_eq_nsmul ℚ, h_νc]
  refine ⟨fun x x' hx ↦ h_bij.injective ?_, fun y hy ↦ ?_⟩
  · -- `l^* x = N (c^* x) = N (c^* x') = l^* x'`
    exact (h_left x).symm.trans ((congrArg N hx).trans (h_left x'))
  obtain ⟨x, hx⟩ : N y ∈ range (ellAdicPull n l) := h_bij.surjective (N y)
  -- `c^* x = m^* (l^* x) = m^* (N y)` is the average of the `g^* y = y`
  have h_pull : ellAdicPull n m (ellAdicPull n l x) = ellAdicPull n (m ≫ l) x :=
    ellAdicPull.comp m l x
  rw [h_ml] at h_pull
  refine ⟨x, h_pull.symm.trans ?_⟩
  have hy_fixed : ∀ g : Δ.toGrp,
      ellAdicPull n (freeAb.map (testIncl.whiskerLeft ((geomPoints R Ω).map (a g).asHom))) y =
        y := hy
  simp [N, ellAdicPull.comp, ← Nat.cast_smul_eq_nsmul ℚ, hx, h_mν, hy_fixed]

end Transfer
