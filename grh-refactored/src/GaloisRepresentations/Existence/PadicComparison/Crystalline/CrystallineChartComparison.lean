module

public import GaloisRepresentations.Existence.PadicComparison.Crystalline.DividedPowerEnvelope
public import GaloisRepresentations.Existence.Cohomology.Etale.ChartedSchemes
public import GaloisRepresentations.Existence.PadicComparison.Primitive.PeriodCoefficients
public import GaloisRepresentations.Existence.PadicComparison.Crystalline.ComparisonMap
public import GaloisRepresentations.Existence.Cohomology.Etale.AdditiveYoneda
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyAsExt
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyFunctoriality

/-!
# Crystalline comparison on toric charts

Compatible systems of roots of a unit form a line. Applying this one
coordinate at a time gives comparison on charts étale over a torus.

## Relation to the literature

Source: variant of known. Bhatt–Morrow–Scholze, *Integral p-adic Hodge theory*,
2018, Theorem 1.1(i), following Faltings, *Crystalline cohomology and p-adic
Galois representations*, 1989. This comparison is on p-adic tests and uses
p-complete torsion-free algebras modulo the divided-power ideal.

For the site see Bhatt, *Prismatic F-gauges*, 2022, Remark 2.5.12. For the
line argument see Andreatta–Brinon, *Acyclicité géométrique de B_cris
relatif*, 2013.
-/

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields PadicHodge Selmer ThetaFunction UnitaryGroups

@[expose] public section

noncomputable section

namespace Existence.Variety
open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety Selmer.Variety UnitaryGroups.Variety

/-!
## Root systems of a unit form a line on p-torsion-free p-complete A_max-algebras

Here 𝔡(D) is the ideal `Existence.Variety.pdIdeal` of the x with n! ∣ x^n for all n, and a unit is taken
in D/𝔡(D).
-/

section CrystallineLines

open Nat AddMonoidAlgebra CategoryTheory Function Period SModEq WittVector NNRat Envelope

variable {p : ℕ} [ThePrime p]
/-- Let a ∈ ℚ≥0 have denominator greater than 1, so that a is not an integer. Then
p · ([ε^a] − 1) divides μ = [ε] − 1 in A_max, where [ε^a] is the Teichmüller lift of ε^a
(`Existence.Variety.epsPowNNRat`) mapped from A_inf to A_max by the algebra structure that
`CrysPeriodAlgebra` fixes. -/
lemma CrysPeriodAlgebra.p_mul_teichmuller_sub_one_dvd {p : ℕ} [ThePrime p] [h : CrysPeriodAlgebra]
    {a : ℚ≥0} (ha : 1 < a.den) :
    ↑p * (algebraMap Ainf Amax (teichmuller p (epsPowNNRat (Multiplicative.ofAdd a))) - 1) ∣
      algebraMap Ainf Amax mu := by
  -- Let `a = m / l` in lowest terms and `x = [ε ^ (1 / l)]`. Then `[ε ^ a] - 1` and `μ` are
  -- `x - 1` times `∑ i < m, x ^ i` and `∑ i < l, x ^ i`; `θ x` is a primitive `l`-th root of unity.
  let x : Ainf := teichmuller p (epsPowNNRat (.ofAdd (a.den : ℚ≥0)⁻¹))
  let ι : Ainf →+* Amax := algebraMap Ainf Amax
  have h_prim : IsPrimitiveRoot (epsPow (Multiplicative.ofAdd (a.den : ℚ)⁻¹)).untilt a.den := by
    simpa using isPrimitiveRoot_untilt_epsPow (.ofAdd (a.den : ℚ)⁻¹)
  -- `θ` kills the sum of `l` terms, so `ξ` divides it, and `p` divides the image of `ξ`
  have h_theta : theta (∑ i ∈ Finset.range a.den, x ^ i) = 0 := by
    simpa [x, theta_teichmuller] using h_prim.geom_sum_eq_zero ha
  have h_den : ↑p ∣ ι (∑ i ∈ Finset.range a.den, x ^ i) :=
    h.dvd_xi.trans (map_dvd ι (theta_eq_zero_iff_xi_dvd.mp h_theta))
  -- the sum of `m` terms is a cyclotomic unit modulo the divided power ideal, hence a unit
  have h_num_mod : IsUnit (pdQuotientMk Amax (∑ i ∈ Finset.range a.num, ι x ^ i)) := by
    simpa [x, ι, integersToPdQuotient_untilt] using!
      (h_prim.geom_sum_isUnit ha a.coprime_num_den).map integersToPdQuotient
  have h_num : IsUnit (∑ i ∈ Finset.range a.num, ι x ^ i) :=
    h.isLocalHom_pdQuotientMk.map_nonunit _ h_num_mod
  have h_dvd_pow : p * (ι x ^ a.num - 1) ∣ ι x ^ a.den - 1 := by
    simpa [geom_sum_mul] using mul_dvd_mul h_den (h_num.mul_left_dvd.mpr (refl (ι x - 1)))
  -- `x ^ m = [ε ^ a]` and `x ^ l = [ε]`
  have h_pow_num : ι x ^ a.num = ι (teichmuller p (epsPowNNRat (.ofAdd a))) := by
    simp [x, ι, ← map_pow, ← ofAdd_nsmul, ← cast_def, ← division_def]
  have h_pow_den : ι x ^ a.den - 1 = ι mu := by
    simp [x, ι, ← epsPow_one, ← map_pow, ← ofAdd_nsmul, mu]
  rwa [h_pow_num, h_pow_den] at h_dvd_pow

/-- The split of c ∈ ℚ≥0 into its fractional part c − ⌊c⌋, in [0, 1), and its integral part ⌊c⌋. -/
private def _root_.NNRat.equivIcoProdNat : ℚ≥0 ≃ Set.Ico (0 : ℚ≥0) 1 × ℕ where
  toFun c := (⟨c - ⌊c⌋₊, by simp [tsub_lt_iff_left, floor_le, lt_floor_add_one]⟩, ⌊c⌋₊)
  invFun := fun (a, n) ↦ a + n
  left_inv := by aesop_cat (add simp floor_le)
  right_inv := by aesop_cat (add simp [floor_add_natCast, floor_le])

/-- For t in a p-torsion-free p-complete A_max-algebra A, the element t − v of A[ℚ≥0], where
`single a 1` stands for v^a. -/
private abbrev lineGen {A : CrysTest Amax} (t : A.obj) : A.obj[ℚ≥0] := single 0 t - single 1 1

/-- The divided power envelope of A[ℚ≥0] along t − v (`lineGen`). -/
private abbrev lineEnvelope {A : CrysTest Amax} (t : A.obj) : CrysTest Amax :=
  Envelope _ {lineGen t}

/-- The map from A to the envelope `lineEnvelope t`. -/
private abbrev lineEnvelope.incl {A : CrysTest Amax} (t : A.obj) : A ⟶ lineEnvelope t :=
  ⟨CommAlgCat.ofHom (Algebra.algHom ..)⟩

/-- The character a ↦ v^a of ℚ≥0 in the envelope `lineEnvelope t`. -/
private abbrev lineEnvelope.var {A : CrysTest Amax} (t : A.obj) :
    Multiplicative ℚ≥0 →* (lineEnvelope t).obj :=
  (algebraMap A.obj[ℚ≥0] (lineEnvelope t).obj).toMonoidHom.comp (of A.obj ℚ≥0)

/-- In the envelope `lineEnvelope t`, the variable v and t agree modulo 𝔡, because t − v has
divided powers there. -/
private lemma pdQuotientMk_lineEnvelope_var_ofAdd_one {A : CrysTest Amax} (t : A.obj) :
    pdQuotientMk (lineEnvelope t).obj (lineEnvelope.var t (.ofAdd 1)) =
      pdQuotientMk (lineEnvelope t).obj (algebraMap A.obj (lineEnvelope t).obj t) := by
  have h_sub_mem : algebraMap A.obj (lineEnvelope t).obj t - lineEnvelope.var t (.ofAdd 1) ∈
      pdIdeal (lineEnvelope t).obj := by
    simpa [lineGen] using! algebraMap_mem_pdIdeal (A.obj[ℚ≥0]) {lineGen t} rfl
  exact (Ideal.Quotient.eq.mpr h_sub_mem).symm

/-- The point of the root systems of t modulo 𝔡 at the envelope `lineEnvelope t`: the variable v
modulo 𝔡, and the map from A. -/
private abbrev lineEnvelope.point [CrysPeriodAlgebra] {A : CrysTest Amax} (t : A.obj) :
    (TimesBNat.incl _ ⋙ compatibleRootsAt (pdReduction integersToPdQuotient) ⟨⟦t⟧⟩)
      (lineEnvelope t) :=
  ⟨(⟨(pdQuotientMk _).toMonoidHom.comp (lineEnvelope.var t)⟩, ⟨lineEnvelope.incl t⟩),
    congrArg ULift.up (pdQuotientMk_lineEnvelope_var_ofAdd_one t)⟩

/-- The envelope `lineEnvelope t` with its point `lineEnvelope.point t` represents the root systems
of t modulo 𝔡: for every p-torsion-free p-complete A_max-algebra B, a map f : A → B with a
character of ℚ≥0 in B/𝔡(B) whose value at 1 is f(t) modulo 𝔡 comes from exactly one map from the
envelope to B. -/
private lemma bijective_pointMap_lineEnvelope_point [CrysPeriodAlgebra]
    {A : CrysTest Amax} (t : A.obj) (B : CrysTest Amax) :
    Bijective (pointMap (lineEnvelope.point t) B) := by
  let z : A[ℚ≥0] := lineGen t
  let E : CrysTest Amax := lineEnvelope t
  let i : A ⟶ E := lineEnvelope.incl t
  let v : Multiplicative ℚ≥0 →* E := lineEnvelope.var t
  refine (bijective_iff_existsUnique _).2 ?_
  rintro ⟨⟨⟨w⟩, ⟨f⟩⟩, hw⟩
  -- a root system in `B / 𝔡` lifts uniquely to `χ` in `B`; `(f, χ)` factors uniquely through `E`
  obtain ⟨χ, rfl⟩ := B.property.monoidHom_lift_bijective.surjective w
  have h_diff_mem : f.hom.hom t - χ (.ofAdd 1) ∈ pdIdeal B :=
    SModEq.sub_mem.mp (ULift.ext_iff.mp hw).symm
  have h_lift_mem : ∀ y ∈ ({z} : Set A[ℚ≥0]),
      liftNCAlgHom f.hom.hom χ (fun _ _ ↦ Commute.all _ _) y ∈ pdIdeal B := by
    simpa [z, lineGen] using h_diff_mem
  obtain ⟨g, hg, g_unique⟩ :=
    existsUnique_lift _ {z} (liftNCAlgHom f.hom.hom χ fun _ _ ↦ Commute.all _ _) h_lift_mem
  have hg_v : MonoidHom.comp g.hom.hom v = χ := by
    ext a
    exact (DFunLike.congr_fun hg _).trans (by simp)
  have hg_i : i ≫ g = f := by
    ext c
    exact (DFunLike.congr_fun hg _).trans (by simp)
  subst hg_v hg_i
  refine ⟨⟨g⟩, rfl, ?_⟩
  rintro ⟨g'⟩ hg'
  -- `g'` agrees with `g` on `v`, because lifts of root systems are unique, and on `A`
  obtain ⟨h_roots, h_maps⟩ := Prod.ext_iff.mp (Subtype.ext_iff.mp hg')
  have h_roots_mod : (pdQuotientMk B).toMonoidHom.comp (MonoidHom.comp g'.hom.hom v) =
      (pdQuotientMk B).toMonoidHom.comp (MonoidHom.comp g.hom.hom v) :=
    congrArg ULift.down h_roots
  have hv : MonoidHom.comp g'.hom.hom v = MonoidHom.comp g.hom.hom v :=
    B.property.monoidHom_lift_bijective.injective h_roots_mod
  have hi : i ≫ g' = i ≫ g := congrArg ULift.down h_maps
  refine congrArg ULift.up (g_unique g' ?_)
  rw [← hg]
  exact algHom_ext' hv (congrArg (·.hom.hom) hi)

/-- Let t ∈ A be a unit modulo 𝔡(A), E = `lineEnvelope t` with the map i from A and the variable
v, and γ an endomorphism of E that fixes A (`hγ_fix`) and multiplies v^a by [ε^a] for every
a ∈ ℚ≥0 (`hγ_v`). Then B_max ⊗ − (`crysPeriodCoeff`) turns i and γ into a Koszul-exact pair. -/
private lemma koszulExact_lineEnvelope {p : ℕ} [ThePrime p] [h : CrysPeriodAlgebra]
    {A : CrysTest Amax} {t : A.obj} (ht : IsUnit (pdQuotientMk A.obj t))
    (γ : lineEnvelope t ⟶ lineEnvelope t)
    (hγ_fix : (lineEnvelope.incl t ≫ γ).hom.hom = (lineEnvelope.incl t).hom.hom)
    (hγ_v : MonoidHom.comp γ.hom.hom (lineEnvelope.var t) =
      (algebraMap Amax (lineEnvelope t).obj).toMonoidHom.comp
        ((algebraMap Ainf Amax).toMonoidHom.comp ((teichmuller p).comp epsPowNNRat)) *
        lineEnvelope.var t) :
    KoszulExact (crysPeriodCoeff.map (lineEnvelope.incl t)) (crysPeriodCoeff.map γ) := by
  let z : A[ℚ≥0] := lineGen t
  let E : CrysTest Amax := lineEnvelope t
  -- the algebra structures on `E` are fixed once, so that later steps do not search for them
  let algebra_A_E : Algebra A E := inferInstance
  let algebra_preEnvelope_E : Algebra (preEnvelope {z}) E := inferInstance
  let v : Multiplicative ℚ≥0 →* E := lineEnvelope.var t
  let e : Multiplicative ℚ≥0 →* Amax :=
    (algebraMap Ainf Amax).toMonoidHom.comp ((teichmuller p).comp epsPowNNRat)
  let γ' : E →ₐ[A] E := ⟨γ.hom.hom, fun c ↦ DFunLike.congr_fun hγ_fix c⟩
  -- the basis `v ^ a * y n` of the uncompleted envelope, with `z ^ n = n ! * y n`
  obtain ⟨y, b, hb, hz⟩ : ∃ (y : ℕ → preEnvelope {z})
      (b : Module.Basis (Set.Ico (0 : ℚ≥0) 1 × ℕ) A (preEnvelope {z})),
      (∀ a n, b (a, n) = algebraMap A[ℚ≥0] _ (single (a : ℚ≥0) 1) * y n) ∧
        ∀ n, algebraMap A[ℚ≥0] _ z ^ n = n ! * y n :=
    exists_preEnvelope_basis A z ((basis ..).reindex NNRat.equivIcoProdNat) (single · 1)
      (by simp [NNRat.equivIcoProdNat]) rfl
  have v_unit_mod : IsUnit (pdQuotientMk E (v (.ofAdd 1))) := by
    rw [pdQuotientMk_lineEnvelope_var_ofAdd_one t]
    exact ht.map (pdQuotientMap _)
  have v_unit : IsUnit (v (.ofAdd 1)) := E.property.isLocalHom_pdQuotientMk.map_nonunit _ v_unit_mod
  -- apply `koszulExact_pd_line` with `q = μ` and `η = [ε ^ a] - 1`; for `0 < a < 1`, `p * η`
  -- divides `μ`
  refine koszulExact_pd_line A E isCompletionBijective_completion (b := b)
    (u := fun a ↦ v (.ofAdd (a : ℚ≥0))) (y := fun n ↦ algebraMap _ E (y n)) (t := t)
    (fun a n ↦ ?_) (fun n ↦ ?_) v_unit rfl
    h.p_cube_dvd_mu h.isUnit_mu γ' ?_ fun a ha ↦ ⟨e (.ofAdd (a : ℚ≥0)) - 1, ?_, ?_⟩
  · -- `hb`: the basis is `v ^ a` times the divided powers `y n`
    exact (congrArg (algebraMap (preEnvelope {z}) E) (hb a n)).trans (map_mul ..)
  · -- `hy`: `(t - v) ^ n = n ! * y n`
    have hz_E : algebraMap A[ℚ≥0] E z = algebraMap A E t - v (.ofAdd 1) := map_sub ..
    simpa [← hz_E] using! congrArg (algebraMap (preEnvelope {z}) E) (hz n)
  · -- `hγv`: `γ v = (μ + 1) • v`, as `[ε] = μ + 1`
    have h_one : γ' (v (.ofAdd 1)) = algebraMap Amax E (e (.ofAdd 1)) * v (.ofAdd 1) :=
      DFunLike.congr_fun hγ_v _
    simpa [e, ← epsPow_one, mu, Algebra.smul_def] using h_one
  · -- `hγu`: `γ (v ^ a) = (η + 1) • v ^ a` with `η = [ε ^ a] - 1`
    have h_a : γ' (v (.ofAdd (a : ℚ≥0))) =
        algebraMap Amax E (e (.ofAdd (a : ℚ≥0))) * v (.ofAdd (a : ℚ≥0)) :=
      DFunLike.congr_fun hγ_v _
    simpa [Algebra.smul_def] using h_a
  · -- `hγu`: `p * η` divides `μ`, as `a` lies strictly between `0` and `1` and is not an
    -- integer
    obtain ⟨-, h_lt_one⟩ : 0 ≤ (a : ℚ≥0) ∧ (a : ℚ≥0) < 1 := a.property
    have h_den : 1 < (a : ℚ≥0).den := by
      refine Nat.lt_of_le_of_ne (a : ℚ≥0).den_pos fun h_den_eq ↦ ha ?_
      simpa [← h_den_eq, lt_def, num] using h_lt_one
    exact h.p_mul_teichmuller_sub_one_dvd h_den

/-- Let A be a p-torsion-free p-complete A_max-algebra (with the standing structure
`CrysPeriodAlgebra`) and y a unit of A/𝔡(A), where 𝔡 is the ideal `Existence.Variety.pdIdeal` and
`pdReduction` sends D to D/𝔡(D), an O_C-algebra through `integersToPdQuotient`. On such algebras D,
let Y(D) be the pairs of a map f : A → D and a character s : ℚ≥0 → D/𝔡(D) with s(1) = f(y), with the
twist multiplying s by the image of a ↦ (ε^a)^♯. Then forgetting s induces a bijection, in every
degree, from the cohomology of Hom(A, −) to that of Y on the product with Bℕ (the homotopy quotient
by the twist), with coefficients D ↦ B_max ⊗_{A_max} D (`crysPeriodCoeff`). -/
lemma compatibleRootsAreLines_crysTest {p : ℕ} [ThePrime p] [h : CrysPeriodAlgebra] :
    CompatibleRootsAreLines crysPeriodCoeff (pdReduction integersToPdQuotient) := by
  -- Write `𝔡` for the divided power ideal `pdIdeal`. The root systems of `t` modulo `𝔡` are
  -- represented by the divided power envelope `E` of `A[v ^ ℚ≥0]` along `z = t - v`. It has the
  -- topological basis `v ^ a * z ^ n / n !`, `0 ≤ a < 1`, and the twist `γ` multiplies `v ^ a` by
  -- `[ε ^ a]`; `koszulExact_lineEnvelope` gives the exactness that `IsLine.of_acyclic` asks for.
  rintro A ⟨⟨t⟩⟩ ht
  let E : CrysTest Amax := lineEnvelope t
  let i : A ⟶ E := lineEnvelope.incl t
  let v : Multiplicative ℚ≥0 →* E := lineEnvelope.var t
  let x : (TimesBNat.incl _ ⋙ compatibleRootsAt (pdReduction integersToPdQuotient) ⟨⟦t⟧⟩) E :=
    lineEnvelope.point t
  have x_univ : ∀ B : CrysTest Amax, Bijective (pointMap x B) :=
    bijective_pointMap_lineEnvelope_point t
  -- the twist of the universal point is induced by an endomorphism `γ` of `E`
  obtain ⟨⟨γ⟩, hγ⟩ := (x_univ E).surjective ((TimesBNat.shiftEnd _ 1).asHom.app E x)
  obtain ⟨hγ_roots, hγ_maps⟩ := Prod.ext_iff.mp (Subtype.ext_iff.mp hγ)
  refine .of_acyclic (ψ := 𝟭 _) (F' := crysPeriodCoeff) (isoOfAppBijective _ x_univ)
    (IsCohomEquiv.of_isIso _).bij i γ (fun D f ↦ rfl) ⟨uliftCoyonedaEquiv.injective hγ⟩ ?_
  -- `γ (v ^ a) = [ε ^ a] * v ^ a`: this holds modulo `𝔡`, and lifts of root systems are unique
  let e : Multiplicative ℚ≥0 →* Amax :=
    (algebraMap Ainf Amax).toMonoidHom.comp ((teichmuller p).comp epsPowNNRat)
  have hγ_v : MonoidHom.comp γ.hom.hom v = (algebraMap Amax E).toMonoidHom.comp e * v := by
    refine E.property.monoidHom_lift_bijective.injective (MonoidHom.ext fun a ↦ ?_)
    refine (DFunLike.congr_fun (congrArg ULift.down hγ_roots) a).trans ?_
    exact congrArg (pdQuotientMap _ · * _) (integersToPdQuotient_untilt _)
  -- `γ` fixes the image of `A`
  have hγ_i : i ≫ γ = i := congrArg ULift.down hγ_maps
  exact koszulExact_lineEnvelope ht γ (by rw [hγ_i]) hγ_v

end CrystallineLines

/-!
## The comparison on a chart étale over a torus

A root system of t is a character of ℚ≥0 with value t at 1.
-/

section CrystallineChart

open CategoryTheory AddMonoidAlgebra CommRingCat RingHom TensorProduct Function
  Algebra.TensorProduct MvPolynomial Fin Comparison TimesBNat Functor ULift

variable {p : ℕ} [ThePrime p]

/-- Let P be a closed class of functors from C × Bℕ to abelian groups (`IsClosedClass`: P holds
for zero objects, and along a short exact sequence whose first term is in P, the middle term is in
P exactly when the last one is). If P holds for the free abelian group functor of Y × ℕ (Y
restricted to C, times ℕ with its shift), then it holds for that of Y: the short exact sequence
`TimesBNat.shortExact_induced` resolves ℤ[Y] by two copies of ℤ[Y × ℕ]. -/
lemma IsClosedClass.of_prod_nat {C : Type 1} [Category C] {P : (TimesBNat C ⥤ Ab) → Prop}
    (hP : IsClosedClass P) {Y : TimesBNat C ⥤ Type 1}
    (h : P (freeAb (MonoidalCategory.tensorObj (TimesBNat.fst C ⋙ incl C ⋙ Y) natWithShift))) :
    P (freeAb Y) := by
  obtain ⟨-, h_two_of_three⟩ := hP
  obtain ⟨w, h_exact⟩ := shortExact_induced Y
  exact (h_two_of_three _ h_exact h).mp h

variable {C C' : Type 1} [Category C] [Category C']
  {F : AbFunctor C} {F' : AbFunctor C'} {c : Comparison (C := C) (C' := C') F F'}
  {ψ : C ⥤ CommAlg OC} {ψ' : C' ⥤ CommAlg OC} {η : ψ' ⟶ c.functor ⋙ ψ} in
/-- Let c be a comparison from F on C to F' on C' (a functor φ : C' ⥤ C with a map of coefficients),
ψ and ψ' functors to O_C-algebras with η : ψ' ⟶ φ ⋙ ψ, and U a functor on O_C-algebras. Let t₁, …,
t_n be unit-valued functions on U (`h_unit`), x a point of U(T), and r_i root systems of the t_i(x),
that is, characters of ℚ≥0 with r_i(1) = t_i(x) (`h_root`). Suppose that T, with x and the r_i,
represents the points y of U together with root systems s_i of the t_i(y) (`h_rep`). Suppose root
systems form lines (`CompatibleRootsAreLines`) for ψ with F and for ψ' with F': for each unit of
ψ(A), projecting its root systems to Hom(A, −) is bijective on cohomology. Then bijectivity of c on
the functor represented by T (`hT`) implies bijectivity on U. Here c is bijective on P when the maps
Hⁿ(ψ ⋙ P, F) → Hⁿ(ψ' ⋙ P, F') induced along η are bijective for all n. -/
lemma Comparison.IsBijective.isBijectiveOn_of_compatibleRoots {n : ℕ} {U : CommAlg OC ⥤ Type 1}
    {T : CommAlg OC} (h_lines : CompatibleRootsAreLines F ψ)
    (h_lines' : CompatibleRootsAreLines F' ψ')
    (hT : c.IsBijectiveOn η (reprBy T)) (t : Fin n → (U ⟶ underlyingSet))
    (x : (fun X : Type 1 ↦ X) (U.obj T))
    (r : Fin n → Multiplicative ℚ≥0 →* T)
    (h_unit : ∀ (i : Fin n) (A : CommAlg OC) (y : (fun X : Type 1 ↦ X) (U.obj A)),
      IsUnit (t i A y).down)
    (h_root : ∀ i : Fin n, ⟨r i (Multiplicative.ofAdd 1)⟩ = t i T x)
    (h_rep : ∀ (A : CommAlg OC) (y : (fun X : Type 1 ↦ X) (U.obj A))
      (s : Fin n → Multiplicative ℚ≥0 →* A),
      (∀ i : Fin n, ⟨s i (Multiplicative.ofAdd 1)⟩ = t i A y) →
      ∃! f : (reprBy T).obj A,
        pointMap x A f = y ∧ ∀ i : Fin n, MonoidHom.comp f.down.hom (r i) = s i) :
    c.IsBijectiveOn η U := by
  -- Induction on the number of units, adjoining the roots of `t 0` first.
  induction n generalizing U with
  | zero =>
    -- With no unit, `h_rep` says that `x` represents `U`.
    have h_bij : AllBijective fun A : CommAlg OC ↦ (pointMap x).app A := by
      simp_all [AllBijective, bijective_iff_existsUnique]
    exact (c.isClosedClass η).freeAb_of_bijective (pointMap x) h_bij hT
  | succ n ih =>
    -- `Y` is the functor of points of `U` with a root system of `t 0`, with its action of `ℕ`. It
    -- is a line over `U` on both sides, because its fibres over points are.
    let Y : TimesBNat (CommAlg OC) ⥤ Type 1 := fibreProd compatibleRoots.atOne (whiskerLeft _ (t 0))
    let a : Y ⟶ TimesBNat.fst _ ⋙ U := fibreProd.snd ..
    have h_line {D : Type 1} [Category D] {G : AbFunctor D} {χ : D ⥤ CommAlg OC}
        (h : CompatibleRootsAreLines G χ) : IsLine G ((χ.prod _).whiskerLeft a) :=
      isBijective_of_fibres (χ.whiskerLeft (t 0))
        (isPullback_fibreProd.map (Variety.restrictAlong _)) fun B y ↦ h _ _ (h_unit 0 _ _)
    -- With the action forgotten, `Y` carries the `n` other units and is covered by `ih`.
    have hY : c.IsBijectiveOn η (incl _ ⋙ Y) := by
      refine ih ((incl _).whiskerLeft a ≫ t ·.succ) ⟨(_, _), h_root 0⟩ _
        (fun i B y ↦ h_unit i.succ B _) (tail h_root) ?_
      rintro A ⟨⟨⟨s₀⟩, y⟩, hs₀⟩ s hs
      -- A root system `s₀` of `t 0` and root systems `s` of the others are one tuple `cons s₀ s`.
      refine (existsUnique_congr fun f ↦ ?_).1 (h_rep A y (cons s₀ s) (cases hs₀ hs))
      -- a point of `Y` is a subtype only after unfolding `fibreProd`, which `rw` does not do
      erw [Subtype.ext_iff, Prod.mk_inj, up_inj, forall_fin_succ]
      tauto
    let c' : Comparison (TimesBNat.fst C ⋙ F) (TimesBNat.fst C' ⋙ F') :=
      ⟨c.functor.prod (𝟭 _), (TimesBNat.fst C').whiskerLeft c.coeffHom⟩
    -- The comparison `c'` over `C × Bℕ` is bijective on `Y × ℕ`, which on both sides has the
    -- cohomology of `Y` with the action forgotten (`isLine_fst`); hence it is bijective on
    -- `Y`.
    have hY' : c'.IsBijectiveOn (ψ := ψ.prod (𝟭 _)) (η.prod (𝟙 _)) Y := by
      -- `(… :)` elaborates the term before unifying it with the goal
      refine ((c'.isClosedClass (ψ := ψ.prod (𝟭 _)) (η.prod (𝟙 _))).of_prod_nat (Y := Y)
        fun m ↦ ?_ :)
      refine ((isLine_fst (X := ψ ⋙ incl _ ⋙ Y) m).of_comp_iff _).1 ?_
      refine (funext pull_trans).symm.subst (hY.trans isLine_fst ?_ m)
      exact freeAb.hom_ext fun _ _ ↦ rfl
    -- Both lines carry the bijection from `Y` down to `U`.
    refine ((h_line h_lines').trans_iff ?_).1 ((h_line h_lines).trans hY' rfl)
    exact freeAb.hom_ext fun _ _ ↦ rfl

/-- Assume the conditions `CrysPeriodAlgebra` on A_max. On p-adic tests (`PadicTest.algFunctor`
sends a test to its O_C-algebra), the root systems of every unit form a line
(`CompatibleRootsAreLines`) for the coefficients of the crystalline comparison, B_max ⊗ D read on
the thickening `crysThickening` of the test. That is, for every test A and unit y of its
O_C-algebra, the projection from the root systems of y to Hom(A, −) is bijective on cohomology with
these coefficients. -/
lemma compatibleRootsAreLines_padicTest [h : CrysPeriodAlgebra] :
    CompatibleRootsAreLines (crysThickening ⋙ crysPeriodCoeff) PadicTest.algFunctor := by
  intro c v hv
  -- The fibre `Y` is a line for the coefficients `S^♭ ⊗ (O^♭ ⊗ A_max) ⊗ 𝔪` (`h_line`), and it has
  -- flat base change once the action of `ℕ` is forgotten (`h_fp`).
  obtain ⟨h_fp, h_line⟩ := c.isLine_compatibleRoots
    (isAcyclicOnPerfect_almostCoeff h.pFlat_smul_eq_zero) v
    hv
  let Y : PadicTest × SingleObj (Multiplicative ℕ) ⥤ Type 1 :=
    compatibleRootsAt PadicTest.algFunctor v
  -- Base change to `Period.Bmax` holds for `Y × ℕ` by `isLine_fst`, hence for `Y`.
  have h_flat (G : CommAlg Period.OFlat ⥤ ModuleCat Period.Amax) :
      AllBijective
        (baseChangeMap Period.Bmax Period.Bmax (freeAb Y)
          ((TimesBNat.fst PadicTest ⋙ PadicTest.tilt) ⋙ G) ·) := by
    have h_nat :=
      (isLine_fst.baseChangeMap_bijective_iff (T := Period.Bmax) (M := Period.Bmax)
          (Φ := PadicTest.tilt ⋙ G) (β := 𝟙 _) h_fp).mpr
        ((coeffCompBijective_id_iff_restrict (.refl _)).mpr isLine_fst)
    -- `(… :)` elaborates the term first; unifying it with the goal directly times out
    exact (HasBaseChange.devissage.isClosedClass.of_prod_nat h_nat :)
  -- Lift from these coefficients to `B_max ⊗ (A_max ⊗ W(S^♭))^`.
  -- `(… :)` elaborates the term first; unifying it with the goal directly times out
  exact ((coeffCompBijective_id_iff_restrict (.refl _)).mp
    (.periodAlg_of_almostCoeff (hasFlatBaseChange_freeAb_reprBy _) h.toIsPeriodRingPair h_flat
      PadicTest.isPerfectTorsionFree_tilt (fun X ↦ X.fst.isPerfectTorsionFree_tilt)
      ((coeffCompBijective_id_iff_restrict (.refl _)).mpr h_line)) :)

/-- Crystalline comparison on a chart. Assume `Existence.Variety.CrysPeriodAlgebra`, let O_C be an
R-algebra, and let t_1, …, t_d be units of the R-algebra B such that the map R[X_1, …, X_d] → B,
X_i ↦ t_i (`polyEval t`), is étale. Then the functor of R-algebra maps from B to O_C-algebras
satisfies `Existence.Variety.HasCrysComparison`: restriction from p-complete p-torsion-free A_max-algebras
to p-adic tests is bijective on cohomology. -/
lemma hasCrysComparison_chart [h : CrysPeriodAlgebra] {R : Type} [CommRing R] [Algebra R OC] {d : ℕ}
    {B : CommAlg R} (t : Fin d → B) (ht : Etale (polyEval t)) (hu : ∀ i : Fin d, IsUnit (t i)) :
    HasCrysComparison (restrictAlg R OC ⋙ reprBy B) := by
  -- Adjoin all roots of the `t i`: `B' = OC[G] ⊗ B` over `R[X]`, `G = ℚ≥0 ^ d`, is étale over the
  -- monoid algebra, and it represents points of `B` together with root systems of the `t i`.
  let G : Type := Fin d → ℚ≥0
  let g : MvPolynomial (Fin d) R →ₐ[R] OC[G] := aeval fun i ↦ of OC G (Pi.single i 1)
  algebraize [g.toRingHom, polyEval t]
  let B' : CommAlg OC := .of _ (OC[G] ⊗[MvPolynomial (Fin d) R] B)
  have tmul_eq (x : MvPolynomial (Fin d) R) : g x ⊗ₜ 1 = 1 ⊗ₜ polyEval t x := tmul_one_eq_one_tmul x
  -- Algebra maps from `OC[G]` are `d`-tuples of characters of `ℚ≥0`.
  let e (A : CommAlg OC) : (OC[G] →ₐ[OC] A) ≃ (Fin d → Multiplicative ℚ≥0 →* A) :=
    (lift OC A G).symm.trans (Pi.monoidHomMulEquiv (fun _ ↦ Multiplicative _) A).1
  -- The universal point is `b ↦ 1 ⊗ b`; the universal root systems are `e _ includeLeft`.
  let x : (restrictAlg R _ ⋙ reprBy B).obj B' :=
    ⟨CommAlg.homOfRingHom includeRight.1 fun c ↦ by simpa using! (tmul_eq (C c)).symm⟩
  refine .isBijectiveOn_of_compatibleRoots compatibleRootsAreLines_crysTest
    compatibleRootsAreLines_padicTest
    (hasCrysComparison_of_etale G B') (fun i ↦ {app _ := ↾fun y ↦ ⟨y.down.hom (t i)⟩}) x
    (e _ includeLeft) (fun i _ _ ↦ (hu i).map _)
    (fun i ↦ up_inj.2 (by simpa [g] using! tmul_eq (X i))) fun A ⟨y⟩ ↦ ?_
  -- A point `y` of `B` and a map `F` from `OC[G]` that agree on `R[X]` glue uniquely through `B'`.
  refine (e A).forall_congr_right.1 fun F hF ↦ ?_
  have pushout := isPushout_tensorProduct (MvPolynomial (Fin d) R) OC[G] B
  -- `F` and `y` agree on `R[X]`; after `simp` both goals are the commuting facts
  obtain ⟨f, hf_left, hf_right⟩ := pushout.exists_desc (ofHom F.1) (ofHom y.1.1) <| by
    ext c <;> simp [g, algebraMap_toAlgebra]
    · -- On constants both are maps of `R`-algebras.
      exact (F.commutes _).trans (y.hom.commutes _).symm
    · exact up_inj.1 (hF _)
  refine ⟨⟨CommAlg.homOfRingHom f.hom fun c ↦
    (ConcreteCategory.congr_hom hf_left _).trans (F.commutes c)⟩, ⟨?_, fun i ↦ ?_⟩, ?_⟩
  · exact congr(⟨CommAlg.homOfRingHom $hf_right.1 _⟩)
  · ext
    exact ConcreteCategory.congr_hom hf_left _
  · -- Uniqueness: `y` and `F` are the restrictions of `f'` to the two factors.
    rintro ⟨f'⟩ ⟨⟨⟩, hf'⟩
    cases (e A).injective (a₁ := f'.1.comp includeLeft) (funext hf')
    cases pushout.hom_ext hf_left hf_right
    rfl

end CrystallineChart

end Existence.Variety

end
