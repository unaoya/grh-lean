module

public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import KeyTheorems.PoincareMap.BesselSeriesData.FillingDataAndTerms
public import KeyTheorems.PoincareMap.RealPlace.Basic.FrameLattice
public import NumberTheory.NumberFields.NumberTheory.General.AdelicRepresentatives
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorBesselSubgroups
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.EichlerIsometries

/-!
# Integral points and the level of the Bessel group

The lattice basis identifies the Bessel subgroup over the base and over the
finite adeles. The formulas give the character and the principal level in
these coordinates.

## Relation to the literature

Source: new. Part of the proof of the Poincaré map estimate, shown for this proof.
-/

open Analysis AutomorphicForm ClassField DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups

@[expose] public section

open PoincareMap

noncomputable section

/-!
## Bessel groups at rational, finite adelic and archimedean points

* `PoincareMap.BesselSeriesData.termsOver.mul`, `PoincareMap.BesselSeriesData.termsOver.inv`: the sets `PoincareMap.BesselSeriesData.termsOver` compose
  like a groupoid.
* `PoincareMap.BesselSeriesData.prod_wave_simpleRootSum_adelicToInf`, `PoincareMap.BesselSeriesData.prod_wave_simpleRootSum_ratToInf`:
  the character of `𝖴` at infinity in terms of the finite character.
-/

namespace PoincareMap
namespace BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling UnitaryGroups.Filling

open NumberField Matrix Complex Circle Finset Real Prod Floors.FloorGroups

variable {E : Type} [Field E] [CMType E]
  {𝔰 : Shape} {S : BesselSeriesData E 𝔰} {R R' : Type} [CommRing R] [CommRing R']

attribute [local aesop simp] selfDualChar ideleM splitGram middleGram latticeMiddleGram
  besselLatticeBasis BesselIndex.level

/-! ### Change of ring and of basis in the Bessel groups -/

/-- A ring homomorphism carries the Gram matrix in the lattice basis over `R` to the one over
`R'`: `S.latticeMiddle R` is the middle block of this matrix and `splitGram` the whole matrix. -/
lemma map_splitGram_latticeMiddle (f : R →+* R') :
    (S.latticeMiddle R).splitGram.map f = (S.latticeMiddle R').splitGram := by
  aesop (add simp [fromBlocks_map, fromCols_map, fromRows_map])

/-- If `γ` agrees with the identity matrix at the entries `(i, j)` with `r i j`, then so does its
image under a ring homomorphism `f`; `agreeWithOneOn` is the group of such invertible matrices. -/
lemma _root_.Membership.mem.map_mem_agreeWithOneOn (f : R →+* R')
    {r : 𝔰.BesselIndex → 𝔰.BesselIndex → Prop}
    {hr : ∀ i k j : 𝔰.BesselIndex, r i j → r i k ∨ r k j} {H : Subgroup (GL 𝔰.BesselIndex R)}
    {γ : H} (hγ : γ ∈ (agreeWithOneOn r R hr).subgroupOf H) :
    GeneralLinearGroup.map f γ.val ∈ agreeWithOneOn r R' hr := by
  aesop (add simp [Subgroup.mem_subgroupOf, Matrix.one_apply])

variable (S) in
lemma isUnit_natCast_N : IsUnit (S.N : E) := (Nat.cast_ne_zero.2 S.N_prime.ne_zero).isUnit

/-- The rational Gram matrix `S.ratMiddle E` of the middle space is hermitian and invertible. -/
instance : Floors.IsHermitianUnit (S.ratMiddle E) where
  conjTranspose_eq := by aesop (add simp fromBlocks_conjTranspose)
  isUnit := by simp [isUnit_iff_isUnit_det, middleGram, Nat.Prime.ne_zero]

/-- A finite adelic point lies in the unipotent group `besselU` in rational coordinates iff it does
in the lattice basis; `S.toLatticeBasis` is the change to the lattice basis. -/
lemma toLatticeBasis_mem_besselU {x : S.G (𝔸f E)} : S.toLatticeBasis x ∈ besselU ↔ x ∈ besselU := by
  -- `S.toLatticeBasis` is conjugation by `S.latticeBasis`; both `S.latticeBasis` and its inverse
  -- are block triangular.
  obtain ⟨h_tri, h_inv_tri⟩ : S.latticeBasis.val.BlockTriangular BesselIndex.level ∧
      (S.latticeBasis⁻¹).val.BlockTriangular BesselIndex.level := by
    aesop (add simp [BlockTriangular, Matrix.one_apply])
  refine ⟨fun hx ↦ ?_, fun hx ↦ conj_mem_unitriangular h_tri hx.out⟩
  have h_eq : S.latticeBasis⁻¹⁻¹ * (S.toLatticeBasis x).val * S.latticeBasis⁻¹ = x.val := by
    simp [toLatticeBasis, mul_assoc]
  rw [Shape.Form.besselU, Subgroup.mem_subgroupOf, ← h_eq]
  exact conj_mem_unitriangular h_inv_tri hx.out

/-- A rational point lies in the unipotent group `besselU` iff its finite adelic image in the
lattice basis does. -/
@[simp]
lemma ratToFin_mem_besselU_iff {γ : S.G E} : S.ratToFin γ ∈ besselU ↔ γ ∈ besselU := by
  have h_entry (i j : 𝔰.BesselIndex) :
      (S.toLatticeBasis.symm (S.ratToFin γ)).val i j = algebraMap E (𝔸f E) (γ.val i j) := by
    simp [ratToFin, adelicToFin, ratToAdelic]
  rw [← S.toLatticeBasis.apply_symm_apply (S.ratToFin γ), toLatticeBasis_mem_besselU]
  -- The conditions on the entries are reflected by the injective map `E → 𝔸f E`.
  have h_one (i j : 𝔰.BesselIndex) : (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)) i j =
      algebraMap E (𝔸f E) ((1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) i j) := by
    simp [Matrix.one_apply, apply_ite]
  simp only [mem_besselU, h_entry, h_one, (algebraMap E (𝔸f E)).injective.eq_iff]

/-- The inclusion `S.inclHFin` of the finite adelic points of the unitary group of `X₀` lands in
`besselH`, the isometries that fix the basis vectors outside `κ`. -/
lemma inclHFin_mem_besselH (k : U 1) : S.inclHFin k ∈ besselH := by
  simp [besselLatticeBasis, floorGroup, inclHFin, toLatticeBasis, Subgroup.mem_subgroupOf,
    val_toBesselH_apply_coe, fromBlocks_multiply, fromCols_mul_fromBlocks, Matrix.one_apply]

/-- The rational-coordinate matrix of a finite adelic Bessel Levi element fixes the same basis
vectors outside the definite part. -/
lemma toLatticeBasis_symm_mem_besselH {x : S.GFin} (hx : x ∈ besselH) :
    S.toLatticeBasis.symm x ∈ besselH := by
  apply mul_mem (mul_mem _ hx.out) <;> aesop (add simp Matrix.one_apply)

/-- Read the definite block of a finite adelic Bessel Levi element in the rational coordinates. -/
noncomputable def besselHFinFactor {x : S.GFin} (hx : x ∈ besselH) : Gf E 𝔰.κ :=
  besselHFactor (toLatticeBasis_symm_mem_besselH hx) (by simp [← piN_mul_star])

lemma inclHFin_besselHFinFactor {x : S.GFin} (hx : x ∈ besselH) :
    S.inclHFin (besselHFinFactor hx) = x :=
  S.toLatticeBasis.eq_symm_apply.1
    (eq_toBesselHFactor (toLatticeBasis_symm_mem_besselH hx) (by simp [← piN_mul_star])).symm

/-- The image of `S.inclHFin`, the inclusion of the finite adelic points of the unitary group of
`X₀ = span κ` in the lattice basis, is the group `besselH` of isometries that fix the basis vectors
outside `κ`. -/
lemma range_inclHFin : S.inclHFin.range = besselH := by
  refine le_antisymm (Set.range_subset_iff.2 inclHFin_mem_besselH) fun x hx ↦ ?_
  exact ⟨besselHFinFactor hx, inclHFin_besselHFinFactor hx⟩

/-- The finite image of the rational `toBesselH` of `γ ∈ U(X₀)` is the inclusion `S.inclHFin` of the
finite adelic image of `γ`. -/
lemma ratToFin_toBesselH (γ : U 1) :
    S.ratToFin (toBesselH 𝔰 (S.N : E) γ) = S.inclHFin (stdEmbFin γ) := by
  ext
  simp [stdSpace_embFin γ, coe_ratToFin, val_toBesselH_apply_coe, fromBlocks_map, inclHFin,
    toLatticeBasis]

/-- For a class `c`, let h be the image under `toBesselH` of the chosen element `c.out` of the
double coset `c`, in rational coordinates. This is the finite adelic matrix h · `S.latticeBasis`.
Its columns form a basis of hΛ₀, where Λ₀ is the lattice spanned by the columns of
`S.latticeBasis`. -/
noncomputable def classBasis (c : S.Classes) : GL 𝔰.BesselIndex (𝔸f E) :=
  (toBesselH 𝔰 (S.N : 𝔸f E) c.out).val * S.latticeBasis

lemma classBasis_eq_latticeBasis_mul_classRep (c : S.Classes) :
    classBasis c = S.latticeBasis * (S.classRep c).val := by
  simp [classBasis, classRep, inclHFin, toLatticeBasis, mul_assoc]

/-- The matrix of `S.translateByClassReps c c' γ` is `B_c⁻¹ γ B_c'`, with `B_c = classBasis c`. -/
lemma coe_translateByClassReps (c c' : S.Classes) (γ : S.G E) :
    (S.translateByClassReps c c' γ).val =
      (classBasis c)⁻¹ * GeneralLinearGroup.map (algebraMap E (𝔸f E)) γ.val * classBasis c' := by
  simp only [classBasis_eq_latticeBasis_mul_classRep, translateByClassReps, Subgroup.coe_mul,
    InvMemClass.coe_inv, coe_ratToFin, _root_.mul_inv_rev, mul_assoc]

/-- The chosen representative `h_c = S.classRep c` of a class lies in `besselS`, as it lies in
`besselH`. -/
lemma classRep_mem_besselS (c : S.Classes) : S.classRep c ∈ besselS :=
  mem_partialUnitriangularGroup_of_mem_floorGroup (inclHFin_mem_besselH c.out)

/-- If a rational `γ` lies in `besselU`, then so does `h_c⁻¹ γ h_c = S.translateByClassReps c c
γ`. -/
lemma _root_.Membership.mem.translateByClassReps_mem_besselU {γ : S.G E} (c : S.Classes)
    (hγ : γ ∈ besselU) : S.translateByClassReps c c γ ∈ besselU :=
  -- `besselS` normalises `besselU`.
  (besselS_le_normalizer_besselU (inv_mem (classRep_mem_besselS c)) _).1
    (ratToFin_mem_besselU_iff.2 hγ)

/-- A term `γ` over the classes `c`, `c'` determines the reduction `s` of its block `(c, s, c')`. -/
lemma eq_of_mem_termsOver {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}
    {c c' : S.Classes} {γ : S.G E} {s s' : S.ResidueGL}
    (h : γ ∈ S.termsOver c s c') (h' : γ ∈ S.termsOver c s' c') : s = s' := by
  obtain ⟨k : S.latticeStabilizer, rfl, hk : k.val = S.translateByClassReps c c' γ⟩ := h
  obtain ⟨k' : S.latticeStabilizer, rfl, hk' : k'.val = S.translateByClassReps c c' γ⟩ := h'
  rw [Subtype.ext (hk.trans hk'.symm)]

/-- The product of a term over `(c, s, c')` and a term over `(c', t, c'')` is a term over
`(c, s * t, c'')`. -/
lemma termsOver.mul {c : S.Classes} {s : S.ResidueGL} {c' : S.Classes} {t : S.ResidueGL}
    {c'' : S.Classes} {γ δ : S.G E} (hγ : γ ∈ S.termsOver c s c') (hδ : δ ∈ S.termsOver c' t c'') :
    γ * δ ∈ S.termsOver c (s * t) c'' := by
  obtain ⟨(k : S.latticeStabilizer), rfl, hk⟩ := hγ
  obtain ⟨(k' : S.latticeStabilizer), rfl, hk'⟩ := hδ
  exact ⟨k * k', map_mul .., by simp [hk, hk', translateByClassReps, mul_assoc]⟩

/-- The inverse of a term over `(c, s, c')` is a term over `(c', s⁻¹, c)`. -/
lemma termsOver.inv {c : S.Classes} {s : S.ResidueGL} {c' : S.Classes} {γ : S.G E}
    (hγ : γ ∈ S.termsOver c s c') : γ⁻¹ ∈ S.termsOver c' s⁻¹ c := by
  obtain ⟨(k : S.latticeStabilizer), rfl, hk⟩ := hγ
  exact ⟨k⁻¹, map_inv .., by simp [hk, translateByClassReps, mul_assoc]⟩

/-- If `σ` is a term over `(c, t, c₁)` and `σ'` one over `(c', t', c₁')`, then `γ` is a term over
`(c₁, s, c₁')` if and only if `σ γ σ'⁻¹` is one over `(c, t s t'⁻¹, c')`. -/
lemma mem_termsOver_iff_mul_mul_inv_mem {c c₁ c' c₁' : S.Classes} {t t' s : S.ResidueGL}
    {σ σ' γ : S.G E} (hσ_over : σ ∈ S.termsOver c t c₁) (hσ'_over : σ' ∈ S.termsOver c' t' c₁') :
    γ ∈ S.termsOver c₁ s c₁' ↔ σ * γ * σ'⁻¹ ∈ S.termsOver c (t * s * t'⁻¹) c' :=
  ⟨fun hγ ↦ termsOver.mul (.mul hσ_over hγ) (.inv hσ'_over),
    fun hγ ↦ by simpa using termsOver.mul (.inv hσ_over) (.mul hγ hσ'_over)⟩

/-! ### The unipotent transformation law -/

/-- Let `u` be an adelic point of the unitary group of the filling data `S`, and let
`σ = simpleRootSum` be the sum of the entries just above the diagonal on the frame e₁, …, e_ϱ, z.
The value of `σ` at `S.adelicToFin u`, the finite part of `u` written in the lattice basis, is the
finite part (the second component) of the adele `σ(u)`. -/
@[local simp]
lemma simpleRootSum_adelicToFin (u : S.G (𝔸 E)) :
    simpleRootSum (S.adelicToFin u) = (simpleRootSum u).2 := by
  -- Conjugation by the lattice basis does not change the entries just above the diagonal.
  have h_entry (a : Fin 𝔰.ϱ) :
      (S.adelicToFin u).val (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.succ) =
        (u.val (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.succ)).2 := by
    cases a.succ using Fin.lastCases <;>
      simp [adelicToFin, besselLatticeBasis, mul_apply, toLatticeBasis, Matrix.one_apply]
  simp only [simpleRootSum, snd_sum, h_entry]

/-- The sum of the entries just above the diagonal on the frame commutes with the embedding of
`E` in the adeles. -/
@[simp]
lemma simpleRootSum_ratToAdelic (u : S.G E) :
    simpleRootSum (S.ratToAdelic u) = ↑(simpleRootSum u) :=
  (map_sum (toAdele (E := E)) _ _).symm

@[simp]
lemma norm_selfDualChar {x : 𝔸f E} : ‖S.selfDualChar x‖ = 1 := norm_coe _

/-- If a rational `γ` agrees with the identity matrix at the entries `(i, j)` with `r i j`, then so
does each component of its archimedean image `S.ratToInf γ`. -/
lemma _root_.Membership.mem.ratToInf_mem_agreeWithOneOn {γ : S.G E}
    {r : 𝔰.BesselIndex → 𝔰.BesselIndex → Prop}
    {hr : ∀ i k j : 𝔰.BesselIndex, r i j → r i k ∨ r k j}
    (hγ : γ ∈ (agreeWithOneOn r E hr).subgroupOf (S.G E)) (v : InfinitePlace E) :
    S.ratToInf γ v ∈ (agreeWithOneOn r ℂ hr).subgroupOf 𝔰.G₁ := by
  aesop (add simp [Subgroup.mem_subgroupOf, Matrix.one_apply])

variable (S) in
/-- For adelic `x` and an infinite place `v`, `simpleRootSum (S.adelicToInf x v)` is the sum of the
entries just above the diagonal of the block on `(e_0, …, e_{ϱ-1}, z)` of the rescaled `v`-component
of `x`. It equals `-2πi` times the `v`-component of `-simpleRootSum x / (M ϖ)`. Here `M = S.M` is
the level and `ϖ = S.deltaE` generates the different of `E`. -/
lemma simpleRootSum_adelicToInf (x : S.G (𝔸 E)) (v : InfinitePlace E) :
    simpleRootSum (S.adelicToInf x v) =
      -π * 2 * .I * (toAdele (-(S.M * S.deltaE : E)⁻¹) * simpleRootSum x).1 v := by
  have h_entry (a : Fin 𝔰.ϱ) :
      (S.adelicToInf x v).val (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.succ) =
        (x.val (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.succ)).1 v * (S.realM v : ℂ)⁻¹ := by
    have h_exp : 𝔰.ϱ - (a.castSucc : ℕ) = 𝔰.ϱ - (a.succ : ℕ) + 1 := by grind
    simp only [adelicToInf_apply, basisScale_besselFrame, h_exp]
    have hN : (√S.N : ℂ) ≠ 0 := by simp [S.N_prime.ne_zero]
    simp [field, pow_succ']
  simp only [simpleRootSum, h_entry, ← sum_mul]
  simp [fst_sum, Finset.sum_apply, coe_realM, field, mul_assoc]

variable (S) in
/-- Let `σ = PoincareMap.simpleRootSum` be the sum of the entries just above the diagonal on the frame e₁,
…, e_ϱ, z, let `x` be an adelic point, and let `c_v = σ (S.adelicToInf x v)` be the value of `σ` at
the component of `x` at `v`, written in the basis rescaled by `S.basisScale v`. Let `ψ` be the
standard character of the adeles and `ψ_f` its finite part, `M = S.M` the level, the product of the
two primes `S.levelPrime i`, and `ϖ = S.deltaE` the generator of the different of `E`. The product
of the numbers `wave c_v = exp (c_v - c̄_v)` over the infinite places is `ψ(-σ(x) / (M ϖ))` divided
by `S.unipotentChar x_f = ψ_f(-σ(x_f) / (M ϖ))`, where `x_f = S.adelicToFin x` is the finite part of
`x`; that is, it is the archimedean factor of `ψ(-σ(x) / (M ϖ))`. -/
lemma prod_wave_simpleRootSum_adelicToInf (x : S.G (𝔸 E)) :
    ∏ v : InfinitePlace E, wave (simpleRootSum (S.adelicToInf x v)) =
      NumberFields.stdAddChar E (toAdele (-(S.M * S.deltaE : E)⁻¹) * simpleRootSum x) /
        S.unipotentChar (S.adelicToFin x) := by
  set z : 𝔸 E := toAdele (-(S.M * S.deltaE : E)⁻¹) * simpleRootSum x with hz
  -- The finite factor of `ψ(z)` is `unipotentChar`, so the quotient is the archimedean factor.
  have h_fin : S.unipotentChar (S.adelicToFin x) = ψf E z.2 := by
    have h_arg : z.2 = algebraMap E (𝔸f E) (-(S.deltaE : E)⁻¹) *
        (algebraMap E (𝔸f E) (S.M : E)⁻¹ * (simpleRootSum x).2) := by
      rw [← mul_assoc, ← map_mul, neg_mul, ← mul_inv, mul_comm (S.deltaE : E)]
      rfl -- the finite component of a product of adeles is the product of the finite components
    have h_coe (t : Circle) : Circle.coeHom t = (t : ℂ) := rfl
    simp [h_arg, unipotentChar, selfDualChar, ideleM, h_coe]
  -- With `c = -2πi z_v` one has `c - c̄ = -2πi · 2 Re z_v`.
  have h_arch (v : InfinitePlace E) : wave (simpleRootSum (S.adelicToInf x v)) =
      Complex.exp (↑(2 * π * -(2 * (z.1 v).re)) * .I) := by
    rw [S.simpleRootSum_adelicToInf x v, ← hz, wave, sub_conj]
    simp [mul_assoc]
  have h_split : NumberFields.stdAddChar E z =
      fourierChar (-∑ v : InfinitePlace E, 2 * (z.1 v).re) * ψf E z.2 := rfl
  rw [h_fin, h_split, Circle.coe_mul, mul_div_cancel_right₀ _ (Circle.coe_ne_zero _),
    fourierChar_apply]
  simp only [h_arch, ← Complex.exp_sum, ← sum_mul, ← ofReal_sum, ← mul_sum, sum_neg_distrib]

variable (S) in
/-- For a rational point `γ`, take the product of `wave (simpleRootSum (S.ratToInf γ v))` over the
infinite places `v`; this is the character of `besselU` at infinity. It equals the complex conjugate
of the finite character `S.unipotentChar` at `S.ratToFin γ`, the finite adelic image of `γ`. -/
lemma prod_wave_simpleRootSum_ratToInf (γ : S.G E) :
    ∏ v : InfinitePlace E, wave (simpleRootSum (S.ratToInf γ v)) =
      star (S.unipotentChar (S.ratToFin γ)) := by
  let z : 𝔸 E := toAdele (-(S.M * S.deltaE : E)⁻¹) * simpleRootSum (S.ratToAdelic γ)
  -- The adelic character is trivial on the rational element `z`.
  have h_trivial : NumberFields.stdAddChar E z = 1 := by
    simp only [z, simpleRootSum_ratToAdelic, ← map_mul, stdAddChar_toAdele]
  calc _ = NumberFields.stdAddChar E z / S.unipotentChar (S.ratToFin γ) :=
      S.prod_wave_simpleRootSum_adelicToInf (S.ratToAdelic γ)
    _ = star (S.unipotentChar (S.ratToFin γ)) := by
      rw [h_trivial, Circle.coe_one, one_div]
      exact Complex.inv_eq_conj norm_selfDualChar

/-- Let `x` be an adelic point in the unipotent group `besselU`. Left translation by
`S.adelicToInf x`, the rescaled infinite components of `x`, multiplies the Bessel function
`S.besselFn side` (full or cut) by a scalar. This scalar is the character of `besselU` at infinity:
the product of `wave (simpleRootSum (S.adelicToInf x v))` over the infinite places `v`. -/
lemma besselFn_adelicToInf_mul_eq_prod_wave_smul {x : S.G (𝔸 E)} {side : FullOrCut}
    (hx : x ∈ besselU) (y : InfinitePlace E → 𝔰.G₁) :
    S.besselFn side (S.adelicToInf x * y) =
      (∏ v : InfinitePlace E, wave (simpleRootSum (S.adelicToInf x v))) • S.besselFn side y := by
  -- Each local Bessel function transforms by `wave c = exp (c - c̄)` under the unipotent group,
  -- which contains every component of `S.adelicToInf x`.
  have h_inf (v : InfinitePlace E) : S.adelicToInf x v ∈ besselU :=
    conj_mem_unitriangular (blockTriangular_diagonal _) (hx.map_mem_agreeWithOneOn _)
  have h_loc (v : InfinitePlace E) (g : 𝔰.G₁) :
    (S.besselSystem v).besselFn side (S.adelicToInf x v * g) =
      wave (simpleRootSum (S.adelicToInf x v)) • (S.besselSystem v).besselFn side g :=
    ((S.besselSystem v).isCutPair.isBesselFunction side).2 _ (h_inf v) g
  funext i
  simp [besselFn, h_loc, prod_mul_distrib]

/-- For rational `γ` in the unipotent group, left translation by the archimedean image of `γ`
multiplies the Bessel function `S.besselFn side` by the inverse of the finite character
`PoincareMap.BesselSeriesData.unipotentChar` of the finite image of `γ`. -/
lemma besselFn_ratToInf_mul {γ : S.G E} {side : FullOrCut} (hγ : γ ∈ besselU)
    (y : InfinitePlace E → 𝔰.G₁) :
    S.besselFn side (S.ratToInf γ * y) =
      (S.unipotentChar (S.ratToFin γ))⁻¹ • S.besselFn side y := by
  have h_inv : (S.unipotentChar (S.ratToFin γ))⁻¹ = star (S.unipotentChar (S.ratToFin γ)) :=
    Complex.inv_eq_conj norm_selfDualChar
  rw [h_inv, ← prod_wave_simpleRootSum_ratToInf]
  exact besselFn_adelicToInf_mul_eq_prod_wave_smul (hγ.map_mem_agreeWithOneOn _) y

end BesselSeriesData
end PoincareMap

/-!
## Unimodularity of the lattice form and Eichler maps in 𝖴

Matrix computations for the form `T.splitGram` of `ϱ` hyperbolic planes and a middle space with Gram
matrix `T`, over a commutative ring with involution.

The basis is `e₁, …, e_ϱ`, a basis of the middle space ending in `z`, and `e*₁, …, e*_ϱ`. The frame
is `f = (e₁, …, e_ϱ, z)`, and `h(x, y)` is `xᴴ J y`.
-/

namespace PoincareMap

open Matrix Fin Sum Floors Finset

-- `Type _`: the universe is `0` in the statements about `simpleRootSum`, arbitrary in the others.
variable {A : Type _} [CommRing A]
  {R : Subring A} {𝔰 : Shape} {T : Shape.Form 𝔰 A}

/-- The combination of the frame vectors e₁, …, e_ϱ, z with coefficients `x` has `e`-coordinates
`init x`, `z`-coordinate the last coefficient, and all other coordinates zero. -/
lemma frameImage_one_mulVec {x : Fin (𝔰.ϱ + 1) → A} :
    frameImage (R := A) (𝔰 := 𝔰) 1 *ᵥ x = init x ⊕ᵥ ((0 ⊕ᵥ fun _ : Unit ↦ x 𝔰.top) ⊕ᵥ 0) :=
  funext (by simp [init, mulVec_eq_sum, sum_univ_castSucc, Matrix.one_apply])

/-- The combination of the columns of `γ` at the frame indices with coefficients `x` is the image
under `γ` of the same combination of the frame vectors. -/
lemma frameImage_mulVec (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) (x : Fin (𝔰.ϱ + 1) → A) :
    frameImage (R := A) (𝔰 := 𝔰) γ *ᵥ x = γ *ᵥ frameImage 1 *ᵥ x := by simp [← mul_inclMatrix]

/-- Multiply a row on the right by the matrix inverse. -/
noncomputable def rowMulMatrixInv {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A]
    (J : Matrix ι ι A) (l : ι → A) : ι → A := l ᵥ* J⁻¹

/-- The row obtained using the inverse recovers the prescribed row. -/
lemma rowMulMatrixInv_mul {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A]
    (J : Matrix ι ι A) (l : ι → A) (hJ : IsUnit J) :
    rowMulMatrixInv J l ᵥ* J = l := by
  rw [rowMulMatrixInv, vecMul_vecMul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hJ), vecMul_one]

variable [StarRing A]

/-- The vector representing a row against an invertible Hermitian matrix.
Extracted by multiplying the row by the inverse and conjugating. -/
noncomputable def hermitianRowVector (J : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A)
    (l : 𝔰.BesselIndex → A) : 𝔰.BesselIndex → A :=
  star (rowMulMatrixInv J l)

/-- For an invertible hermitian matrix `J`, every row vector is `vᴴ J` for some `v`. -/
lemma hermitianRowVector_spec (J : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) [hJ : IsHermitianUnit J]
    (l : 𝔰.BesselIndex → A) : star (hermitianRowVector J l) ᵥ* J = l := by
  simpa only [hermitianRowVector, star_star] using rowMulMatrixInv_mul J l hJ.isUnit

lemma frameEichler_isometry {v : 𝔰.BesselIndex → A} [hJ : IsHermitianUnit T.splitGram]
    [TraceOne A] (a : Fin (𝔰.ϱ + 1)) (j : Fin (𝔰.ϱ + 1) → A) (r : A)
    (hj : ∀ b : Fin (𝔰.ϱ + 1), a ≤ b → j b = 0)
    (hm_low : ∀ b : Fin (𝔰.ϱ + 1), b < a → (star v ᵥ* T.splitGram) (𝔰.besselFrame b) = 0) :
    let M := eichlerMap T.splitGram (r • frameImage 1 *ᵥ j) v
      (TraceOne.element * star v ⬝ᵥ T.splitGram *ᵥ v)
    Mᴴ * T.splitGram * M = T.splitGram := by
  -- The vector `x = r • frameImage 1 *ᵥ j` has only `e`-coordinates, as `hj` kills the one at `z`.
  -- So the form `h(x, ·)` reads only `e*`-coordinates, and vanishes at `x` and on the frame.
  set x : 𝔰.BesselIndex → A := r • frameImage 1 *ᵥ j
  set ς : A := TraceOne.element * star v ⬝ᵥ T.splitGram *ᵥ v
  have hx : x = (fun b ↦ r * j b.castSucc) ⊕ᵥ 0 := by
    simp [x, frameImage_one_mulVec, funext_iff, init, hj _ (le_last a)]
  -- The entry of `star v ᵥ* T.splitGram` at `besselFrame c` is the conjugate of the `e*_c`-coordinate of `v`. For `c ≤ b` either
  -- `a ≤ b`, and `j b = 0`, or `c < a`, and that coordinate is `0`.
  have h_low (b c : Fin 𝔰.ϱ) (hcb : c ≤ b) : j b.castSucc = 0 ∨ v (inr (inr c)) = 0 := by
    refine (le_or_gt a b.castSucc).imp (hj _) fun hb ↦ ?_
    simpa [splitGram, vecMul, dotProduct, Matrix.one_apply] using hm_low c.castSucc (by grind)
  have hxx : star x ⬝ᵥ T.splitGram *ᵥ x = 0 := by
    simp [hx, splitGram, mulVec, dotProduct]
  have hvx : star v ⬝ᵥ T.splitGram *ᵥ x = 0 := by
    have h_term (b : Fin 𝔰.ϱ) : star (v (inr (inr b))) * (r * j b.castSucc) = 0 := by
      obtain h | h := h_low b b le_rfl <;> simp [h]
    simp [hx, splitGram, mulVec, dotProduct, Matrix.one_apply, h_term]
  have hς : ς + star ς = star v ⬝ᵥ T.splitGram *ᵥ v := by
    simp [ς, star_dotProduct_mulVec_comm hJ.conjTranspose_eq, ← add_mul]
  obtain ⟨u, hu⟩ := exists_unitary_eq_eichlerMap hJ.conjTranspose_eq hxx hvx hς
  change (eichlerMap T.splitGram x v ς)ᴴ * T.splitGram * eichlerMap T.splitGram x v ς = T.splitGram
  rw [← hu]
  exact u.prop

/-- The Eichler map that moves the combination with coefficients `j` by the form of `v`. -/
def frameEichler {v : 𝔰.BesselIndex → A} [hJ : IsHermitianUnit T.splitGram]
    [TraceOne A] (a : Fin (𝔰.ϱ + 1)) (j : Fin (𝔰.ϱ + 1) → A) (r : A)
    (hj : ∀ b : Fin (𝔰.ϱ + 1), a ≤ b → j b = 0)
    (hm_low : ∀ b : Fin (𝔰.ϱ + 1), b < a → (star v ᵥ* T.splitGram) (𝔰.besselFrame b) = 0) :
    T.G :=
  U.of hJ.isUnit (eichlerMap T.splitGram (r • frameImage 1 *ᵥ j) v
    (TraceOne.element * star v ⬝ᵥ T.splitGram *ᵥ v))
    (frameEichler_isometry a j r hj hm_low)

/-- Let `J = T.splitGram` be hermitian and invertible, and `h(y, y') = yᴴ J y'`, conjugate-linear in
`y`. Let `f j = frameImage 1 *ᵥ j` be the combination of the frame vectors e₁, …, e_ϱ, z with
coefficients `j`, and put `x = r • f j`. Suppose `j b = 0` for `b ≥ a`, and that `v` is orthogonal
to the frame vectors of index below `a`. Let `τ = TraceOne.element` be the chosen element with
`τ + τ̄ = 1`, and `ς = τ h(v, v)`. Then the Eichler map `eichlerMap J x v ς : y ↦ y + h(v, y) x -
h(x, y) (v + ς x)` is an element `u` of the unipotent group `besselU`. Its `simpleRootSum`, the sum
of the entries just above the diagonal on the frame, is `r h(v, f j')`, where `j' = cons 0 (init j)`
is `j` shifted by one place. -/
lemma frameEichler_spec {v : 𝔰.BesselIndex → A} [hJ : IsHermitianUnit T.splitGram]
    [TraceOne A] (a : Fin (𝔰.ϱ + 1)) (j : Fin (𝔰.ϱ + 1) → A) (r : A) {m : 𝔰.BesselIndex → A}
    (hm : star v ᵥ* T.splitGram = m) (hj : ∀ b : Fin (𝔰.ϱ + 1), a ≤ b → j b = 0)
    (hm_low : ∀ b : Fin (𝔰.ϱ + 1), b < a → m (𝔰.besselFrame b) = 0) :
    let u := frameEichler a j r hj (fun b hb ↦ hm.symm ▸ hm_low b hb)
    u ∈ T.besselU ∧
      simpleRootSum u = r * m ∘ 𝔰.besselFrame ⬝ᵥ Fin.cons 0 (init j) ∧
      u.val.val = eichlerMap T.splitGram (r • frameImage 1 *ᵥ j) v
    (TraceOne.element * star v ⬝ᵥ T.splitGram *ᵥ v) := by
  let u := frameEichler a j r hj (fun b hb ↦ hm.symm ▸ hm_low b hb)
  -- The vector `x = r • frameImage 1 *ᵥ j` has only `e`-coordinates, as `hj` kills the one at `z`.
  -- So the form `h(x, ·)` reads only `e*`-coordinates, and vanishes at `x` and on the frame.
  set x : 𝔰.BesselIndex → A := r • frameImage 1 *ᵥ j
  set ς : A := TraceOne.element * star v ⬝ᵥ T.splitGram *ᵥ v
  have hx : x = (fun b ↦ r * j b.castSucc) ⊕ᵥ 0 := by
    simp [x, frameImage_one_mulVec, funext_iff, init, hj _ (le_last a)]
  have hx_form : star x ᵥ* T.splitGram =
      (0 ⊕ᵥ (0 ⊕ᵥ fun b ↦ star (r * j b.castSucc)) : 𝔰.BesselIndex → A) := by
    simp [hx, funext_iff, splitGram, vecMul, dotProduct, Matrix.one_apply]
  -- `m (besselFrame c)` is the conjugate of the `e*_c`-coordinate of `v`. For `c ≤ b` either
  -- `a ≤ b`, and `j b = 0`, or `c < a`, and that coordinate is `0`.
  have h_low (b c : Fin 𝔰.ϱ) (hcb : c ≤ b) : j b.castSucc = 0 ∨ v (inr (inr c)) = 0 := by
    refine (le_or_gt a b.castSucc).imp (hj _) fun hb ↦ ?_
    simpa [← hm, splitGram, vecMul, dotProduct, Matrix.one_apply] using hm_low c.castSucc (by grind)
  have hu : u.val.val = eichlerMap T.splitGram x v ς := rfl
  change u ∈ T.besselU ∧ _ ∧ _
  refine ⟨?_, ?_, hu⟩
  · -- block by block, the entries on and below the diagonal are those of `1`, by `h_low`
    suffices h_below : ∀ p q : 𝔰.BesselIndex, BesselIndex.level q ≤ BesselIndex.level p →
        eichlerMap T.splitGram x v ς p q = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) p q by
      simpa [mem_besselU, hu] using h_below
    simp [eichlerMap, hx, vecMulVec, BesselIndex.level, splitGram, vecMul, dotProduct,
      Matrix.one_apply, sub_eq_zero]
    -- each product left contains `j b` and `v (e*_c)` with `c ≤ b`, so one factor is zero
    grind [star_zero]
  · change simpleRootSum u = _
    have h_entry (b : Fin 𝔰.ϱ) : u.val (𝔰.besselFrame b.castSucc) (𝔰.besselFrame b.succ) =
        r * m (𝔰.besselFrame b.succ) * j b.castSucc := by
      rw [hu, eichlerMap, hx_form, hx, hm]
      -- `b.succ` is the index of `z` or of some `e_c`.
      cases hb : b.succ using lastCases <;> simp [vecMulVec, Matrix.one_apply] <;> grind
    simp only [simpleRootSum, h_entry]
    simp [dotProduct, sum_univ_succ, mul_sum, init, mul_assoc]

end PoincareMap

/-!
## The idele M, the self-dual character and the level subgroup K(M)

The global data `S` are translated into the terms of the abstract local theory over the pair
`Ô E ⊆ 𝔸f E` of integral and all finite adeles.
-/

namespace PoincareMap
namespace BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling UnitaryGroups.Filling

open Matrix Circle intGL Floors IsHermitianUnit

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : BesselSeriesData E 𝔰) {F : Type} [CommRing F]

/-- The middle block `S.latticeMiddle F` of the form in the lattice basis, over a ring `F` with
involution, is hermitian and lies in `GL(R)` for every subring `R` of `F`. -/
lemma isUnimodular_latticeMiddle [StarRing F] {R : Subring F} :
    IsUnimodular R (S.latticeMiddle F) := by
  simp [isUnimodular_latticeMiddleGram]

instance [StarRing F] : IsHermitianUnit (S.latticeMiddle F) := by
  obtain ⟨h_herm, u, -, hu⟩ : IsUnimodular ⊤ (S.latticeMiddle F) := S.isUnimodular_latticeMiddle
  exact ⟨h_herm, u, hu⟩

/-- The Gram matrix of the whole form in the lattice basis is symmetric. -/
lemma transpose_splitGram : (S.latticeMiddle F).splitGramᵀ = (S.latticeMiddle F).splitGram := by
  -- For the trivial involution on `F`, hermitian means symmetric.
  let : StarRing F := starRingOfComm
  exact (conjTranspose_eq : (S.latticeMiddle F).splitGramᴴ = (S.latticeMiddle F).splitGram)

/-- The inverse adjoint s ↦ J⁻¹s⁻ᵀJ, an automorphism of the general linear group over F; J is the
Gram matrix in the lattice basis. -/
def invAdjoint : MulAut (Matrix 𝔰.BesselIndex 𝔰.BesselIndex F)ˣ :=
  letI : StarRing F := starRingOfComm
  MulAut.conj (isUnit (J := (S.latticeMiddle F).splitGram)).unit⁻¹ * invTransposeGL

/-- The automorphism s ↦ J⁻¹s⁻ᵀJ of the general linear group over F if b is true, else the
identity; J is the Gram matrix in the lattice basis. -/
def idOrInvAdjoint (b : Bool) : MulAut (Matrix 𝔰.BesselIndex 𝔰.BesselIndex F)ˣ :=
  if b then S.invAdjoint else 1

lemma idOrInvAdjoint_true : S.idOrInvAdjoint (F := F) true = S.invAdjoint := rfl

/-- For a chosen place w, of norm p₀ or p₁, and a Boolean, the ring homomorphism from the integral
finite adeles to the residue field at w: reduction modulo w, preceded by conjugation if the Boolean
is true. -/
def reduceAboveM (x : (Σ i : Fin 2, S.chosenPlaces i) × Bool) :
    Ô E →+* ResField (x.1.snd : FinPlace E) :=
  if x.2 then (reduceAt (x.1.snd : FinPlace E)).comp (starRingEnd (Ô E))
  else reduceAt (x.1.snd : FinPlace E)

lemma reduceAboveM_false (p : Σ i : Fin 2, S.chosenPlaces i) :
    S.reduceAboveM (p, false) = reduceAt (p.snd : FinPlace E) := rfl

lemma reduceAboveM_true (p : Σ i : Fin 2, S.chosenPlaces i) :
    S.reduceAboveM (p, true) = (reduceAt (p.snd : FinPlace E)).comp (starRingEnd (Ô E)) := rfl

/-- The integral lift of a finite adelic isometry in the lattice stabilizer. -/
def integralUnitaryLift (k : S.latticeStabilizer) : (S.latticeMiddle (Ô E)).G :=
  let M := intGL.toMatrix ((S.GFin.subtype.subgroupComap (intGL 𝔰.BesselIndex (Ô E))) k)
  U.of isUnit M (by
    have h_form : (Mᴴ * (S.latticeMiddle (Ô E)).splitGram * M).map (Ô E).subtype =
        (S.latticeMiddle (Ô E)).splitGram.map (Ô E).subtype := by
      rw [map_conjTranspose_mul_mul (Ô E).subtype coe_star_Ô, S.map_splitGram_latticeMiddle]
      exact k.val.prop
    exact Matrix.map_injective (Ô E).subtype_injective h_form)

/-- The integral lift maps back to the original finite adelic isometry. -/
lemma integralUnitaryLift_spec (k : S.latticeStabilizer) :
    U.map (Ô E).subtype coe_star_Ô (S.map_splitGram_latticeMiddle (Ô E).subtype)
      (S.integralUnitaryLift k) = k.val :=
  Subtype.ext (Units.ext rfl)

/-- Let `k` be an integral finite adelic isometry, `i : Fin 2`, `w` a place in `S.chosenPlaces i`
and `b` a Boolean. The image of `k` under `S.reduceAboveM (⟨i, w⟩, b)`, applied entrywise by
`intGL.map`, is `S.idOrInvAdjoint b` applied to the reduction `S.reduction k i w` of `k` at `w`. -/
lemma intGL_map_reduceAboveM (k : S.latticeStabilizer) (i : Fin 2) (w : S.chosenPlaces i)
    (b : Bool) :
    intGL.map (S.reduceAboveM (⟨i, w⟩, b)) ⟨k, k.2⟩ = S.idOrInvAdjoint b (S.reduction k i w) := by
  cases b
  · rfl
  let g := S.integralUnitaryLift k
  have hg := S.integralUnitaryLift_spec k
  have hk' : (U.map (Ô E).subtype coe_star_Ô (S.map_splitGram_latticeMiddle (Ô E).subtype) g) ∈
      S.latticeStabilizer := hg.symm ▸ k.prop
  have hk : k = ⟨_, hk'⟩ := Subtype.ext hg.symm
  rw [hk]
  set k' : S.latticeStabilizer :=
    ⟨U.map (Ô E).subtype coe_star_Ô (S.map_splitGram_latticeMiddle (Ô E).subtype) g, hk'⟩
  let A : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (Ô E) := g
  let A_inv : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (Ô E) := (g⁻¹ : (S.latticeMiddle (Ô E)).G)
  let p : FinPlace E := w
  let J : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (ResField p) :=
    (S.latticeMiddle (ResField p)).splitGram
  -- Transpose `Aᴴ J = J A⁻¹` and reduce it modulo `w`; the Gram matrix `J` is symmetric.
  have h_unitary : J * Aᴴᵀ.map (reduceAt p) = A_invᵀ.map (reduceAt p) * J := by
    have h_form : (Aᴴ * (S.latticeMiddle (Ô E)).splitGram)ᵀ.map (reduceAt p) =
        ((S.latticeMiddle (Ô E)).splitGram * A_inv)ᵀ.map (reduceAt p) := by
      rw [U.form_mul_inv_eq]
    simpa only [transpose_mul, Matrix.map_mul, transpose_splitGram, map_splitGram_latticeMiddle]
      using h_form
  have h_conj : (intGL.map (S.reduceAboveM (⟨i, w⟩, true)) ⟨k', k'.2⟩).val =
      Aᴴᵀ.map (reduceAt p) := rfl
  have h_inv : (invTransposeGL (S.reduction k' i w)).val = A_invᵀ.map (reduceAt p) := rfl
  rw [idOrInvAdjoint_true, invAdjoint, MulAut.mul_apply, MulAut.conj_apply, inv_inv, mul_assoc,
    eq_inv_mul_iff_mul_eq, Units.ext_iff]
  -- both sides are now the products in `h_unitary`
  simpa only [Units.val_mul, h_conj, h_inv, IsUnit.unit_spec] using h_unitary

lemma ideleM_val : S.ideleM.val = S.M := by simp [ideleM]

lemma ideleM_mem : (S.ideleM : 𝔸f E) ∈ Ô E := by simp [ideleM, mul_mem]

/-- The ring `Ô E` of integral finite adeles is self-dual for the character
`S.selfDualChar : x ↦ ψ_f(-x / ϖ)`, where `ψ_f` is the finite part of the standard additive
character and `ϖ` is the chosen generator of the different of `E`: the character is trivial on
`Ô E * a` iff `a` is integral. -/
lemma forall_selfDualChar_mul_eq_one_iff (a : 𝔸f E) :
    (∀ r : Ô E, S.selfDualChar (r * a) = 1) ↔ a ∈ Ô E := by
  set x : 𝔸f E := algebraMap E (𝔸f E) (-(S.deltaE : E)⁻¹) * a with hx
  have h_char (r : 𝔸f E) : S.selfDualChar (r * a) = 1 ↔ ψf E (r * x) = 1 := by
    simp [hx, mul_left_comm r, selfDualChar, map_eq_one_iff coeHom @Circle.ext]
  -- The different is generated by `ϖ`, which cancels the factor `ϖ⁻¹` in `x`.
  have h_cancel (r : NumberField.RingOfIntegers E) :
      algebraMap E (𝔸f E) ↑(r * S.deltaE) * x = -(r • a) := by
    rw [hx, ← mul_assoc, ← map_mul]
    simp [Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  calc
    _ ↔ ∀ r ∈ Ô E, ψf E (r * x) = 1 := by simp only [h_char, Subtype.forall]
    _ ↔ ∀ d ∈ Ideal.span {S.deltaE}, algebraMap E (𝔸f E) d * x ∈ Ô E := by
      rw [forall_ψf_mul_eq_one_iff, S.span_deltaE]
    _ ↔ ∀ r : NumberField.RingOfIntegers E, r • a ∈ Ô E := by
      simp only [Ideal.mem_span_singleton', forall_exists_index, forall_apply_eq_imp_iff, h_cancel,
        neg_mem_iff]
    _ ↔ a ∈ Ô E := ⟨fun h ↦ by simpa using h 1, fun ha r ↦ mul_mem (coe_mem_Ô r) ha⟩

lemma selfDualChar_eq_one_of_mem (x : 𝔸f E) (hx : x ∈ Ô E) : S.selfDualChar x = 1 := by
  simpa using (S.forall_selfDualChar_mul_eq_one_iff x).2 hx 1

/-- For an integral finite adele `r` and the level `M`, seen as the idele `S.ideleM`, the adele
`M⁻¹ r` is integral iff `r` and its conjugate reduce to `0` at every chosen place; these reductions
are the maps `S.reduceAboveM x`. -/
lemma inv_ideleM_smul_mem_iff (r : Ô E) :
    S.ideleM⁻¹ • (r : 𝔸f E) ∈ Ô E ↔
      ∀ x : ((i : Fin 2) × S.chosenPlaces i) × Bool, S.reduceAboveM x r = 0 := by
  -- `M⁻¹ r` is integral iff `M` divides `r` in `Ô E`, and `M_dvd_iff` describes this by the places.
  have h_coe : ((S.levelPrime 0 * S.levelPrime 1 : ℕ) : Ô E) = (S.ideleM : 𝔸f E) := by
    simp [ideleM_val, -Nat.cast_mul]
  have h_dvd : S.ideleM⁻¹ • (r : 𝔸f E) ∈ Ô E ↔
      ((S.levelPrime 0 * S.levelPrime 1 : ℕ) : Ô E) ∣ r := by
    simp only [dvd_def, Subtype.ext_iff, MulMemClass.coe_mul, h_coe, Units.smul_def, smul_eq_mul,
      ← S.ideleM.inv_mul_eq_iff_eq_mul, Subtype.exists, exists_prop, exists_eq_right']
  simp only [h_dvd, S.M_dvd_iff r, Prod.forall, Bool.forall_bool, reduceAboveM_false,
    reduceAboveM_true, RingHom.comp_apply, starRingEnd_apply]

/-- An integral finite adelic isometry `k` reduces to `1` at all chosen places iff `k` is congruent
to `1` modulo the level `M = S.ideleM`, that is, `M⁻¹ (k - 1)` has integral entries. -/
lemma reduction_eq_one_iff (k : S.latticeStabilizer) :
    S.reduction k = 1 ↔ IsIntMatrix (Ô E)
      (S.ideleM⁻¹ • (((k : S.GFin) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)) - 1)) := by
  let k' : intGL 𝔰.BesselIndex (Ô E) := ⟨k, k.2⟩
  calc
    -- At a conjugate place the reduction is the inverse adjoint of the one at the place itself.
    _ ↔ ∀ (i : Fin 2) (w : S.chosenPlaces i) (b : Bool),
        S.idOrInvAdjoint b (S.reduction k i w) = 1 := by
      simp only [EmbeddingLike.map_eq_one_iff, forall_const, funext_iff, Pi.one_apply]
    _ ↔ ∀ x : (Σ i : Fin 2, S.chosenPlaces i) × Bool, intGL.map (S.reduceAboveM x) k' = 1 := by
      simp only [Prod.forall, Sigma.forall, ← intGL_map_reduceAboveM, k']
    _ ↔ ∀ (a b : 𝔰.BesselIndex) (x : (Σ i : Fin 2, S.chosenPlaces i) × Bool),
        S.reduceAboveM x (toMatrix k' a b - toMatrix 1 a b) = 0 := by
      simp only [intGL.map_eq_one, forall_comm (α := (Σ i : Fin 2, S.chosenPlaces i) × Bool)]
    _ ↔ _ := forall₂_congr fun a b ↦ by
      rw [← inv_ideleM_smul_mem_iff]
      by_cases hab : a = b <;> simp [k', toMatrix, hab, Units.smul_def]

/-- The image `S.principalLevel` of the kernel of the reduction at the chosen places equals
`unitaryLevel`: the isometries of the Gram matrix `(S.latticeMiddle (𝔸f E)).splitGram` that are
integral over `Ô E` and congruent to `1` modulo the level `M = S.ideleM`. -/
lemma principalLevel_eq_unitaryLevel :
    S.principalLevel = unitaryLevel (Ô E) S.ideleM (S.latticeMiddle (𝔸f E)).splitGram := by
  refine le_antisymm ?_ fun k ⟨hk, h_congr⟩ ↦
    ⟨⟨k, hk⟩, (S.reduction_eq_one_iff ⟨k, hk⟩).2 h_congr, rfl⟩
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨k.property, (S.reduction_eq_one_iff k).1 hk⟩

end BesselSeriesData
end PoincareMap

end
