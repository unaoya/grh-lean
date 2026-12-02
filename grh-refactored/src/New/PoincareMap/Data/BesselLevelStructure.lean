module

public import New.PoincareMap.Data.IntegralBesselGroup

/-!
# Strong approximation for the Bessel unipotent

Approximation in the coordinates of the unipotent group preserves the
level and the value of the character.
-/

@[expose] public section

noncomputable section

/-!
## Strong approximation for 𝖴, rational terms of given reduction, and freeness

* `New.Filling.unipotentChar_eq_of_mem_principalLevel`,
  `New.Filling.classUnipotentApprox_spec`: approximation keeps the character
  `S.unipotentChar`.
-/

section UnipotentApproximation

open NumberField Matrix Subgroup Fintype Set New Floors TraceOne Fact IsHermitianUnit FloorGroups
  Function RingHom

section Density

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔰 : Shape}

/-- The element `1 / 2` of the finite adeles has trace one. -/
noncomputable instance : TraceOne (𝔸f E) where
  element := (2⁻¹ : E)
  element_add_star := by norm_num [← map_add]

/-- The Heisenberg element `heisenbergElem a p` of floor `a` over the finite adeles is a continuous
function of its parameter `p`, a pair of a vector and a skew element. -/
lemma New.continuous_heisenbergElem_finAdele {T : 𝔰.Form (𝔸f E)} [IsHermitianUnit T.splitGram]
    (a : Fin 𝔰.ϱ) : Continuous (heisenbergElem (T := T) a) := by
  rw [(U.isClosedEmbedding_coe isUnit).continuous_iff]
  simp [comp_def, heisenbergElem, eichlerMap]
  fun_prop

/-- The skew elements `t - t̄` with `t ∈ E` are dense in the skew finite adeles. -/
lemma New.denseRange_skewPart_algebraMap :
    DenseRange fun t : E ↦ skewPart (algebraMap E (𝔸f E) t) := by
  -- A skew element `β` is the skew part of `τ β`, as `τ + τ̄ = 1`.
  have h_onto : Surjective (skewPart : 𝔸f E → skewAdjoint (𝔸f E)) :=
    fun β ↦ ⟨element * (β : 𝔸f E), by simp [skewPart, ← add_mul]⟩
  exact h_onto.denseRange.comp denseRange_algebraMap_finAdele (by fun_prop)

/-- Let `T` be an invertible hermitian middle block over `E`, and `T'` one over the finite adeles
`𝔸f E` whose Gram matrix `T'.splitGram` is the image of `T.splitGram` (`hT`). Take `a < 𝔰.ϱ`, the
index of a hyperbolic pair (e_a, e*_a). Let `v` be a vector on the basis indices `i` with
`floorOf i ≥ a + 1`. Let `β` be skew. Then `heisenbergElem a (v, β)` is the Eichler map with
e*_a ↦ e*_a + v + (β - h(v, v) / 2) e_a. The map from rational to finite adelic isometries sends the
element for `T` with parameter `(v, skewPart t)`, where `skewPart t = t - t̄`, to the element for
`T'` whose parameter is the image of `(v, t - t̄)` in `𝔸f E`. -/
lemma New.map_heisenbergElem_finAdele {T : 𝔰.Form E} [IsHermitianUnit T] {T' : 𝔰.Form (𝔸f E)}
    [IsHermitianUnit T'.splitGram] (hT : T.splitGram.map (↑) = T'.splitGram) (a : Fin 𝔰.ϱ)
    (v : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → E) (t : E) :
    (U.map (algebraMap E (𝔸f E)) (h := hT)) (heisenbergElem (T := T) a (v, skewPart t)) =
      heisenbergElem (T := T') a (fun i ↦ (v i : 𝔸f E), skewPart (t : 𝔸f E)) := by
  -- Both sides are the same polynomial expression in `v`, `t`, `τ = 1 / 2` and the Gram matrix.
  ext
  simp [heisenbergElem, eichlerMap, ← hT, vecMulVec, vecMul, dotProduct, mulVec,
    apply_ite (algebraMap E (𝔸f E)), apply_ite star, element, -sum_sum_type,
    -splitGram_eq_ite_oppositeIndex, Pi.single_apply, Matrix.one_apply]

/-- Strong approximation for the unipotent group 𝖴 = `besselU` of the form made of ϱ hyperbolic
planes and a middle block. Let `T` be an invertible hermitian middle block over `E`, and `T'` one
over the finite adeles whose Gram matrix is the image of that of `T`. Then 𝖴(𝔸_f) lies in the
closure of the image of 𝖴(E). -/
lemma New.besselU_dense {T : 𝔰.Form E} [IsHermitianUnit T] {T' : 𝔰.Form (𝔸f E)}
    (hT : T.splitGram.map (↑) = T'.splitGram) :
    T'.besselU ≤ (T.besselU.map (U.map (algebraMap E (𝔸f E)) (h := hT))).topologicalClosure := by
  have : IsHermitianUnit T'.splitGram := by
    rw [← hT]
    exact ⟨IsHermitian.map conjTranspose_eq _ fun _ ↦ by simp, isUnit.map (mapMatrix _)⟩
  set C : Subgroup T'.G :=
    (T.besselU.map (U.map (algebraMap E (𝔸f E)) (h := hT))).topologicalClosure
  -- `besselU` is built floor by floor from the groups `floorUnipotent l`, so it is enough that each
  -- of them lies in the closure.
  suffices h_floor : ∀ l : ℕ, ∀ x ∈ floorUnipotent l, x ∈ C by
    rw [← unipotentBelow_eq_besselU (l := 𝔰.ϱ) le_rfl]
    exact unipotentBelow_induction (C := fun _ x ↦ x ∈ C) (one_mem C)
      (fun l x hx y hy ↦ mul_mem (h_floor l x hx) hy) 𝔰.ϱ
  intro l x hx
  obtain hl | hl := le_or_gt 𝔰.ϱ l
  · -- For `ϱ ≤ l` the group `floorUnipotent l` is trivial.
    simp [eq_one_of_mem_floorGroup_inf hx (.inr hl)]
  -- For `l < ϱ`, `x` is a Heisenberg element, and rational parameters are dense.
  let a : Fin 𝔰.ϱ := ⟨l, hl⟩
  obtain ⟨p, rfl⟩ : ∃ p, x = heisenbergElem a p := exists_eq_heisenbergElem_of_mem hx
  have h_dense : DenseRange fun q : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → E) × E ↦
      (fun i ↦ (q.1 i : 𝔸f E), skewPart (q.2 : 𝔸f E)) :=
    (DenseRange.piMap fun _ ↦ denseRange_algebraMap_finAdele).prodMap denseRange_skewPart_algebraMap
  refine map_mem_closure (continuous_heisenbergElem_finAdele a) (h_dense p) ?_
  rintro _ ⟨⟨v, t⟩, rfl⟩
  obtain ⟨-, h_below⟩ := heisenbergElem_mem_floorUnipotent (T := T) a (v, skewPart t)
  exact ⟨_, unipotentBelow_le_besselU h_below, map_heisenbergElem_finAdele hT a v t⟩

abbrev BesselCoordinate (𝔰 : Shape) :=
  Σ a : Fin 𝔰.ϱ, Option {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i}

/-- Multiply the inverse Heisenberg corrections from the first `j` floors, in descending order. -/
def besselWord {A : Type} [CommRing A] [StarRing A] [TraceOne A]
    {T : 𝔰.Form A} [IsHermitianUnit T.splitGram] (p : BesselCoordinate 𝔰 → A) :
    ℕ → T.G
  | 0 => 1
  | j + 1 =>
    if hj : j < 𝔰.ϱ then
      let a : Fin 𝔰.ϱ := ⟨j, hj⟩
      (heisenbergElem a (fun i ↦ p ⟨a, some i⟩, skewPart (p ⟨a, none⟩)))⁻¹ * besselWord p j
    else besselWord p j

private lemma besselWord_mem {A : Type} [CommRing A] [StarRing A] [TraceOne A]
    {T : 𝔰.Form A} [IsHermitianUnit T.splitGram] (p : BesselCoordinate 𝔰 → A) (j : ℕ) :
    besselWord (T := T) p j ∈ besselU := by
  induction j with
  | zero => exact one_mem _
  | succ j ih =>
    by_cases hj : j < 𝔰.ϱ
    · rw [besselWord, dite_eq_left hj]
      exact mul_mem (inv_mem (unipotentBelow_le_besselU (heisenbergElem_mem_floorUnipotent _ _).2)) ih
    · simpa only [besselWord, dite_eq_right hj] using ih

private lemma continuous_besselWord (T : 𝔰.Form (𝔸f E)) [IsHermitianUnit T.splitGram] (j : ℕ) :
    Continuous (fun p : BesselCoordinate 𝔰 → 𝔸f E ↦ besselWord (T := T) p j) := by
  induction j with
  | zero => exact continuous_const
  | succ j ih =>
    by_cases hj : j < 𝔰.ϱ
    · let a : Fin 𝔰.ϱ := ⟨j, hj⟩
      simp only [besselWord, dite_eq_left hj]
      have h_vec : Continuous (fun p : BesselCoordinate 𝔰 → 𝔸f E ↦
          fun i : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} ↦ p ⟨a, some i⟩) :=
        continuous_pi fun i ↦ continuous_apply (⟨a, some i⟩ : BesselCoordinate 𝔰)
      have h_skew : Continuous (fun p : BesselCoordinate 𝔰 → 𝔸f E ↦ skewPart (p ⟨a, none⟩)) :=
        (show Continuous (skewPart : 𝔸f E → skewAdjoint (𝔸f E)) by fun_prop).comp
          (continuous_apply (⟨a, none⟩ : BesselCoordinate 𝔰))
      exact ((continuous_heisenbergElem_finAdele (T := T) a).comp (h_vec.prodMk h_skew)).inv.mul ih
    · simpa only [besselWord, dite_eq_right hj] using ih

private lemma map_besselWord {T : 𝔰.Form E} [IsHermitianUnit T]
    {T' : 𝔰.Form (𝔸f E)} [IsHermitianUnit T'.splitGram]
    (hT : T.splitGram.map (↑) = T'.splitGram) (p : BesselCoordinate 𝔰 → E) (j : ℕ) :
    (U.map (algebraMap E (𝔸f E)) (h := hT)) (besselWord (T := T) p j) =
      besselWord (T := T') (fun i ↦ (p i : 𝔸f E)) j := by
  induction j with
  | zero => exact map_one _
  | succ j ih =>
    by_cases hj : j < 𝔰.ϱ
    · simp only [besselWord, dite_eq_left hj, map_mul, map_inv, map_heisenbergElem_finAdele hT, ih]
    · simp only [besselWord, dite_eq_right hj, ih]

def besselCoordinates {T : 𝔰.Form (𝔸f E)} [IsHermitianUnit T.splitGram]
    (x : T.G) (i : BesselCoordinate 𝔰) : 𝔸f E :=
  let a := i.1
  let p := heisenbergParamsOfColumn a (floorFactors a x).1⁻¹ (eStar a) 1
  i.2.elim (element * (p.2 : 𝔸f E)) p.1

private lemma besselWord_coordinates {T : 𝔰.Form (𝔸f E)} [IsHermitianUnit T.splitGram]
    (x : T.G) (j : ℕ) :
    besselWord (besselCoordinates x) j = (floorFactors j x).2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    by_cases hj : j < 𝔰.ϱ
    · simp [besselWord, floorFactors, splitFloorStep, dite_eq_left hj, ih, besselCoordinates,
        skewPart, ← add_mul]
    · simp [besselWord, floorFactors, splitFloorStep, dite_eq_right hj, ih]

private lemma besselWord_coordinates_top {T : 𝔰.Form (𝔸f E)} [IsHermitianUnit T.splitGram]
    {x : T.G} (hx : x ∈ besselU) :
    besselWord (besselCoordinates x) 𝔰.ϱ = x := by
  rw [besselWord_coordinates]
  obtain ⟨h_floor, h_unip, h_eq⟩ :=
    floorFactors_spec (j := 𝔰.ϱ) (mem_partialUnitriangularGroup_of_mem_besselU hx)
  rw [← unipotentBelow_eq_besselU (l := 𝔰.ϱ) le_rfl, h_eq] at hx
  have h_one := eq_one_of_mem_floorGroup_inf
    ⟨h_floor, (mul_mem_cancel_right h_unip).1 hx⟩ (.inl le_rfl)
  rw [h_one, one_mul] at h_eq
  exact h_eq.symm

end Density

namespace New.Filling

variable {𝔰 : Shape} {E : Type} [Field E] [CMType E] {S : Filling E 𝔰}

@[simp]
lemma unipotentChar_one : S.unipotentChar 1 = 1 := by
  simp [unipotentChar, simpleRootSum_eq_zero_of_mem_besselH]

instance ratMiddleFinHermitian : IsHermitianUnit (S.ratMiddle (𝔸f E)).splitGram := by
  rw [← S.map_splitGram_ratMiddle E (algebraMap E (𝔸f E))]
  exact ⟨IsHermitian.map conjTranspose_eq _ fun _ ↦ by simp, isUnit.map (mapMatrix _)⟩

/-- The Heisenberg coordinates whose associated point is in the prescribed congruence coset. -/
def besselApproxNeighborhood (x y : S.GFin) : Set (BesselCoordinate 𝔰 → 𝔸f E) :=
  {p | y⁻¹ * (x⁻¹ * S.toLatticeBasis (besselWord p 𝔰.ϱ)) * y ∈ S.principalLevel}

lemma besselApproxNeighborhood_mem_nhds {x : S.GFin} (hx : x ∈ besselU) (y : S.GFin) :
    besselApproxNeighborhood x y ∈ nhds (besselCoordinates (S.toLatticeBasis.symm x)) := by
  have h_cont := continuous_besselWord (S.ratMiddle (𝔸f E)) 𝔰.ϱ
  have h_open : IsOpen (besselApproxNeighborhood x y) := by
    unfold besselApproxNeighborhood
    refine IsOpen.preimage (f := fun p ↦ y⁻¹ * (x⁻¹ * S.toLatticeBasis (besselWord p 𝔰.ϱ)) * y)
      (.subtype_mk ?_ _) ?_
    · simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
      fun_prop
    · rw [S.principalLevel_eq_unitaryLevel]
      exact (isOpen_intGL isOpen_Ô).preimage_val.and isOpen_Ô.matrix.preimage_of_continuous
  refine h_open.mem_nhds ?_
  have h_bessel : S.toLatticeBasis.symm x ∈ besselU :=
    toLatticeBasis_mem_besselU.1 (by simpa using hx)
  simp [besselApproxNeighborhood, besselWord_coordinates_top h_bessel]

/-- A rational unipotent point in the prescribed congruence neighborhood, obtained from the
finite adelic Heisenberg coordinates and a numbered integral basis. -/
noncomputable def besselUApprox {k : ℕ} (basis : Module.Basis (Fin k) ℤ (𝓞 E))
    {x : S.GFin} (hx : x ∈ besselU) (y : S.GFin) : S.G E :=
  besselWord (finAdeleVectorRepresentative basis (besselCoordinates (S.toLatticeBasis.symm x))
    (besselApproxNeighborhood_mem_nhds hx y)) 𝔰.ϱ

/-- The approximating point is unipotent and has the required congruence. -/
lemma besselUApprox_spec {k : ℕ} (basis : Module.Basis (Fin k) ℤ (𝓞 E))
    {x : S.GFin} (hx : x ∈ besselU) (y : S.GFin) :
    besselUApprox basis hx y ∈ besselU ∧
      y⁻¹ * (x⁻¹ * S.ratToFin (besselUApprox basis hx y)) * y ∈ S.principalLevel := by
  let z := besselCoordinates (S.toLatticeBasis.symm x)
  let p := finAdeleVectorRepresentative basis z (besselApproxNeighborhood_mem_nhds hx y)
  refine ⟨besselWord_mem p _, ?_⟩
  let φ : S.G E →* S.G (𝔸f E) :=
    U.map (algebraMap E (𝔸f E)) (h := S.map_splitGram_ratMiddle E (algebraMap E (𝔸f E)))
  have h_map (u : S.G E) : S.ratToFin u = S.toLatticeBasis (φ u) := by
    apply S.toLatticeBasis.symm.injective
    ext
    simp [φ, ratToFin, adelicToFin, ratToAdelic]
  change y⁻¹ * (x⁻¹ * S.ratToFin (besselWord p 𝔰.ϱ)) * y ∈ S.principalLevel
  rw [h_map]
  have h_word := map_besselWord (S.map_splitGram_ratMiddle E (algebraMap E (𝔸f E))) p 𝔰.ϱ
  change φ (besselWord p 𝔰.ϱ) = _ at h_word
  rw [h_word]
  exact finAdeleVectorRepresentative_spec basis z (besselApproxNeighborhood_mem_nhds hx y)

/-- Let `u`, `v` lie in the unipotent group `besselU` inside the finite adelic unitary group
`S.GFin`. Let `g` be a finite adelic point of U(X₀), the unitary group `U 1` of the identity form on
`𝔰.κ`, and let `h = S.inclHFin g` be its image in `S.GFin`, an element of `New.Shape.Form.besselH`.
If `u⁻¹ h⁻¹ v h` lies in the principal congruence subgroup `S.principalLevel`, then the complex
character `S.unipotentChar` has the same value at `u` and `v`. -/
lemma unipotentChar_eq_of_mem_principalLevel {u v : S.GFin} (hu : u ∈ besselU) (hv : v ∈ besselU)
    (g : U (1 : Matrix 𝔰.κ 𝔰.κ (𝔸f E)))
    (h_mem : u⁻¹ * ((S.inclHFin g)⁻¹ * v * S.inclHFin g) ∈ S.principalLevel) :
    S.unipotentChar v = S.unipotentChar u := by
  set h : S.GFin := S.inclHFin g
  set k : S.GFin := u⁻¹ * (h⁻¹ * v * h) with hk
  obtain ⟨hu_bes, hv_bes⟩ : u ∈ besselS ∧ v ∈ besselS :=
    ⟨mem_partialUnitriangularGroup_of_mem_besselU hu,
      mem_partialUnitriangularGroup_of_mem_besselU hv⟩
  have hh_bes : h ∈ besselS := mem_partialUnitriangularGroup_of_mem_floorGroup
    (inclHFin_mem_besselH g)
  have hk_bes : k ∈ besselS :=
    mul_mem (inv_mem hu_bes) (mul_mem (mul_mem (inv_mem hh_bes) hv_bes) hh_bes)
  -- `simpleRootSum` is additive on `besselS`; apply it to `v h = h u k`.
  have h_add : simpleRootSum v = simpleRootSum u + simpleRootSum k := by
    have h_sum : simpleRootSum (v * h) = simpleRootSum (h * (u * k)) := by simp [hk, mul_assoc]
    simp only [simpleRootSum_mul, hv_bes, hh_bes, hu_bes, hk_bes, mul_mem] at h_sum
    linear_combination h_sum
  -- As `k` is congruent to `1` modulo `S.ideleM`, it does not contribute to the character.
  have h_int : ↑S.ideleM⁻¹ * simpleRootSum k ∈ Ô E :=
    inv_mul_simpleRootSum_mem (S.principalLevel_eq_unitaryLevel.le h_mem)
  simp [unipotentChar, h_add, mul_add, S.selfDualChar.map_add_eq_mul,
    S.selfDualChar_eq_one_of_mem _ h_int]

/-- Let `k` be an integral finite adelic isometry, `γ` a rational one, and `c`, `d` classes with
representatives `h_c`, `h_d`. Then `h_c⁻¹ γ h_d = S.translateByClassReps c d γ` is integral with the
same reduction as `k` iff it lies in `k K(M)`, with `K(M) = S.principalLevel`. -/
lemma mem_termsOver_reduction_iff {c d : S.Classes} {γ : S.G E} {k : S.latticeStabilizer} :
    γ ∈ S.termsOver c (S.reduction k) d ↔
      (k : S.GFin)⁻¹ * S.translateByClassReps c d γ ∈ S.principalLevel := by
  constructor
  · rintro ⟨k', h_reduction, h_position⟩
    exact ⟨k⁻¹ * k', by simp [h_reduction, ← h_position]⟩
  · rintro ⟨k', h_kernel, h_position⟩
    exact ⟨k * k', by simp [MonoidHom.mem_ker.1 h_kernel], eq_inv_mul_iff_mul_eq.1 h_position⟩

/-- Let `c`, `d` be classes, that is, double cosets in U(X₀)(E⁺) \ U(X₀)(𝔸_f) / `S.sourceLevel`,
with chosen representatives `h_c = S.classRep c` and `h_d`. Let `S` satisfy the standing hypotheses
`S.IsAdmissible`; they include that `S.sourceLevel` is the preimage in U(X₀)(𝔸_f) of the principal
congruence subgroup `K(M) = S.principalLevel`. Let `γ` be a rational element of the Bessel subgroup
`besselS`. If `S.translateByClassReps c d γ = h_c⁻¹ γ h_d` lies in `K(M)`, then `c = d` and `γ` lies
in `S.classUnipotent c`, the group of rational unipotent `u` with `h_c⁻¹ u h_c ∈ K(M)`. -/
lemma eq_and_mem_classUnipotent_of_besselS [hS : S.IsAdmissible] {c d : S.Classes}
    {γ : (S.ratMiddle E).G} (hγ_bes : γ ∈ besselS)
    (hγ_level : S.translateByClassReps c d γ ∈ S.principalLevel) :
    c = d ∧ γ ∈ S.classUnipotent c := by
  obtain ⟨u, hu, η, rfl⟩ : ∃ u ∈ besselU, ∃ η : U (1 : Matrix 𝔰.κ 𝔰.κ E),
      γ = u * toBesselH 𝔰 (S.N : E) η :=
    exists_besselU_mul_toBesselH hγ_bes S.isUnit_natCast_N
  -- `h_c⁻¹ γ h_d` splits into a part in `besselU` and a part in `besselH`. The second part lies in
  -- `K(M)` too, and relates the representatives of `c` and `d` modulo `S.sourceLevel`.
  have h_split : S.translateByClassReps c d (u * toBesselH 𝔰 (S.N : E) η) =
      S.translateByClassReps c c u * S.inclHFin (c.out⁻¹ * stdEmbFin η * d.out) := by
    simp [translateByClassReps, ratToFin_toBesselH, mul_assoc]
  have h_level : c.out⁻¹ * stdEmbFin η * d.out ∈ S.sourceLevel := by
    rw [h_split, principalLevel_eq_unitaryLevel] at hγ_level
    exact hS.sourceLevel_eq.ge (S.principalLevel_eq_unitaryLevel.ge (mem_unitaryLevel_of_besselU_mul
      (hu.translateByClassReps_mem_besselU c) (inclHFin_mem_besselH _) hγ_level))
  -- The level `S.sourceLevel` is free, so `c = d` and `η = 1`, and `γ` is unipotent.
  have h_free (δ : U (stdSpace E 𝔰.κ).J) (hδ : d.out⁻¹ * stdEmbFin δ * d.out ∈ S.sourceLevel) :
      δ = 1 :=
    (map_eq_one_iff _ out).1 ((S.classAut_eq_bot d.out).le ⟨⟨δ, rfl⟩, hδ⟩)
  obtain ⟨rfl, rfl⟩ : c = d ∧ η = 1 :=
    eq_and_eq_one_of_doubleCoset_rep Quotient.out_eq h_free η h_level
  exact ⟨rfl, by simpa using hu, by simpa [translateByClassReps] using hγ_level⟩

/-- Approximate a finite adelic unipotent point after conjugating by the class representative. -/
noncomputable def classUnipotentApprox {k : ℕ} (basis : Module.Basis (Fin k) ℤ (𝓞 E))
    (c : S.Classes) {u : S.GFin} (hu : u ∈ besselU) : S.G E :=
  besselUApprox basis ((besselS_le_normalizer_besselU (classRep_mem_besselS c) u).1 hu) (S.classRep c)

/-- The approximating point preserves the character as well as the congruence. -/
lemma classUnipotentApprox_spec [_hS : S.IsAdmissible] {k : ℕ}
    (basis : Module.Basis (Fin k) ℤ (𝓞 E)) (c : S.Classes) {u : S.GFin} (hu : u ∈ besselU) :
    let u₀ := classUnipotentApprox basis c hu
    u₀ ∈ besselU ∧ u⁻¹ * S.translateByClassReps c c u₀ ∈ S.principalLevel ∧
      S.unipotentChar (S.ratToFin u₀) = S.unipotentChar u := by
  intro u₀
  have h_conj : S.classRep c * u * (S.classRep c)⁻¹ ∈ besselU :=
    (besselS_le_normalizer_besselU (classRep_mem_besselS c) u).1 hu
  obtain ⟨hu₀, h_approx⟩ := besselUApprox_spec basis h_conj (S.classRep c)
  have h_level : u⁻¹ * S.translateByClassReps c c u₀ ∈ S.principalLevel := by
    change (S.classRep c)⁻¹ * ((S.classRep c * u * (S.classRep c)⁻¹)⁻¹ *
      S.ratToFin u₀) * S.classRep c ∈ S.principalLevel at h_approx
    simpa [translateByClassReps, mul_assoc] using h_approx
  exact ⟨hu₀, h_level,
    unipotentChar_eq_of_mem_principalLevel hu (ratToFin_mem_besselU_iff.2 hu₀) c.out h_level⟩

/-- Let `S` satisfy the standing hypotheses `S.IsAdmissible`. They include that `S.sourceLevel` is
the preimage in U(X₀)(𝔸_f) of `S.principalLevel`, the kernel of reduction at the chosen places. Let
`s` in `S.ResidueGL`, the product of the general linear groups over the residue fields at these
places, be the reduction of an integral finite adelic element of the Bessel subgroup `besselS`. For
each class `c`, a double coset in U(X₀)(E⁺) \ U(X₀)(𝔸_f) / `S.sourceLevel`, there are a class `d`
and a rational `γ ∈ besselS` with `γ ∈ S.termsOver c s d`. -/
lemma exists_besselS_mem_termsOver [hS : S.IsAdmissible] (c : S.Classes) {s : S.ResidueGL}
    (hs : s ∈ S.reducedImage besselS) :
    ∃ (d : S.Classes) (γ : S.G E), γ ∈ besselS ∧ γ ∈ S.termsOver c s d := by
  obtain ⟨k, hk, rfl⟩ := hs
  -- Split `h_c k = u * S.inclHFin g`, approximate `u` by a rational `x`, and write `g` as
  -- `stdEmbFin η * d.out * a` with `η` rational, `d` a class and `a ∈ S.sourceLevel`.
  let factors := Floors.FloorGroups.besselGroupFactors (S.classRep c * (k : S.GFin))
  obtain ⟨hu, hh, h_factors⟩ :=
    Floors.FloorGroups.besselGroupFactors_spec (mul_mem (classRep_mem_besselS c) hk)
  let u := factors.1
  let g := besselHFinFactor hh
  have h_split : S.classRep c * (k : S.GFin) = u * S.inclHFin g := by
    rw [inclHFin_besselHFinFactor hh]
    exact h_factors
  refine withNumberedIntegralBasis (E := E) fun _ basis ↦ ?_
  let x := besselUApprox basis hu (S.inclHFin g)
  obtain ⟨hx, h_approx⟩ := besselUApprox_spec basis hu (S.inclHFin g)
  obtain ⟨d, η, a, hg⟩ : ∃ (d : S.Classes) (η : U (stdSpace E 𝔰.κ).J) (a : S.sourceLevel),
      g = stdEmbFin η * d.out * a :=
    exists_eq_map_mul_rep_mul stdEmbFin S.sourceLevel Quotient.out_eq g
  let γ : S.G E := x * toBesselH 𝔰 (S.N : E) η
  -- `h_c⁻¹ γ h_d` is `k` times an element of `S.principalLevel`, which reduces to `1`.
  have h_quotient : (k : S.GFin)⁻¹ * S.translateByClassReps c d γ =
      (S.inclHFin g)⁻¹ * (u⁻¹ * S.ratToFin x) * S.inclHFin g * (S.inclHFin a)⁻¹ := by
    simp [eq_mul_inv_of_mul_eq h_split.symm, hg, γ, translateByClassReps, ratToFin_toBesselH η,
      mul_assoc]
  refine ⟨d, γ, mem_besselS.2 ⟨x, hx, _, toBesselH_mem η, rfl⟩, ?_⟩
  rw [mem_termsOver_reduction_iff, h_quotient]
  exact mul_mem h_approx (inv_mem (hS.sourceLevel_eq.le a.property))

/-- Freeness in rank at most `𝔰.k`, the rank of the definite space X₀. Let `E` be a CM field that
contains a primitive 5040th root of unity, and let the filling data `S` over `E` satisfy the
standing hypotheses `S.IsAdmissible`. For `i = 0, 1`, `S.chosenPlaces i` is the chosen set of finite
places of `E` of norm the prime `S.levelPrime i`. Let `γ` be a rational point of the standard
unitary group in `n` variables, `|n| ≤ 𝔰.k`, and `g` a finite adelic point. If `g⁻¹ γ g` is integral
(lies in `stdLevel E n`) and reduces to `1` at every place of `S.chosenPlaces i`, then `γ = 1`. -/
lemma eq_one_of_reduceAt_eq_one [_hS : S.IsAdmissible] [HasPrimitiveRoot5040 E] {n : Type}
    [Fintype n] [DecidableEq n] (hn : card n ≤ 𝔰.k) (i : Fin 2) {γ : U (stdSpace E n).J}
    {g : Gf E n} (h_int : g⁻¹ * (stdSpace E n).embFin γ * g ∈ stdLevel E n)
    (h_red : ∀ w : S.chosenPlaces i,
      stdLevel.reduceAt w ⟨g⁻¹ * (stdSpace E n).embFin γ * g, h_int⟩ = 1) :
    γ = 1 := by
  -- There are `[E : ℚ] / 2` places in `S.chosenPlaces i`, each of norm above `(2 * card n) ^ 2`.
  have h_lt : (2 * card n) ^ 2 < S.levelPrime i :=
    calc
      _ ≤ (𝔰.k * 𝔰.k) ^ 2 := by gcongr; grind [S.thousand_mul_le_k]
      _ = 𝔰.k ^ 4 := by ring
      _ < 𝔰.k ^ 10 := Nat.pow_lt_pow_right (by grind [S.thousand_mul_le_k]) (by norm_num)
      _ ≤ S.levelPrime i := by
        exact_mod_cast (pow_le_pow_left₀ 𝔰.k.cast_nonneg S.k_le_b 10).trans (S.le_levelPrime i)
  have h_prod : (2 * card n) ^ Module.finrank ℚ E < ∏ w : S.chosenPlaces i, w.1.q := by
    simp only [S.chosenPlaces_q i _ (Subtype.prop _), Finset.prod_const, Finset.card_univ,
      S.card_chosenPlaces, finrank_eq_two_mul_card_infinitePlace, pow_mul]
    gcongr
  exact Variety.eq_one_of_reduceAt_eq_one Subtype.val_injective h_prod h_int h_red

end New.Filling

end UnipotentApproximation

end
