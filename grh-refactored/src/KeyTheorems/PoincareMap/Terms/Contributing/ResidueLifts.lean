module

public import NumberTheory.NumberFields.NumberTheory.General.IntegralMatrixScaling
public import Foundations.Analysis.Adelic.QuotientMeasure.UnfoldingInStages
public import KeyTheorems.PoincareMap.Terms.Cutoffs.AmplitudeSums
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorBesselSubgroups
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.EichlerIsometries

/-!
# Residue lifts in the integral adeles

Lift data at the chosen places and their conjugates to integral adeles, and compare reduction in the chosen lattice basis with the corresponding congruence groups.

## Relation to the literature

Source: new. Part of the description of the contributing terms of the Poincaré map estimate, shown
for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

noncomputable section

/-! ## Lifting residues at the level primes -/

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

open Function Matrix Finset
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}

/-- An entry of the reduction of an integral element modulo a chosen place `w` depends only on the
same entry of its matrix. -/
lemma reduction_apply_congr {k : S.latticeStabilizer} (l : S.latticeStabilizer) (i : Fin 2)
    (w : S.chosenPlaces i) {a b : 𝔰.BesselIndex}
    (h_entry : (k : S.GFin).val a b = (l : S.GFin).val a b) :
    S.reduction k i w a b = S.reduction l i w a b :=
  congrArg (NumberFields.reduceAt (w : FinPlace E)) (Subtype.ext h_entry)

variable (S) in
/-- The residue field at a chosen place `w` of index `i` has `S.levelPrime i` elements. -/
lemma card_resField_eq_levelPrime (i : Fin 2) (w : S.chosenPlaces i) :
    Nat.card (ResField w.val) = S.levelPrime i := by
  rw [card_ResField, S.chosenPlaces_q i w w.property]

/-- The canonical ring isomorphism from `ZMod q` to the residue field of a chosen
degree-one place above the prime `q`. -/
def chosenDegreeOneResidueEquiv (p : Σ i : Fin 2, S.chosenPlaces i) :
    ZMod (S.levelPrime p.1) ≃+* ResField p.2.val := by
  letI : Fintype (ResField p.2.val) := Fintype.ofFinite _
  have h_card : Fintype.card (ResField p.2.val) = S.levelPrime p.1 := by
    exact Fintype.card_eq_nat_card.trans (card_resField_eq_levelPrime S p.1 p.2)
  exact ZMod.ringEquivOfPrime _ (S.levelPrime_prime_and_ne p.1).1 h_card

/-- The least nonnegative integer representing a residue at a chosen degree-one place.
The name `chosenResidueNat` referred to the unique representative below the level prime. -/
def leastNatResidue (p : Σ i : Fin 2, S.chosenPlaces i) (t : ResField p.2.val) : ℕ :=
  ((chosenDegreeOneResidueEquiv p).symm t).val

/-- The natural representative reduces to the given residue. -/
lemma leastNatResidue_cast (p : Σ i : Fin 2, S.chosenPlaces i) (t : ResField p.2.val) :
    (leastNatResidue p t : ResField p.2.val) = t := by
  let _ : NeZero (S.levelPrime p.1) := ⟨(S.levelPrime_prime_and_ne p.1).1.ne_zero⟩
  rw [leastNatResidue, ← map_natCast (chosenDegreeOneResidueEquiv p),
    ZMod.natCast_zmod_val, RingEquiv.apply_symm_apply]

variable (S) in
open scoped Classical in
/-- Let `P` be a set of chosen places of the filling data `S`. There is an idempotent `e` of the
ring `Ô E` of integral finite adeles with `e * star e = 0`, where `star` is complex conjugation.
Modulo the places of `P`, `e` reduces (`reduceAt`) to `1`, and modulo the other chosen places it
reduces to `0`. `star e` reduces to `0` modulo all the chosen places. -/
noncomputable def chosenPlaceIdempotent (P : Set (Σ i : Fin 2, S.chosenPlaces i)) : Ô E :=
  let places := (fun p : Σ i : Fin 2, S.chosenPlaces i ↦ (p.2 : FinPlace E)) '' P
  ⟨idem places, idem_mem_Ô places⟩

variable (S) in
open scoped Classical in
/-- Idempotence, disjointness from the conjugate, and the reductions at the chosen places. -/
lemma chosenPlaceIdempotent_spec (P : Set (Σ i : Fin 2, S.chosenPlaces i)) :
    let e := S.chosenPlaceIdempotent P
    e * e = e ∧ e * star e = 0 ∧
      ∀ p : Σ i : Fin 2, S.chosenPlaces i,
        reduceAt (p.2 : FinPlace E) e = (if p ∈ P then 1 else 0) ∧
        reduceAt (p.2 : FinPlace E) (star e) = 0 := by
  let places : Set (FinPlace E) := (fun p ↦ (p.2 : FinPlace E)) '' P
  let e : Ô E := ⟨idem places, idem_mem_Ô places⟩
  change e * e = e ∧ e * star e = 0 ∧ ∀ p : Σ i : Fin 2, S.chosenPlaces i,
    reduceAt (p.2 : FinPlace E) e = (if p ∈ P then 1 else 0) ∧ reduceAt (p.2 : FinPlace E) (star e) = 0
  have h_star_notMem : ∀ p : Σ i : Fin 2, S.chosenPlaces i,
      (p.2 : FinPlace E) ∉ star ⁻¹' places := by
    rintro ⟨i, w, hw⟩ ⟨⟨j, v, hv⟩, -, rfl : v = star w⟩
    exact S.star_notMem_chosenPlaces hw hv
  refine ⟨Subtype.ext (idem_mul_self places), ?_, fun p ↦ ⟨?_, ?_⟩⟩
  · refine Subtype.ext (IsDedekindDomain.FiniteAdeleRing.ext _ fun w ↦ ?_)
    change idem places w * star (idem places) w = 0
    by_cases hw : w ∈ places
    · obtain ⟨p, -, rfl⟩ := hw
      rw [star_idem, idem_of_notMem (h_star_notMem p), mul_zero]
    · rw [idem_of_notMem hw, zero_mul]
  · simp only [e, places, reduceAt_idem, S.chosenPlaces_injective.mem_set_image]
  · rw [show star e = ⟨idem (star ⁻¹' places), idem_mem_Ô _⟩ from Subtype.ext (star_idem places),
      reduceAt_idem, ite_eq_right (h_star_notMem p)]

/-- The idempotent supported at one chosen place.
The name `chosenResidueIdem` referred to selecting this one residue component. -/
def chosenPlaceSingletonIdempotent (p : Σ i : Fin 2, S.chosenPlaces i) : Ô E :=
  S.chosenPlaceIdempotent {p}

/-- Lift the specified residues to an integral adele supported on the chosen places.
The name `chosenResidueSum` referred to summing the single-place lifts. -/
def residueLiftOnChosenPlaces (u : ∀ p : Σ i : Fin 2, S.chosenPlaces i, ResField p.2.val) : Ô E :=
  ∑ p, (leastNatResidue p (u p) : Ô E) * chosenPlaceSingletonIdempotent p

/-- The lift has the prescribed residues and zero residues at the conjugate places. -/
lemma residueLiftOnChosenPlaces_spec (u : ∀ p : Σ i : Fin 2, S.chosenPlaces i, ResField p.2.val)
    (p : Σ i : Fin 2, S.chosenPlaces i) :
    NumberFields.reduceAt p.2.val (residueLiftOnChosenPlaces u) = u p ∧
      NumberFields.reduceAt p.2.val (star (residueLiftOnChosenPlaces u)) = 0 := by
  classical
  have h_idem (p q : Σ i : Fin 2, S.chosenPlaces i) :
      NumberFields.reduceAt (p.snd : FinPlace E) (chosenPlaceSingletonIdempotent q) = if p = q then 1 else 0 := by
    simpa only [chosenPlaceSingletonIdempotent, Set.mem_singleton_iff] using
      ((S.chosenPlaceIdempotent_spec {q}).2.2 p).1
  have h_star_idem (p q : Σ i : Fin 2, S.chosenPlaces i) :
      NumberFields.reduceAt (p.snd : FinPlace E) (star (chosenPlaceSingletonIdempotent q)) = 0 :=
    ((S.chosenPlaceIdempotent_spec {q}).2.2 p).2
  constructor
  · simp [residueLiftOnChosenPlaces, h_idem, leastNatResidue_cast]
  · simp [residueLiftOnChosenPlaces, h_star_idem]

/-- Lift `t` at the chosen places and `t'` at their conjugates, using the sum of a lift
and the conjugate of a lift. -/
def pairedResidueLift (t t' : ∀ p : Σ i : Fin 2, S.chosenPlaces i, ResField p.2.val) : Ô E :=
  residueLiftOnChosenPlaces t + star (residueLiftOnChosenPlaces t')

/-- Reduction recovers `t` at the chosen places and `t'` at their conjugates. -/
lemma pairedResidueLift_spec (t t' : ∀ p : Σ i : Fin 2, S.chosenPlaces i, ResField p.2.val)
    (p : Σ i : Fin 2, S.chosenPlaces i) :
    NumberFields.reduceAt p.2.val (pairedResidueLift t t') = t p ∧
      NumberFields.reduceAt p.2.val (star (pairedResidueLift t t')) = t' p := by
  simp [pairedResidueLift, (residueLiftOnChosenPlaces_spec t p).1, (residueLiftOnChosenPlaces_spec t p).2,
    (residueLiftOnChosenPlaces_spec t' p).1, (residueLiftOnChosenPlaces_spec t' p).2]

/-- Lift the two families of residues at the places above the level `M`. -/
def liftAboveM (t : ∀ x : (Σ i : Fin 2, S.chosenPlaces i) × Bool, ResField x.1.2.val) : Ô E :=
  pairedResidueLift (fun p ↦ t (p, false)) (fun p ↦ t (p, true))

/-- The lift of the zero residue family is the zero integral adele. -/
@[simp]
lemma liftAboveM_zero : liftAboveM (S := S) 0 = 0 := by
  simp [liftAboveM, pairedResidueLift, residueLiftOnChosenPlaces, leastNatResidue]

/-- The reduction at each place above the level `M` recovers the specified residue. -/
lemma liftAboveM_spec (t : ∀ x : (Σ i : Fin 2, S.chosenPlaces i) × Bool, ResField x.1.2.val)
    (x : (Σ i : Fin 2, S.chosenPlaces i) × Bool) : S.reduceAboveM x (liftAboveM t) = t x := by
  obtain ⟨p, b⟩ := x
  have h := pairedResidueLift_spec (fun p ↦ t (p, false)) (fun p ↦ t (p, true)) p
  cases b
  · exact h.1
  · exact h.2

end PoincareMap.BesselSeriesData

/-!
## The group U(X₀) in the lattice basis: integrality, reduction, class sums

The unitary group `UnitaryGroups.Gf E 𝔰.κ` of the standard form on `X₀`, with basis indexed by `𝔰.κ`, over
the finite adeles embeds, by `PoincareMap.BesselSeriesData.inclHFin`, in the larger unitary group of the filling data
`S` (`PoincareMap.BesselSeriesData`). The larger group is written in the basis of a lattice that involves the idele
`S.piN` of norm `S.N` at the index `𝔰.k₀`.

`MatrixAlgebra.IsIntMatrix` says that a matrix has entries in a subring; `scaleAt p k₀` is the diagonal
matrix with `p` at `k₀` and `1` elsewhere; `congruenceGL M e` is the group of integral invertible
matrices whose rows `e i` are congruent to those of `1` modulo `M`.
-/

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

open NumberField Matrix Valued
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : BesselSeriesData E 𝔰)

/-- Let `S.piN` be the integral idele of the filling data `S`, and let `l` be a matrix over the
finite adeles with rows indexed by `𝔰.κ`; a matrix is integral (`IsIntMatrix (Ô E)`) if its entries
are integral finite adeles. The columns of `middleInclusionMatrix 𝔰 S.piN` are the orthonormal basis
vectors of `X₀` in the lattice basis of `X₀ ⊕ ⟨z⟩`. Its product with `l` is integral iff `l` is
integral and every entry of row `k₀` of `l` is `S.piN` times an integral adele. -/
lemma isIntMatrix_middleInclusionMatrix_mul_iff {m : Type*} {l : Matrix 𝔰.κ m (𝔸f E)} :
    IsIntMatrix (Ô E) (middleInclusionMatrix 𝔰 S.piN * l) ↔
      IsIntMatrix (Ô E) l ∧ ∀ j : m, l 𝔰.k₀ j ∈ Ô E ∙ S.piN.val := by
  -- The product has the rows of `l` outside `k₀`, row `k₀` times `star piN`, and row `k₀` times
  -- `-piN⁻¹`. As `piN` and `star piN` are integral, the last row decides for row `k₀`.
  have h_rows : IsIntMatrix (Ô E) (middleInclusionMatrix 𝔰 S.piN * l) ↔
      IsIntMatrix (Ô E) (scaleAt (star S.piN.val) 𝔰.k₀ * l) ∧
        ∀ j : m, S.piN⁻¹.val * l 𝔰.k₀ j ∈ Ô E := by
    simp [middleInclusionMatrix, IsIntMatrix, Matrix.mul_apply]
  rw [h_rows, isIntMatrix_scaleAt_mul_iff]
  constructor
  · rintro ⟨⟨-, h_other⟩, h_div⟩
    have h_row (j : m) : l 𝔰.k₀ j ∈ Ô E := by
      simpa using mul_mem S.piN_mem (h_div j)
    have h_int : IsIntMatrix (Ô E) l := by
      intro i j
      obtain rfl | hi := eq_or_ne i 𝔰.k₀
      · exact h_row j
      · exact h_other i hi j
    exact ⟨h_int, fun j ↦ mem_span_unit_iff.2 (h_div j)⟩
  · rintro ⟨h_int, h_span⟩
    have h_star (j : m) : star S.piN.val * l 𝔰.k₀ j ∈ Ô E :=
      mul_mem (star_mem_Ô S.piN_mem) (h_int 𝔰.k₀ j)
    have h_div (j : m) : S.piN⁻¹.val * l 𝔰.k₀ j ∈ Ô E := mem_span_unit_iff.1 (h_span j)
    exact ⟨⟨h_star, fun i _ j ↦ h_int i j⟩, h_div⟩

/-- If `l` stays integral after dividing its row `k₀` by `S.piN`, then the product of
`middleInclusionMatrix 𝔰 S.piN` with `l` is integral. -/
lemma isIntMatrix_middleInclusionMatrix_mul_of_scaleAt {m : Type*} {l : Matrix 𝔰.κ m (𝔸f E)}
    (hl : IsIntMatrix (Ô E) (scaleAt S.piN⁻¹.val 𝔰.k₀ * l)) :
    IsIntMatrix (Ô E) (middleInclusionMatrix 𝔰 S.piN * l) := by
  obtain ⟨h_div, h_other⟩ := isIntMatrix_scaleAt_mul_iff.1 hl
  refine S.isIntMatrix_middleInclusionMatrix_mul_iff.2
    ⟨fun i j ↦ ?_, fun j ↦ mem_span_unit_iff.2 (h_div j)⟩
  obtain rfl | hi := eq_or_ne i 𝔰.k₀
  · simpa using mul_mem S.piN_mem (h_div j)
  · exact h_other i hi j

/-- The blocks follow `𝔰.BesselIndex = Fin ϱ ⊕ (𝔰.κ ⊕ Unit) ⊕ Fin ϱ`. The image of `k` in the large
unitary group, in the lattice basis, differs from `1` only in the block with rows `𝔰.κ ⊕ Unit` and
columns `𝔰.κ`. There the difference is `middleInclusionMatrix * ((k - 1) * D)` with `D` the diagonal
matrix `scaleAt (star piN⁻¹) k₀`. -/
lemma inclHFin_sub_one_eq {k : U (1 : Matrix 𝔰.κ 𝔰.κ (𝔸f E))} :
    (S.inclHFin k).val.val - 1 = fromBlocks 0 0 0 (fromBlocks (fromCols
      (middleInclusionMatrix 𝔰 S.piN * ((k.val.val - 1) * scaleAt (star S.piN⁻¹.val) 𝔰.k₀)) 0)
      0 0 0) := by
  -- `S.inclHFin k` is the conjugate, by the lattice basis `B`, of `k` acting on the block `𝔰.κ`.
  let B : GL 𝔰.BesselIndex (𝔸f E) := besselLatticeBasis 𝔰 S.piN
  have h_block : (toBesselH 𝔰 (S.N : 𝔸f E) k).val.val - 1 =
      fromBlocks 0 0 0 (fromBlocks (fromBlocks (k.val.val - 1) 0 0 0) 0 0 0) := by
    simp [toBesselH, ← Matrix.ext_iff, Matrix.one_apply]
  have h_conj : (S.inclHFin k).val.val - 1 =
      B⁻¹.val * ((toBesselH 𝔰 (S.N : 𝔸f E) k).val.val - 1) * B.val := by
    simp [inclHFin, toLatticeBasis, B, mul_sub, sub_mul]
  rw [h_conj, h_block]
  simp [B, besselLatticeBasis, fromBlocks_multiply, fromCols_mul_fromBlocks, Matrix.mul_assoc]

/-- A property that holds for `0` holds for all entries of `S.inclHFin k - 1` iff it holds for all
entries of `middleInclusionMatrix * ((k - 1) * D)`, with `D` the diagonal matrix
`scaleAt (star piN⁻¹) k₀`. -/
lemma forall_inclHFin_sub_one_iff {k : U (1 : Matrix 𝔰.κ 𝔰.κ (𝔸f E))} (P : 𝔸f E → Prop) (hP : P 0) :
    (∀ a b : 𝔰.BesselIndex, P (((S.inclHFin k).val.val - 1) a b)) ↔
      ∀ (a : 𝔰.κ ⊕ Unit) (b : 𝔰.κ),
        P ((middleInclusionMatrix 𝔰 S.piN * ((k.val.val - 1) * scaleAt (star S.piN⁻¹.val) 𝔰.k₀) :
          Matrix (𝔰.κ ⊕ Unit) 𝔰.κ (𝔸f E)) a b) := by
  rw [inclHFin_sub_one_eq]
  simp [hP]

/-- The diagonal matrix with `a ∈ O` at `o` and `1` elsewhere has entries in the subring `O`. -/
lemma isIntMatrix_scaleAt {A κ : Type*} [CommRing A] [DecidableEq κ] {O : Subring A} {a : A}
    (ha : a ∈ O) (o : κ) : IsIntMatrix O (scaleAt a o) := by
  simp [ha, IsIntMatrix, diagonal, ite_mem]

/-- Let `p` be an integral idele such that at each place `p` or its conjugate is a unit. Let `L` be
the lattice of integral vectors whose coordinate `o` is divisible by `p`; its dual `L^∨` consists of
the vectors that are integral except for a denominator `p̄` in that coordinate. A finite adelic
unitary matrix `k` is integral with row `o` congruent to that of `1` modulo `p` if and only if
`k - 1` maps `L^∨` into `L`. -/
lemma mem_congruenceGL_iff_isIntMatrix_scaleAt {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : (𝔸f E)ˣ) (o : κ) (hp_int : p.val ∈ Ô E)
    (hp_unit : ∀ w : FinPlace E, v (p.val w) = 1 ∨ v (p.val (star w)) = 1) {k : Gf E κ} :
    k.val ∈ congruenceGL (Ô E ∙ p.val) (fun _ : Unit ↦ o) ↔
      IsIntMatrix (Ô E) (scaleAt p⁻¹.val o * ((k.val.val - 1) * scaleAt (star p⁻¹.val) o)) := by
  refine ⟨isIntMatrix_scaleAt_mul_sub_one_mul_scaleAt p o hp_unit, fun hM ↦ ?_⟩
  -- Undo the divisions by multiplying with integral diagonal matrices.
  have h_row : IsIntMatrix (Ô E) (scaleAt p⁻¹.val o * (k.val.val - 1)) := by
    simpa +contextual [Matrix.mul_assoc, ← star_mul] using
      hM.mul (isIntMatrix_scaleAt (star_mem_Ô hp_int) o)
  have h_sub : IsIntMatrix (Ô E) (k.val.val - 1) := by
    simpa +contextual [← Matrix.mul_assoc] using (isIntMatrix_scaleAt hp_int o).mul h_row
  refine ⟨mem_stdLevel.2 ?_, fun _ j ↦ mem_span_unit_iff.2 ?_⟩
  · simpa [IsIntMatrix] using h_sub.add .one
  · simpa using h_row o j

/-- An element `x` of the large unitary group lies in the stabilizer of the lattice iff `x - 1` is
integral: an isometry of a unimodular form with `x - 1` integral has an integral inverse. -/
lemma mem_latticeStabilizer_iff_isIntMatrix_sub_one {x : S.GFin} :
    x ∈ S.latticeStabilizer ↔ IsIntMatrix (Ô E) (x.val.val - 1) := by
  refine ⟨fun hx ↦ hx.isIntMatrix.sub .one, fun hx ↦ ?_⟩
  rw [latticeStabilizer, ← unitaryLevel_one]
  exact S.isUnimodular_latticeMiddle.splitGram.mem_unitaryLevel (one_mem _) (by simpa using hx)

/-- Let `k` be a unitary matrix for the identity form on `𝔰.κ` over the finite adeles `𝔸f E`. Its
image `S.inclHFin k` in the finite adelic unitary group of V, written in the lattice basis, lies in
`S.latticeStabilizer` exactly when `k` lies in `congruenceGL`. That means `k` is integral and its
row at `𝔰.k₀` is congruent to that of `1` modulo the integral idele `S.piN`. -/
lemma inclHFin_mem_latticeStabilizer_iff {k : U (1 : Matrix 𝔰.κ 𝔰.κ (𝔸f E))} :
    S.inclHFin k ∈ S.latticeStabilizer ↔
      k.val ∈ congruenceGL (Ô E ∙ S.piN.val) fun _ : Unit ↦ 𝔰.k₀ := by
  -- Both sides say that `(k - 1) * D⁻¹` stays integral after dividing its row `k₀` by `piN`, `D`
  -- being the diagonal matrix `scaleAt (star piN) k₀`.
  have h_mid : IsIntMatrix (Ô E) ((S.inclHFin k).val.val - 1) ↔ IsIntMatrix (Ô E)
      (middleInclusionMatrix 𝔰 S.piN * ((k.val.val - 1) * scaleAt (star S.piN⁻¹.val) 𝔰.k₀)) :=
    S.forall_inclHFin_sub_one_iff (fun x ↦ x ∈ Ô E) (zero_mem _)
  have h_unit (w : FinPlace E) : v (S.piN.val w) = 1 ∨ v (S.piN.val (star w)) = 1 :=
    (S.N_split w).imp_right And.right
  rw [mem_latticeStabilizer_iff_isIntMatrix_sub_one, h_mid,
    mem_congruenceGL_iff_isIntMatrix_scaleAt S.piN 𝔰.k₀ S.piN_mem h_unit]
  refine ⟨fun hM ↦ ?_, S.isIntMatrix_middleInclusionMatrix_mul_of_scaleAt⟩
  obtain ⟨h_int, h_row⟩ := S.isIntMatrix_middleInclusionMatrix_mul_iff.1 hM
  exact isIntMatrix_scaleAt_mul_iff.2
    ⟨fun j ↦ mem_span_unit_iff.1 (h_row j), fun i _ j ↦ h_int i j⟩

/-- Let `k` be a unitary matrix for the standard form on `X₀`, with basis indexed by `𝔰.κ`, over the
finite adeles. The embedding `S.inclHFin` sends it to the finite adelic unitary group of the whole
space, written in the lattice basis of `S`; `S.latticeStabilizer` consists of the elements whose
matrix in this basis is invertible over `Ô E`. Let `S.inclHFin k` lie in it, so that `k` is
integral. For `i : Fin 2`, indexing the level primes p₀, p₁ of `S`, and a place `w` in
`S.chosenPlaces i`, of norm p_i, the reduction `S.reduction` of `S.inclHFin k` modulo `w` is `1`
exactly when that of `k` is; `stdLevel.reduceAt w` is the entrywise reduction modulo `w` of integral
unitary matrices. -/
lemma reduction_inclHFin_eq_one_iff {k : U (1 : Matrix 𝔰.κ 𝔰.κ (𝔸f E))}
    (h_mem : S.inclHFin k ∈ S.latticeStabilizer) (i : Fin 2) (w : S.chosenPlaces i) :
    S.reduction ⟨S.inclHFin k, h_mem⟩ i w = 1 ↔
      stdLevel.reduceAt w ⟨k, (S.inclHFin_mem_latticeStabilizer_iff.mp h_mem).1⟩ = 1 := by
  -- Each side says that all entries of the matrix minus `1` have valuation `< 1` at `w`.
  have h_left : S.reduction ⟨S.inclHFin k, h_mem⟩ i w = 1 ↔
      ∀ a b : 𝔰.BesselIndex, v (((S.inclHFin k).val.val - 1) a b w) < 1 :=
    intGL.map_eq_one.trans (forall₂_congr fun _ _ ↦ reduceAt_eq_zero)
  have h_right : stdLevel.reduceAt w ⟨k, (S.inclHFin_mem_latticeStabilizer_iff.mp h_mem).1⟩ = 1 ↔
      ∀ a b : 𝔰.κ, v ((k.val.val - 1) a b w) < 1 :=
    intGL.map_eq_one.trans (forall₂_congr fun _ _ ↦ reduceAt_eq_zero)
  rw [h_left, h_right, S.forall_inclHFin_sub_one_iff (fun x ↦ v (x w) < 1) (by simp)]
  -- As `w` has norm `levelPrime i ≠ N`, `piN` and its conjugate are units at `w` and do not
  -- change valuations; the extra row of `middleInclusionMatrix` repeats the condition on row `k₀`.
  have h_unit {u : FinPlace E} (hu : u.q = S.levelPrime i) : v (S.piN.val u) = 1 :=
    (S.N_split u).resolve_right fun h_N ↦ (S.levelPrime_prime_and_ne i).2 (hu.symm.trans h_N.1)
  have h_row : (∀ a b : 𝔰.κ, v ((k.val.val - 1) a b w) < 1) →
      ∀ b : 𝔰.κ, v ((k.val.val - 1) 𝔰.k₀ b w) < 1 := fun h_all ↦ h_all 𝔰.k₀
  simpa [S.chosenPlaces_q i, h_unit, idele_inv_apply_and_ne_zero, apply_ite, ite_apply,
    middleInclusionMatrix, diagonal, Matrix.mul_apply] using h_row

/-- The classes `S.Classes` are the double cosets, in the finite adelic points of `U(X₀)`, of the
rational points `stdRatPoints` and the level subgroup `S.sourceLevel` of the filling data. At this
level the stabilisers are trivial, so the class sum of `f` (the sum over the double cosets weighted
by the inverse orders of the stabilisers) is the plain sum over the classes. -/
lemma classSum_sourceLevel_eq_sum (f : Gf E 𝔰.κ → ℝ) :
    classSum stdRatPoints S.sourceLevel f = (∑ c : S.Classes, f c.out : ℝ) := by
  rw [← finsum_eq_sum_of_fintype]
  exact finsum_congr fun c ↦ by simp [classAut_eq_bot]

end PoincareMap.BesselSeriesData

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

open Matrix Fin Nat Function intGL Units IsAdelic

section
variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : BesselSeriesData E 𝔰}

/-- Conjugation exchanges the reductions at a chosen place and at its conjugate. -/
lemma reduceAboveM_star (q : Σ i : Fin 2, S.chosenPlaces i) (b : Bool) (z : Ô E) :
    S.reduceAboveM (q, b) (star z) = S.reduceAboveM (q, !b) z := by
  cases b <;> simp [reduceAboveM, starRingEnd_apply]

open scoped Classical in
/-- Let `w` be a place above `M`, the product of the two level primes: a chosen place, or its
conjugate if the Boolean is true. Residues at `w` lift to integral adeles, `0` to `0`, that vanish
at all other places above `M`. -/
def singleResidueLift (w : (Σ i : Fin 2, S.chosenPlaces i) × Bool) (t : ResField w.1.2.val) : Ô E :=
  liftAboveM (Pi.single w t)

/-- A single-place lift sends zero to zero and recovers the specified residue at that place.
At all other places above `M` its reduction is zero. -/
lemma singleResidueLift_spec (w : (Σ i : Fin 2, S.chosenPlaces i) × Bool) :
    singleResidueLift w 0 = 0 ∧
      (∀ t : ResField w.1.2.val, S.reduceAboveM w (singleResidueLift w t) = t) ∧
      ∀ w' ≠ w, ∀ t : ResField w.1.2.val, S.reduceAboveM w' (singleResidueLift w t) = 0 := by
  classical
  simp +contextual [singleResidueLift, liftAboveM_spec]

end

variable {E W : Type} {𝔰 : Shape} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {S : BesselSeriesData E 𝔰}

/-- The finite adelic Eichler map for a given row and integral trace-one element. -/
noncomputable def latticeStabilizerEichler [Floors.TraceOne (Ô E)]
    (a : Fin (𝔰.ϱ + 1)) (r : Ô E) (x : Fin (𝔰.ϱ + 1) → Ô E)
    (m : 𝔰.BesselIndex → Ô E) (hx : ∀ b ≥ a, x b = 0) (hm : ∀ b < a, m (𝔰.besselFrame b) = 0) :
    S.GFin :=
  let hv := hermitianRowVector_spec (S.latticeMiddle (Ô E)).splitGram m
  let u := frameEichler a x r hx (fun b hb ↦ hv.symm ▸ hm b hb)
  U.map (Ô E).subtype (by simp) (map_splitGram_latticeMiddle _) u

omit [HasPrimitiveRoot5040 E] in
lemma latticeStabilizerEichler_spec [Floors.TraceOne (Ô E)] (a : Fin (𝔰.ϱ + 1)) (r : Ô E) (x : Fin (𝔰.ϱ + 1) → Ô E)
    (m : 𝔰.BesselIndex → Ô E) (hx : ∀ b ≥ a, x b = 0) (hm : ∀ b < a, m (𝔰.besselFrame b) = 0) :
    let u := latticeStabilizerEichler (S := S) a r x m hx hm
    u ∈ S.latticeStabilizer ∧ u ∈ besselU ∧
      simpleRootSum u = r * (m ∘ 𝔰.besselFrame ⬝ᵥ cons 0 (init x) : Ô E) ∧
      ∀ (_hu : u ∈ S.latticeStabilizer) (w : (Σ i : Fin 2, S.chosenPlaces i) × Bool),
        (∀ i : Fin (𝔰.ϱ + 1), S.reduceAboveM w (star (x i)) = 0) →
        (intGL.map (S.reduceAboveM w) ⟨u, _hu⟩).val =
          1 + S.reduceAboveM w r •
            vecMulVec (frameImage 1 *ᵥ S.reduceAboveM w ∘ x) (S.reduceAboveM w ∘ m) := by
  -- Take the Eichler map over `Ô` for the vector `v` with `h(v, ·) = m` and an integral `τ` of
  -- trace `1`, and push it into the finite adeles.
  let v := hermitianRowVector (S.latticeMiddle (Ô E)).splitGram m
  have hv := hermitianRowVector_spec (S.latticeMiddle (Ô E)).splitGram m
  let u := frameEichler a x r hx (fun b hb ↦ hv.symm ▸ hm b hb)
  obtain ⟨hu, hu_sum, hu_eq⟩ := frameEichler_spec a x r hv hx hm
  change u.val.val = _ at hu_eq
  change simpleRootSum u = _ at hu_sum
  let u' : S.GFin := U.map (Ô E).subtype (by simp) (map_splitGram_latticeMiddle _) u
  have hu'_sum : simpleRootSum u' = (simpleRootSum u : Ô E) := (map_sum (Ô E).subtype _ _).symm
  change u' ∈ S.latticeStabilizer ∧ u' ∈ besselU ∧ _
  refine ⟨⟨u, rfl⟩, hu.map_mem_agreeWithOneOn _, ?_, fun _ w hw ↦ ?_⟩
  · change simpleRootSum u' = _
    rw [hu'_sum, hu_sum, Subring.coe_mul]
  · change u.val.val.map (S.reduceAboveM w) = _
    -- The last term of `eichlerMap` carries the factor `star x`, so it vanishes modulo `w`.
    simp [hu_eq, eichlerMap, hv, hw, vecMulVec_apply, apply_ite, ← ext_iff, dotProduct, mulVec,
      vecMul, Matrix.one_apply]

/-- Let the coordinates `x` in the frame vanish from `a` on, and let the linear form `m` kill the
frame vectors below `a`; both are integral, and so is `r`. Then some `u` in the stabilizer of the
lattice, an Eichler map, lies in the Bessel unipotent group, and the sum of its superdiagonal
entries on the frame is `r` times the value of `m` on `x` shifted up by one index. Modulo a place
`w` above `M` that divides `star x`, it is `1 + r (f x) m`, where `f x = frameImage 1 *ᵥ x` is the
vector with coordinates `x`. -/
lemma exists_eichler_mem_latticeStabilizer (a : Fin (𝔰.ϱ + 1)) (r : Ô E) (x : Fin (𝔰.ϱ + 1) → Ô E)
    (m : 𝔰.BesselIndex → Ô E) (hx : ∀ b ≥ a, x b = 0) (hm : ∀ b < a, m (𝔰.besselFrame b) = 0) :
    ∃ u : S.latticeStabilizer, u.val ∈ besselU ∧
      simpleRootSum u.val = r * (m ∘ 𝔰.besselFrame ⬝ᵥ cons 0 (init x) : Ô E) ∧
      ∀ w : (Σ i : Fin 2, S.chosenPlaces i) × Bool,
        (∀ i : Fin (𝔰.ϱ + 1), S.reduceAboveM w (star (x i)) = 0) →
        (intGL.map (S.reduceAboveM w) ⟨u, u.property⟩).val =
          1 + S.reduceAboveM w r •
            vecMulVec (frameImage 1 *ᵥ S.reduceAboveM w ∘ x) (S.reduceAboveM w ∘ m) := by
  obtain ⟨-, -, τ, hτ_mem, -, -, hτ⟩ := exists_skew_unit (A := 𝔸f E)
  have : Floors.TraceOne (Ô E) := ⟨⟨τ, hτ_mem⟩, Subtype.ext hτ⟩
  obtain ⟨hu, h_bessel, h_sum, h_reduce⟩ := latticeStabilizerEichler_spec (S := S) a r x m hx hm
  exact ⟨⟨_, hu⟩, h_bessel, h_sum, h_reduce hu⟩

end PoincareMap.BesselSeriesData

end
