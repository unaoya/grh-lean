module

public import KeyTheorems.PoincareMap.Terms.Contributing.ResidueLifts
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorBesselSubgroups

/-!
# Frame fixers at the level primes

Reduction of an integral element gives actions on the frame and its opposite. Their fixed vectors control the places where the frames meet, and therefore the indices of the determinants of products with their last vectors.

## Relation to the literature

Source: new. Part of the description of the contributing terms of the Poincaré map estimate, shown
for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

noncomputable section

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

open Function Matrix Finset
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}

/-- The action of `s` on the lattice modulo the place `p` of `E` above `M`: by its component at the
chosen place `w`, or by the inverse adjoint if `p` is the conjugate of `w`.
The name `actionAt` referred to the residue action at this place. -/
def residueActionAtPlace (s : S.ResidueGL) (p : (Σ i : Fin 2, S.chosenPlaces i) × Bool) :
    Matrix 𝔰.BesselIndex 𝔰.BesselIndex (ResField (p.1.snd : FinPlace E)) :=
  (S.idOrInvAdjoint p.2 (s p.1.fst p.1.snd)).val

/-- A nonzero vector of the span of the frame modulo the chosen place `w` (first component `false`)
or modulo its conjugate (`true`), given by its coordinates in the frame.
The name `FrameVector` referred to the chosen nonzero vector of the residue frame span. -/
abbrev ResidueFrameVectorAtEitherPlace {i : Fin 2} (w : S.chosenPlaces i) : Type :=
  Bool × {v : Fin (𝔰.ϱ + 1) → ResField (w : FinPlace E) // v ≠ 0}

/-- For `d = (ε, v)`, the subgroup of the `s` that fix the vector of the span of the frame with
coordinates `v`; the columns of `inclMatrix _ 𝔰.besselFrame` are the frame vectors. If `ε` is false,
`s` acts modulo `w` by its component at `w`; if `ε` is true, it acts modulo the conjugate of `w` by
the inverse adjoint of that component (`S.idOrInvAdjoint ε` makes this choice). See
`mem_residueFrameVectorStabilizer`, `mem_residueFrameVectorStabilizer_false` and `mem_residueFrameVectorStabilizer_true`.
The name `vectorFixer` referred to the subgroup fixing this one vector. -/
def residueFrameVectorStabilizer {i : Fin 2} (w : S.chosenPlaces i)
    (d : S.ResidueFrameVectorAtEitherPlace w) : Subgroup S.ResidueGL :=
  (MulAction.stabilizer (GL 𝔰.BesselIndex (ResField (w : FinPlace E)))
      (inclMatrix (ResField (w : FinPlace E)) 𝔰.besselFrame *ᵥ d.2.val)).comap
    (MonoidHom.mk' (fun s : S.ResidueGL ↦ S.idOrInvAdjoint d.1 (s i w)) (by simp))

/-- For `d = (ε, v)`, an element `s` lies in `residueFrameVectorStabilizer w d` iff its action modulo the place
`(w, ε)` fixes the combination of the frame vectors with coordinates `v`. -/
lemma mem_residueFrameVectorStabilizer {i : Fin 2} {w : S.chosenPlaces i}
    {d : S.ResidueFrameVectorAtEitherPlace w} {s : S.ResidueGL} :
    s ∈ S.residueFrameVectorStabilizer w d ↔
      S.residueActionAtPlace s (⟨i, w⟩, d.1) *ᵥ frameImage 1 *ᵥ d.2.val = frameImage 1 *ᵥ d.2.val :=
  .rfl

/-- To fix a vector modulo the chosen place `w` is to fix it by the component at `w`. -/
lemma mem_residueFrameVectorStabilizer_false {i : Fin 2} {w : S.chosenPlaces i}
    {v : {v : Fin (𝔰.ϱ + 1) → ResField (w : FinPlace E) // v ≠ 0}} {s : S.ResidueGL} :
    s ∈ S.residueFrameVectorStabilizer w (false, v) ↔
      (s i w).val *ᵥ frameImage 1 *ᵥ v.val = frameImage 1 *ᵥ v.val :=
  .rfl

/-- To fix a vector modulo the conjugate of `w` is to fix, by the inverse transpose of the component
at `w`, the linear form that the vector defines through the Gram matrix of the lattice basis. -/
lemma mem_residueFrameVectorStabilizer_true {i : Fin 2} {w : S.chosenPlaces i}
    {v : {v : Fin (𝔰.ϱ + 1) → ResField (w : FinPlace E) // v ≠ 0}} {s : S.ResidueGL} :
    s ∈ S.residueFrameVectorStabilizer w (true, v) ↔
      invTransposeGL (s i w) •
          (S.latticeMiddle (ResField (w : FinPlace E))).splitGram *ᵥ frameImage 1 *ᵥ v.val =
        (S.latticeMiddle (ResField (w : FinPlace E))).splitGram *ᵥ frameImage 1 *ᵥ v.val := by
  let : StarRing (ResField (w : FinPlace E)) := starRingOfComm
  let J : GL 𝔰.BesselIndex (ResField (w : FinPlace E)) :=
    (Floors.IsHermitianUnit.isUnit (J := (S.latticeMiddle
      (ResField (w : FinPlace E))).splitGram)).unit
  set x : 𝔰.BesselIndex → ResField (w : FinPlace E) := frameImage 1 *ᵥ v.val
  -- The inverse adjoint is the conjugate of the inverse transpose by `J⁻¹`.
  change (J⁻¹ * invTransposeGL (s i w) * J⁻¹⁻¹) • x = x ↔ invTransposeGL (s i w) • J • x = J • x
  rw [inv_inv, mul_smul, mul_smul, inv_smul_eq_iff]

/-- The matrix `g` applied to the combination of the frame vectors with coordinates `x` is the
combination of their images with the same coordinates. -/
lemma mulVec_frameImage_one_mulVec {R : Type*} [CommRing R]
    (g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) (x : Fin (𝔰.ϱ + 1) → R) :
    g *ᵥ frameImage 1 *ᵥ x = frameImage g *ᵥ x := by
  rw [mulVec_mulVec]
  exact congrArg (fun N ↦ N *ᵥ x) (mul_inclMatrix g 𝔰.besselFrame)

/-- The element `s` meets at the place `p` of `E` above `M`: modulo `p`, the span of the frame and
its image under `s` share a nonzero vector.
The name `MeetsAt` referred to the two frame spans meeting in a nonzero vector. -/
def HasNonzeroFrameIntersectionAt (s : S.ResidueGL) (p : (Σ i : Fin 2, S.chosenPlaces i) × Bool) : Prop :=
  ∃ x y : Fin (𝔰.ϱ + 1) → ResField (p.1.snd : FinPlace E),
    x ≠ 0 ∧ frameImage 1 *ᵥ x = frameImage (S.residueActionAtPlace s p) *ᵥ y

open Classical in
/-- The absolute norm of the product of the places at which `s` meets; a place above
`S.levelPrime i` has norm `S.levelPrime i`.
The name `meetNorm` referred to the norm of the product of the places where the spans meet. -/
def frameIntersectionPlaceNormProd (s : S.ResidueGL) : ℕ :=
  ∏ p : (Σ i : Fin 2, S.chosenPlaces i) × Bool with S.HasNonzeroFrameIntersectionAt s p, S.levelPrime p.1.fst

/-- An element that fixes a nonzero vector of the span of the frame modulo a place meets there. -/
lemma hasNonzeroFrameIntersectionAt_of_mem_residueFrameVectorStabilizer {i : Fin 2}
    {w : S.chosenPlaces i} {d : S.ResidueFrameVectorAtEitherPlace w}
    {s : S.ResidueGL} (hs : s ∈ S.residueFrameVectorStabilizer w d) : S.HasNonzeroFrameIntersectionAt s (⟨i, w⟩, d.1) := by
  rw [mem_residueFrameVectorStabilizer, mulVec_frameImage_one_mulVec] at hs
  exact ⟨d.2.val, d.2.val, d.2.property, hs.symm⟩

open scoped Classical in
/-- If `s` meets at every place of a set `A` of places above `M`, the product of their norms is at
most `frameIntersectionPlaceNormProd s`, the product of the norms of all the places at which `s` meets. -/
lemma prod_le_frameIntersectionPlaceNormProd {s : S.ResidueGL} {A : Finset ((Σ i : Fin 2, S.chosenPlaces i) × Bool)}
    (hA : ∀ p ∈ A, S.HasNonzeroFrameIntersectionAt s p) :
    ∏ p ∈ A, S.levelPrime p.1.fst ≤ S.frameIntersectionPlaceNormProd s :=
  prod_le_prod_of_subset_of_one_le (fun p hp ↦ mem_filter.2 ⟨mem_univ p, hA p hp⟩)
    fun p _ _ ↦ (S.levelPrime_prime_and_ne p.1.fst).1.one_le

/-- The norm of the product of the places above `M` at which `s` meets is at least `1`. -/
lemma one_le_frameIntersectionPlaceNormProd (s : S.ResidueGL) : 1 ≤ S.frameIntersectionPlaceNormProd s := by
  simpa using prod_le_frameIntersectionPlaceNormProd (s := s) (A := ∅) (by simp)

/-- The subgroup of the elements that fix the given vector modulo `w` or its conjugate, for every
`w` in a set of chosen places above the first level prime. The vectors at other places are
ignored.
The name `fixer` referred to fixing the chosen vectors simultaneously. -/
def frameVectorStabilizerAtPlaces (places : Finset (S.chosenPlaces 0))
    (vectors : ∀ w : S.chosenPlaces 0, S.ResidueFrameVectorAtEitherPlace w) : Subgroup S.ResidueGL :=
  ⨅ w ∈ places, S.residueFrameVectorStabilizer w (vectors w)

/-- An element lies in `frameVectorStabilizerAtPlaces places vectors` iff it fixes `vectors w` for every `w` in
`places`. -/
lemma mem_frameVectorStabilizerAtPlaces {places : Finset (S.chosenPlaces 0)}
    {vectors : ∀ w : S.chosenPlaces 0, S.ResidueFrameVectorAtEitherPlace w} {s : S.ResidueGL} :
    s ∈ S.frameVectorStabilizerAtPlaces places vectors ↔ ∀ w ∈ places, s ∈ S.residueFrameVectorStabilizer w (vectors w) := by
  simp [frameVectorStabilizerAtPlaces, Subgroup.mem_iInf]

open scoped Classical in
/-- For `w` not in `places`, `s` lies in `S.frameVectorStabilizerAtPlaces` for `insert w places` and `update vectors w d`
iff `s` lies in `S.frameVectorStabilizerAtPlaces places vectors` and in `S.residueFrameVectorStabilizer w d`, the subgroup fixing the vector
`d` at `w`. -/
lemma mem_frameVectorStabilizerAtPlaces_insert {places : Finset (S.chosenPlaces 0)}
    {w : S.chosenPlaces 0} (hw : w ∉ places)
    {vectors : ∀ w : S.chosenPlaces 0, S.ResidueFrameVectorAtEitherPlace w} {d : S.ResidueFrameVectorAtEitherPlace w} {s : S.ResidueGL} :
    s ∈ S.frameVectorStabilizerAtPlaces (insert w places) (update vectors w d) ↔
      s ∈ S.frameVectorStabilizerAtPlaces places vectors ∧ s ∈ S.residueFrameVectorStabilizer w d := by
  rw [mem_frameVectorStabilizerAtPlaces, mem_frameVectorStabilizerAtPlaces, forall_mem_insert, update_self, and_comm]
  exact and_congr_left' (forall₂_congr fun v hv ↦ by rw [update_of_ne (ne_of_mem_of_not_mem hv hw)])

/-- At some chosen place above the first level prime, the leading principal minors of order
less than `𝔰.n = ϱ + 1` of the frame product matrix `(h(f_j, s f_l))` are all nonzero.
Here `h` is the reduced form in the lattice basis. The name `IsOpenElement` referred to the
open condition given by the nonvanishing of these minors at that place. -/
def HasNonzeroLeadingFrameMinorsAtSomePlace (s : S.ResidueGL) : Prop :=
  ∃ w : S.chosenPlaces 0, ∀ l : Fin 𝔰.n,
    leadingMinor ((S.latticeMiddle (ResField (w : FinPlace E))).frameGram (s 0 w).val) l.castSucc ≠
      0

/-- The element `s` is `ζ` times an element of the reduction of the Bessel subgroup, the integral
adele `ζ` acting through its residues at the chosen places. -/
def InScalarCoset (ζ : Ô E) (s : S.ResidueGL) : Prop :=
  ∃ t ∈ S.reducedImage besselS, ∀ (i : Fin 2) (w : S.chosenPlaces i),
    (s i w).val = NumberFields.reduceAt (w : FinPlace E) ζ • (t i w).val

end PoincareMap.BesselSeriesData

/-!
## Common vectors of two flags

Two matrices `P`, `P'` with columns indexed by `Fin (n + 1)` give two flags, spanned by the first
columns. A common vector is a relation `P *ᵥ x = P' *ᵥ y`. Indices start at `0`.
-/

namespace PoincareMap
open Matrix Fin

variable {F ι : Type*} [Field F] {n : ℕ} {P P' : Matrix ι (Fin (n + 1)) F}
  {x y : Fin (n + 1) → F} {μ μ' : F} {j l : Fin (n + 1)}

/-- The index `j` is the top index of the vector with coordinates `x` in one frame and `y` in the
other: the least index above which both vanish. For two zero vectors this is `0`.
The name `IsTopIndex` referred to the upper end of the joint support. -/
def IsLastSupportIndexOfPair (x y : Fin (n + 1) → F) (j : Fin (n + 1)) : Prop :=
  IsLeast {a : Fin (n + 1) | ∀ b > a, x b = 0 ∧ y b = 0} j

open scoped Classical in
/-- The largest index where at least one coordinate vector is nonzero, with value `0` when both
coordinate vectors vanish. The name `topFrameIndex` referred to the last index needed to express
the vector in both frames. -/
noncomputable def lastNonzeroIndexOfPair (x y : Fin (n + 1) → F) : Fin (n + 1) :=
  (Finset.univ.filter fun a ↦ x a ≠ 0 ∨ y a ≠ 0).sup id

/-- The maximum of the joint support is the least index above which both vectors vanish. -/
lemma lastNonzeroIndexOfPair_spec (x y : Fin (n + 1) → F) :
    IsLastSupportIndexOfPair x y (lastNonzeroIndexOfPair x y) := by
  classical
  unfold IsLastSupportIndexOfPair lastNonzeroIndexOfPair
  constructor
  · intro b h_lt
    by_contra h_nonzero
    have h_mem : b ∈ (Finset.univ.filter fun a ↦ x a ≠ 0 ∨ y a ≠ 0) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, not_and_or.1 h_nonzero⟩
    exact h_lt.not_ge (Finset.le_sup (f := id) h_mem)
  · intro a h_vanish
    refine Finset.sup_le fun b h_mem ↦ ?_
    by_contra h_le
    have h_lt : a < b := lt_of_not_ge h_le
    exact (Finset.mem_filter.1 h_mem).2.elim
      (fun hx ↦ hx (h_vanish b h_lt).1) (fun hy ↦ hy (h_vanish b h_lt).2)

/-- If `x ≠ 0` and `j` is the least index above which `x` and `y` vanish, then `x j` and `y j` are
not both `0`. -/
lemma IsLastSupportIndexOfPair.ne_zero_or_ne_zero (h_top : IsLastSupportIndexOfPair x y j) (hx : x ≠ 0) :
    x j ≠ 0 ∨ y j ≠ 0 := by
  by_contra! h_zero
  have h_from (b : Fin (n + 1)) (hb : j ≤ b) : x b = 0 ∧ y b = 0 := by
    obtain rfl | h_lt := hb.eq_or_lt
    exacts [h_zero, h_top.1 b h_lt]
  cases j using Fin.cases with
  | zero => exact hx (funext fun b ↦ (h_from b b.zero_le).1)
  | succ i =>
    exact i.castSucc_lt_succ.not_ge (h_top.2 fun b hb ↦ h_from b (castSucc_lt_iff_succ_le.1 hb))

/-- Suppose that whenever `μ`, `μ'` are the coefficients at an index of a common vector of the flags
of `P` and `P'`, they are so at the next index. Then coefficients at `j` are coefficients at every
`l ≥ j`. -/
lemma PairOccursInColumnsAt.of_le
    (h_step : ∀ i : Fin n,
      PairOccursInColumnsAt P P' μ μ' i.castSucc → PairOccursInColumnsAt P P' μ μ' i.succ)
    (h_start : PairOccursInColumnsAt P P' μ μ' j) (hjl : j ≤ l) :
    PairOccursInColumnsAt P P' μ μ' l := by
  induction l using Fin.induction with
  | zero => rwa [Fin.le_zero_iff.1 hjl] at h_start
  | succ i ih =>
    obtain rfl | h_lt := hjl.eq_or_lt
    exacts [h_start, h_step i (ih (le_castSucc_iff.2 h_lt))]

/-- If every linear form `m` that kills the columns of index below `j` of `P` and `P'` takes the
same value on `μ` times column `j` of `P` and `μ'` times column `j` of `P'`, then some vector lies
in the span of the columns of index at most `j` of both `P` and `P'`, with coefficients `μ`, `μ'` at
`j`. -/
lemma pairOccursInColumnsAt_of_forall_mul_vecMul_eq [Fintype ι]
    (h_forms : ∀ m : ι → F, (∀ b < j, (m ᵥ* P) b = 0) → (∀ b < j, (m ᵥ* P') b = 0) →
      μ * (m ᵥ* P) j = μ' * (m ᵥ* P') j) : PairOccursInColumnsAt P P' μ μ' j := by
  obtain ⟨x, y, hxy, hx, hy⟩ := exists_mulVec_eq_of_annihilator P P' (Set.Iio j) (Set.Iio j)
    (Pi.single j μ) (Pi.single j μ') fun m hm hm' ↦ by simpa [mul_comm] using h_forms m hm hm'
  exact ⟨x, y, hxy, by simp [hx], by simp [hy],
    fun b hb ↦ by simp [hx b hb.not_gt, hy b hb.not_gt, hb.ne']⟩

/-- Let `w` vanish up to the index `i` and `x` above it. The vector `cons 0 (init x)` is `x` shifted
up by one index, so only one term remains in the sum of the products `w (b + 1) * x b`. -/
lemma dotProduct_cons_zero_init {R : Type*} [CommRing R] {w x : Fin (n + 1) → R} {i : Fin n}
    (hw : ∀ b < i.succ, w b = 0) (hx : ∀ b > i.castSucc, x b = 0) :
    w ⬝ᵥ cons 0 (init x) = x i.castSucc * w i.succ := by
  rw [dotProduct, sum_univ_succ, cons_zero, mul_zero, zero_add,
    Fintype.sum_eq_single i fun b hb ↦ ?_, cons_succ, init, mul_comm]
  obtain h_lt | h_gt := hb.lt_or_gt
  · simp [hw b.succ (succ_lt_succ_iff.2 h_lt)]
  · simp [init, hx b.castSucc (castSucc_lt_castSucc_iff.2 h_gt)]

end PoincareMap

/-!
## Common vectors of two frames modulo a place above `M`

For an element of the stabilizer of the lattice whose reduction agrees (`PoincareMap.BesselSeriesData.Agrees`), the
coefficients at one index of a common vector of the two flags modulo a place `w` above `M` are also
the coefficients at the next index of some common vector, and so up to the last index. Here `M` is
the product of the two level primes, and a place above `M` is a pair of a chosen place and a Boolean
that is true for its conjugate.
-/

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

open Matrix Fin Nat Function intGL Units IsAdelic

section
variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : BesselSeriesData E 𝔰}

/-- For `w`, a chosen place of norm `S.levelPrime i` together with a Boolean that says whether to
conjugate first, `S.residueActionAtPlace (S.reduction k) w` is the integral matrix of `k` reduced entrywise by
`S.reduceAboveM w`. -/
lemma residueActionAtPlace_reduction (k : S.latticeStabilizer) (w : (Σ i : Fin 2, S.chosenPlaces i) × Bool) :
    S.residueActionAtPlace (S.reduction k) w =
      (intGL.map (S.reduceAboveM w) ⟨k.val.val, k.property⟩).val := by
  rw [residueActionAtPlace, ← intGL_map_reduceAboveM]

/-- The action modulo a place `w` above `M` is multiplicative. -/
lemma residueActionAtPlace_mul (s t : S.ResidueGL) (w : (Σ i : Fin 2, S.chosenPlaces i) × Bool) :
    S.residueActionAtPlace (s * t) w = S.residueActionAtPlace s w * S.residueActionAtPlace t w := by
  simp [residueActionAtPlace]

/-- Two elements `s`, `t` of `S.ResidueGL` are equal if `S.residueActionAtPlace s (q, b) = S.residueActionAtPlace t (q, b)`
for every chosen place `q`. Here `b` is fixed: either `b = false` (modulo the chosen places) or
`b = true` (modulo their conjugates). -/
lemma eq_of_forall_residueActionAtPlace_eq (b : Bool) {s t : S.ResidueGL}
    (h_action : ∀ q : Σ i : Fin 2, S.chosenPlaces i,
      S.residueActionAtPlace s (q, b) = S.residueActionAtPlace t (q, b)) : s = t :=
  funext₂ fun i v ↦ (S.idOrInvAdjoint b).injective (Units.ext (h_action ⟨i, v⟩))

end

variable {E W : Type} {𝔰 : Shape} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {S : BesselSeriesData E 𝔰}

/-- Work modulo a place `w` above `M`. Let `k` stabilize the lattice, let its reduction agree, and
write `γ` for `S.residueActionAtPlace (S.reduction k) w`, the matrix of `k` modulo `w`. Suppose that
`f x = γ f y` for the frame `f`, where the coordinates `x` and `y` vanish from `a` on, and let the
linear form `m` kill `f_c` and `γ f_c` for `c < a`. Then `m` takes the same value on the two vectors
obtained by shifting the coordinates up by one index. -/
lemma vecMul_frameImage_dotProduct_cons_init_eq_of_agrees {k : S.latticeStabilizer}
    (hk : S.Agrees (S.reduction k))
    (w : (Σ i : Fin 2, S.chosenPlaces i) × Bool) {a : Fin (𝔰.ϱ + 1)}
    {m : 𝔰.BesselIndex → ResField (w.1.snd : FinPlace E)}
    {x y : Fin (𝔰.ϱ + 1) → ResField (w.1.snd : FinPlace E)}
    (hxy : frameImage 1 *ᵥ x = frameImage (S.residueActionAtPlace (S.reduction k) w) *ᵥ y)
    (hx : ∀ c ≥ a, x c = 0) (hy : ∀ c ≥ a, y c = 0)
    (hm_frame : ∀ c < a, (m ᵥ* frameImage 1) c = 0)
    (hm_image : ∀ c < a, (m ᵥ* frameImage (S.residueActionAtPlace (S.reduction k) w)) c = 0) :
    m ᵥ* frameImage 1 ⬝ᵥ cons 0 (init x) =
      m ᵥ* frameImage (S.residueActionAtPlace (S.reduction k) w) ⬝ᵥ cons 0 (init y) := by
  -- Lift the data to `Ô` and compare the unipotent character on two Eichler maps `u`, `u'` with
  -- `u k ≡ k u'` modulo `M`.
  obtain ⟨p, b⟩ := w
  let lift := singleResidueLift (p, b)
  obtain ⟨lift_zero, h_lift, h_lift_ne⟩ : lift 0 = 0 ∧
      (∀ t : ResField p.2.val, S.reduceAboveM (p, b) (lift t) = t) ∧
      ∀ w' ≠ (p, b), ∀ t : ResField p.2.val, S.reduceAboveM w' (lift t) = 0 :=
    singleResidueLift_spec (p, b)
  set γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (ResField p.2.val) :=
    S.residueActionAtPlace (S.reduction k) (p, b) with hγ
  have h_star (q : Σ i : Fin 2, S.chosenPlaces i) (t : ResField p.2.val) :
      S.reduceAboveM (q, b) (star (lift t)) = 0 := by
    rw [reduceAboveM_star, h_lift_ne (q, !b) (by simp) t]
  -- `liftPairing 1 x` and `liftPairing γ y` lift the two sides to `Ô`; it suffices that `M` divides
  -- their difference.
  let liftPairing (g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (ResField p.2.val))
      (z : Fin (𝔰.ϱ + 1) → ResField p.2.val) : Ô E :=
    lift ∘ (m ᵥ* frameImage g) ⬝ᵥ cons 0 (init (lift ∘ z))
  suffices h_dvd : S.ideleM⁻¹ • (liftPairing 1 x - liftPairing γ y).val ∈ Ô E by
    simpa [liftPairing, dotProduct, sum_univ_succ, init, h_lift, sub_eq_zero] using
      (S.inv_ideleM_smul_mem_iff _).1 h_dvd (p, b)
  -- `Ô` is self-dual for `S.selfDualChar`, so we test against every `r ∈ Ô`.
  refine (S.forall_selfDualChar_mul_eq_one_iff _).1 fun r ↦ ?_
  -- The Eichler map along `r` times the lift of `z` for the lift of the form `m g`.
  have h_eichler (g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (ResField p.2.val))
      (z : Fin (𝔰.ϱ + 1) → ResField p.2.val) (hz : ∀ c ≥ a, z c = 0)
      (hm_g : ∀ c < a, (m ᵥ* frameImage g) c = 0) :
      ∃ u : S.latticeStabilizer, u.val ∈ besselU ∧ simpleRootSum u.val = r * liftPairing g z ∧
        S.residueActionAtPlace (S.reduction u) (p, b) =
          1 + S.reduceAboveM (p, b) r • vecMulVec (frameImage 1 *ᵥ z) (m ᵥ* g) ∧
        ∀ q ≠ p, S.residueActionAtPlace (S.reduction u) (q, b) = 1 := by
    obtain ⟨u, hu, hu_sum, hu_red⟩ := exists_eichler_mem_latticeStabilizer a r (lift ∘ z)
      (lift ∘ (m ᵥ* g))
      (fun c hc ↦ (congrArg lift (hz c hc)).trans lift_zero)
      fun c hc ↦ (congrArg lift (hm_g c hc)).trans lift_zero
    refine ⟨u, hu, hu_sum, ?_, fun q hq ↦ ?_⟩
    · simp [residueActionAtPlace_reduction, hu_red _ fun c ↦ h_star p (z c), comp_def, h_lift]
    · simp [residueActionAtPlace_reduction, hu_red _ fun c ↦ h_star q (z c), comp_def,
        h_lift_ne (q, b) (by simpa using hq), ← Pi.zero_def]
  obtain ⟨u, hu, hu_sum, hu_at, hu_ne⟩ := h_eichler 1 x hx hm_frame
  obtain ⟨u', hu', hu'_sum, hu'_at, hu'_ne⟩ := h_eichler γ y hy hm_image
  have h_red : S.reduction u * S.reduction k = S.reduction k * S.reduction u' := by
    refine eq_of_forall_residueActionAtPlace_eq b fun q ↦ ?_
    obtain rfl | hq := eq_or_ne q p
    · -- Both sides are `γ + r (f x) (m γ)`.
      have h_vec : γ *ᵥ frameImage 1 *ᵥ y = frameImage 1 *ᵥ x := by
        rw [hxy, mulVec_frameImage_one_mulVec]
      simp [residueActionAtPlace_mul, hu_at, hu'_at, ← hγ, add_mul, mul_add, vecMulVec_mul, mul_vecMulVec,
        h_vec]
    · simp [residueActionAtPlace_mul, hu_ne q hq, hu'_ne q hq]
  have h_char : S.selfDualChar (S.ideleM⁻¹.val * (r * liftPairing 1 x)) =
      S.selfDualChar (S.ideleM⁻¹.val * (r * liftPairing γ y)) := by
    simpa only [unipotentChar, hu_sum, hu'_sum] using hk u u' hu hu' h_red
  simpa [smul_def, mul_sub, mul_left_comm r.val, AddChar.map_sub_eq_div,
    (S.selfDualChar.val_isUnit _).div_eq_one_iff_eq] using h_char

/-- One step up modulo a place above `M = p₀ p₁`, the product of the two level primes. Here `w` is a
chosen place, of norm `p₀` or `p₁`, with a Boolean that picks this place or its conjugate. Let `k`
stabilize the lattice, and let its reduction `S.reduction k` agree: integral unipotent `u`, `u'`
with `u k ≡ k u'` modulo `M` have the same unipotent character. Let
`s = S.residueActionAtPlace (S.reduction k) w` be the matrix of `k` modulo the picked place. Let `A_{≤j}` be the
span of the frame vectors `(e₁,…,e_ϱ,z)` of index at most `j`. If `μ`, `μ'` are the coefficients at
`j` of a vector of `A_{≤j} ∩ s A_{≤j}`, they are also the coefficients at `j + 1` of some vector of
`A_{≤j+1} ∩ s A_{≤j+1}`. -/
lemma pairOccursInColumnsAt_succ_of_agree {k : S.latticeStabilizer} (hk : S.Agrees (S.reduction k))
    (w : (Σ i : Fin 2, S.chosenPlaces i) × Bool) {μ μ' : ResField (w.1.snd : FinPlace E)}
    (j : Fin 𝔰.ϱ)
    (h_occurs : PairOccursInColumnsAt (frameImage 1) (frameImage (S.residueActionAtPlace (S.reduction k) w))
      μ μ' j.castSucc) :
    PairOccursInColumnsAt (frameImage 1) (frameImage (S.residueActionAtPlace (S.reduction k) w)) μ μ'
      j.succ := by
  obtain ⟨x, y, hxy, rfl, rfl, h_above⟩ := h_occurs
  have hx : ∀ b ≥ j.succ, x b = 0 := fun b hb ↦ (h_above b (castSucc_lt_iff_succ_le.2 hb)).1
  have hy : ∀ b ≥ j.succ, y b = 0 := fun b hb ↦ (h_above b (castSucc_lt_iff_succ_le.2 hb)).2
  refine pairOccursInColumnsAt_of_forall_mul_vecMul_eq fun m hm hm' ↦ ?_
  rw [← dotProduct_cons_zero_init hm hx, ← dotProduct_cons_zero_init hm' hy]
  exact vecMul_frameImage_dotProduct_cons_init_eq_of_agrees hk w hxy hx hy hm hm'

/-- Let `s` be the reduction `S.reduction k` of an element `k` of the lattice stabilizer, and let
`s` agree: the unipotent character takes equal values on integral unipotent `u`, `u'` with
`u s = s u'` after reduction. Here `w` is a chosen place above `M = p₀ p₁`, the product of the two
level primes, with a Boolean that picks this place or its conjugate. Suppose the span of the frame
`f = (e₁,…,e_ϱ,z)` and that of `s f` share a nonzero vector modulo this place. Then `f x = s f y`
modulo it for some `x`, `y` whose entries `μ`, `μ'` at the last index `𝔰.top` are not both `0`. -/
lemma pairOccursInColumnsAt_top_of_shared {k : S.latticeStabilizer}
    (hk : S.Agrees (S.reduction k))
    {w : (Σ i : Fin 2, S.chosenPlaces i) × Bool}
    {x y : Fin (𝔰.ϱ + 1) → ResField (w.1.snd : FinPlace E)} (hx : x ≠ 0)
    (hxy : frameImage 1 *ᵥ x = frameImage (S.residueActionAtPlace (S.reduction k) w) *ᵥ y) :
    let j := lastNonzeroIndexOfPair x y
    (x j ≠ 0 ∨ y j ≠ 0) ∧
      PairOccursInColumnsAt (frameImage 1) (frameImage (S.residueActionAtPlace (S.reduction k) w))
        (x j) (y j) 𝔰.top := by
  let j := lastNonzeroIndexOfPair x y
  have h_top : IsLastSupportIndexOfPair x y j := lastNonzeroIndexOfPair_spec x y
  exact ⟨h_top.ne_zero_or_ne_zero hx,
    PairOccursInColumnsAt.of_le (pairOccursInColumnsAt_succ_of_agree hk w)
    ⟨x, y, hxy, rfl, rfl, h_top.1⟩ j.le_last⟩

/-- Let `s : S.ResidueGL` be a tuple of invertible matrices over the residue fields at the places
`S.chosenPlaces i` (of norm p₀ or p₁). Let `δ : Ô E` have conjugate a unit of `𝔸f E`, and let
`S.reduceAboveM w δ = 0` (reduction modulo `w`, after conjugation if the Boolean of `w` is true) at
each chosen `w` where `s` meets: modulo `w`, the span of the frame (e₁,…,e_ϱ,z) and its image under
`s` share a nonzero vector. Then `S.frameIntersectionPlaceNormProd s`, the norm of the product of these places, is at most
the generalised index of the conjugate of `δ`: the inverse of the factor by which it scales Haar
measure, here the order of `Ô / δ Ô`. -/
lemma frameIntersectionPlaceNormProd_le_genIndex_star {s : S.ResidueGL} {δ : Ô E} (h_unit : IsUnit (star (δ : 𝔸f E)))
    (h_vanish : ∀ w : (Σ i : Fin 2, S.chosenPlaces i) × Bool,
      S.HasNonzeroFrameIntersectionAt s w → S.reduceAboveM w δ = 0) :
    (S.frameIntersectionPlaceNormProd s : ℝ) ≤ genIndex (star (δ : 𝔸f E)) := by
  classical
  -- The index is `|Ô / δ|`, and `Ô / δ` maps onto the product of the residue fields at the set `A`
  -- of places where `s` meets.
  have h_index : genIndex (star (δ : 𝔸f E)) = Nat.card (Ô E ⧸ Ideal.span {δ}) := by
    simpa using genIndex_eq_card isOpen_Ô isCompact_Ô δ.property (by simpa using h_unit)
  have h_finite : Finite (Ô E ⧸ Ideal.span {δ}) := finite_of_card_ne_zero
    (Nat.cast_ne_zero.1 (h_index.symm.trans_ne (genIndex_pos h_unit.unit).ne'))
  let A : Finset ((Σ i : Fin 2, S.chosenPlaces i) × Bool) := {w | S.HasNonzeroFrameIntersectionAt s w}
  let π : Ô E →+* ∀ w : A, ResField w.val.1.snd.val := RingHom.pi fun w ↦ S.reduceAboveM w.val
  have h_onto : Surjective π := fun t ↦ by
    let u (w : (Σ i : Fin 2, S.chosenPlaces i) × Bool) : ResField w.1.2.val := if h : w ∈ A then t ⟨w, h⟩ else 0
    exact ⟨liftAboveM u, funext fun w ↦ by simp [π, liftAboveM_spec, u]⟩
  have h_ker : Ideal.span {δ} ≤ RingHom.ker π := by simpa [π, A, funext_iff] using h_vanish
  rw [h_index, Nat.cast_le]
  calc S.frameIntersectionPlaceNormProd s = ∏ w ∈ A, S.levelPrime w.1.fst := rfl
    _ = Nat.card (∀ w : A, ResField w.val.1.snd.val) := by
      simp [card_pi, card_resField_eq_levelPrime, ← A.prod_attach]
    _ ≤ Nat.card (Ô E ⧸ Ideal.span {δ}) :=
      card_le_card_of_surjective _ (Ideal.Quotient.lift_surjective_of_surjective _ h_ker h_onto)

variable (𝔰) in
/-- The two indices of the pair of frames `(f | k f)` that belong to the last vector of `f` and to
the last vector of `k f`, listed along the bijection `ρ` of `W` with a set of two elements.
The name `lastIndices` referred to the last column of each frame in this pair. -/
def framePairLastColumnIndices (ρ : W ≃ Unit ⊕ Unit) : W → Fin (𝔰.ϱ + 1) ⊕ Fin (𝔰.ϱ + 1) :=
  Sum.map (fun _ : Unit ↦ 𝔰.top) (fun _ : Unit ↦ 𝔰.top) ∘ ρ

/-- Let `w` be a chosen place of `E`, with a Boolean that says whether to conjugate first. Let the
reduction of `k` agree: integral unipotent `u`, `u'` with `u k ≡ k u'` have the same unipotent
character. Let `f = (e₁, …, e_ϱ, z)` be the frame, and let the spans of `f` and `k f` share a
nonzero vector modulo `w`. Let `K` be the matrix of `k` over `Ô`, and let `Q = T (f | K f)` for an
integral matrix `T` whose two rows are indexed by `W`. Suppose all columns of `Q` vanish except the
two at the last index of `f` and of `K f`, which `framePairLastColumnIndices 𝔰 ρ` lists. Then the determinant of
these two columns vanishes modulo `w`. -/
lemma reduceAboveM_det_eq_zero_of_hasNonzeroFrameIntersectionAt {k : S.latticeStabilizer}
    (hk : S.Agrees (S.reduction k))
    {w : (Σ i : Fin 2, S.chosenPlaces i) × Bool} (h_meet : S.HasNonzeroFrameIntersectionAt (S.reduction k) w)
    [Fintype W] [DecidableEq W] (ρ : W ≃ Unit ⊕ Unit) {T : Matrix W 𝔰.BesselIndex (Ô E)}
    {K : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (Ô E)}
    (hK : K.map (Ô E).subtype = (k : S.GFin).val.val)
    {Q : Matrix W (Fin (𝔰.ϱ + 1) ⊕ Fin (𝔰.ϱ + 1)) (Ô E)}
    (hQ : Q = T * (frameImage 1).fromCols (frameImage K))
    (h_left : ∀ (a : Fin 𝔰.ϱ) (j : W), Q j (Sum.inl a.castSucc) = 0)
    (h_right : ∀ (a : Fin 𝔰.ϱ) (j : W), Q j (Sum.inr a.castSucc) = 0) :
    S.reduceAboveM w (Q.submatrix id (framePairLastColumnIndices 𝔰 ρ)).det = 0 := by
  by_contra h_ne
  obtain ⟨x₀, y₀, hx₀, hxy₀⟩ := h_meet
  obtain ⟨h_not_both, x, y, hxy, hx, hy, -⟩ := pairOccursInColumnsAt_top_of_shared hk hx₀ hxy₀
  have h_not_both : x 𝔰.top ≠ 0 ∨ y 𝔰.top ≠ 0 := by
    rwa [hx, hy]
  have h_red : S.residueActionAtPlace (S.reduction k) w = K.map (S.reduceAboveM w) := by
    rw [residueActionAtPlace_reduction]
    ext a b
    exact congrArg (S.reduceAboveM w) (Subtype.ext (congrFun₂ hK a b).symm)
  rw [h_red] at hxy
  -- Modulo `w`, `Q` kills `(x, -y)`, and only the two last columns of `Q` take part in the product.
  have h_ker : Q.map (S.reduceAboveM w) *ᵥ (x ⊕ᵥ -y) = 0 := by
    simp [hQ, ← mulVec_mulVec, ← submatrix_map, mulVec_neg, hxy, fromCols_map,
      -Bool.cond_eq_ite]
  have h_ker_last : (S.reduceAboveM w).mapMatrix (Q.submatrix id (framePairLastColumnIndices 𝔰 ρ)) *ᵥ
      ((x ⊕ᵥ -y) ∘ framePairLastColumnIndices 𝔰 ρ) = 0 := by
    simpa [funext_iff, mulVec_eq_sum, sum_univ_castSucc, reindex_equiv ρ.symm, framePairLastColumnIndices, h_left,
      h_right] using h_ker
  have h_last : x 𝔰.top = 0 ∧ y 𝔰.top = 0 := by
    simpa [framePairLastColumnIndices, funext_iff, reindex_equiv ρ.symm] using
      eq_zero_of_mulVec_eq_zero (by rwa [← RingHom.map_det]) h_ker_last
  exact not_and_or.2 h_not_both h_last

/-- Let `k` stabilize the lattice, and let its reduction agree: integral unipotent `u`, `u'` with
`u k ≡ k u'` modulo `M`, the product of the two level primes, have the same unipotent character. Let
`t` be an integral matrix whose two columns are indexed by `W`. Let `P = (f | k f)ᴴ t`, where
`framePair k` is the matrix `(f | k f)` of the frame `f = (e₁, …, e_ϱ, z)` and its image. Suppose
all rows of `P` vanish except the two at the last index of `f` and of `k f`, which `framePairLastColumnIndices 𝔰 ρ`
lists, and that their determinant is a unit of the finite adeles. Then `frameIntersectionPlaceNormProd`, the norm of the
product of the places above `M` modulo which the spans of `f` and `k f` share a nonzero vector, is
at most the generalised index `genIndex` of the determinant: the inverse of the factor by which it
scales Haar measure. -/
lemma frameIntersectionPlaceNormProd_le_genIndex_det {k : S.latticeStabilizer} (hk : S.Agrees (S.reduction k))
    [Fintype W] [DecidableEq W] {t : Matrix 𝔰.BesselIndex W (𝔸f E)} (ht : IsIntMatrix (Ô E) t)
    (h_zero : ((framePair k.val)ᴴ * t).submatrix (Sum.map castSucc castSucc) id = 0)
    (ρ : W ≃ Unit ⊕ Unit)
    (h_unit : IsUnit (((framePair k.val)ᴴ * t).submatrix (framePairLastColumnIndices 𝔰 ρ) id).det) :
    (S.frameIntersectionPlaceNormProd (S.reduction k) : ℝ) ≤
      genIndex (((framePair k.val)ᴴ * t).submatrix (framePairLastColumnIndices 𝔰 ρ) id).det := by
  -- The determinant is the conjugate of an integral `δ` that vanishes at each place where the
  -- frames meet. `T`, `K` and `Q` are `tᴴ`, `k` and `Pᴴ = tᴴ (f | k f)` as matrices over `Ô`.
  let T : Matrix W 𝔰.BesselIndex (Ô E) := of fun i j ↦ ⟨tᴴ i j, ht.conjTranspose i j⟩
  let K : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (Ô E) :=
    (map (RingHom.id (Ô E)) ⟨k.val.val, k.property⟩).val
  let Q : Matrix W (Fin (𝔰.ϱ + 1) ⊕ Fin (𝔰.ϱ + 1)) (Ô E) :=
    T * (frameImage 1).fromCols (frameImage K)
  have hT : T.map (Ô E).subtype = tᴴ := rfl
  have hK : K.map (Ô E).subtype = k.val.val.val := rfl
  have hP : (framePair k.val)ᴴ * t = (Q.map (Ô E).subtype)ᴴ := by
    rw [← conjTranspose_conjTranspose t, ← conjTranspose_mul, Matrix.map_mul, hT, fromCols_map,
      ← submatrix_map, ← submatrix_map, hK, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [hP] at h_zero h_unit ⊢
  obtain ⟨h_left, h_right⟩ : (∀ (a : Fin 𝔰.ϱ) (j : W), Q j (Sum.inl a.castSucc) = 0) ∧
      ∀ (a : Fin 𝔰.ϱ) (j : W), Q j (Sum.inr a.castSucc) = 0 := by
    simpa [← ext_iff] using h_zero
  let δ : Ô E := (Q.submatrix id (framePairLastColumnIndices 𝔰 ρ)).det
  have h_det : ((Q.map (Ô E).subtype)ᴴ.submatrix (framePairLastColumnIndices 𝔰 ρ) id).det = star (δ : 𝔸f E) := by
    rw [← conjTranspose_submatrix, det_conjTranspose, submatrix_map, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, Subring.subtype_apply]
  rw [h_det] at h_unit ⊢
  exact frameIntersectionPlaceNormProd_le_genIndex_star h_unit fun w h_meet ↦
    reduceAboveM_det_eq_zero_of_hasNonzeroFrameIntersectionAt hk h_meet ρ hK rfl h_left h_right

/-- Let `k` stabilize the lattice, and let its reduction agree. Let `t` be an integral matrix with
two columns, and let `P = (f | k f)ᴴ t` for the frame `f`. Suppose all rows of `P` vanish except the
two at the last index of `f` and of `k f`, which `framePairLastColumnIndices 𝔰 ρ` lists, and that their determinant
is a unit of the finite adeles. Let `x` be at most `frameIntersectionPlaceNormProd`, the norm of the product of the places
above `M` modulo which the spans of `f` and `k f` share a nonzero vector. Then `x` is at most the
generalised index of the determinant. -/
lemma le_genIndex_det_of_le_frameIntersectionPlaceNormProd {k : S.latticeStabilizer} {x : ℕ}
    (hk : S.Agrees (S.reduction k))
    [Fintype W] [DecidableEq W] {t : Matrix 𝔰.BesselIndex W (𝔸f E)} (ht : IsIntMatrix (Ô E) t)
    (h_zero : ((framePair k.val)ᴴ * t).submatrix (Sum.map castSucc castSucc) id = 0)
    (ρ : W ≃ Unit ⊕ Unit)
    (h_unit : IsUnit (((framePair k.val)ᴴ * t).submatrix (framePairLastColumnIndices 𝔰 ρ) id).det)
    (h_le : x ≤ S.frameIntersectionPlaceNormProd (S.reduction k)) :
    (x : ℝ) ≤ genIndex (((framePair k.val)ᴴ * t).submatrix (framePairLastColumnIndices 𝔰 ρ) id).det :=
  (Nat.cast_le.2 h_le).trans (frameIntersectionPlaceNormProd_le_genIndex_det hk ht h_zero ρ h_unit)

end PoincareMap.BesselSeriesData

end
