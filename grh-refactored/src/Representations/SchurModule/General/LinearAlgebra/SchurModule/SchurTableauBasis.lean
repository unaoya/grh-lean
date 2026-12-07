module

public import Representations.SchurModule.General.LinearAlgebra.SchurModule.MinorBasis
public import Foundations.LinearAlgebra.General.Groups.CongruenceSubgroups
public import Mathlib.Data.Fintype.Inv

/-!
# Tableau bases of Schur modules

Minor products give the standard basis of the Borel semi-invariants. Their expansions
and linear independence control the coordinates of the tableau polynomials.
-/

open FormalSeries MatrixAlgebra SchurModule

namespace MatrixAlgebra.FitsRanks
end MatrixAlgebra.FitsRanks

@[expose] public section

namespace SchurModule

open MvPolynomial Finset Matrix «GL» Submodule Equiv Fintype Function Sigma

variable {Φ : Type}
  {R S F : Type _} [CommRing R] [CommRing S] [Fintype Φ]
  {n n' : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)]
  [∀ τ : Φ, Fintype (n' τ)] [∀ τ : Φ, DecidableEq (n' τ)] {κ : Φ → ℕ → ℕ}
  (e : Φ → ℕ) (g : ∀ τ : Φ, Matrix (n τ) (n τ) R) (x : ∀ τ : Φ, n τ → R)

/-! ### The standard basis of ∇ -/

omit [∀ τ : Φ, Fintype (n' τ)] [∀ τ : Φ, DecidableEq (n' τ)] in
/-- For each place τ, let `T τ` be a filling with entries in `n' τ` that has `κ τ h` columns of
height `h` for each `h < M τ`. Take the product over τ of the minor products of `T τ`, taken in the
rows (τ, ·). This product lies in `nabla R Sigma.fst (diagramWeight M κ)`. That is, with rows
coloured by τ, it satisfies f(yβ) = ∏ β_{τ,ii}^{l(τ,i)} f(y) for upper triangular β_τ, where l(τ, i)
is the sum of `κ τ h` over i < h < M τ. -/
lemma prod_tableauPoly_mem_nabla
    {M : Φ → ℕ} {T : ∀ τ : Φ, Tableau (n' τ) (M τ) (κ τ)} :
    ∏ τ : Φ, tableauPoly R (Sigma.mk τ) (T τ) ∈ nabla R Sigma.fst (diagramWeight M κ) := by
  -- The product is the product `minorProduct` of the minors over all columns of all colours.
  let I : ColouredTableau (J := Σ τ : Φ, Σ h : Fin (M τ), Fin (κ τ h)) fst (fun j ↦ j.fst)
      (fun j ↦ j.snd.fst) :=
    fun j s ↦ ⟨⟨j.fst, T j.fst j.snd.fst j.snd.snd s⟩, rfl⟩
  have h_prod : minorProduct R I = ∏ τ : Φ, tableauPoly R (Sigma.mk τ) (T τ) := by
    simp [I, tableauPoly, minor, minorProduct, Fintype.prod_sigma]
  rw [← h_prod, diagramWeight_eq_columnWeight]
  exact minorProduct_mem_nabla I

/-- Let ι be a finite alphabet and fix a shape with `k h` columns of height h for each h < M. A
filling (`SchurModule.Tableau ι M k`) assigns to each column an h-tuple in ι, with no ordering condition.
Some finite set s of fillings satisfies two conditions: (a) over every commutative ring, the minor
products of the fillings in s form a basis of the span of all minor products; (b) for every
enumeration e of ι and every x : ι → ℂ, (Σ_{T∈s} x^T)·a_0(x) = a_λ(x), where x^T is the product of x
over the entries of T, a is the alternant `SchurModule.GL.alternant`, and λ(i) = Σ_{i<h<M} k(h). -/
lemma exists_isTableauBasis {ι : Type} [Finite ι] {M : ℕ} {k : ℕ → ℕ} :
    ∃ s : Finset (Tableau ι M k), IsTableauBasis s := by
  let _ : Fintype ι := Fintype.ofFinite ι
  classical
  -- `exists_isStdMinorFamily`, with one colour and `k h` columns of each height `h`, gives a
  -- standard family `I` of fillings: its minor products are independent and span `nabla` over
  -- every ring and satisfy the character formula. Read it as a set of fillings.
  let J : Type := Σ _ : Unit, Σ h : Fin M, Fin (k h)
  obtain ⟨ι', h_fintype, I, hI⟩ :=
    exists_isStdMinorFamily (J := J) (m := ι) 0 fst (fun j ↦ j.snd.fst)
  let fill (i : ι') : Tableau ι M k := fun h j s ↦ I i ⟨(), h, j⟩ s
  have h_prod (R : Type) [CommRing R] : tableauPoly R id ∘ fill = fun i ↦ minorProduct R (I i) :=
    funext fun i ↦ by simp [fill, J, tableauPoly, minorProduct, Fintype.prod_sigma]
  have h_indep (R : Type) [CommRing R] : LinearIndependent R (tableauPoly R id ∘ fill) := by
    rw [h_prod R]
    exact hI.linearIndependent R
  -- Independent vectors are distinct, so distinct indices give distinct fillings.
  have fill_inj : Injective fill := .of_comp (h_indep ℤ).injective
  refine ⟨univ.map ⟨fill, fill_inj⟩,
    .of_linearIndepOn_of_mem_span_of_character (fun R _ ↦ ?_) (fun R _ T ↦ ?_) ?_⟩
  · simpa using (linearIndepOn_univ_iff.mpr (h_indep R)).image_of_comp
  · -- The minor product of any filling `T` lies in `nabla` for this weight, so in the span.
    let cols_T : ColouredTableau (J := J) 0 fst (fun j ↦ j.snd.fst) :=
      fun j s ↦ ⟨T j.snd.fst j.snd.snd s, rfl⟩
    have h_tableau : tableauPoly R id T = minorProduct R cols_T := by
      simp [tableauPoly, minorProduct, cols_T, J, Fintype.prod_sigma]
    rw [h_tableau]
    simpa [← Set.range_comp, h_prod] using
      hI.nabla_le_span R (minorProduct_mem_nabla cols_T)
  · simpa [fill, J, Fintype.prod_sigma, ← diagramWeight_eq_columnWeight, diagramWeight_apply] using
      hI.character ()

/-- Over a finite alphabet `ι`, consider the set of fillings chosen by `Classical.epsilon` (heights
below `M`, `k h` columns of height `h`), which is the set behind `BasisTableau`. This set is a
standard set: (a) over every commutative ring its minor products form a basis of the span of all
minor products; (b) for every enumeration of the rows and every x : ι → ℂ, (Σ_{T∈s} x^T)
a_0(x) = a_λ(x). Here x^T is the product of x over the entries of T, a is the alternant, and λ(i) is
the sum of k(h) over i < h < M.

A weaker form of the standard basis theorem for products of minors. The basis is chosen abstractly,
not described by standard tableaux. -/
lemma isTableauBasis_epsilon {ι : Type} [Finite ι] {M : ℕ} {k : ℕ → ℕ} :
    IsTableauBasis (Classical.epsilon IsTableauBasis : Finset (Tableau ι M k)) :=
  Classical.epsilon_spec exists_isTableauBasis

/-- The minor products of the chosen fillings `SchurModule.BasisTableau` are linearly independent over
every ring. -/
lemma linearIndependent_basisTableau {ι : Type} [Finite ι] {M : ℕ} {k : ℕ → ℕ}
    (R : Type) [CommRing R] :
    LinearIndependent R fun T : BasisTableau ι M k ↦ tableauPoly R id T.val := by
  -- `BasisTableau ι M k` is the subtype of the members of the chosen set.
  exact (isTableauBasis_epsilon (ι := ι) (M := M) (k := k)).linearIndepOn R

/-- The minor product of any filling is a linear combination of those of the standard fillings. -/
lemma exists_sum_basisTableau_smul_eq {ι : Type} [Finite ι] {M : ℕ} {k : ℕ → ℕ}
    (R : Type) [CommRing R] (T : Tableau ι M k) :
    ∃ c : BasisTableau ι M k → R,
      ∑ U : BasisTableau ι M k, c U • tableauPoly R id U.val = tableauPoly R id T := by
  -- The chosen set of fillings spans all minor products.
  exact (mem_span_image_finset_iff_exists_fun R).mp (isTableauBasis_epsilon.mem_span R T)

/-- The character formula for the standard fillings: the sum of their monomials, times the
alternant of weight zero, is the alternant of the weight whose `i`-th entry counts the columns of
height greater than `i`. -/
lemma sum_basisTableau_mul_alternant {ι : Type} {M : ℕ} {k : ℕ → ℕ}
    {a : ℕ} (e : Fin a ≃ ι) (x : ι → ℂ) :
    (∑ T : BasisTableau ι M k, ∏ h : Fin M, ∏ j : Fin (k h), ∏ s : Fin h, x (T.val h j s)) *
        alternant (x ∘ e) 0 =
      alternant (x ∘ e) fun i : ℕ ↦ ∑ h ∈ Finset.Ioo i M, k h := by
  let _ : Finite ι := Finite.of_equiv (Fin a) e
  -- Read the sum over the subtype as a sum over the chosen set of fillings.
  have h_sum :
      ∑ T : BasisTableau ι M k, ∏ h : Fin M, ∏ j : Fin (k h), ∏ s : Fin h, x (T.val h j s) =
        ∑ T ∈ Classical.epsilon IsTableauBasis,
          ∏ h : Fin M, ∏ j : Fin (k h), ∏ s : Fin h, x (T h j s) :=
    sum_coe_sort _ fun T : Tableau ι M k ↦ ∏ h : Fin M, ∏ j : Fin (k h), ∏ s : Fin h, x (T h j s)
  rw [h_sum]
  exact isTableauBasis_epsilon.weyl_character_formula a e x

omit [∀ τ : Φ, DecidableEq (n τ)] in
/-- Over any commutative ring `R`, the polynomials `nablaBasis R n κ` are linearly independent. For
a family `i` of chosen standard fillings, `nablaBasis R n κ i` is the product over places `τ` of the
minor product of `i τ` in the rows of block `τ`.

Part of the standard basis theorem for Schur (dual Weyl) modules over any ring. -/
lemma linearIndependent_nablaBasis : LinearIndependent R (nablaBasis R n κ) := by
  classical
  -- Induction on the number of places. Single out a place `τ` and view polynomials in all rows as
  -- polynomials in the rows of the other places, over the polynomials in the rows of `τ`; then a
  -- basis product is a scalar (its factor at `τ`) times a basis product for the other places.
  induction hk : card Φ using Nat.strongRec generalizing Φ R with | ind k ih => ?_
  rcases isEmpty_or_nonempty Φ with hΦ | ⟨⟨τ⟩⟩
  · -- With no place there is a single, empty product, equal to `1`.
    exact .of_subsingleton' default fun r h_zero ↦ by
      simpa [nablaBasis, univ_eq_empty, ← C_mul'] using h_zero
  let P : Type := MatrixPoly (n τ) R
  let split : MatrixPoly (Σ σ, n σ) R →ₐ[R] MatrixPoly (Σ σ : {σ // σ ≠ τ}, n σ) P :=
    aeval fun (⟨σ, a⟩, j) ↦
      if hσ : σ = τ then C (X ⟨cast (congrArg n hσ) a, j⟩) else X ⟨⟨⟨σ, hσ⟩, a⟩, j⟩
  -- The factors at `τ` are independent over `R` by the choice of the standard set, the products
  -- over the other places are independent over the larger ring by induction.
  have h_card_lt : card {σ : Φ // σ ≠ τ} < k :=
    (card_subtype_lt (x := τ) fun h_ne ↦ h_ne rfl).trans_eq hk
  have h_rest : LinearIndependent P (nablaBasis P (fun σ : {σ : Φ // σ ≠ τ} ↦ n σ) fun σ ↦ κ σ) :=
    ih _ h_card_lt rfl
  -- `split` carries each basis product to the corresponding product of the two families.
  have h_split (i : WeylIndexFamily n κ) :
      split (nablaBasis R n κ i) =
        (tableauPoly R id (i τ).val : P) •
          nablaBasis P (fun σ : {σ : Φ // σ ≠ τ} ↦ n σ) (fun σ ↦ κ σ) (fun σ ↦ i σ) := by
    have h_ne (σ : {σ : Φ // σ ≠ τ}) : (σ : Φ) ≠ τ := σ.prop
    simp [P, split, nablaBasis, prod_eq_mul_prod_subtype_ne _ τ, h_ne, tableauPoly, minor, ← C_mul',
      RingHom.map_det, Matrix.map, AlgHom.map_det]
  have h_one :
      LinearIndependent R fun T : BasisTableau (n τ) (rankAt n τ) (κ τ) ↦ tableauPoly R id T.val :=
    linearIndependent_basisTableau R
  refine .of_comp split.toLinearMap
    ((linearIndependent_equiv' (piSplitAt τ _) ?_).mpr (linearIndependent_smul h_one h_rest))
  funext i
  exact (h_split i).symm

omit [∀ τ : Φ, DecidableEq (n τ)] in
/-- Over any commutative ring, the polynomial ∏_τ det(y_τ)^{e_τ} is a regular element (not a
zero divisor) of the polynomial ring. -/
lemma isRegular_detPow {e : Φ → ℕ} : IsRegular (detPow R n e) := by
  -- The involution `y ↦ 1 - y` of the polynomial ring (`1` the array of identity matrices) gives
  -- the product of determinants the constant term `1`, so that its image in the power series
  -- ring is not a zero divisor.
  let reflect : MatrixPoly (Σ τ, n τ) R →ₐ[R] MatrixPoly (Σ τ, n τ) R :=
    bind₁ (permArray (fun τ a ↦ rowEquivFin n τ a) - X)
  have h_reflect : Involutive reflect := fun f ↦ by simp [reflect, bind₁_bind₁, permArray]
  have h_inj : Injective ((coeToMvPowerSeries.algHom R).comp reflect) :=
    (coe_injective _ R).comp h_reflect.injective
  rw [isRegular_iff_mem_nonZeroDivisors]
  refine mem_nonZeroDivisors_of_injective h_inj
    (MvPowerSeries.mem_nonZeroDivisors_of_constantCoeff ?_)
  -- The constant coefficient of the image is `1`.
  simp [reflect, map_pow, map_sub, detPow, minor, AlgHom.map_det, Matrix.map, permArray,
    ← Fin.ext_iff, RingHom.map_det, ← diagonal.eq_1]

omit [Fintype Φ]
  [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, Fintype (n' τ)] [∀ τ : Φ, DecidableEq (n' τ)] in
/-- For I a tuple of |n_τ| rows of n'_τ, the substitution y ↦ zy sends the minor on rows I
(determinant of the variables in rows (τ, I a) and columns 0, …, |n_τ|−1) to det(z_τ[I, ·]) times
the minor on the rows of n_τ, both taken in the fixed enumeration `SchurModule.GL.rowEquivFin n τ` of
n_τ. -/
lemma GL.rowSubst_minor (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R) (τ : Φ)
    (I : Fin (Fintype.card (n τ)) → n' τ) :
    rowSubst z (minor R fun a : Fin (Fintype.card (n τ)) ↦ ⟨τ, I a⟩) =
      det ((z τ).submatrix I (rowEquivFin n τ).symm) •
        minor R fun a : Fin (Fintype.card (n τ)) ↦ ⟨τ, (rowEquivFin n τ).symm a⟩ := by
  -- The substitution multiplies the matrix of variables on the left by the rows `I` of `z τ`.
  simp [rowSubst, reindex_equiv (rowEquivFin n τ).symm, ← C_mul', minor, AlgHom.map_det, Matrix.map,
    RingHom.map_det, ← det_mul]
  -- Both sides are the determinant of the same matrix: once entrywise, once as a product.
  show (of fun (a b : Fin (Fintype.card (n τ))) ↦ ∑ c : Fin (Fintype.card (n τ)),
        C (z τ (I a) ((rowEquivFin n τ).symm c)) *
          X ((⟨τ, (rowEquivFin n τ).symm c⟩ : Σ σ : Φ, n σ), (b : ℕ))).det =
      ((of fun (a c : Fin (Fintype.card (n τ))) ↦ C (z τ (I a) ((rowEquivFin n τ).symm c))) *
        of fun (c b : Fin (Fintype.card (n τ))) ↦
          X ((⟨τ, (rowEquivFin n τ).symm c⟩ : Σ σ : Φ, n σ), (b : ℕ))).det
  refine congrArg det (Matrix.ext fun a b ↦ ?_)
  rw [Matrix.mul_apply]
  simp

/-- Substituting y ↦ g y, for square matrices g_τ of size n_τ, multiplies the product
∏_τ det(y_τ)^{e_τ} of determinants by the scalar ∏_τ det(g_τ)^{e_τ}. -/
@[simp]
lemma rowSubst_detPow : rowSubst g (detPow R n e) = (∏ τ : Φ, (g τ).det ^ e τ) • detPow R n e := by
  simp [rowSubst_minor, mul_pow, detPow, ← C_mul', prod_mul_distrib]

variable [DecidableEq Φ]

omit [∀ τ : Φ, DecidableEq (n τ)] in
/-- Consider polynomials over `R` in a matrix of variables whose rows, indexed by pairs (τ, row of
`n τ`), are coloured by the place τ. Let f be a Borel semi-invariant (`nabla`) whose weight is
`diagramWeight (rankAt n) κ` plus `e τ` at each column i < |n τ| of each place τ, i.e. the weight of
`κ` with `e τ` further full-height columns at τ. Then f is an `R`-linear combination of the products
`nablaBasis R n κ U * detPow R n e` over `U : WeylIndexFamily n κ`, where `detPow` is the product
over τ of the `e τ`-th powers of the determinants of the block-τ variables in the first |n τ|
columns. -/
lemma nabla_le_span_nablaBasis_mul_detPow (e : Φ → ℕ) :
    nabla R Sigma.fst (diagramWeight (rankAt n) κ +
        ∑ τ : Φ, e τ • ∑ i ∈ range (rankAt n τ), Finsupp.single (τ, i) 1) ≤
      (Fintype.linearCombination R fun U : WeylIndexFamily n κ ↦
        nablaBasis R n κ U * detPow R n e).range := by
  classical
  -- The weight is that of the columns of `κ` together with `e τ` further columns of full height at
  -- each `τ`, so the module lies in a span of products of minors on these columns. In a product
  -- the minors on the columns of `κ` expand in the standard ones, and a minor of full height is a
  -- multiple of the determinant.
  let J : Type := (Σ τ : Φ, Σ h : Fin (rankAt n τ), Fin (κ τ h)) ⊕ Σ τ : Φ, Fin (e τ)
  let colour : J → Φ := Sigma.fst ⊕ᵥ Sigma.fst
  let height : J → ℕ := (fun j ↦ j.snd.fst) ⊕ᵥ fun j ↦ rankAt n j.fst
  have h_weight : columnWeight colour height =
      diagramWeight (rankAt n) κ +
        ∑ τ : Φ, e τ • ∑ i ∈ range (rankAt n τ), Finsupp.single (τ, i) 1 := by
    simp_rw [← Fin.sum_const, ← Fintype.sum_sigma', diagramWeight_eq_columnWeight]
    exact sum_sum_type _
  obtain ⟨ι, h_fintype, I, hI⟩ : ∃ (ι : Type) (_ : Fintype ι)
      (I : ι → ColouredTableau (fst : (Σ τ : Φ, n τ) → Φ) colour height), IsStdMinorFamily I :=
    exists_isStdMinorFamily (m := Σ τ : Φ, n τ) fst colour height
  rw [← h_weight]
  refine (hI.nabla_le_span R).trans ?_
  rw [span_le, Set.range_subset_iff]
  intro i
  -- The entries of the filling `I i` are the rows `⟨colour j, T j s⟩`.
  have h_rows (j : J) (s : Fin (height j)) :
      ∃ a : n (colour j), (sigmaSubtype (colour j)).symm a = I i j s :=
    (sigmaSubtype (colour j)).symm.surjective (I i j s)
  choose T hT using h_rows
  have h_expand (τ : Φ) : ∃ a : BasisTableau (n τ) (rankAt n τ) (κ τ) → R,
      ∑ U : BasisTableau (n τ) (rankAt n τ) (κ τ), a U • tableauPoly R id U.val =
        tableauPoly R id fun h j ↦ T (.inl ⟨τ, h, j⟩) :=
    exists_sum_basisTableau_smul_eq R _
  choose a ha using h_expand
  -- A minor of full height is a multiple of the determinant (`rowSubst_minor` with `z = 1`).
  have h_full (j : Σ τ : Φ, Fin (e τ)) : ∃ b_j : R,
      (minor R fun s ↦ (⟨j.fst, T (.inr j) s⟩ : Σ τ : Φ, n τ)) =
        b_j • minor R fun s ↦ (⟨j.fst, (rowEquivFin n j.fst).symm s⟩ : Σ τ : Φ, n τ) :=
    by
    refine ⟨det ((1 : Matrix (n j.fst) (n j.fst) R).submatrix (T (.inr j))
      (rowEquivFin n j.fst).symm), ?_⟩
    exact (rowSubst_one _).symm.trans (rowSubst_minor (R := R) (fun _ ↦ 1) j.fst (T (.inr j)))
  choose b hb using h_full
  -- Multiply all these expansions together.
  rw [← funext₂ hT]
  refine ⟨fun U ↦ (∏ j, b j) * ∏ τ, a τ (U τ), ?_⟩
  have h_prod :
      (∏ τ : Φ, rename (Prod.map (Sigma.mk τ) id)
          (∑ U : BasisTableau (n τ) (rankAt n τ) (κ τ), a τ U • tableauPoly R id U.val)) *
          ∏ j : Σ τ : Φ, Fin (e τ),
            b j • minor R (fun s ↦ (⟨j.fst, (rowEquivFin n j.fst).symm s⟩ : Σ τ : Φ, n τ)) =
        (∏ τ : Φ, rename (Prod.map (Sigma.mk τ) id)
          (tableauPoly R id fun h j ↦ T (.inl ⟨τ, h, j⟩))) *
          ∏ j : Σ τ : Φ, Fin (e τ), minor R fun s ↦ (⟨j.fst, T (.inr j) s⟩ : Σ τ : Φ, n τ) := by
    simp only [ha, hb]
  -- The rows of the filling, as elements of the sigma type.
  have h_entry (τ : Φ) (t : n τ) : ((sigmaSubtype τ).symm t : Σ σ : Φ, n σ) = ⟨τ, t⟩ := rfl
  -- The left side of `h_prod` is the combination of the `nablaBasis R n κ U * detPow R n e` with
  -- the coefficients above, the right side the minor product of the filling, after unfolding `J`.
  -- `using!`: after simp the two sides differ only by `(id ∘ T j) s` against `T j s` inside a
  -- dependent pair, where simp does not rewrite.
  simpa [linearCombination_apply, ← Fin.prod_const, -prod_const, J, colour, height,
    nablaBasis, h_entry, rowEquivFin, minor, AlgHom.map_det, Matrix.map, detPow, Fintype.prod_sigma,
    minorProduct, tableauPoly, prod_univ_sum, prod_smul, sum_mul, smul_sum,
    ← mul_smul] using! h_prod

omit [∀ τ : Φ, DecidableEq (n τ)] in
/-- The map `SchurModule.GL.nablaCombination` κ, which sends coefficients to the linear combination of the
basis minor products b_i, is injective. -/
lemma GL.nablaCombination_injective : Injective (nablaCombination (R := R) (n := n) κ) :=
  linearIndependent_nablaBasis.fintypeLinearCombination_injective

omit [∀ τ : Φ, DecidableEq (n τ)] in
/-- The R-linear map `nablaCombination κ`, sending ξ to Σ_i ξ_i b_i with b_i the basis products of
minors `nablaBasis` (indexed by families of chosen standard fillings), has range exactly
`nablaFamily R n κ`. That is the module of Borel semi-invariant polynomials in rows (τ,a), coloured
by τ, whose weight is the partition tuple built from κ using heights below |n_τ|, over any
commutative ring R. -/
lemma range_nablaCombination : (nablaCombination κ).range = nablaFamily R n κ := by
  -- The basis products lie in `∇` (`prod_tableauPoly_mem_nabla`), and
  -- `nabla_le_span_nablaBasis_mul_detPow` with `e = 0` is the converse.
  refine le_antisymm ?_ ?_
  · rw [nablaCombination, Fintype.range_linearCombination, span_le, Set.range_subset_iff]
    exact fun i ↦ prod_tableauPoly_mem_nabla
  · -- For `e = 0` the extra weight is `0` and `detPow R n 0 = 1`.
    simpa [nablaFamily, nablaCombination] using
      nabla_le_span_nablaBasis_mul_detPow (R := R) (n := n) (κ := κ) 0

omit [∀ τ : Φ, DecidableEq (n τ)] in
/-- For f in ∇ = `SchurModule.nablaFamily`, the coordinates chosen by `invFun` of the linear combination map
`SchurModule.GL.nablaCombination` give back f as a combination of the basis products b_i. -/
lemma sum_coords_nablaBasis {f : MatrixPoly (Sigma n) R} (hf : f ∈ nablaFamily R n κ) :
    ∑ i : WeylIndexFamily n κ, invFun (nablaCombination κ) f i • nablaBasis R n κ i = f :=
  invFun_eq (range_nablaCombination.ge hf)

omit [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)] in
/-- Over any commutative ring R and for any exponents e_τ, the polynomials b_i · ∏_τ
det(y_τ)^{e_τ}, with b_i the basis minor products for κ, are linearly independent over R. -/
lemma GL.linearIndependent_nablaBasis_mul_detPow :
    LinearIndependent R fun i : WeylIndexFamily n κ ↦ nablaBasis R n κ i * detPow R n e :=
  linearIndependent_nablaBasis.map_injOn (LinearMap.mulRight R (detPow R n e))
    isRegular_detPow.right.injOn

omit [∀ τ : Φ, DecidableEq (n τ)] in
/-- If all coefficients of a combination of the basis products times `detPow R n e` lie in an
additive subgroup `A` of `R`, then so do the coordinates of the combination.

A consequence of the standard basis theorem for products of minors, stated for membership in an
additive subgroup A and with a determinant-power factor. -/
lemma GL.coord_mem_of_coeff_mem (A : AddSubgroup R) (e : Φ → ℕ) {f : MatrixPoly (Σ τ : Φ, n τ) R}
    {x : WeylIndexFamily n κ → R}
    (h_sum : ∑ j : WeylIndexFamily n κ, x j • (nablaBasis R n κ j * detPow R n e) = f)
    (h_coeff : ∀ d : (Σ τ : Φ, n τ) × ℕ →₀ ℕ, f.coeff d ∈ A) (i : WeylIndexFamily n κ) :
      x i ∈ A := by
  -- `A` need not be an ideal, so pass to the ring `Q = ℤ ⊕ R ⧸ A` with `(R ⧸ A)² = 0`. The products
  -- have integer coefficients and stay independent over `Q`, and the classes of the `x j` form a
  -- linear relation among them.
  have h_int (S : Type) [CommRing S] (j : WeylIndexFamily n κ) (d : (Σ τ, n τ) × ℕ →₀ ℕ) :
      (nablaBasis S n κ j * detPow S n e).coeff d =
        ((nablaBasis ℤ n κ j * detPow ℤ n e).coeff d : ℤ) := by
    simpa using (nablaBasis ℤ n κ j * detPow ℤ n e).coeff_map (algebraMap ℤ S) d
  let Q : Type := TrivSqZeroExt ℤᵐᵒᵖ (TensorProduct ℤ ℤᵐᵒᵖ (R ⧸ A))
  let φ : R ⧸ A → Q := TrivSqZeroExt.inrHom ℤᵐᵒᵖ _ ∘ TensorProduct.mk ℤ ℤᵐᵒᵖ (R ⧸ A) 1
  have h_rel : ∑ j, φ (x j) • (nablaBasis Q n κ j * detPow Q n e) = 0 := by
    ext1 d
    -- The class of `f.coeff d` in `R ⧸ A` is zero; expand `f` by `h_sum` and apply `φ`.
    have h_class : ((f.coeff d : R) : R ⧸ A) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr (h_coeff d)
    simpa [φ, Q, ← h_sum, coeff_sum, h_int R, h_int Q, ← zsmul_eq_mul'] using congrArg φ h_class
  have h_zero : φ (x i) = 0 :=
    linearIndependent_iff.mp (linearIndependent_nablaBasis_mul_detPow e) (fun j ↦ φ (x j)) h_rel i
  -- `φ` is injective: its value at `x i` is zero only if the class of `x i` is.
  have h_class_zero : ((x i : R) : R ⧸ A) = 0 := by simpa [φ, Q, TrivSqZeroExt.ext_iff] using h_zero
  exact (QuotientAddGroup.eq_zero_iff _).mp h_class_zero

end SchurModule
