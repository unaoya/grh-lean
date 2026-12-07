module

public import Foundations.LinearAlgebra.NumberTheory.General.PadicComplexInt
public import Representations.SchurModule.YoungDiagram.General.ProductsOfMinors
public import Foundations.LinearAlgebra.NumberTheory.General.FactorialValuation
public import AutomorphicTheory.ThetaFunction.JetEstimates.Divisibility.NullFrames
public import AutomorphicTheory.ThetaFunction.ThetaProducts.NormalForm

/-!
# Jets after row substitutions in products of minors

The p-adic valuation of a homogeneous jet is bounded by the factorial valuations of its monomials.
A linear substitution for the entries of a matrix turns a product of minors into a product of
linear forms with a determinant factor for each column. The direction variables have an exact
cardinality given by the sum of their heights and the numbers of places and rows.
-/

open Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section


open Finset MvPolynomial Matrix Fintype

namespace ThetaFunction

section Factorials
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ]

/-- If the coefficients of degree `l` of the series `G` are integral and `Q` is a homogeneous
polynomial of degree `l` with integral coefficients, then the jet `(Q(∂) G)(0)` has valuation at
least `l / (p - 1) - card σ * (1 + Nat.log p l)`.

For each exponent `m` of a monomial of `Q`, Legendre's formula bounds `v(m!)` from below by
`m / (p - 1) - (1 + Nat.log p m)`. The sum of the exponents is `l`. -/
lemma norm_jet_le_of_isHomogeneous {G : MvPowerSeries σ ℂ_[p]} {l : ℕ}
    (hG : ∀ d : σ →₀ ℕ, d.degree = l → ‖G.coeff d‖ ≤ 1) {Q : MvPolynomial σ (PadicComplexInt p)}
    (hQ : Q.IsHomogeneous l) :
    ‖jet ℂ_[p] (Q.map (PadicComplexInt p).subtype) G‖ ≤
      p ^ (card σ * (p.log l + 1) - l / (p - 1) : ℝ) := by
  rw [jet_eq_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun d hd ↦ ?_
  have h_deg : d.degree = l := by
    rw [Finsupp.degree_apply]
    exact ((hQ.map (PadicComplexInt p).subtype).degree_eq_sum_deg_support hd).symm
  have h_coeff : ‖(PadicComplexInt p).subtype (Q.coeff d)‖ ≤ 1 :=
    PadicComplexInt.mem_iff_norm_le_one.mp (Q.coeff d).property
  rw [coeff_map, norm_mul, norm_mul, ← h_deg]
  grw [h_coeff, norm_prod_factorial_le, hG d h_deg, one_mul, mul_one]

end Factorials

/-- The factorial loss for the direction variables of a rank `N` and `f` places in
degree `B`. There are `(∑ h < N, h) * (f * N)` variables and Legendre contributes
`Nat.log p B + 1` per variable. -/
noncomputable def directionJetFactorialLoss (p f N B : ℕ) : ℝ :=
  ((∑ h ∈ range N, h) * (f * N) : ℕ) * (p.log B + 1)

/-- A direction index `(⟨h, k⟩, τ, b)` records a height `h < N`, a direction `k < h`,
a place `τ` and a row `b`. The product and sigma indices supply the finite enumeration when the
places and rows are finite. -/
abbrev DirectionVar (Φ n' : Type*) (N : ℕ) := (Σ h : Fin N, Fin h) × Φ × n'

/-- A determinant whose entries are homogeneous of degree `d` is homogeneous of degree
`card ι * d`. -/
lemma isHomogeneous_det_of_entries {ι σ R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {A : Matrix ι ι (MvPolynomial σ R)} {d : ℕ}
    (hA : ∀ i j, (A i j).IsHomogeneous d) : A.det.IsHomogeneous (card ι * d) := by
  rw [det_apply']
  refine IsHomogeneous.sum univ _ _ fun perm _ ↦ ?_
  have h_term : (∏ i : ι, A (perm i) i).IsHomogeneous (card ι * d) := by
    simpa [nsmul_eq_mul] using IsHomogeneous.prod univ _ (fun _ ↦ d) fun i _ ↦ hA (perm i) i
  simpa only [map_intCast] using h_term.C_mul ((Equiv.Perm.sign perm : ℤ) : R)

section Directions
variable {Φ n n' R : Type} [Fintype Φ] [Fintype n] [Fintype n'] [DecidableEq n']
  [CommRing R] {κ : Φ → ℕ → ℕ}

omit [DecidableEq n'] in
/-- The number of direction variables is `(∑ h < N, h) * card Φ * card n'`. -/
lemma card_directionVar (N : ℕ) :
    card (DirectionVar Φ n' N) = (∑ h ∈ range N, h) * (card Φ * card n') := by
  simp [DirectionVar, Fintype.card_sigma, sum_range]

omit [DecidableEq n'] in
/-- At height cutoff `card n'`, there are at most `card Φ * card n' ^ 3` direction variables. -/
lemma card_directionVar_le : card (DirectionVar Φ n' (card n')) ≤ card Φ * card n' ^ 3 := by
  rw [card_directionVar]
  have h_pairs : ∑ h ∈ range (card n'), h ≤ card n' * card n' := by
    calc
      _ ≤ ∑ _ ∈ range (card n'), card n' := sum_le_sum fun _ h ↦ (mem_range.1 h).le
      _ = _ := by simp
  exact (Nat.mul_le_mul_right _ h_pairs).trans_eq (by ring)

/-- The matrix of the linear substitution `z(s)` with row factors `c` and directions `β`: row `b`
of `z_τ(s)` is `∑_(h, k) c_(τ h b) s_(τ h k b) β_(τ h k)`. So the entry at `x = (τ, b, a)` and
`o = (⟨h, k⟩, τ', b')` is `c τ h b * β τ h k a` if `(τ', b') = (τ, b)`, and zero otherwise. -/
noncomputable def directionSubst [DecidableEq Φ]
    {N : ℕ} (c : Φ → ℕ → n' → R) (β : Φ → ∀ h : ℕ, Fin h → n → R) :
    Matrix (Φ × n' × n) (DirectionVar Φ n' N) R := open Classical in
  of fun (x : Φ × n' × n) (o : DirectionVar Φ n' N) ↦
    if o.2 = (x.1, x.2.1) then c x.1 o.1.1 x.2.1 * β x.1 o.1.1 o.1.2 x.2.2 else 0

/-- The map `linSubst M` sends each variable `X o` to `∑_x M x o • X x`. For the matrix `M` of the
substitution `z(s)` it sends `s_(τ h k b)` to `c_(τ h b)` times the linear form
`∑_a β_(τ h k a) z_(τ b a)`. -/
lemma linSubst_directionSubst_X [DecidableEq Φ]
    {N : ℕ} (c : Φ → ℕ → n' → R) (β : Φ → ∀ h : ℕ, Fin h → n → R)
    (h : Fin N) (k : Fin h) (τ : Φ) (b : n') :
    linSubst (directionSubst c β) (X (⟨h, k⟩, τ, b)) =
      C (c τ h b) * ∑ a : n, C (β τ h k a) * X (τ, b, a) := by
  simp [directionSubst, linSubst, sum_prod_type, smul_eq_C_mul, mul_sum, ite_and,
    mul_assoc]

variable (R) in
/-- The polynomial `P_*` in the new variables: the product, over the places `τ` and the columns `j`
of height `h < card n'` of the diagram `κ τ`, of the determinants `det (s_(τ h k b))`, with `k < h`
and `b` among the rows that the filling `i'` puts into the column. -/
noncomputable def columnDetProd (i' : WeylIndex n' κ) :
    MvPolynomial (DirectionVar Φ n' (card n')) R :=
  ∏ τ : Φ, ∏ h : Fin (card n'), ∏ j : Fin (κ τ h),
    (of fun b k : Fin h ↦ X (⟨h, k⟩, τ, (i' τ).1 h j b)).det

omit [DecidableEq n'] in
/-- The polynomial `columnDetProd R i'` is compatible with change of the coefficient ring. -/
lemma map_columnDetProd {R' : Type} [CommRing R'] (φ : R →+* R') (i' : WeylIndex n' κ) :
    (columnDetProd R i').map φ = columnDetProd R' i' := by
  simp [columnDetProd, RingHom.map_det, Matrix.map]

omit [Fintype Φ] [Fintype n'] [DecidableEq n'] in
/-- The determinant of the `h × h` matrix of the variables `s_(τ h k b) = X (⟨h, k⟩, τ, I b)` of
`MvPolynomial (DirectionVar Φ n' N) R`, with rows `I b` and directions `k < h`, is homogeneous of
degree `h`. -/
lemma isHomogeneous_det_directionVar {N : ℕ} (τ : Φ) (h : Fin N) (I : Fin h → n') :
    IsHomogeneous (of fun b k : Fin h ↦
      (X (⟨h, k⟩, τ, I b) : MvPolynomial (DirectionVar Φ n' N) R)).det h := by
  simpa using isHomogeneous_det_of_entries (d := 1)
    (A := of fun b k : Fin h ↦ (X (⟨h, k⟩, τ, I b) : MvPolynomial (DirectionVar Φ n' N) R))
    fun b k ↦ by
      simpa only [of_apply] using
        isHomogeneous_X R ((⟨h, k⟩, τ, I b) : DirectionVar Φ n' N)

omit [DecidableEq n'] in
/-- The product `columnDetProd R i'` of the determinants of the columns of `κ` is homogeneous. Its
degree `boxes κ (card n')` is the number of boxes in the columns of height below `card n'`. -/
lemma isHomogeneous_columnDetProd (i' : WeylIndex n' κ) :
    (columnDetProd R i').IsHomogeneous (boxes κ (card n')) := by
  have h_boxes : boxes κ (card n') = ∑ τ : Φ, ∑ h : Fin (card n'), ∑ _ : Fin (κ τ h), (h : ℕ) := by
    simp [boxes, sum_range, mul_comm]
  rw [h_boxes, columnDetProd]
  exact .prod univ _ _ fun τ _ ↦ .prod univ _ _ fun h _ ↦ .prod univ _ _ fun j _ ↦
    isHomogeneous_det_directionVar τ h ((i' τ).1 h j)

/-- The chain rule for the substitution `z(s)` along the polynomial `P_* = columnDetProd R i'`. The
filling `i'` puts the row `(i' τ).1 h j b` into box `b` of column `j` of height `h` at the place
`τ`. With new variables `s_(τ h k r)`, `P_*` is the product over all `τ`, `h`, `j` of the
determinants `det (s_(τ h k r))`, with `k < h` and `r` among the rows of the column. The matrix
`directionSubst c (directionRowCombination g y)` defines the substitution `z_(τ r a) = ∑_(h, k) c_(τ h r) *
β_(τ h k a) * s_(τ h k r)`, where `β_(τ h k a)` is the new direction
`∑_k' (g τ h)_(k k') y_(τ a k')`. The jet of `F(z(s))` along `P_*` is the jet of `F` along the
product of minors `minorProd i' y`, times `det (g τ h)` for each column and `c_(τ h r)` for each
box, `r` being its row. -/
lemma jet_columnDetProd_subst [DecidableEq Φ] (i' : WeylIndex n' κ) (c : Φ → ℕ → n' → R)
    (g : Φ → ∀ h : ℕ, Matrix (Fin h) (Fin h) R) (y : Φ → n → ℕ → R)
    (F : MvPowerSeries (Φ × n' × n) R) :
    jet R (columnDetProd R i')
        (F.subst fun x : Φ × n' × n ↦ linearSeries (directionSubst c (directionRowCombination g y) x)) =
      (∏ τ : Φ, ∏ h : Fin (card n'), ∏ j : Fin (κ τ h),
        ((g τ h).det * ∏ b : Fin h, c τ h ((i' τ).1 h j b))) *
        jet R (minorProd i' y) F := by
  -- For one column, the matrix of derivatives along the `β` is that along the `y` times `gᵀ`,
  -- with the rows scaled by the `c`.
  have h_column (τ : Φ) (h : Fin (card n')) (I : Fin h → n') :
      (linSubst (directionSubst c (directionRowCombination g y))).mapMatrix
          (of fun b k : Fin h ↦ X (⟨h, k⟩, τ, I b)) =
        diagonal (fun b ↦ C (c τ h (I b))) *
          (of fun b k : Fin h ↦ ∑ a : n, y τ a k • X (τ, I b, a)) * C.mapMatrix (g τ h)ᵀ := by
    ext b k : 1
    rw [Matrix.mul_assoc, diagonal_mul, AlgHom.mapMatrix_apply, map_apply, of_apply,
      linSubst_directionSubst_X]
    simp only [directionRowCombination, dotProduct, mul_apply, of_apply, RingHom.mapMatrix_apply, map_apply,
      transpose_apply, map_sum, map_mul, smul_eq_C_mul, sum_mul]
    exact congrArg _ (sum_comm.trans (sum_congr rfl fun k' _ ↦ sum_congr rfl fun a _ ↦ by ring))
  have h_poly : linSubst (directionSubst c (directionRowCombination g y)) (columnDetProd R i') =
      (∏ τ : Φ, ∏ h : Fin (card n'), ∏ j : Fin (κ τ h),
        ((g τ h).det * ∏ b : Fin h, c τ h ((i' τ).1 h j b))) • minorProd i' y := by
    rw [columnDetProd, minorProd, smul_eq_C_mul]
    simp only [map_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun τ _ ↦ prod_congr rfl fun h _ ↦ prod_congr rfl fun j _ ↦ ?_
    rw [AlgHom.map_det, h_column, det_mul, det_mul, det_diagonal, ← RingHom.map_det, det_transpose,
      map_mul, map_prod]
    ring
  rw [jet_subst_linearSeries, h_poly, LinearMap.map_smul₂, smul_eq_mul]

end Directions

/-- The factorial loss is at most `f * N ^ 3 * (1 + Real.logb p (max B 1))`.
The two factors bound the number of direction variables and `1 + Nat.log p B`,
respectively. -/
lemma directionJetFactorialLoss_le (p f N B : ℕ) :
    directionJetFactorialLoss p f N B ≤ f * N ^ 3 * (1 + Real.logb p (max B 1 : ℕ)) := by
  have h_count : (∑ h ∈ range N, h) * (f * N) ≤ f * N ^ 3 := by
    simpa only [card_directionVar, Fintype.card_fin] using
      (card_directionVar_le (Φ := Fin f) (n' := Fin N))
  have h_log : (p.log B + 1 : ℝ) ≤ 1 + Real.logb p (max B 1 : ℕ) := by
    grw [Nat.log_mono_right (le_max_left B 1), Real.natLog_le_logb, add_comm]
  unfold directionJetFactorialLoss
  exact mul_le_mul (by exact_mod_cast h_count) h_log (by positivity) (by positivity)

end ThetaFunction
