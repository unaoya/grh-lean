module

public import Lib.CM.Integrality.IntegralParameter
public import Lib.General.Algebra.SeriesBounds
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.SumFourSquares

/-! # Lowest terms and linear combinations of copies of a power series -/

@[expose] public section

open MvPowerSeries Finset Nat

namespace New

section LowestTerm
variable {X R : Type} [CommRing R]

/-- `c z ^ m` is the lowest term of `f` for the weight `w`: in weight at most that of `m`, the
coefficients of `f` are those of the monomial `c z ^ m` (here `c = 0` is allowed). -/
def IsLowestTerm (w : X → ℕ) (f : MvPowerSeries X R) (m : X →₀ ℕ) (c : R) : Prop :=
  ∀ d : X →₀ ℕ, d.weight w ≤ m.weight w → coeff d f = (monomial m c).coeff d

/-- The lowest term of a product is the product of the lowest terms: if `f` has lowest term
`c * z ^ D` and `g` has lowest term `d * z ^ D'` for the weights `w`, then `f * g` has lowest term
`(c * d) * z ^ (D + D')`. -/
lemma IsLowestTerm.mul {w : X → ℕ} {f g : MvPowerSeries X R} {D D' : X →₀ ℕ} {c d : R}
    (hf : IsLowestTerm w f D c) (hg : IsLowestTerm w g D' d) :
    IsLowestTerm w (f * g) (D + D') (c * d) := by
  classical
  intro e he
  -- Compare the coefficients of the two products at `e` term by term, over all `x + y = e`.
  rw [← monomial_mul_monomial, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun ⟨x, y⟩ hxy ↦ ?_
  obtain rfl : x + y = e := mem_antidiagonal.1 hxy
  rw [map_add, map_add] at he
  by_cases hx : x.weight w ≤ D.weight w
  · by_cases hy : y.weight w ≤ D'.weight w
    · rw [hf x hx, hg y hy]
    · -- `y` is heavier than `D'`, so `x` is lighter than `D` and both first factors vanish.
      rw [hf x hx, coeff_monomial_ne (by grind : x ≠ D), zero_mul, zero_mul]
  · -- `x` is heavier than `D`, so `y` is lighter than `D'` and both second factors vanish.
    rw [hg y (by omega), coeff_monomial_ne (by grind : y ≠ D'), mul_zero, mul_zero]

end LowestTerm

/-- If each factor `f i` has lowest term `c i * z ^ α i` for the weights `w`, then the product of
the `f i` has lowest term `(∏ c i) * z ^ (∑ α i)`. -/
lemma IsLowestTerm.prod {X R ι : Type} [Fintype X] [CommRing R] {w : X → ℕ} {s : Finset ι}
    {f : ι → MvPowerSeries X R} {α : ι → X →₀ ℕ} {c : ι → R}
    (hf : ∀ i ∈ s, IsLowestTerm w (f i) (α i) (c i)) :
    IsLowestTerm w (∏ i ∈ s, f i) (∑ i ∈ s, α i) (∏ i ∈ s, c i) := by
  induction s using cons_induction with
  | empty => simp [IsLowestTerm]
  | cons i s hi ih =>
    simp only [prod_cons, sum_cons]
    exact (hf i (mem_cons_self i s)).mul (ih fun j hj ↦ hf j (mem_cons_of_mem hj))

/-- If `f` has lowest term `c * z ^ α`, then `f ^ k` has lowest term `c ^ k * z ^ (k • α)`. -/
lemma IsLowestTerm.pow {X R : Type} [Fintype X] [CommRing R] {w : X → ℕ} {f : MvPowerSeries X R}
    {α : X →₀ ℕ} {c : R} (hf : IsLowestTerm w f α c) (k : ℕ) :
    IsLowestTerm w (f ^ k) (k • α) (c ^ k) := by
  simpa using IsLowestTerm.prod (s := range k) fun _ _ ↦ hf

/-- The substitution `F ↦ F (∑ a_k z_k)` of a linear combination of copies `z_k` of the variables
`z`, with the same coefficients `a_k` for all variables. The copy `k` of the variable `x` is the
variable `(x, k)`. -/
noncomputable def copySubst {X K R : Type} [Fintype X] [Fintype K] [CommRing R] (a : K → R) :
    MvPowerSeries X R →ₐ[R] MvPowerSeries (X × K) R :=
  substAlgHom (a := fun x : X ↦ ∑ k : K, a k • MvPowerSeries.X (x, k))
    (hasSubst_of_constantCoeff_zero (by simp))

section copySubst
variable {X K R : Type} [Fintype X] [Fintype K] [CommRing R]

lemma hasSubst_sum_smul_X (a : K → R) :
    HasSubst fun x : X ↦ ∑ k : K, a k • (MvPowerSeries.X (x, k) : MvPowerSeries (X × K) R) :=
  hasSubst_of_constantCoeff_zero (by simp)

lemma copySubst_apply (a : K → R) (F : MvPowerSeries X R) :
    copySubst a F = F.subst fun x : X ↦ ∑ k : K, a k • MvPowerSeries.X (x, k) :=
  substAlgHom_apply _ F

/-- The chain rule: the derivative of `F (∑ a_l z_l)` in the `k`-th copy of the variable `x` is
`a_k` times `(∂_x F) (∑ a_l z_l)`. -/
lemma pderiv_copySubst (a : K → R) (F : MvPowerSeries X R) (x : X) (k : K) :
    pderiv (x, k) (copySubst a F) = a k • copySubst a (pderiv x F) := by
  classical
  have h_form (y : X) : pderiv (x, k) (∑ k' : K, a k' • MvPowerSeries.X (y, k')) =
      if y = x then a k • (1 : MvPowerSeries (X × K) R) else 0 := by
    simp [pderiv_X, Pi.single_apply, Prod.ext_iff, ite_and]
  -- `-map_sum`: the derivative of each linear form is rewritten as a whole by `h_form`
  simp [copySubst_apply, pderiv_subst (hasSubst_sum_smul_X a), h_form, -map_sum]

/-- The substitution of copies commutes with a change of coefficients along a ring map. -/
lemma map_copySubst {S : Type} [CommRing S] (f : R →+* S) (a : K → R) (F : MvPowerSeries X R) :
    map f (copySubst a F) = copySubst (fun k : K ↦ f (a k)) (map f F) := by
  rw [copySubst_apply, copySubst_apply, map_subst (hasSubst_sum_smul_X a)]
  simp [smul_eq_C_mul]

/-- Setting all copies but the `k`-th to zero turns `F (∑ a_l z_l)` into `F (a_k z)`. -/
lemma killCompl_copySubst (a : K → R) (F : MvPowerSeries X R) (k : K) :
    killCompl (Function.Embedding.sectL X k) (copySubst a F) = rescale (fun _ : X ↦ a k) F := by
  have h_form (x : X) : killCompl (Function.Embedding.sectL X k)
      (∑ k' : K, a k' • MvPowerSeries.X (x, k')) = a k • MvPowerSeries.X (R := R) x := by
    rw [map_sum, sum_eq_single_of_mem k (mem_univ k), map_smul]
    · exact congrArg (a k • ·) (killCompl_X x)
    exact fun k' _ hk' ↦ by simp [killCompl_X_eq_zero, Prod.ext_iff, hk'.symm]
  ext d
  -- Both coefficients are sums over the monomials of `F`; compare them term by term.
  rw [coeff_killCompl, copySubst_apply, coeff_subst (hasSubst_sum_smul_X a), rescale_eq_subst,
    coeff_subst (HasSubst.smul_X _)]
  refine finsum_congr fun n ↦ ?_
  simp only [← coeff_killCompl, map_finsuppProd, map_pow, h_form, Pi.smul_apply']

/-- Scaling all variables by `r` commutes with the substitution of copies: both composites send
`F` to `F (∑ r a_k z_k)`. -/
lemma rescale_copySubst (a : K → R) (r : R) (F : MvPowerSeries X R) :
    rescale (fun _ : X × K ↦ r) (copySubst a F) = copySubst a (rescale (fun _ : X ↦ r) F) := by
  rw [copySubst_apply, copySubst_apply, rescale_eq_subst, rescale_eq_subst,
    subst_comp_subst_apply (hasSubst_sum_smul_X a) (HasSubst.smul_X _),
    subst_comp_subst_apply (HasSubst.smul_X _) (hasSubst_sum_smul_X a)]
  congr 1
  funext x
  -- both sides are the linear form `∑ r a_k z_k`
  trans ∑ k : K, r • a k • (MvPowerSeries.X (x, k) : MvPowerSeries (X × K) R)
  · simp only [← coe_substAlgHom (HasSubst.smul_X _), map_sum, map_smul, substAlgHom_X,
      Pi.smul_apply', smul_comm r]
  · simp [← coe_substAlgHom (hasSubst_sum_smul_X a), smul_sum,
      hasSubst_of_constantCoeff_zero]

/-- The exponent `γ.mapDomain Prod.fst` adds up the copies of each variable in `γ`. -/
lemma mapDomain_fst_apply (γ : X × K →₀ ℕ) (x : X) :
    γ.mapDomain Prod.fst x = ∑ k : K, γ (x, k) := by
  classical simp [Finsupp.mapDomain, Finsupp.sum_fintype, Finsupp.single_apply,
    Fintype.sum_prod_type]

/-- For `γ : X × K →₀ ℕ`, let `γ.mapDomain Prod.fst` be the exponent on `X` that adds up `γ (x, k)`
over `k`. Then `∏ x, (γ.mapDomain Prod.fst x)!` is `∏ y, (γ y)!` times the product over `x` of the
multinomial coefficients of the exponents `γ (x, k)`, `k : K`. -/
lemma prod_factorial_mapDomain_fst (γ : X × K →₀ ℕ) :
    ∏ x : X, (γ.mapDomain Prod.fst x)! =
      (∏ y : X × K, (γ y)!) * ∏ x : X, multinomial univ fun k : K ↦ γ (x, k) := by
  simp only [mapDomain_fst_apply, ← multinomial_spec, Fintype.prod_prod_type, prod_mul_distrib]

/-- Let `δ` be the exponent that adds up the copies of each variable in `γ`. Then `γ!` times the
coefficient of `z ^ γ` in `F (∑ a_k z_k)` is `a ^ γ` times `δ!` times the coefficient of `z ^ δ`
in `F`. -/
lemma prod_factorial_mul_coeff_copySubst (a : K → R) (F : MvPowerSeries X R) (γ : X × K →₀ ℕ) :
    (∏ y : X × K, ((γ y)! : R)) * coeff γ (copySubst a F) =
      (∏ y : X × K, a y.2 ^ γ y) * (∏ x : X, ((γ.mapDomain Prod.fst x)! : R)) *
        coeff (γ.mapDomain Prod.fst) F := by
  classical
  -- Apply the chain rule along `z ^ γ`.
  -- `jet R P F` is `P(∂)F(0)`, and `linSubst M` substitutes `∑ M x y • z_x` for the variable `y`.
  set δ : X →₀ ℕ := γ.mapDomain Prod.fst with hδ
  let M : Matrix X (X × K) R := fun x y ↦ if y.1 = x then a y.2 else 0
  have h_subst : copySubst a F = F.subst fun x : X ↦ linearSeries (M x) := by
    simp [copySubst, linearSeries, M, Fintype.sum_prod_type, ite_smul]
  have h_monomial : linSubst M (.monomial γ 1) = .monomial δ (∏ y : X × K, a y.2 ^ γ y) := by
    simp [linSubst, M, MvPolynomial.monomial_eq, Finsupp.prod_fintype, ite_smul, hδ,
      mapDomain_fst_apply, MvPolynomial.smul_eq_C_mul, mul_pow, prod_mul_distrib,
      Fintype.prod_prod_type, prod_pow_eq_pow_sum]
  calc _ = jet R (.monomial γ 1) (copySubst a F) := by simp [jet_monomial, Finsupp.prod_fintype]
    _ = jet R (.monomial δ (∏ y : X × K, a y.2 ^ γ y)) F := by
      rw [h_subst, jet_subst_linearSeries, h_monomial]
    _ = (∏ y : X × K, a y.2 ^ γ y) * (∏ x : X, ((δ x)! : R)) * coeff δ F := by
      simp [jet_monomial, Finsupp.prod_fintype, mul_assoc]

/-- Over a domain of characteristic zero, the coefficient of `z ^ γ` in `F (∑ a_k z_k)` is `a ^ γ`
times a product of multinomial coefficients times the coefficient of `F` whose exponent adds up the
copies of each variable in `γ`. -/
lemma coeff_copySubst [IsDomain R] [CharZero R] (a : K → R) (F : MvPowerSeries X R)
    (γ : X × K →₀ ℕ) :
    coeff γ (copySubst a F) = (∏ y : X × K, a y.2 ^ γ y) *
      (∏ x : X, multinomial univ fun k : K ↦ γ (x, k) : ℕ) * coeff (γ.mapDomain Prod.fst) F := by
  have h_factorial : (∏ x : X, ((γ.mapDomain Prod.fst x)! : R)) = (∏ y : X × K, ((γ y)! : R)) *
      (∏ x : X, multinomial univ fun k : K ↦ γ (x, k) : ℕ) :=
    mod_cast congrArg (Nat.cast (R := R)) (prod_factorial_mapDomain_fst γ)
  refine mul_left_cancel₀ (a := ∏ y : X × K, ((γ y)! : R))
    (by simp [prod_ne_zero_iff, factorial_ne_zero]) ?_
  rw [prod_factorial_mul_coeff_copySubst, h_factorial]
  ring

/-- A coefficient of `F (∑ a_k z_k)` with integral `a_k` is at most as large as the coefficient of
`F` of the same degree, of which it is an integral multiple. The degree of the exponent `γ` adds up
the copies of each variable. -/
lemma norm_coeff_copySubst_le {p : ℕ} [Fact p.Prime] {a : K → ℂ_[p]} (ha : ∀ k : K, ‖a k‖ ≤ 1)
    (F : MvPowerSeries X ℂ_[p]) (γ : X × K →₀ ℕ) :
    ‖coeff γ (copySubst a F)‖ ≤ ‖coeff (γ.mapDomain Prod.fst) F‖ := by
  rw [coeff_copySubst, norm_mul, norm_mul, norm_prod]
  refine mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans (IsUltrametricDist.norm_natCast_le_one _ _))
  exact prod_le_one₀ (by simp) fun y _ ↦ by simpa using pow_le_one₀ (norm_nonneg _) (ha y.2)

end copySubst

/-- Every `p`-adic integer is a sum of four squares, by Lagrange's theorem and compactness. -/
lemma padicInt_sum_four_squares {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    ∃ a : Fin 4 → ℤ_[p], ∑ i : Fin 4, a i ^ 2 = x := by
  -- The range of the sum of four squares is closed and contains the dense set of naturals.
  change x ∈ Set.range fun a : Fin 4 → ℤ_[p] ↦ ∑ i : Fin 4, a i ^ 2
  refine PadicInt.denseRange_natCast.induction_on x
    (isCompact_range (by fun_prop)).isClosed fun k : ℕ ↦ ?_
  obtain ⟨a, b, c, e, h_sum⟩ := k.sum_four_squares
  exact ⟨![a, b, c, e], by simp [Fin.sum_univ_four, ← h_sum]⟩

/-- For the argument `-1`, four squares can be produced by Hensel lifting a finite residue
solution. -/
lemma padicInt_neg_one_sum_four_squares {p : ℕ} [Fact p.Prime] :
    ∃ a : Fin 4 → ℤ_[p], ∑ i : Fin 4, a i ^ 2 = -1 := by
  by_cases hp : p = 2
  · subst p
    let f : Polynomial ℤ_[2] := Polynomial.X ^ 2 + Polynomial.C 7
    have h2 : ‖(2 : ℤ_[2])‖ = (1 / 2 : ℝ) := (PadicInt.norm_p (p := 2)).trans (by norm_num)
    have h8 : ‖(8 : ℤ_[2])‖ = (1 / 8 : ℝ) := by
      rw [show (8 : ℤ_[2]) = (2 : ℤ_[2]) ^ 3 by norm_num, norm_pow, h2]
      norm_num
    have h_start : ‖f.aeval (1 : ℤ_[2])‖ < ‖f.derivative.aeval (1 : ℤ_[2])‖ ^ 2 := by
      norm_num [f, Polynomial.derivative_pow, h2, h8]
    obtain ⟨b, hb, -⟩ := hensels_lemma h_start
    have h_b : b ^ 2 + 7 = 0 := by simpa [f] using hb
    refine ⟨![1, 1, 2, b], ?_⟩
    rw [Fin.sum_univ_four]
    change (1 : ℤ_[2]) ^ 2 + 1 ^ 2 + 2 ^ 2 + b ^ 2 = -1
    linear_combination h_b
  · have hp_gt : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le (fun h ↦ hp h.symm)
    obtain ⟨a, b, c, d, habcd⟩ := (p - 1).sum_four_squares
    let v : Fin 4 → ℕ := ![a, b, c, d]
    have h_sum : ∑ i, v i ^ 2 = p - 1 := by simpa [v, Fin.sum_univ_four] using habcd
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra! h_zero
      simp [h_zero] at h_sum
      omega
    let w := v ∘ Equiv.swap 0 j
    have h_sumw : ∑ i, w i ^ 2 = p - 1 :=
      (Equiv.sum_comp (Equiv.swap (0 : Fin 4) j) (fun i ↦ v i ^ 2)).trans h_sum
    have h_w0 : 0 < w 0 := by simpa [w, pos_iff_ne_zero] using hj
    have h_wlt : w 0 < p := by
      have h_sq : w 0 ^ 2 ≤ p - 1 :=
        (Finset.single_le_sum (f := fun i : Fin 4 ↦ w i ^ 2)
          (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ 0)).trans_eq h_sumw
      nlinarith [Nat.sub_le p 1]
    let A : ℕ := w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 + 1
    let f : Polynomial ℤ_[p] := Polynomial.X ^ 2 + Polynomial.C (A : ℤ_[p])
    have h_eval : f.aeval (w 0 : ℤ_[p]) = (p : ℤ_[p]) := by
      simp only [Fin.sum_univ_four] at h_sumw
      have h_p : w 0 ^ 2 + A = p := by dsimp [A]; omega
      exact_mod_cast (show f.aeval (w 0 : ℤ_[p]) = ((w 0 ^ 2 + A : ℕ) : ℤ_[p]) by simp [f]).trans
        (congrArg (fun x : ℕ ↦ (x : ℤ_[p])) h_p)
    have h_deriv : ‖f.derivative.aeval (w 0 : ℤ_[p])‖ = 1 := by
      have h2 : ‖(2 : ℤ_[p])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.2
        ((Fact.out : p.Prime).coprime_iff_not_dvd.2
          (fun h ↦ (not_le_of_gt hp_gt) (Nat.le_of_dvd (by decide) h)))
      have hw : ‖(w 0 : ℤ_[p])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.2
        ((Fact.out : p.Prime).coprime_iff_not_dvd.2
          (fun h ↦ (not_le_of_gt h_wlt) (Nat.le_of_dvd h_w0 h)))
      simp [f, Polynomial.derivative_pow, norm_mul, h2, hw]
    have h_start : ‖f.aeval (w 0 : ℤ_[p])‖ < ‖f.derivative.aeval (w 0 : ℤ_[p])‖ ^ 2 := by
      rw [h_eval, h_deriv, one_pow]
      exact (PadicInt.norm_lt_one_iff_dvd _).2 dvd_rfl
    obtain ⟨x, hx, -⟩ := hensels_lemma h_start
    have h_x : x ^ 2 + (A : ℤ_[p]) = 0 := by simpa [f] using hx
    refine ⟨![x, (w 1 : ℤ_[p]), (w 2 : ℤ_[p]), (w 3 : ℤ_[p])], ?_⟩
    rw [Fin.sum_univ_four]
    change x ^ 2 + (w 1 : ℤ_[p]) ^ 2 + (w 2 : ℤ_[p]) ^ 2 + (w 3 : ℤ_[p]) ^ 2 = -1
    dsimp only [A] at h_x
    push_cast at h_x
    linear_combination h_x

/-- Pad four square summands with an initial one and a final zero. -/
noncomputable def sixSquareScales {p : ℕ} [Fact p.Prime] (a : Fin 4 → ℤ_[p]) : Fin 6 → ℤ_[p] :=
  ![1, a 0, a 1, a 2, a 3, 0]

@[simp]
lemma sixSquareScales_zero {p : ℕ} [Fact p.Prime] (a : Fin 4 → ℤ_[p]) :
    sixSquareScales a 0 = 1 := rfl

/-- If the four supplied squares add to `-1`, the six scales have square sum zero. -/
lemma sum_sq_sixSquareScales {p : ℕ} [Fact p.Prime] {a : Fin 4 → ℤ_[p]}
    (ha : ∑ i : Fin 4, a i ^ 2 = -1) :
    ∑ c : Fin 6, sixSquareScales a c ^ 2 = 0 := by
  rw [Fin.sum_univ_four] at ha
  simp only [sixSquareScales, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  linear_combination ha

end New
