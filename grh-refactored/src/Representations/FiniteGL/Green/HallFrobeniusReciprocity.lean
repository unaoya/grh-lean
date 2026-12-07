module

public import Foundations.LinearAlgebra.General.Groups.BesselGroups
public import Foundations.LinearAlgebra.General.Groups.CharacterTheory
public import Representations.FiniteGL.Green.HallAlgebra
public import Representations.FiniteGL.Green.HallBlockAverages

/-!
# Adjoint operators and Frobenius reciprocity in the Hall algebra

Rank-wise inner products identify induction and block averages as adjoint operations.
The skew operator and evaluation on parabolic subgroups give Frobenius reciprocity.
-/

open MatrixAlgebra

namespace FiniteGL.Hall
end FiniteGL.Hall

@[expose] public section

noncomputable section

namespace FiniteGL.Hall

/-!
## Block averages as adjoint of the induction product

* `FiniteGL.Hall.rankInner_eq_classInner_simClassOf`, `FiniteGL.Hall.classInner_evalGL`: inner products over
  the automorphisms of any `V`, or over `GL ι k`, depend only on the dimension.
-/

section InductionMean

open Module Pointwise LinearMap GeneralLinearGroup Submodule Finset MulAction

attribute [local instance low] Fintype.ofFinite

variable {k V ι : Type*} [Field k] [Finite k] [AddCommGroup V] [Module k V] [Module.Finite k V]
  {F H : Hall k} {a : End k V} (n : ℕ) (X A B : Hall k) [Fintype ι]

omit [Finite k] in
/-- The chosen representative of the class of `a` is the identity if and only if `a` is. -/
lemma simClassOf_out_eq_one_iff :
    (∀ x : Fin (Quot.out (simClassOf a)).fst → k, (simClassOf a).out.2 x = x) ↔ a = 1 := by
  obtain ⟨e, he⟩ := exists_equiv_simClassOf_out a
  simp [e.surjective.forall, ← he, LinearMap.ext_iff]

/-- The pairing `FiniteGL.Hall.rankInner` in rank `dim V` is the mean over the automorphisms of `V`. -/
lemma rankInner_eq_classInner_simClassOf :
    rankInner (finrank k V) F H =
      classInner (fun g : (End k V)ˣ ↦ F (simClassOf g.val)) fun g : (End k V)ˣ ↦
        H (simClassOf g.val) := by
  -- Conjugate by the coordinates of a basis of `V`; this is how `simClassOf` is defined.
  refine finMean_equiv (congrLinearEquiv (finBasis k V).equivFun).1 fun g ↦ ?_
  congr!
  all_goals exact (Quot.sound ⟨_, rfl⟩).symm

/-- For class functions F, H on matrices over the finite field k, the average over GL_ι(k) of
conj F(g) · H(g) is the inner product `FiniteGL.Hall.rankInner` of F and H in rank |ι|. -/
lemma classInner_evalGL [DecidableEq ι] :
    classInner (G := GL ι k) F.evalGL H.evalGL = rankInner (Fintype.card ι) F H := by
  simp_rw [← finrank_pi k, rankInner_eq_classInner_simClassOf, classInner,
    finMean_equiv Matrix.GeneralLinearGroup.toLin.1]
  rfl

/-- `Hall k` is the space of complex functions on similarity classes of matrices over the finite
field k, with product given by parabolic induction. In it, `rankInner n (A * B) X`, the
GL_n(k)-average of conj(A * B)·X, equals ∑_{p+q=n} `rankInner p A (skew q B X)`. Here `skew q B X`
sends a class a to the GL_q(k)-average over b of conj B(b) times the block average of X at (a,
b). -/
lemma rankInner_mul_eq_sum_skew :
    rankInner n (A * B) X =
      ∑ p ∈ HasAntidiagonal.antidiagonal n, rankInner p.1 A (skew p.2 B X) := by
  -- Expand `A * B` as a sum over pairs `(g, U)`, `U` a `g`-stable subspace, and sum first over `g`
  -- in the stabiliser of `U`, which is the group of block triangular matrices for `U ⊕ Z`.
  let d (U : Submodule k (Fin n → k)) : ℕ := finrank k U
  have smul_eq (g : (End k (Fin n → k))ˣ) {U Y : Submodule k (Fin n → k)} (h : ∀ x ∈ U, g.1 x ∈ Y)
      (hd : d Y = d U) : g • U = Y :=
    eq_of_le_of_finrank_eq (map_le_iff_le_comap.2 h)
      (((toLinearEquiv g).finrank_map_eq U).trans hd.symm)
  -- A sum over dimensions `p ≤ n` is a sum over subspaces, each weighted by `1 / #{dim = p}`.
  have image_d : Finset.range (n + 1) = univ.image d := by
    refine Subset.antisymm (fun p hp ↦ ?_) (by simp [subset_iff, (finrank_le _).trans, d])
    obtain ⟨f, hf⟩ : ∃ f : (Fin p → k) →ₗ[k] Fin n → k, Function.Injective f :=
      finrank_le_iff_exists_linearMap.1 (by simpa [Nat.lt_succ_iff] using hp)
    exact mem_image.2 ⟨_, mem_univ _, (finrank_range_of_inj hf).trans (finrank_fin_fun k)⟩
  have sum_dim (M : ℕ → ℂ) : ∑ p ∈ .range (n + 1), M p = ∑ U, M (d U) / #{Y | d Y = d U} := by
    rw [sum_comp (fun p ↦ M p / (#{Y | d Y = p} : ℂ)) d]
    exact sum_congr image_d (by simp [field])
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, rankInner, finMean_eq, sum_dim]
  -- Expanding the product, the left side is a sum over the pairs `(g, U)`.
  suffices h_pairs : (∑ x : Σ g : (End k (Fin n → k))ˣ, g.1.invtSubmodule,
        starRingEnd ℂ (A (simClassOf (x.1.val.restrict
          (x.1.val.mem_invtSubmodule_iff_forall_mem_of_mem.mp x.2.property)))) *
          starRingEnd ℂ (B (simClassOf (x.2.val.mapQ x.2.val x.1.val
            (x.1.val.mem_invtSubmodule.mp x.2.property)))) *
          X (simClassOf x.1.1)) / (Fintype.card (End k (Fin n → k))ˣ : ℂ) =
      ∑ U, rankInner (d U) A (skew (n - d U) B X) / (#{Y | d Y = d U} : ℂ) by
    simpa [mul_simClassOf, sum_mul, sum_sigma', finsum_eq_sum_of_fintype] using h_pairs
  -- Reindex the pairs `(g, U)` by `U` first, then `g` in its stabiliser.
  let pairs : (Σ U : Submodule k (Fin n → k), stabilizer (End k (Fin n → k))ˣ U) ≃
      Σ g : (End k (Fin n → k))ˣ, g.1.invtSubmodule :=
    { toFun x := ⟨x.snd, x.fst, map_le_iff_le_comap.1 x.snd.property.le⟩
      invFun y := ⟨y.snd.val, y.fst,
        smul_eq y.fst (y.fst.val.mem_invtSubmodule_iff_forall_mem_of_mem.mp y.snd.property) rfl⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← pairs.sum_comp, Fintype.sum_sigma, sum_div]
  congr with U
  -- The orbit of `U` consists of the subspaces of the same dimension.
  have mem_orbit (Y : Submodule k (Fin n → k)) : d Y = d U ↔ Y ∈ orbit (End k (Fin n → k))ˣ U := by
    refine ⟨fun hY ↦ ?_, ?_⟩
    · obtain ⟨g, hg⟩ := exists_linearEquiv_restrict_eq (.ofFinrankEq U Y hY.symm)
      exact ⟨ofLinearEquiv g, smul_eq _ (fun x hx ↦ by simp [← hg ⟨x, hx⟩]) hY⟩
    · rintro ⟨g, rfl⟩
      exact (toLinearEquiv g).finrank_map_eq U
  -- The stabiliser of `U` is parametrised by the three blocks.
  obtain ⟨Z, hZ⟩ : ∃ Z, IsCompl U Z := U.exists_isCompl
  let e : (Z × U) ≃ₗ[k] Fin n → k := Z.prodEquivOfIsCompl U hZ.symm
  -- The automorphism of `Z × U` with diagonal blocks `b`, `a` and off-diagonal block `x`, carried
  -- to `Fin n → k` by `e`, maps `U` into `U`; an element of the stabiliser maps `U` onto `U`.
  have skewProd_mem (a : (End k U)ˣ) (b : (End k Z)ˣ) (x : Z →ₗ[k] U) (u : U) :
      (congrLinearEquiv e (ofLinearEquiv (.skewProd (toLinearEquiv b) (toLinearEquiv a) x)) :
        End k (Fin n → k)) u ∈ U := by
    simp [e]
  have map_eq (g : (End k (Fin n → k))ˣ) (hg : g ∈ stabilizer (End k (Fin n → k))ˣ U) :
      U.map (toLinearEquiv g : (Fin n → k) →ₗ[k] Fin n → k) = U := hg
  let blocks : (End k U)ˣ × (End k Z)ˣ × (Z →ₗ[k] U) ≃ stabilizer (End k (Fin n → k))ˣ U :=
    { toFun := fun (a, b, x) ↦
        ⟨congrLinearEquiv e (ofLinearEquiv (.skewProd (toLinearEquiv b) (toLinearEquiv a) x)),
          smul_eq _ (fun u hu ↦ skewProd_mem a b x ⟨u, hu⟩) rfl⟩
      invFun := fun ⟨g, hg⟩ ↦
        (ofLinearEquiv ((toLinearEquiv g).ofSubmodules U U (map_eq g hg)),
          congrLinearEquiv (U.quotientEquivOfIsCompl Z hZ)
            (ofLinearEquiv (Quotient.equiv U U (toLinearEquiv g) (map_eq g hg))),
          U.projectionOnto Z hZ ∘ₗ domRestrict g Z)
      left_inv := by
        rintro ⟨a, b, x⟩
        simp [e]
        refine ⟨?_, ?_, ?_⟩ <;> ext z <;> simp
      right_inv _ := by
        ext : 2
        simp [e, LinearMap.ext_iff]
        grind [projection_add_projection_eq_self] }
  -- Orbit-stabiliser: the order of the group is `#{dim = d U}` times that of the stabiliser, so
  -- the term of `U` is the weight times an average over the stabiliser.
  rw [← card_orbit_mul_card_stabilizer_eq_card_group _ U,
    Fintype.card_of_subtype {Y | d Y = d U} fun Y ↦ (mem_filter_univ Y).trans (mem_orbit Y),
    Nat.cast_mul, div_mul_eq_div_div_swap, ← finMean_eq, finMean_equiv blocks fun _ ↦ rfl]
  -- For the element with blocks `a`, `b`, `x`, the restriction to `U` is `a`, the map on the
  -- quotient is similar to `b`, and the whole map to `blockTriangularEnd a b x`.
  have h_sub (a : (End k U)ˣ) (b : (End k Z)ˣ) (x : Z →ₗ[k] U) :
      let pair := pairs ⟨U, blocks (a, b, x)⟩
      let f := pair.1.val
      simClassOf (f.restrict (f.mem_invtSubmodule_iff_forall_mem_of_mem.mp pair.2.property)) =
        simClassOf a.1 := by
    dsimp only
    refine congrArg simClassOf (LinearMap.ext fun u ↦ Subtype.ext ?_)
    simp [pairs, blocks, ↓Equiv.coe_fn_mk, e, LinearMap.restrict_apply]
  have h_quot (a : (End k U)ˣ) (b : (End k Z)ˣ) (x : Z →ₗ[k] U) :
      let pair := pairs ⟨U, blocks (a, b, x)⟩
      let f := pair.1.val
      simClassOf (pair.2.val.mapQ pair.2.val f (f.mem_invtSubmodule.mp pair.2.property)) =
        simClassOf b.1 :=
    simClassOf_endOnQuot _ (by simp [pairs, blocks, ↓Equiv.coe_fn_mk, e]) _
      (projectionOnto_surjective hZ.symm) (by simp [pairs, ↓Equiv.coe_fn_mk])
  have h_whole (a : (End k U)ˣ) (b : (End k Z)ˣ) (x : Z →ₗ[k] U) :
      simClassOf (pairs ⟨U, blocks (a, b, x)⟩).1.1 = simClassOf (blockTriangularEnd a.1 b.1 x) :=
    simClassOf_eq_of_equiv e.symm (by simp [pairs, blocks, ↓Equiv.coe_fn_mk, e, add_comm])
  -- Both sides become means over `a`, `b`, `x`: `dim Z = n - dim U`, and `blockAverage_simClassOf`
  -- computes the block average on the representatives `a`, `b`.
  have dim_eq : n = finrank k Z + finrank k U := by simpa using e.finrank_eq.symm
  simp [h_sub, h_quot, h_whole, d, finMean_prod, rankInner_eq_classInner_simClassOf,
    blockAverage_simClassOf, skew, classInner, mul_assoc, ← finMean_const_mul, dim_eq]

end InductionMean

/-!
## Adjoint of multiplication by a class function

* `FiniteGL.Hall.skew_of_isCuspidal`: for cuspidal `c` and `d ≠ 0`, `FiniteGL.Hall.skew d f c` is the scalar
  `FiniteGL.Hall.rankInner d f c` times the unit.
-/

section SkewOperator

open Module Finset

variable {k : Type*} [Field k] [Finite k]
  {F H c f : Hall k} {d n : ℕ} {o : SimClass k} (hc : c.IsCuspidal) (hd : d ≠ 0)

/-- Here `rankInner m F₁ F₂` is the average over g ∈ GL_m(k) of conj F₁(g)·F₂(g), and `skew d f F`
sends a class a to the average over b ∈ GL_d(k) of conj f(b) times the block average
(`FiniteGL.Hall.blockAverage`) of `F` at (a, b). Adjunction: if `f` vanishes on the classes of dimension
other than `d`, then `rankInner (d + n) (f * H) F = rankInner n H (skew d f F)`, where `*` is the
parabolic induction product. -/
lemma rankInner_mul_eq_rankInner_skew (hf : ∀ c : SimClass k, c.dim ≠ d → f c = 0) :
    rankInner (d + n) (f * H) F = rankInner n H (skew d f F) := by
  -- In the expansion `rankInner_mul_eq_sum_skew` over the sizes (p, q) of the two diagonal blocks
  -- only (p, q) = (n, d) survives, as `f` vanishes off dimension `d`.
  rw [mul_comm, rankInner_mul_eq_sum_skew, sum_eq_single_of_mem (n, d) (by simp [add_comm])]
  intro p hp hne
  have h_size : p.2 ≠ d := by grind [HasAntidiagonal.mem_antidiagonal]
  simp [hf, h_size, rankInner, skew]

omit [Finite k] in
/-- The only class of dimension `0` is that of the zero map of the zero space. -/
lemma eq_simClassOf_zero_of_dim_eq_zero (h_dim : o.dim = 0) :
    o = simClassOf (0 : End k (Fin 0 → k)) := by
  -- Both spaces are zero, so any isomorphism intertwines the maps.
  rw [← simClassOf_out o]
  exact simClassOf_eq_of_equiv (.funCongrLeft k k (finCongr h_dim.symm)) (by subsingleton)

@[simp]
lemma mul_apply_of_dim_zero (h_dim : o.dim = 0) : (F * H) o = F o * H o := by
  -- In size zero an average has one term, so `rankInner_mul_eq_sum_skew` against `1` is the
  -- conjugate of the claim.
  simpa [eq_simClassOf_zero_of_dim_eq_zero, h_dim, rankInner, skew, blockAverage_of_dim_eq_zero]
    using
    star_inj.2 (rankInner_mul_eq_sum_skew 0 1 F H)

include hc hd

/-- For cuspidal `c` and `d ≠ 0`, the pairing with `c` in degree `d` satisfies the Leibniz rule, the
other factor being evaluated at the zero space (`FiniteGL.Hall.rankInner 0`). -/
lemma rankInner_mul_of_isCuspidal :
    rankInner d c (F * H) =
      rankInner d c F * rankInner 0 constOne H + rankInner 0 constOne F * rankInner d c H := by
  classical
  -- Expand the conjugate pairing by `rankInner_mul_eq_sum_skew`. As `c` is cuspidal, only the block
  -- sizes (d, 0) and (0, d) contribute.
  have h_sum : rankInner d (F * H) c = rankInner d F (skew 0 H c) + rankInner 0 F (skew d H c) := by
    rw [rankInner_mul_eq_sum_skew, sum_eq_add (d, 0) (0, d) (by simp [hd]) _ (by simp) (by simp)]
    rintro ⟨p, q⟩ h_mem ⟨h_ne_d0, h_ne_0d⟩
    -- any other pair of sizes has both positive, and there `blockAverage` of `c` vanishes
    have h_add : p + q = d := HasAntidiagonal.mem_antidiagonal.1 h_mem
    have hp : p ≠ 0 := by grind
    have hq : q ≠ 0 := by grind
    have h_cusp : ∀ a b : SimClass k, a.dim ≠ 0 → b.dim ≠ 0 → c.blockAverage a b = 0 := hc
    simp [rankInner, skew, h_cusp, hp, hq]
  -- Conjugate; in these two terms `blockAverage` of `c` is `c` at the block of size `d`
  -- (`blockAverage_of_dim_eq_zero`).
  replace h_sum := congrArg star h_sum
  simp_all [← finMean_conj, mul_comm, IsCuspidal, rankInner, skew, blockAverage_of_dim_eq_zero]
  -- what is left is to pull the constant `rankInner 0 constOne H` out of an average
  simp [finMean_eq, sum_mul, field, mul_assoc]

/-- Take `c` cuspidal in the sense of `FiniteGL.Hall.IsCuspidal` and `d ≠ 0`. Let `skew d f c` be the
function x ↦ average over y in GL_d(k) of conj f(y) · δc(x, y), with δ the block average
`FiniteGL.Hall.blockAverage`. Then `skew d f c` equals the unit `1` of the Hall algebra times
`rankInner d f c`, the average over GL_d(k) of conj f · c. -/
lemma skew_of_isCuspidal : skew d f c = rankInner d f c • 1 := by
  funext o
  by_cases h_o : o.dim = 0
  · -- At a class of dimension zero `blockAverage` of `c` is `c` itself.
    have h_avg : c.blockAverage o = c := funext fun a ↦ (blockAverage_of_dim_eq_zero c h_o a).1
    simp [skew, h_avg, h_o]
  · -- At any other class it vanishes on blocks of size `d ≠ 0`, as `c` is cuspidal.
    have h_avg (g : (End k (Fin d → k))ˣ) : c.blockAverage o (simClassOf g.1) = 0 :=
      hc o _ h_o (by simpa using hd)
    simp [skew, rankInner, h_avg, h_o]

/-- `skew d c` is the map sending `F` to the function x ↦ average over y in GL_d(k) of conj
c(y) · δF(x, y), with δ the block average `FiniteGL.Hall.blockAverage`. For `c` cuspidal in the sense of
`FiniteGL.Hall.IsCuspidal` and `d ≠ 0`, this map is a derivation of the Hall algebra:
`skew d c (F * H) = skew d c F * H + F * skew d c H`.

This is the derivation property of the adjoint of multiplication by a cuspidal element, from
Zelevinsky's PSH-algebra structure on class functions of finite general linear groups; only the
Leibniz rule is stated. -/
lemma skew_mul : skew d c (F * H) = skew d c F * H + F * skew d c H := by
  -- At an endomorphism `g` both sides are sums over the `g`-stable subspaces `W`: the left by
  -- `blockAverage_mul`, the right by the definition of the product (`mul_simClassOf`).
  ext _ g
  simp only [skew, rankInner, add_apply, mul_simClassOf, finsum_eq_sum_of_fintype,
    ← sum_add_distrib]
  simp only [blockAverage_mul, mul_sum, finMean_sum]
  -- The terms at `W` agree by `rankInner_mul_of_isCuspidal` for
  -- the block averages of `F` and `H` at the classes of the restriction and quotient.
  -- Their values at the zero space are the corresponding values of `F` and `H`.
  refine sum_congr rfl fun W _ ↦ (rankInner_mul_of_isCuspidal hc hd).trans ?_
  simp [rankInner, blockAverage_of_dim_eq_zero]

end SkewOperator

end FiniteGL.Hall

/-!
## Frobenius reciprocity along parabolic subgroups

The proof removes the largest level and uses the adjunction
`FiniteGL.Hall.rankInner_mul_eq_rankInner_skew`.
-/

namespace FiniteGL

open Matrix Function Hall GeneralLinearGroup Finset Fintype Equiv

variable {k m n ι : Type*} [Field k] [Fintype m] [Fintype n] [DecidableEq n]
  [LinearOrder ι] (b : n → ι) (F : ι → Hall k)

/-- Reindexing the rows and columns of a matrix by one bijection does not change its similarity
class. -/
lemma simClassOf_submatrix [DecidableEq m] (e : m ≃ n) (M : Matrix n n k) :
    simClassOf (M.submatrix e e).toLin' = simClassOf M.toLin' :=
  simClassOf_eq_of_equiv (.funCongrLeft k k e.symm) (by simp [funext_iff])

/-- A function on `GL n k` that is invariant under conjugation is the restriction of a function on
similarity classes. -/
lemma exists_eq_evalGL {Y : GL n k → ℂ} (h_conj : IsClassFunction Y) :
    ∃ X : Hall k, Y = Hall.evalGL X := by
  -- Matrices in the same similarity class are conjugate, by the matrix of the intertwiner `e`.
  refine (factorsThrough_iff Y).1 fun g l h_cls ↦ ?_
  obtain ⟨e, he⟩ := simClassOf_eq_iff.1 h_cls.symm
  have h_g : g = toLin.symm (.ofLinearEquiv e) * l * (toLin.symm (.ofLinearEquiv e))⁻¹ := by
    simp_all [← toLin.injective.eq_iff, eq_mul_inv_iff_mul_eq, Units.ext_iff, DFunLike.ext_iff]
  rw [h_g, h_conj l]

/-- **Frobenius reciprocity.** Let `k` be a finite field. Each `F a` is a complex function on
similarity classes of square matrices over `k` of all sizes, in `Hall k`, whose product is parabolic
induction. Let `s` contain all levels `b i` and let `Y` be a class function on `GL n k`. Restrict
each `F a`, `a ∈ s`, to classes of the size of the block of level `a`, and take the product. The
mean over `GL n k` of conj of this product times `Y` equals the mean over block upper triangular `g`
of `conj (∏ a ∈ s, F a (g_a)) * Y g`. Here `g_a` is the diagonal block of level `a`. -/
lemma classInner_evalGL_prod [Finite k] {s : Finset ι} (hs : ∀ i : n, b i ∈ s) (Y : GL n k → ℂ)
    (hY : IsClassFunction Y) :
    classInner (∏ a ∈ s, (F a).rankPart (Fintype.card {i // b i = a})).evalGL Y =
      classInner (∏ a ∈ s, (F a).evalGL ∘ blockHom b a) fun g : parabolic (R := k) b ↦ Y g.val := by
  obtain ⟨X, rfl⟩ := exists_eq_evalGL hY
  clear hY
  -- Induction on the set of levels, removing the largest level `m`.
  induction s using induction_on_max generalizing n X with
  | empty => simp_all [← isEmpty_iff, classInner, Hall.evalGL, eq_simClassOf_zero_of_dim_eq_zero]
  | insert m s hm ih => ?_
  -- With the indices of level `m` put first by `e`, the matrix `M g` of an element of `parabolic b`
  -- has a zero upper right block and invertible diagonal blocks.
  let e := sumCompl (b · = m)
  let M (g : parabolic (R := k) b) := g.1.1.submatrix e e
  have h_zero (g : parabolic (R := k) b) : (M g).toBlocks₁₂ = 0 :=
    ext fun _ _ ↦ g.2 (by grind [sumCompl_apply_inl, sumCompl_apply_inr])
  have h_blocks (g : parabolic (R := k) b) :
      fromBlocks (M g).toBlocks₁₁ 0 (M g).toBlocks₂₁ (M g).toBlocks₂₂ =
        g.val.val.submatrix e e := by
    rw [← h_zero g, fromBlocks_toBlocks]
  have h_unit (g : parabolic (R := k) b) : IsUnit (M g).toBlocks₁₁ ∧ IsUnit (M g).toBlocks₂₂ := by
    have h_M_unit :
        IsUnit (fromBlocks (M g).toBlocks₁₁ 0 (M g).toBlocks₂₁ (M g).toBlocks₂₂) := by
      rw [h_blocks g]
      simp
    exact isUnit_fromBlocks_zero₁₂.1 h_M_unit
  -- Move the factor of level `m` to the other side (`rankInner_mul_eq_rankInner_skew`) and apply
  -- the induction hypothesis to the indices of the other levels.
  let b' (i : {i // ¬b i = m}) := b i
  have h_card (a : ι) (ha : a ∈ s) : card {i // b i = a} = card {i // b' i = a} :=
    card_congr (subtypeSubtypeEquivSubtype (q := (b · = a)) (by grind)).symm
  have h_prod : ∏ a ∈ s, (F a).rankPart (card {i // b i = a}) =
      ∏ a ∈ s, (F a).rankPart (card {i // b' i = a}) :=
    prod_congr rfl fun a ha ↦ by rw [h_card a ha]
  have hs' (i : {i // ¬b i = m}) : b' i ∈ s := by grind
  have h_notMem : m ∉ s := by grind
  rw [classInner_evalGL, prod_insert h_notMem, ← card_congr e, card_sum,
    rankInner_mul_eq_rankInner_skew (by grind [rankPart]), ← classInner_evalGL, h_prod, ih b' hs']
  simp [skew, ← classInner_evalGL, classInner, blockAverage_simClassOf, ← finMean_const_mul,
    ← finMean_prod (Prod.rec _), Hall.evalGL]
  -- A matrix with invertible diagonal blocks and a zero upper right block is invertible, and it is
  -- block triangular for the levels `b` when its block of the levels in `s` is so for `b'`.
  have h_unit_inv (t : parabolic (R := k) b' × GL {i // b i = m} k ×
      (({i // b i = m} → k) →ₗ[k] {i // ¬b i = m} → k)) :
      IsUnit (reindex e e (fromBlocks t.2.1 0 t.2.2.toMatrix' t.1.1)) := by
    simp
  have h_tri_inv (t : parabolic (R := k) b' × GL {i // b i = m} k ×
      (({i // b i = m} → k) →ₗ[k] {i // ¬b i = m} → k)) :
      BlockTriangular (fromBlocks t.2.1 0 t.2.2.toMatrix' t.1.1) (b ∘ e) := by
    have h_tri : BlockTriangular t.1.1.1 b' := t.1.2
    simp [e, BlockTriangular]
    grind [BlockTriangular]
  -- The left side is now a mean over the two diagonal blocks and the lower left block, which
  -- parametrise `parabolic b`.
  let blocks : parabolic (R := k) b ≃ parabolic (R := k) b' ×
      GL {i // b i = m} k × (({i // b i = m} → k) →ₗ[k] {i // ¬b i = m} → k) :=
    { toFun g := (⟨(h_unit g).2.unit, g.2.submatrix⟩, (h_unit g).1.unit, (M g).toBlocks₂₁.toLin')
      invFun t := ⟨(h_unit_inv t).unit, blockTriangular_reindex_iff.2 (h_tri_inv t)⟩
      left_inv := by aesop_cat
      right_inv := by aesop_cat }
  apply finMean_equiv blocks
  simp_intro g [blocks, mul_left_comm, ← mul_assoc, h_notMem]
  symm
  congr!
  · -- The blocks of the levels in `s` agree up to a bijection of their index sets.
    exact (simClassOf_submatrix (subtypeSubtypeEquivSubtype (by grind)) _).symm
  -- The matrix `g` is similar to the block triangular matrix of its blocks.
  rw [← simClassOf_submatrix e, ← h_blocks, simClassOf_eq_iff]
  use LinearEquiv.sumArrowLequivProdArrow _ _ k k
  simp [fromBlocks_mulVec]
  -- both sides are the pair of the two parts of `x`
  exact fun x ↦ rfl

end FiniteGL

end
