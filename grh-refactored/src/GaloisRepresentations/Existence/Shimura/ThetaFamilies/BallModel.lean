module

public import GaloisRepresentations.Existence.Shimura.ThetaModuli.PELThetaTori
public import GaloisRepresentations.Existence.Shimura.MarkedOrbits.MarkedPairs
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.PELPeriodData
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.TorsionLattices
public import GaloisRepresentations.Existence.Shimura.ThetaFamilies.PeriodSignatures
public import GaloisRepresentations.Existence.Shimura.ThetaFamilies.AnalyticThetaFamilies
public import GaloisRepresentations.Existence.Shimura.ThetaFamilies.PositiveBallPeriods

/-!
# Ball coordinates and local terms for Hecke translates

Put moduli points and Hecke translates into ball coordinates and compute the corresponding local terms.

## Relation to the literature

Source: variant of known. G. Shimura, *On analytic families of polarized abelian varieties and automorphic functions* (1963). The period families here are described in a ball chart.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

section BallModel

open Topology Matrix Polynomial ComplexOrder Complex LinearMap Real Fintype Finset

namespace Existence.Variety
open AutomorphicForm.Variety ClassField.Variety FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety UnitaryGroups.Variety

variable {E : Type} {n : Type} [Field E] [Ψ : CMBase E] [Fintype.{0} n]
  {D : PEL E} (e : (n → ℂ) ≃L[ℂ] ℂ × BallBase n) {H : Matrix n n ℂ}

open scoped Classical in
/-- An endomorphism Y of K × Kⁿ that preserves both factors and acts by ν on the first is ν ⊕ N, and
the characteristic roots of N are those of Y with one copy of ν removed. -/
lemma exists_charpoly_roots_eq_erase [DecidableEq n]
    {K : Type*} [Field K] (ν : K) (Y : Module.End K (K × (n → K)))
    (hY_first : Y (1, 0) = (ν, 0)) (hY_second : ∀ w : n → K, (Y (0, w)).1 = 0) :
    ∃ N : Matrix n n K,
      (∀ x : K × (n → K), Y x = (ν * x.fst, N *ᵥ x.snd)) ∧
        N.charpoly.roots = Y.charpoly.roots.erase ν := by
  let N : Matrix n n K := (snd K K (n → K) ∘ₗ Y ∘ₗ inr K K (n → K)).toMatrix'
  -- The first block `ν` is written `0 - -ν • 1` so that `charpoly_sub_smul` gives its
  -- characteristic polynomial `X - C ν`.
  have Y_eq : Y = .prodMap (0 - -ν • 1) N.toLin' := by
    ext <;> simp [N, hY_first, hY_second, Prod.mk_zero_zero]
  have charpoly_eq : Y.charpoly = (X - C ν) * N.charpoly := by
    rw [Y_eq, charpoly_prodMap, charpoly_sub_smul]
    simp [sub_eq_add_neg]
  refine ⟨N, fun x ↦ by simp [Y_eq], ?_⟩
  simp [charpoly_eq, roots_mul (mul_ne_zero (X_sub_C_ne_zero ν) N.charpoly_monic.ne_zero)]

/-- The point of an analytic family f at p = (b, z): it has the frame of f, the reflection of the
member b, and the vectors Q_b⁻¹(z_i) + P_i, where Q_b is the period map of the member b. -/
@[simp]
def AnalyticFamily.ballPoint {ν : ℕ} (f : AnalyticFamily D) (P : Fin ν → RealVectors E D.Index)
    (p : BallBase D.Index × (Fin ν → BallFibre E D.Index)) :
    ModuliPoint E D.Index ν :=
  ModuliPoint.mk f.frame (f.reflection p.1) ((f.torus p.1).realEquiv.symm ∘ p.2 + P)
    ⟨(f.torus p.1).formMatrix, (f.torus p.1).isSignedFrameFor⟩ (f.torus p.1).reflection

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- The Hecke translate of an analytic family by a similitude γ: it has the frame gγ, the same
domain, reflections and period maps, and the matrix β and each form B are multiplied by the positive
rational c with γᴴ(c·1)γ a unit of Ẑ, that is, by the inverse of the rational similitude factor of
γ. -/
def AnalyticFamily.heckeTranslate (f : AnalyticFamily D) (γ : GUPlus E D.Index) :
    AnalyticFamily D := by
  -- `c > 0` is the inverse of the rational multiplier of the similitude `γ`: `γᴴ (c • 1) γ` is a
  -- unit of `Ẑ`
  have h_similitude : ∃ c : ℚ, 0 < c ∧ IsFrameFor ((c : E) • 1) γ.val :=
    (mem_GUPlus_iff.1 γ.prop).left
  choose c hc hγ using h_similitude
  exact
    { domain := f.domain
      isConnected := f.isConnected
      frame := f.frame * γ
      reflection := f.reflection
      torus b :=
        let x : ThetaTori.ThetaTorus D f.frame (f.reflection b) (BallFibre E D.Index) :=
          f.torus b
        { formMatrix := (c : E) • x.formMatrix
          realEquiv := x.realEquiv
          automorphyForm := c • x.automorphyForm
          isFrameFor := x.isFrameFor.mul_iff.2 hγ
          isPeriodMap := x.isPeriodMap
          re_symm := by simp [x.re_symm]
          riemannForm_eq := by
            simp [map_rat_smul, x.riemannForm_eq, Rat.smul_def, mul_left_comm, polarisationForm,
              PEL.xi_im_pos_and_re_eq_zero, mul_sum, map_smul', smul_mulVec]
          isPosRiemann := isPosRiemann_of_re_pos (by simpa [hc, Prod.ext_iff] using f.re_pos b)
          reflection := x.reflection
          adjoint := by simpa [hc.ne', ThetaTori.PeriodMap.intAction] using x.adjoint
          exists_std_equiv := x.exists_std_equiv }
      analyticAt := f.analyticAt
      eq_zero_of_linear := f.eq_zero_of_linear
      form_const := by simp [f.form_const 0]
      re_pos := by simpa [hc, Prod.ext_iff] using f.re_pos }

/-- Let `f` be an analytic family whose frame `f.frame` has the sign condition for the matrix `β`
and some complex matrix `ℓ` (only `β` is used afterwards) (`hβ`), let `H = Φ_{v₀}(β)` be negative
definite on the vectors `y ≠ 0` with `(e (star y)).fst = 0` (`hneg`), let the domain of `f` be
`positiveBall e H` (`hU`), and let its reflection at `b` be the reflection for `H` in
`star (e.symm (1, b))` (`hℓ`). Then every moduli point `a` with frame `f.frame` is the point
`f.ballPoint 0 p` for some `p` whose first coordinate lies in the domain. -/
lemma AnalyticFamily.exists_ballPoint_eq {ν : ℕ} (f : AnalyticFamily D)
    (e : (D.Index → ℂ) ≃L[ℂ] ℂ × BallBase D.Index) {ℓ : Matrix D.Index D.Index ℂ}
    {β : Matrix D.Index D.Index E} (hβ : IsSignedFrameFor f.frame ℓ β)
    (hneg : ∀ y ≠ (0 : D.Index → ℂ), (e (star y)).fst = 0 → star y ⬝ᵥ β.map (Φ v₀) *ᵥ y < 0)
    (hU : f.domain.carrier = positiveBall e (β.map (Φ v₀)))
    (hℓ : ∀ b ∈ f.domain, f.reflection b = formReflection (β.map (Φ v₀)) (star (e.symm (1, b))))
    (a : ModuliPoint E D.Index ν) (ha : a.frame = f.frame) :
    ∃ p ∈ f.domain.carrier ×ˢ .univ, f.ballPoint 0 p = a := by
  -- The point has the same form `β`; its involution is the reflection in a positive vector `u`,
  -- and `e (star u)` scales to some `(1, b)`.
  obtain ⟨x, J, P, ⟨β', hβ'⟩, hJ⟩ := a
  cases ha
  obtain rfl : β = β' := by simpa using hβ'.conjTranspose_mul_mul_eq_smul hβ (y := 1)
                              ⟨one_pos, 1, by simp⟩
  have hdef : (β.map (Φ v₀) * J).PosDef := by simpa using hβ'.right v₀
  obtain ⟨u, hu, rfl⟩ := exists_eq_formReflection hβ.left.isHermitian_map hdef hJ
  have hu_ne_zero : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hu_ne : (e (star u)).fst ≠ 0 := mt (hneg u hu_ne_zero) hu.not_gt
  obtain ⟨b, hb⟩ : ∃ b : BallBase D.Index, (1, b) = (e (star u)).fst⁻¹ • e (star u) := by
    simp [hu_ne, Prod.ext_iff]
  have hb_ball : b ∈ positiveBall e (β.map (Φ v₀)) := by
    simpa [hb, hu_ne, inv_mul_eq_div, div_div, mul_conj, mulVec_smul] using (Complex.lt_def.1 hu).1
  have hbU : b ∈ f.domain := hU.ge hb_ball
  refine ⟨(b, (f.torus b).realEquiv ∘ P), ?_⟩
  -- Scaling `u` does not change the reflection.
  have hu_conj : starRingEnd ℂ (e (star u)).fst ≠ 0 := by simpa using hu_ne
  simp [hℓ b hbU, hbU, hb, formReflection, ext_iff_mulVec, funext_iff, field, mulVec_smul,
    smul_mulVec, vecMulVec_mulVec, ← dotProduct_mulVec]

/-- The action on the fibre (ℂ × ℂ^(n−1)) × ∏_{v ≠ v₀} ℂⁿ = `Existence.Variety.BallFibre` that matches a •
z on periods, for z in GL_n(E) with eigenvalue μ at v₀, the block `N` of its entrywise conjugate in
the ball chart and a in E: multiplication by Φ_{v₀}(a)μ, by the conjugate of Φ_{v₀}(a) times `N`,
and by Φ_v(a)Φ_v(z) at each place v ≠ v₀. -/
private def fibreEnd (μ : ℂ) (N : Matrix (Fin (card D.Index - 1)) (Fin (card D.Index - 1)) ℂ)
    (z : GL D.Index E) (a : E) : Module.End ℂ (BallFibre E D.Index) :=
  ((mulLeft ℂ (Φ v₀ a * μ)).prodMap (star (Φ v₀ a) • N).toLin').prodMap
    (piMap fun v : {v // v ≠ v₀} ↦ (Φ v.val a • z.val.map (Φ v.val)).toLin')

/-- The linear map on the coordinates (b, (z_i)_i) of points near the base point of a ball family
that an isomorphism z with eigenvalue μ and block `N` induces: (μ̄)⁻¹N on b, and
`Existence.Variety.fibreEnd` at α i on z_i. -/
private def ballEnd {ν : ℕ} (μ : ℂ)
    (N : Matrix (Fin (card D.Index - 1)) (Fin (card D.Index - 1)) ℂ) (z : GL D.Index E)
    (α : Fin ν → NumberField.RingOfIntegers E) :
    Module.End ℂ (BallBase D.Index × (Fin ν → BallFibre E D.Index)) :=
  (star μ⁻¹ • N).toLin'.prodMap (piMap fun i : Fin ν ↦ fibreEnd μ N z (α i))

/-- The map 1 − t·`ballEnd μ N z α` is block diagonal, so its determinant is the product of the
factors 1 − tλ over the eigenvalues λ of its blocks: (μ̄)⁻¹ times the roots of `N`; and for each i,
Φ_{v₀}(α i)μ, the conjugate of Φ_{v₀}(α i) times the roots of `N`, and Φ_v(α i) times the roots of
the characteristic polynomial of z at each place v ≠ v₀. -/
private lemma det_one_sub_smul_ballEnd {ν : ℕ} (μ : ℂ)
    (N : Matrix (Fin (card D.Index - 1)) (Fin (card D.Index - 1)) ℂ) (z : GL D.Index E)
    (α : Fin ν → NumberField.RingOfIntegers E) (t : ℂ) :
    LinearMap.det (1 - t • ballEnd μ N z α) =
      (N.charpoly.roots.map fun r : ℂ ↦ 1 - t * star μ⁻¹ * r).prod *
        ∏ i : Fin ν, (1 - t * (Φ v₀ (α i : E) * μ)) *
          (N.charpoly.roots.map fun r : ℂ ↦ 1 - t * star (Φ v₀ (α i : E)) * r).prod *
          ∏ v : {v // v ≠ v₀},
            ((z.val.charpoly.map (Φ v)).roots.map
              fun r : ℂ ↦ 1 - t * Φ v.val (α i : E) * r).prod := by
  have h_block : 1 - t • ballEnd μ N z α =
      .prodMap (1 - t • (star μ⁻¹ • N).toLin') (piMap fun i : Fin ν ↦
        .prodMap (.prodMap (1 - t • mulLeft ℂ (Φ v₀ (α i : E) * μ))
            (1 - t • (star (Φ v₀ (α i : E)) • N).toLin'))
          (piMap fun v : {v // v ≠ v₀} ↦
            1 - t • (Φ v.val (α i : E) • z.val.map (Φ v.val)).toLin')) := rfl
  simp [h_block, det_prodMap, det_pi, piMap, ← det_toMatrix', map_smul,
    det_one_sub_smul_eq_prod_roots, charpoly_map, prod_mul_distrib, smul_smul]

/-- Let μ be the j-th root (`AutomorphicForm.Variety.numberedRoots`) under Φ_{v₀} of the separable
characteristic polynomial P of z, let every root r of P under Φ_{v₀} have r·r̄ = μ·μ̄, and let the
roots of `N` be those of P under the conjugate of Φ_{v₀} with one copy of μ̄ removed. Then the
polynomial p = `Existence.Variety.localTerm` α P j satisfies p(t) = p(0)·det(1 − t·`ballEnd μ N z α`). -/
private lemma eval_localTerm_eq_mul_det {ν : ℕ} {z : GL D.Index E} {j : D.Index}
    {α : Fin ν → NumberField.RingOfIntegers E} {μ : ℂ}
    {N : Matrix (Fin (card D.Index - 1)) (Fin (card D.Index - 1)) ℂ}
    (hz : z.val.charpoly.Separable) (hμ : μ = numberedRoots (Φ v₀) z.val.charpoly j) (hμ_ne : μ ≠ 0)
    (hnorm : ∀ r ∈ (z.val.charpoly.map (Φ v₀)).roots, r * star r = μ * star μ)
    (hN_roots : N.charpoly.roots = (z.val.charpoly.map (star (Φ v₀))).roots.erase (star μ))
    (t : ℂ) :
    (localTerm α z.val.charpoly j).eval t =
      (localTerm α z.val.charpoly j).eval 0 * LinearMap.det (1 - t • ballEnd μ N z α) := by
  -- As `μ * star μ = r * star r`, a factor `μ * t - r` of the Lagrange polynomial is its value
  -- at `t = 0` times a factor of `det (1 - t • (star μ)⁻¹ • N)`.
  have hfactor (r : ℂ) (hr : r ∈ (z.val.charpoly.map (Φ v₀)).roots) :
      μ * t - r = -r * (1 - (star μ)⁻¹ * star r * t) := by
    grind [hnorm r hr, star_ne_zero.2 hμ_ne]
  subst hμ
  -- Split the embeddings into the `Φ v` and their conjugates, `v₀` apart, and the roots at `v₀`
  -- into `μ` and the others; the factors of `lieRoots` without `X` do not depend on `t`.
  simp [det_one_sub_smul_ballEnd, hN_roots, hfactor, hz, localTerm, lieRoots, IsLieRoot,
    Lagrange.basis, Lagrange.basisDivisor, eval_prod, ↓prod_embeddings_eq_prod_pairs,
    prod_eq_mul_prod_subtype_ne _ v₀, @Subtype.prop _ (· ≠ _), ↓roots_map_conjugate, ← map_val,
    ← map_erase, ← Multiset.map_erase _ star_injective, ← erase_val, prod_ite, filter_eq',
    filter_ne', sub_ite, ← star_def, mul_comm t, mul_assoc, prod_mul_distrib,
    -mul_eq_mul_left_iff, -neg_mul, -RCLike.star_def, roots_eq_map_numberedRoots]
  ring

/-- An analytic family f around the point o, with A p = `f.ballPoint o.markedPoint p` its point at p
with the vectors of o: A 0 = o, f meets every point with the frame of o, and an isomorphism from a
translate of o to o acts linearly on the parameters near 0, with a determinant formula for its local
term. -/
structure IsBallFamily {ν : ℕ} (o : ModuliPoint E D.Index ν) (f : AnalyticFamily D) : Prop where
  /-- The domain of the family contains the parameter `0`. -/
  zero_mem : 0 ∈ f.domain
  /-- At `0` the family passes through `o`. -/
  ballPoint_zero : f.ballPoint o.markedPoint 0 = o
  /-- Each point with the frame of `o` is the point of `f` at some p with p.1 ∈ f.domain and vectors
  0. -/
  exists_ballPoint_eq (a : ModuliPoint E D.Index ν) (ha : a.frame = o.frame) :
    ∃ p ∈ f.domain.carrier ×ˢ .univ, f.ballPoint 0 p = a
  /-- If z : o·(g, α) ≅ o at level `levelGU D.Index D.level` has separable characteristic polynomial
  and the reflection of o is `markedReflection z j`, some linear map K has z : A(q)·(g, α) ≅ A(Kq)
  for q near 0, where A(q) = `f.ballPoint o.markedPoint q`, and p(t) = p(0)·det(1 − tK) for
  p = `localTerm α z.val.charpoly j`. -/
  exists_linear_isLevelIso {g : GUPlus E D.Index} {α : Fin ν → NumberField.RingOfIntegers E}
    {z : GL D.Index E} {j : D.Index} (hz : z.val.charpoly.Separable)
    (h_refl : o.reflection = markedReflection z j)
    (h_iso : (o.act g α).IsLevelIso (levelGU D.Index D.level) z o) :
    ∃ K : Module.End ℂ (BallBase D.Index × (Fin ν → BallFibre E D.Index)),
      (∀ᶠ q in 𝓝 0, ((f.ballPoint o.markedPoint q).act g α).IsLevelIso (levelGU D.Index D.level) z
        (f.ballPoint o.markedPoint (K q))) ∧
      ∀ t : ℂ, (localTerm α z.val.charpoly j).eval t = (localTerm α z.val.charpoly j).eval 0 *
        (1 - t • K).det

/-- Every moduli point `o` (a finite adelic frame, a reflection `J` and marked vectors) has a ball
family: an analytic family of theta tori `f` whose point at parameter 0, with the marked vectors of
`o`, is `o`. The family passes through every moduli point having the same frame as `o`, and an
isomorphism from a translate of `o` to `o` acts linearly on its parameters near 0
(`Existence.Variety.IsBallFamily`). -/
theorem exists_isBallFamily {ν : ℕ} (o : ModuliPoint E D.Index ν) :
    ∃ f : AnalyticFamily D, IsBallFamily o f := by
  -- Let `β` be the form of the frame of `o`; the involution `o.reflection` is the reflection in a
  -- positive vector `u₀`. Positive lines form a ball, which carries the family of
  -- `exists_analyticFamily_positiveBall`. An automorphism `z` preserves the line of `u₀`, so it
  -- acts linearly on the coordinates of the ball and on the periods.
  obtain ⟨x₀, J₀, P₀, ⟨β, hsig⟩, hJ₀⟩ := o
  have hH : (β.map (Φ v₀)).IsHermitian := hsig.left.isHermitian_map
  have hdef : (β.map (Φ v₀) * J₀).PosDef := by simpa using hsig.right v₀
  obtain ⟨u₀, hu₀, rfl⟩ := exists_eq_formReflection hH hdef hJ₀
  obtain ⟨e, hstar, he, he₀⟩ := exists_ball_chart hH rfl hu₀
  have h0 : 0 ∈ positiveBall e (β.map (Φ v₀)) := by simpa [he₀] using (Complex.lt_def.1 hu₀).1
  -- The form is negative definite on the orthogonal complement of `u₀`, where `J₀ = -1`.
  have hneg (y : D.Index → ℂ) (hy : y ≠ 0) (hy_first : (e (star y)).fst = 0) :
      star y ⬝ᵥ β.map (Φ v₀) *ᵥ y < 0 := by
    simpa [← he (star y), hy_first, sub_mulVec, mulVec_smul, smul_mulVec, ← mulVec_mulVec,
      vecMulVec_mulVec, mulVec_sub] using hdef.dotProduct_mulVec_pos (x := y) hy
  obtain ⟨f, hU, rfl, hf⟩ :=
    exists_analyticFamily_positiveBall e (hstar.isPathConnected h0).isConnected hneg hsig rfl
  replace h0 : 0 ∈ f.domain := hU.ge h0
  refine ⟨f, h0, by simp [hf _ h0, he₀],
    f.exists_ballPoint_eq e hsig hneg hU fun b hb ↦ (hf b hb).left,
    fun {g α z j} hz h_refl h_iso ↦ ?_⟩
  -- The automorphism `z` is a similitude of `β`, `zᴴ β z = c • β` (`hsim`), and all its
  -- eigenvalues at all places have square norm `c` (`hnorm`).
  obtain ⟨c, hc⟩ := div_mem g.property.left h_iso.mem_level.left
  have h_frame : IsScalarFrame (f.frame⁻¹ * toFinGL z * f.frame)⁻¹ c := by
    simpa [← mul_assoc, ModuliPoint.act] using hc
  obtain ⟨hsim, hnorm⟩ := hsig.similitude_and_root_norm h_frame h_iso.reflection_eq
  -- `u₀` is an eigenvector of `z` at `v₀`, for the root `μ` with index `j`.
  obtain ⟨i, heig, hi⟩ := (isReflection_markedReflection_and_exists_eq_iff hz).2 _ hJ₀
    h_iso.reflection_eq
  obtain rfl : j = i := ((hi j).1 h_refl).symm
  set μ : ℂ := numberedRoots (Ψ.Φ v₀) z.val.charpoly j
  have hμ : z.val.map (Φ v₀) *ᵥ u₀ = μ • u₀ := by
    simpa [hu₀.ne', smul_comm μ, mulVec_smul, smul_mulVec, -vecMulVec_smul, ← mulVec_mulVec,
      vecMulVec_mulVec, ← dotProduct_mulVec] using
      congrArg (fun M : Matrix D.Index D.Index ℂ ↦ M *ᵥ u₀) heig
  have hμ_norm : μ * star μ = c := hnorm v₀ μ (by simp [μ, roots_eq_map_numberedRoots hz])
  have hc_ne : (c : ℂ) ≠ 0 := by aesop
  have hμ_ne : μ ≠ 0 := left_ne_zero_of_mul (hμ_norm.trans_ne hc_ne)
  have hform (x w : D.Index → ℂ) :
      x ᵥ* (z.val.map (Φ v₀))ᴴ ⬝ᵥ β.map (Φ v₀) *ᵥ z.val.map (Φ v₀) *ᵥ w =
        c * x ⬝ᵥ β.map (Φ v₀) *ᵥ w := by
    simpa [↓map_conjTranspose_mul_mul, dotProduct_mulVec _ _ᴴ, smul_mulVec, ← mulVec_mulVec,
      map_smul'] using congrArg (fun M : Matrix D.Index D.Index E ↦ x ⬝ᵥ M.map (Φ v₀) *ᵥ w) hsim
  -- In the chart `e` the complex conjugate of `z` preserves both factors (the second by `hform`),
  -- so it is `star μ ⊕ N`; the eigenvalues of `N` are the conjugates of the other roots.
  have h_first : e.conj (z.val.map (Φ v₀))ᴴᵀ.toLin' (1, 0) = (star μ, 0) := by
    simp [hμ, he₀, ← star_mulVec, ← e.symm_apply_eq.1 he₀, mulVec_transpose]
  have h_second (w : BallBase D.Index) : (e.conj (z.val.map (Φ v₀))ᴴᵀ.toLin' (0, w)).fst = 0 := by
    simpa [hμ, ← he (_ ᵥ* _), ← he (e.symm _), hu₀.ne', hμ_ne, mulVec_smul, mulVec_transpose] using
      hform (e.symm (0, w)) u₀
  obtain ⟨N, hN, hN_roots⟩ := exists_charpoly_roots_eq_erase (star μ) _ h_first h_second
  -- `erw`: `ᴴᵀ` is the entrywise conjugate only after unfolding, which `rw` does not do.
  have h_roots : N.charpoly.roots = (z.val.charpoly.map (star (Φ v₀))).roots.erase (star μ) := by
    erw [hN_roots, e.charpoly_conj, charpoly_toLin', z.val.charpoly_map (star _)]
  -- `fibreEnd μ N z a` is the action of `a • z` on periods; `ballEnd μ N z α` moves the base
  -- point by `(star μ)⁻¹ • N`.
  refine ⟨ballEnd μ N z α, ?_, eval_localTerm_eq_mul_det hz rfl hμ_ne
    (fun r hr ↦ (hnorm v₀ r hr).trans hμ_norm.symm) h_roots⟩
  have hnear : ∀ᶠ p in 𝓝 0, (ballEnd μ N z α p).fst ∈ f.domain ∧ p.fst ∈ f.domain :=
    ((f.domain.isOpen.prod f.domain.isOpen).preimage (f := fun p ↦ ((ballEnd μ N z α p).fst, p.fst))
      (by fun_prop)).mem_nhds (by simpa)
  filter_upwards [hnear] with p ⟨hKp, hp⟩
  -- The periods intertwine `a • z` and `fibreEnd μ N z a`: in the first coordinate this is
  -- `hform`.
  have h_Q_smul (a : E) (w : RealVectors E D.Index) :
      (f.torus (ballEnd μ N z α p).fst).realEquiv (cmEmbedding a • z.val.map cmEmbedding *ᵥ w) =
        fibreEnd μ N z a ((f.torus p.fst).realEquiv w) := by
    have hconj (y : D.Index → ℂ) :
        y ᵥ* (z.val.map (Φ v₀))ᴴ = e.symm (star μ * (e y).fst, N *ᵥ (e y).snd) := by
      simpa [← e.eq_symm_apply, mulVec_transpose] using hN (e y)
    simp [hf _ hp, hf _ hKp, ballPeriod, mulVec_smul, -smul_eq_mul, ← Pi.smul_def, smul_smul,
      Prod.ext_iff, -mulVec_mulVec]
    simpa [fibreEnd, ballEnd, star_mulVec, hconj, funext_iff, hμ_ne, ← hμ_norm, field,
      mulVec_smul, mulVec_sub] using Or.inl (hform (star μ⁻¹ • e.symm (1, p.fst)) _)
  -- `IsPeriodMap.ratConj_eq`: a complex linear map of periods induced by `z` makes `z` conjugate
  -- the reflections
  refine ⟨h_iso.mem_level, (f.torus _).isPeriodMap.ratConj_eq (f.torus _).isPeriodMap
    (fibreEnd μ N z 1) (by simp [← h_Q_smul]), ?_⟩
  simpa [ballEnd, (f.torus _).realEquiv.eq_symm_apply.2 (h_Q_smul ..), mulVec_smul, mulVec_add,
    ModuliPoint.act] using h_iso.sub_mem_lattice

end Existence.Variety

end BallModel

end
