module

public import Foundations.LinearAlgebra.General.Groups.CharacterTheory
public import Representations.FiniteGL.Green.HallAlgebra

/-!
# Block averages in the Hall algebra

Block averages detect cuspidality. Mackey’s formula expresses the averages
of induction products in terms of the averages of their factors.
-/

open MatrixAlgebra

namespace FiniteGL.Hall
end FiniteGL.Hall

@[expose] public section

noncomputable section

namespace FiniteGL.Hall

/-!
## Block averages, cuspidality and inner products

* `FiniteGL.Hall.rankInner`, `FiniteGL.Hall.skew`: the inner product in rank `n`, and the inner product of `F`
  with the block average of `H` in the second class.
* `FiniteGL.Hall.brauerLift`, `FiniteGL.Hall.mulMoebius`, `FiniteGL.Hall.greenCuspidal`: the sum `β_η` of `η` over
  the eigenvalues, and the function `(β_η · μ) * constOne`, where μ = `FiniteGL.Hall.moebius` is the
  inverse of `FiniteGL.Hall.constOne`.
-/

section CoproductDefs

open Module ComplexConjugate Ring

variable {k : Type*} [Field k] [Finite k] (n : ℕ) (F H : Hall k)

/-- For F on similarity classes, the function of two classes a, b averaging F over block upper
triangular endomorphisms with diagonal blocks a, b and arbitrary off-diagonal block. -/
def blockAverage : SimClass k → Hall k :=
  fun a b ↦ finMean fun x ↦ F (simClassOf (blockTriangularEnd a.out.2 b.out.2 x))

/-- The inverse μ of the constant function `FiniteGL.Hall.constOne` for the induction product. -/
abbrev moebius : Hall k := constOne⁻¹ʳ

/-- The pointwise product F·μ, where μ is the inverse, for the parabolic-induction product, of
the constant class function 1. -/
abbrev mulMoebius : Hall k := fun c ↦ F c * moebius c

/-- F is cuspidal: its average over block triangular endomorphisms with diagonal blocks a, b
vanishes whenever both a and b have nonzero dimension. -/
def IsCuspidal : Prop := ∀ a b : SimClass k, a.dim ≠ 0 → b.dim ≠ 0 → F.blockAverage a b = 0

/-- For n and complex functions F, H on similarity classes, the average over GL_n(k) of the
conjugate of F times H. -/
def rankInner : ℂ :=
  finMean fun g : (End k (Fin n → k))ˣ ↦ conj (F (simClassOf g.1)) * H (simClassOf g.1)

/-- The function sending a class a to the average over b in GL_n(k) of conj F(b) times the block
average `FiniteGL.Hall.blockAverage` of H at (a, b). -/
def skew : Hall k := fun a ↦ rankInner n F (H.blockAverage a)

variable (k) {K : Type*} [Field K] [Algebra k K] (η : K → ℂ)

/-- The class function β_η sending an endomorphism to the sum of η over the roots in K of its
characteristic polynomial, counted with multiplicity. -/
@[simp]
def brauerLift : Hall k := fun c ↦ ((c.charpoly.aroots K).map η).sum

/-- The class function C_η = (β_η·μ) ∗ 𝟙: the pointwise product of the eigenvalue sum β_η with
the inverse μ of 𝟙, multiplied in the induction product by the constant function 𝟙. -/
def greenCuspidal : Hall k := (brauerLift k η).mulMoebius * constOne

end CoproductDefs

/-! ## Mackey's formula for block averages -/

section MackeyFormula

open Module Submodule.Quotient Free LinearMap Fintype QuotientAddGroup

variable {k V W : Type*} [Field k] [Finite k] [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module.Finite k W]
  (F H : Hall k) (a : End k V) (b : End k W)

/-- The block average of `F` at the classes of `a` and `b` is the average of `F` over the block maps
`FiniteGL.blockTriangularEnd a b x`, the map `(w, v) ↦ (b w, x w + a v)` of `W × V` for `x : W →ₗ[k] V`,
for these representatives `a`, `b` rather than the chosen ones. -/
lemma blockAverage_simClassOf :
    F.blockAverage (simClassOf a) (simClassOf b) =
      finMean fun x : W →ₗ[k] V ↦ F (simClassOf (blockTriangularEnd a b x)) := by
  -- `blockAverage` is defined with the chosen representatives of the two classes; the isomorphisms
  -- `e` and `f` carry them to `a` and `b`, and `f × e` conjugates the block maps.
  obtain ⟨e, he⟩ : ∃ e : (Fin (simClassOf a).out.1 → k) ≃ₗ[k] V,
      ∀ x, e ((simClassOf a).out.2 x) = a (e x) := exists_equiv_simClassOf_out a
  obtain ⟨f, hf⟩ : ∃ f : (Fin (simClassOf b).out.1 → k) ≃ₗ[k] W,
      ∀ x, f ((simClassOf b).out.2 x) = b (f x) := exists_equiv_simClassOf_out b
  refine finMean_equiv (f.arrowCongr e).symm.toEquiv fun x ↦ congrArg F ?_
  exact simClassOf_eq_of_equiv (f.prodCongr e) (by simp [he, hf])

omit [Finite k] [Module.Finite k V] [Module.Finite k W] in
/-- Any maps `B → A` and `W ⧸ B → V ⧸ A` are induced by one map `W → V` that takes `B` into `A`. -/
lemma exists_restrict_eq_and_mapQ_eq {A : Submodule k V} {B : Submodule k W} (α : B →ₗ[k] A)
    (β : W ⧸ B →ₗ[k] V ⧸ A) :
    ∃ (y : W →ₗ[k] V) (hy : ∀ w ∈ B, y w ∈ A), y.restrict hy = α ∧ B.mapQ A y hy = β := by
  -- Extend `α` to `c : W → A`, lift `β` to `r : W ⧸ B → V`, and add.
  obtain ⟨c, rfl⟩ : ∃ g : W →ₗ[k] A, g ∘ₗ B.subtype = α := α.exists_extend
  obtain ⟨r, rfl⟩ := projective_lifting_property _ β A.mkQ_surjective
  refine ⟨A.subtype ∘ₗ c + r ∘ₗ B.mkQ, fun w hw ↦ by simp [(mk_eq_zero _).mpr hw], ?_, ?_⟩
  all_goals
    ext w
    simp [(mk_eq_zero _).mpr]

/-- The right side of Mackey's formula written out: a sum over the pairs `P = (A, B)` of stable
subspaces of `a` and `b` of the mean, over the maps `B → A` and `W ⧸ B → V ⧸ A`, of `F` at the block
map `blockTriangularEnd` on `B × A` of the restrictions of `a`, `b`, times `H` at the
block map on the quotients of the induced maps. -/
private lemma sum_blockAverage_mul_blockAverage_eq :
    ∑ A : a.invtSubmodule,
        (F.blockAverage (simClassOf
          (a.restrict (a.mem_invtSubmodule_iff_forall_mem_of_mem.mp A.property))) *
          H.blockAverage (simClassOf (A.val.mapQ A.val a (a.mem_invtSubmodule.mp A.property))))
            (simClassOf b) =
      ∑ P : a.invtSubmodule × b.invtSubmodule,
        (∑ z : (P.2.1 →ₗ[k] P.1.1) × (W ⧸ P.2.1 →ₗ[k] V ⧸ P.1.1),
          F (simClassOf (blockTriangularEnd
            (a.restrict (a.mem_invtSubmodule_iff_forall_mem_of_mem.mp P.1.property))
            (b.restrict (b.mem_invtSubmodule_iff_forall_mem_of_mem.mp P.2.property)) z.1)) *
            H (simClassOf (blockTriangularEnd
              (P.1.val.mapQ P.1.val a (a.mem_invtSubmodule.mp P.1.property))
              (P.2.val.mapQ P.2.val b (b.mem_invtSubmodule.mp P.2.property)) z.2))) /
          ((Fintype.card (P.2.1 →ₗ[k] P.1.1) * Fintype.card (W ⧸ P.2.1 →ₗ[k] V ⧸ P.1.1) : ℕ) :
            ℂ) := by
  -- Expand the Hall product and the two block averages, and multiply the two means.
  simp [mul_simClassOf, blockAverage_simClassOf, finMean_eq, finsum_eq_sum_of_fintype,
    div_mul_div_comm, ← Nat.cast_mul, sum_mul_sum, ← sum_prod_type']

/-- Mackey formula for the block averaging map δ = `FiniteGL.Hall.blockAverage`, where δF(x, y) averages
`F` over block upper triangular endomorphisms with diagonal blocks x, y and arbitrary off-diagonal
block. The claim is that δ(F * H) at the classes of `a` and `b` equals a sum over the `a`-stable
subspaces `A`. Each term is the Hall product of the block averages of `F` at the restriction
of `a` to `A` and of `H` at the induced endomorphism of `V ⧸ A`. The product is taken in the
second variable and evaluated at the class of `b`. -/
lemma blockAverage_mul :
    (F * H).blockAverage (simClassOf a) (simClassOf b) =
      ∑ A : a.invtSubmodule,
        (F.blockAverage (simClassOf
          (a.restrict (a.mem_invtSubmodule_iff_forall_mem_of_mem.mp A.property))) *
          H.blockAverage (simClassOf (A.val.mapQ A.val a (a.mem_invtSubmodule.mp A.property))))
            (simClassOf b) := by
  classical
  -- The left side sums over pairs `(x, U)` with `U` stable under `blockTriangularEnd a b x`. Such a
  -- `U` is the preimage of a product `B × A` of stable subspaces under a shear
  -- `(w, v) ↦ (w, v + s w)`. Here `s` is unique modulo the space `S (A, B)` of maps taking `B` into
  -- `A`, which contains `y = x - (a s - s b)`. So `φ` parametrises the pairs by `(A, B)`, `y` and
  -- the class of `s`.
  let S (P : a.invtSubmodule × b.invtSubmodule) : Submodule k (W →ₗ[k] V) :=
    P.snd.val.compatibleMaps P.fst.val
  let φ : (Σ P : a.invtSubmodule × b.invtSubmodule, S P × ((W →ₗ[k] V) ⧸ S P)) →
      Σ x : W →ₗ[k] V, Module.End.invtSubmodule (blockTriangularEnd a b x)
    | ⟨⟨A, B⟩, y, s⟩ => ⟨a ∘ₗ s.out - s.out ∘ₗ b + y,
      invtSubmoduleComap (LinearEquiv.skewProd 1 1 s.out).1 (g' := blockTriangularEnd a b y) (by simp; grind)
        ⟨B.val.prod A.val, by
          intro z hz
          obtain ⟨hw, hv⟩ := Submodule.mem_prod.mp hz
          have hw' := b.mem_invtSubmodule_iff_forall_mem_of_mem.mp B.property z.1 hw
          have hv' := a.mem_invtSubmodule_iff_forall_mem_of_mem.mp A.property z.2 hv
          exact Submodule.mem_prod.mpr ⟨by simpa using hw', by
            simpa using A.val.add_mem (y.property hw) hv'⟩⟩⟩
  have mem_φ (P : a.invtSubmodule × b.invtSubmodule) (y : S P) (s : (W →ₗ[k] V) ⧸ S P) (w : W)
      (v : V) : (w, v) ∈ (φ ⟨P, y, s⟩).snd.val ↔ w ∈ P.snd.val ∧ v + s.out w ∈ P.fst.val := by
    simp [φ, invtSubmoduleComap]
  have φ_inj : φ.Injective := by
    rintro ⟨⟨A, B⟩, y, s⟩ ⟨⟨A', B'⟩, y', s'⟩ h
    obtain ⟨hx, hU⟩ := Sigma.subtype_ext_iff.1 h
    have mem_iff (w : W) (v : V) :
        w ∈ B.1 ∧ v + s.out w ∈ A.1 ↔ w ∈ B'.1 ∧ v + s'.out w ∈ A'.1 := by
      rw [← mem_φ (A, B) y, ← mem_φ (A', B') y', hU]
    have hA (v : V) : v ∈ A.1 ↔ v ∈ A'.1 := by simpa using mem_iff 0 v
    obtain rfl : A = A' := Subtype.ext (SetLike.ext hA)
    -- at `v = -s w` the left side holds for `w ∈ B`, and at `v = -s' w` the right side for `w ∈ B'`
    have h_left (w : W) (hw : w ∈ B.1) : w ∈ B'.1 ∧ -s.out w + s'.out w ∈ A.1 := by
      have h_mem : w ∈ B.1 ∧ -s.out w + s.out w ∈ A.1 := ⟨hw, by simp⟩
      exact (mem_iff w (-s.out w)).1 h_mem
    have h_right (w : W) (hw : w ∈ B'.1) : w ∈ B.1 := by
      have h_mem : w ∈ B'.1 ∧ -s'.out w + s'.out w ∈ A.1 := ⟨hw, by simp⟩
      exact ((mem_iff w (-s'.out w)).2 h_mem).1
    obtain rfl : B = B' :=
      Subtype.ext (SetLike.ext fun w ↦ ⟨fun hw ↦ (h_left w hw).left, h_right w⟩)
    -- `-s w + s' w ∈ A` for `w ∈ B`: the two classes agree
    obtain rfl : s = s' := s.out_equiv_out.1 (leftRel_apply.2 fun w hw ↦ (h_left w hw).right)
    simpa [φ] using hx
  have φ_surj : φ.Surjective := by
    rintro ⟨x, U⟩
    -- `A` is the preimage of `U` under `inr` and `B` the first projection of `U`; the map `t`
    -- into `U` extends a section of `U → B`, and `s` is the class of minus its second component.
    let A : a.invtSubmodule := invtSubmoduleComap (inr ..) (by simp) U
    let B : b.invtSubmodule := ⟨U.1.map (fst ..), fun _ ⟨z, hz, h_fst⟩ ↦
      ⟨blockTriangularEnd a b x z, U.property hz, by simp [← h_fst]⟩⟩
    obtain ⟨r, hr⟩ := projective_lifting_property _ .id ((fst ..).submoduleMap_surjective U.1)
    obtain ⟨t, rfl⟩ := r.exists_extend
    have t_fst (w : W) (hw : w ∈ B.1) : (t w).val.fst = w := congr($hr ⟨w, hw⟩)
    let s := (S (A, B)).mkQ (-snd .. ∘ₗ U.1.subtype ∘ₗ t)
    -- For `w ∈ B` the vector `(w, -s.out w)` is `t w` plus an element of `0 × A`.
    have graph_mem (w : W) (hw : w ∈ B.1) : (w, -s.out w) ∈ U.1 := by
      simpa [Prod.add_def, t_fst w hw] using add_mem (t w).2 (QuotientAddGroup.eq.1 s.out_eq hw)
    have mem_U (w : W) (v : V) : w ∈ B.1 ∧ v + s.out w ∈ A.1 ↔ (w, v) ∈ U.1 := by
      refine (and_congr_right fun hw ↦ ?_).trans (and_iff_right_of_imp fun h ↦ ⟨_, h, rfl⟩)
      -- membership in `A` is membership of `(0, v)` in `U`
      have h_A_mem : v + s.out w ∈ A.1 ↔ ((0 : W), v + s.out w) ∈ U.1 := Iff.rfl
      rw [h_A_mem]
      simpa using U.1.sub_mem_iff_left (x := (w, v)) (graph_mem w hw)
    have hy : x - (a ∘ₗ s.out - s.out ∘ₗ b) ∈ S (A, B) := fun w hw ↦ by
      simpa [sub_add, ← sub_eq_add_neg] using ((mem_U _ _).mpr (U.property (graph_mem w hw))).right
    -- `(A, B)`, `y` and `s` give back the map `x`, and by `mem_U` the subspace `U`.
    let y : S (A, B) := ⟨x - (a ∘ₗ s.out - s.out ∘ₗ b), hy⟩
    refine ⟨⟨(A, B), y, s⟩, Sigma.subtype_ext ?_ ?_⟩
    · exact add_sub_cancel ..
    · exact SetLike.ext fun ⟨w, v⟩ ↦ (mem_φ (A, B) y s w v).trans (mem_U w v)
  have φ_bij : φ.Bijective := ⟨φ_inj, φ_surj⟩
  -- The left side is the sum over the pairs `(x, U)`, reindexed by `φ`, divided by `#(W → V)`.
  have h_lhs : (F * H).blockAverage (simClassOf a) (simClassOf b) =
      (∑ i, let d : End k (W × V) := blockTriangularEnd a b (φ i).1
            let U := (φ i).2
            F (simClassOf (d.restrict (d.mem_invtSubmodule_iff_forall_mem_of_mem.mp U.property))) *
              H (simClassOf (U.val.mapQ U.val d (d.mem_invtSubmodule.mp U.property)))) /
        (Fintype.card (W →ₗ[k] V) : ℂ) := by
    simp [mul_simClassOf, blockAverage_simClassOf, finMean_eq, finsum_eq_sum_of_fintype,
      ← sum_sigma', ← φ_bij.sum_comp]
  -- The right side is a sum over the pairs `(A, B)`; compare the terms of one pair.
  rw [h_lhs, sum_blockAverage_mul_blockAverage_eq, sum_sigma, Finset.sum_div]
  congr with ⟨⟨A, hA⟩, ⟨B, hB⟩⟩
  -- The number of all `x` is that of the `y` times that of the classes `s`.
  have h_card : Fintype.card (W →ₗ[k] V) =
      Fintype.card (B.compatibleMaps A) * Fintype.card ((W →ₗ[k] V) ⧸ B.compatibleMaps A) := by
    simpa using (B.compatibleMaps A).card_eq_card_quotient_mul_card
  simp_rw [S, h_card, ← card_prod, ← finMean_eq]
  -- So both sides are averages. The term at `(y, s)` depends only on the maps `B → A` and
  -- `W ⧸ B → V ⧸ A` that `y` induces, and every pair of such maps occurs.
  let induced :
      B.compatibleMaps A × (_ ⧸ B.compatibleMaps A) →+ (B →ₗ[k] A) × (_ ⧸ B →ₗ[k] _ ⧸ A) :=
    -- (`clear * -` keeps `aesop` fast: the context here is large.)
    .mk' (fun (⟨y, hy⟩, _) ↦ (y.restrict fun w hw ↦ hy hw, B.mapQ A y fun w hw ↦ hy hw))
      (by clear * -; aesop)
  have induced_surj : Function.Surjective induced := fun ⟨α, β⟩ ↦
    have ⟨y, hy, hα, hβ⟩ := exists_restrict_eq_and_mapQ_eq α β
    ⟨(⟨y, hy⟩, 0), Prod.ext hα hβ⟩
  refine (congrArg finMean (funext fun _ ↦ ?_)).trans (finMean_comp_surjective _ induced_surj _)
  -- The shear is bijective, so it identifies the maps on `U` and on the quotient by `U` with those
  -- for `B × A`; these are block maps on `B × A` and on the product of the quotients.
  rw [simClassOf_endOnSub_comap, simClassOf_endOnQuot_comap,
      simClassOf_endOnSub (B.subtype.prodMap A.subtype),
      simClassOf_endOnQuot (B.mkQ.prodMap A.mkQ)] <;>
    simp [induced, Submodule.mapQ, ← ker_eq_bot, ← range_eq_top]

/-- If the class `o` has dimension `0`, the block average of `F` at `(o, a)` and at `(a, o)` is
`F a`. -/
lemma blockAverage_of_dim_eq_zero {o : SimClass k} (h_dim : o.dim = 0) (a : SimClass k) :
    F.blockAverage o a = F a ∧ F.blockAverage a o = F a := by
  -- With one block of dimension zero, each block map is similar to the other diagonal block.
  have h_empty : IsEmpty (Fin o.out.1) := (Fin.cast h_dim).isEmpty
  have h_left (x : (Fin a.out.1 → k) →ₗ[k] Fin o.out.1 → k) :
      simClassOf (blockTriangularEnd o.out.2 a.out.2 x) = simClassOf a.out.2 :=
    simClassOf_eq_of_equiv .prodUnique (by simp)
  have h_right (x : (Fin o.out.1 → k) →ₗ[k] Fin a.out.1 → k) :
      simClassOf (blockTriangularEnd a.out.2 o.out.2 x) = simClassOf a.out.2 :=
    simClassOf_eq_of_equiv .uniqueProd (by simp [Subsingleton.elim x 0])
  simp [blockAverage, h_left, h_right]

omit [Finite k] in
/-- For an `a`-stable subspace `U`, the characteristic polynomial of `a` is the product of those of
its restriction to `U` and of the induced map on `V ⧸ U`. -/
lemma charpoly_endOnSub_mul_endOnQuot (U : a.invtSubmodule) :
    (a.restrict (a.mem_invtSubmodule_iff_forall_mem_of_mem.mp U.property)).charpoly *
      (U.val.mapQ U.val a (a.mem_invtSubmodule.mp U.property)).charpoly = a.charpoly := by
  -- In a basis of `V` made of a basis of `U` and lifts of a basis of `V ⧸ U`, the matrix of `a`
  -- is block upper triangular, with the restriction and quotient matrices on the diagonal.
  let bU := chooseBasis k U.1
  let bQ := chooseBasis k (V ⧸ U.1)
  let M := toMatrix (bU.sumQuot bQ) (bU.sumQuot bQ) a
  have h_block :
      M = .fromBlocks
        (toMatrix bU bU (a.restrict (a.mem_invtSubmodule_iff_forall_mem_of_mem.mp U.property)))
        M.toBlocks₁₂ 0 (toMatrix bQ bQ (U.val.mapQ U.val a (a.mem_invtSubmodule.mp U.property))) := by
    -- For the lower right block, `bQ j` is the class of the lifted basis vector. (Without
    -- `-Basis.sumQuot_inr` the reversed rewrite loops.)
    have h_stable : ∀ x ∈ U.val, a x ∈ U.val :=
      a.mem_invtSubmodule_iff_forall_mem_of_mem.mp U.property
    ext (i | i) (j | j) <;>
      simp [M, h_stable, LinearMap.restrict, (mk_eq_zero _).2, Matrix.toBlocks₁₂, Submodule.mapQ,
        ← Basis.sumQuot_inr bU bQ, -Basis.sumQuot_inr, toMatrix_apply]
    rfl
  have h_charpoly : a.charpoly = M.charpoly := (charpoly_toMatrix a _).symm
  rw [h_charpoly, h_block, Matrix.charpoly_fromBlocks_zero₂₁, charpoly_toMatrix, charpoly_toMatrix]

end MackeyFormula

end FiniteGL.Hall

end
