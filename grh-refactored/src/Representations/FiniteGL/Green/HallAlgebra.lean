module

public import Foundations.LinearAlgebra.General.Topology

/-!
# The Hall algebra of finite general linear groups

Similarity classes and invariant subspaces define the induction product.
The product is commutative, and the constant class function is invertible.
-/

open MatrixAlgebra

namespace FiniteGL.Hall
end FiniteGL.Hall

@[expose] public section

noncomputable section

namespace FiniteGL

/-!
## Similarity classes of matrices and the induction product

* `FiniteGL.SimClass k`: similarity classes of square matrices of any size, invertible or not.
  `FiniteGL.simClassOf g` is the class of an endomorphism `g`, and `FiniteGL.SimClass.dim` and
  `FiniteGL.SimClass.charpoly` give its size and characteristic polynomial. The size does not depend on
  the representative (`FiniteGL.SimClass.dim_mk`).
-/

section HallDefs

open Module Quot

variable (k : Type*) [Field k]

/-- Similarity classes of square matrices over k of all sizes: pairs (n, endomorphism of kⁿ)
modulo intertwining by linear isomorphisms. -/
def SimClass : Type _ :=
  Quot fun a b : Σ n : ℕ, End k (Fin n → k) ↦
    ∃ e : (Fin a.fst → k) ≃ₗ[k] Fin b.fst → k, e.conj a.2 = b.2

/-- The complex-valued functions on similarity classes of square matrices over k of all sizes; the
product is parabolic induction (sum over stable subspaces). -/
@[implicit_reducible]
def Hall : Type _ := SimClass k → ℂ
  deriving AddCommGroup, Module ℂ, TopologicalSpace, T2Space, IsTopologicalAddGroup

variable {k}
  {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V] (g : End k V) (c : SimClass k)

/-! ### The class of an endomorphism; stable subspaces -/

/-- The similarity class of an endomorphism g of a finite-dimensional k-vector space V, obtained
by choosing a basis of V. -/
def simClassOf : SimClass k := Quot.mk _ ⟨finrank k V, (finBasis k V).equivFun.conj g⟩

@[simp]
lemma simClassOf_out : simClassOf c.out.2 = c := (sound ⟨_, rfl⟩).symm.trans c.out_eq

variable {g} (n : ℕ) (F : Hall k)

/-- The dimension `n` of the space `k ^ n` on which the chosen representative of the class `c` acts.
-/
abbrev SimClass.dim : ℕ := c.out.1

/-- The class of an endomorphism of `k ^ n` has dimension `n`, whichever representative is
chosen. -/
lemma SimClass.dim_mk (a : Σ n : ℕ, End k (Fin n → k)) :
    SimClass.dim (k := k) (Quot.mk _ a) = a.1 := by
  -- The size is constant on classes (similar matrices have the same size), so it descends to a
  -- function `dimOf` on classes; both sides are values of `dimOf`.
  let dimOf : SimClass k → ℕ := Quot.lift (·.1) fun _ _ ⟨e, _⟩ ↦ eq_of_fin_equiv k e
  exact congrArg dimOf (Quot.out_eq (Quot.mk _ a : SimClass k))

/-- The function sending the similarity class of a k-linear endomorphism of k^n to its
characteristic polynomial in k[X]. -/
def SimClass.charpoly : SimClass k → Polynomial k :=
  lift (·.2.charpoly) fun _ _ ⟨_, h⟩ ↦ by simp [← h]

/-- The induction product: `(f * h) c` is the sum, over the subspaces `W` stable under the chosen
representative of `c`, of `f` at its class on `W` times `h` at its class on the quotient by `W`. -/
instance : Mul (Hall k) where
  mul f h c := ∑ᶠ W : c.out.2.invtSubmodule,
    f (simClassOf (c.out.2.restrict (c.out.2.mem_invtSubmodule_iff_forall_mem_of_mem.mp W.property))) *
      h (simClassOf (W.val.mapQ W.val c.out.2 (c.out.2.mem_invtSubmodule.mp W.property)))

/-! ### Particular class functions -/

/-- The complex-valued function on classes of endomorphisms that takes the value 1 on every class,
in every dimension. -/
@[simp]
def Hall.constOne : Hall k := fun _ ↦ 1

/-- The function on similarity classes equal to F on classes of dimension n and zero on the
others. -/
@[simp]
def Hall.rankPart : Hall k := fun c ↦ if c.dim = n then F c else 0

/-- The unit of the induction product: the function that is `1` on the classes of dimension `0`
and `0` elsewhere. -/
instance : One (Hall k) := ⟨.rankPart 0 .constOne⟩

/-- For a complex function F on similarity classes and an invertible matrix g in `GL n k`, indexed
by a finite type n, the value of F at the class of the endomorphism of `n → k` given by g. -/
def Hall.evalGL {n : Type*} [Fintype n] [DecidableEq n] (g : GL n k) :
    ℂ := F (simClassOf g.val.toLin')

/-- Evaluation on `g` reads the Hall function at the similarity class of its linear map. -/
@[simp]
lemma Hall.evalGL_apply {n : Type*} [Fintype n] [DecidableEq n] (g : GL n k) :
    F.evalGL g = F (simClassOf g.val.toLin') := rfl

end HallDefs

/-!
## The commutative ring of class functions and invertibility of the constant function

* `FiniteGL.simClassOf_eq_dualMap`: an endomorphism is similar to its transpose; this gives
  commutativity.
-/

section HallAlgebra

open Module Submodule Function Finset LinearMap LinearEquiv Polynomial BilinForm
  AEval' Quot

section

variable {k V V' : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup V'] [Module k V'] [Module.Finite k V']
  {g : End k V} {g' : End k V'} {f h : Hall k}

/-! ### Similarity classes and stable subspaces -/

/-- Two endomorphisms `g` and `g'` have the same similarity class if and only if a linear
isomorphism intertwines them. -/
lemma simClassOf_eq_iff :
    simClassOf g = simClassOf g' ↔ ∃ e : V ≃ₗ[k] V', ∀ x : V, e (g x) = g' (e x) := by
  unfold simClassOf
  generalize (finBasis k V).equivFun = b, (finBasis k V').equivFun = c
  -- Similarity is an equivalence relation, so equality of classes is similarity of the matrices.
  have h_equiv : Equivalence fun A B : Σ n, End k (Fin n → k) ↦
      ∃ e : (Fin A.fst → k) ≃ₗ[k] Fin B.fst → k, e.conj A.snd = B.snd := by
    refine ⟨fun A ↦ ⟨LinearEquiv.refl k _, rfl⟩, ?_, ?_⟩
    · rintro A B ⟨e, he⟩
      exact ⟨e.symm, by simp [← he]⟩
    · rintro A B C ⟨e, he⟩ ⟨e', he'⟩
      exact ⟨e.trans e', by simp [← he', ← he, DFunLike.ext_iff]⟩
  refine (h_equiv.quot_mk_eq_iff _ _).trans ?_
  -- Transport an intertwiner along the coordinate maps `b` and `c`, in either direction.
  constructor
  · rintro ⟨e, he⟩
    refine ⟨b ≪≫ₗ e ≪≫ₗ c.symm, fun x ↦ ?_⟩
    simpa [symm_apply_eq] using LinearMap.congr_fun he (e (b x))
  · rintro ⟨e, he⟩
    exact ⟨b.symm ≪≫ₗ e ≪≫ₗ c, by simp [DFunLike.ext_iff, he]⟩

lemma simClassOf_eq_of_equiv (e : V ≃ₗ[k] V') (he : ∀ x : V, e (g x) = g' (e x)) :
    simClassOf g = simClassOf g' :=
  simClassOf_eq_iff.mpr ⟨e, he⟩

/-- The chosen representative of the class of `g`, an endomorphism of `k^d` with `d` the dimension
of `V`, is conjugate to `g` by a linear isomorphism `e : k^d ≃ V`. -/
lemma exists_equiv_simClassOf_out (g : End k V) :
    ∃ e : (Fin (simClassOf g).dim → k) ≃ₗ[k] V, ∀ x : Fin (simClassOf g).dim → k,
      e ((simClassOf g).out.2 x) = g (e x) :=
  simClassOf_eq_iff.mp (simClassOf_out (simClassOf g))

@[simp]
lemma dim_simClassOf : (simClassOf g).dim = finrank k V :=
  SimClass.dim_mk (k := k) _

@[simp]
lemma charpoly_simClassOf : (simClassOf g).charpoly = g.charpoly :=
  charpoly_conj (finBasis k V).equivFun g

/-! ### Values of sums and products -/

/-- Two class functions are equal once they agree at the class of every endomorphism of every
`k^n`. -/
@[ext]
lemma Hall.ext (H : ∀ (n : ℕ) (g : End k (Fin n → k)), f (simClassOf g) = h (simClassOf g)) :
    f = h := by
  funext c
  rw [← simClassOf_out c]
  exact H c.out.fst c.out.snd

/-- The value of the induction product `f * h` at a class `c`, as in its definition. Let g be the
chosen representative of `c`. The value is the finite sum, over the g-stable subspaces W, of `f` at
the class of the restriction of g to W times `h` at the class of the map g induces on the quotient
by W. -/
lemma Hall.mul_apply (c : SimClass k) :
    (f * h) c =
      ∑ᶠ W : c.out.2.invtSubmodule,
        f (simClassOf (c.out.2.restrict
          (c.out.2.mem_invtSubmodule_iff_forall_mem_of_mem.mp W.property))) *
          h (simClassOf (W.val.mapQ W.val c.out.2 (c.out.2.mem_invtSubmodule.mp W.property))) :=
  rfl

/-- If `f` vanishes in dimensions below `m` and `h` in dimensions below `n`, then the induction
product `f * h` vanishes in dimensions below `m + n`. -/
lemma Hall.mul_apply_eq_zero_of_dim_lt {m n : ℕ} (hf : ∀ c : SimClass k, c.dim < m → f c = 0)
    (hh : ∀ c : SimClass k, c.dim < n → h c = 0) (c : SimClass k) (hc : c.dim < m + n) :
    (f * h) c = 0 := by
  -- The dimensions of `W` and of the quotient add up to `c.dim < m + n`, so one factor vanishes.
  rw [Hall.mul_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun W ↦ ?_
  have h_dims : finrank k ((Fin c.out.1 → k) ⧸ W.val) + finrank k W.val = c.dim := by
    rw [W.val.finrank_quotient_add_finrank, Module.finrank_fin_fun]
  rcases lt_or_ge (finrank k W.val) m with h_lt | h_ge
  · rw [hf _ (dim_simClassOf.trans_lt h_lt), zero_mul]
  · have h_quot_lt : finrank k ((Fin c.out.1 → k) ⧸ W.val) < n := by omega
    rw [hh _ (dim_simClassOf.trans_lt h_quot_lt), mul_zero]

@[simp]
lemma Hall.add_apply (c : SimClass k) : (f + h) c = f c + h c := rfl

@[simp]
lemma Hall.zero_apply (c : SimClass k) : (0 : Hall k) c = 0 := rfl

@[simp]
theorem Hall.neg_apply (c : SimClass k) : (-f) c = -f c := rfl

@[simp]
lemma Hall.smul_apply (a : ℂ) (c : SimClass k) : (a • f) c = a * f c := rfl

@[simp]
lemma Hall.one_apply (c : SimClass k) : (1 : Hall k) c = if c.dim = 0 then 1 else 0 := rfl

/-- The block triangular endomorphism `(w, v) ↦ (b w, x w + a v)` of `V' × V`. -/
abbrev blockTriangularEnd (a : End k V) (b : End k V') (x : V' →ₗ[k] V) : V' × V →ₗ[k] V' × V :=
  (b.prod x).coprod (LinearMap.prod 0 a)

/-- For finite `k`, an endomorphism of a finite-dimensional space has finitely many stable
subspaces. -/
instance [Finite k] : Fintype g.invtSubmodule :=
  have := @finite_of_finite k V
  .ofFinite _

/-- For finite k, there are finitely many linear maps between two finite-dimensional spaces. -/
instance fintypeLinearHom [Finite k] : Fintype (V →ₗ[k] V') := @.ofFinite _ (finite_of_finite k)

/-- If `p` is surjective with kernel `W` and intertwines `g` and `g'`, then `g` on `V / W` has the
class of `g'`. -/
lemma simClassOf_endOnQuot (p : V →ₗ[k] V') (hp : ∀ x : V, p (g x) = g' (p x))
    (W : g.invtSubmodule) (h_surj : Surjective p) (h_ker : (W : Submodule k V) = p.ker) :
    simClassOf (W.val.mapQ W.val g (g.mem_invtSubmodule.mp W.property)) = simClassOf g' := by
  -- `p` induces an isomorphism `e : V ⧸ W ≃ V'`, which sends the class of `v` to `p v`.
  let e : (V ⧸ W.val) ≃ₗ[k] V' :=
    quotEquivOfEq W.val p.ker h_ker ≪≫ₗ p.quotKerEquivOfSurjective h_surj
  refine simClassOf_eq_of_equiv e fun x ↦ ?_
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    change e (Submodule.Quotient.mk (g v)) = g' (e (Submodule.Quotient.mk v))
    simpa [e] using hp v

/-- If `p` is injective with image `U` and intertwines `g` and `g'`, then `g'` on `U` has the class
of `g`. -/
lemma simClassOf_endOnSub (p : V →ₗ[k] V') (hp : ∀ x : V, p (g x) = g' (p x))
    {U : g'.invtSubmodule} (h_inj : Injective p) (h_range : p.range = (U : Submodule k V')) :
    simClassOf (g'.restrict (g'.mem_invtSubmodule_iff_forall_mem_of_mem.mp U.property)) = simClassOf g := by
  -- `p` induces an isomorphism `e : V ≃ U`; on vectors, the intertwining is `hp`.
  let e : V ≃ₗ[k] U.val := ofInjective p h_inj ≪≫ₗ ofEq p.range U.val h_range
  have he (x : V) :
      e (g x) = (g'.restrict (g'.mem_invtSubmodule_iff_forall_mem_of_mem.mp U.property)) (e x) :=
    Subtype.ext (hp x)
  exact (simClassOf_eq_of_equiv e he).symm

/-- For a `k`-linear map `p` intertwining `g` and `g'`, the preimage `p⁻¹(U)` of a `g'`-stable
subspace `U`, as a `g`-stable subspace. -/
def invtSubmoduleComap (p : V →ₗ[k] V') (hp : ∀ x : V, p (g x) = g' (p x))
    (U : g'.invtSubmodule) : g.invtSubmodule :=
  ⟨U.val.comap p, g.mem_invtSubmodule_iff_forall_mem_of_mem.mpr fun x hx ↦ by
    change p (g x) ∈ U.val
    rw [hp]
    exact U.property hx⟩

/-- For injective `p` intertwining `g` and `g'` and `U` in the image of `p`, `g` on `p⁻¹(U)` has
the class of `g'` on `U`. -/
@[simp]
lemma simClassOf_endOnSub_comap (p : V →ₗ[k] V') (hp : ∀ x : V, p (g x) = g' (p x))
    (h_ker : p.ker = ⊥) (U : g'.invtSubmodule) (h_le : (U : Submodule k V') ≤ p.range) :
    simClassOf (g.restrict
      (g.mem_invtSubmodule_iff_forall_mem_of_mem.mp (invtSubmoduleComap p hp U).property)) =
        simClassOf (g'.restrict (g'.mem_invtSubmodule_iff_forall_mem_of_mem.mp U.property)) :=
  -- `p` restricts to an isomorphism `p⁻¹(U) ≃ U`; on vectors, the intertwining is `hp`.
  simClassOf_eq_of_equiv (comap_equiv_self_of_inj_of_le (ker_eq_bot.mp h_ker) h_le)
    fun x ↦ Subtype.ext (hp x)

open scoped Classical in
/-- For `p` intertwining `g` and `g'`, the sum of `F` over the `g`-stable subspaces containing
`ker p` equals the sum of `F (p⁻¹ W)` over the `g'`-stable subspaces `W` contained in the image of
`p`. -/
lemma invtSubmodule_sum_comap [Finite k] (p : V →ₗ[k] V') (hp : ∀ x : V, p (g x) = g' (p x))
    (F : g.invtSubmodule → ℂ) :
    ∑ W : g.invtSubmodule with p.ker ≤ W.val, F W =
      ∑ W : g'.invtSubmodule with W.val ≤ p.range, F (invtSubmoduleComap p hp W) := by
  -- Image and preimage under `p` are inverse bijections between the two index sets.
  have h_map_stable (W : g.invtSubmodule) : ∀ y ∈ W.val.map p, g' y ∈ W.val.map p := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨g x, W.property hx, hp x⟩
  refine sum_nbij'
    (fun W ↦ ⟨W.val.map p, g'.mem_invtSubmodule_iff_forall_mem_of_mem.mpr (h_map_stable W)⟩)
    (invtSubmoduleComap p hp) ?_ ?_ ?_ ?_ ?_
  · -- The image of `W` lies in the range of `p`.
    simp [map_le_range]
  · -- The preimage of `U` contains `ker p`.
    simp [invtSubmoduleComap, ker_le_comap]
  · -- For `W` containing `ker p`, the preimage of the image of `W` is `W`.
    simp +contextual [invtSubmoduleComap, comap_map_eq]
  · -- For `U` in the range of `p`, the image of the preimage of `U` is `U`.
    simp +contextual [invtSubmoduleComap, map_comap_eq]
  · -- The summands match.
    simp +contextual [invtSubmoduleComap, comap_map_eq]

/-- For surjective `p` intertwining `g` and `g'`, `g` on `V / p⁻¹(U)` has the class of `g'` on
`V' / U`. -/
@[simp]
lemma simClassOf_endOnQuot_comap (p : V →ₗ[k] V') (hp : ∀ x : V, p (g x) = g' (p x))
    (h_range : p.range = ⊤) (U : g'.invtSubmodule) :
    simClassOf ((invtSubmoduleComap p hp U).val.mapQ (invtSubmoduleComap p hp U).val g
      (g.mem_invtSubmodule.mp (invtSubmoduleComap p hp U).property)) =
        simClassOf (U.val.mapQ U.val g' (g'.mem_invtSubmodule.mp U.property)) := by
  -- `p` followed by the quotient map is surjective with kernel `p⁻¹(U)`, and intertwines `g` with
  -- the map induced by `g'` on `V' ⧸ U`.
  have h_comm (x : V) : (U.val.mkQ ∘ₗ p) (g x) =
      (U.val.mapQ U.val g' (g'.mem_invtSubmodule.mp U.property)) ((U.val.mkQ ∘ₗ p) x) := by
    change Submodule.Quotient.mk (p (g x)) = Submodule.Quotient.mk (g' (p x))
    rw [hp]
  have h_ker : (invtSubmoduleComap p hp U).val = (U.val.mkQ ∘ₗ p).ker := by
    simp [invtSubmoduleComap, LinearMap.ker_comp]
  exact simClassOf_endOnQuot (U.val.mkQ ∘ₗ p) h_comm _
    (U.val.mkQ_surjective.comp (LinearMap.range_eq_top.mp h_range)) h_ker

variable [Finite k]

/-- The product f * h at the class of an endomorphism g is the sum, over the g-stable subspaces
W, of f at g on W times h at g on V/W. -/
@[local simp]
lemma Hall.mul_simClassOf :
    (f * h) (simClassOf g) =
      ∑ᶠ W : g.invtSubmodule,
        f (simClassOf (g.restrict (g.mem_invtSubmodule_iff_forall_mem_of_mem.mp W.property))) *
          h (simClassOf (W.val.mapQ W.val g (g.mem_invtSubmodule.mp W.property))) := by
  -- The product is defined through the chosen representative of `simClassOf g`; an isomorphism
  -- `e` intertwining it with `g` matches the stable subspaces and their classes.
  obtain ⟨e, he⟩ := exists_equiv_simClassOf_out g
  rw [Hall.mul_apply, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  let a := (simClassOf g).out.2
  simpa [a] using
    invtSubmodule_sum_comap (g := a) (g' := g) e.toLinearMap he fun W ↦
      f (simClassOf (a.restrict (a.mem_invtSubmodule_iff_forall_mem_of_mem.mp W.property))) *
        h (simClassOf (W.val.mapQ W.val a (a.mem_invtSubmodule.mp W.property)))

/-- For a finite field `k`, a finite-dimensional quotient `A` of `k[X]` carries a linear form `L`
for which the pairing `(x, y) ↦ L (x * y)` is nondegenerate. -/
lemma exists_nondegenerate_mul_form (I : Ideal k[X]) [Module.Finite k (k[X] ⧸ I)] :
    ∃ L : Dual k (k[X] ⧸ I), BilinForm.Nondegenerate ((LinearMap.mul k (k[X] ⧸ I)).compr₂ L) := by
  -- Let `k[X]` act on the dual of `A` by `(q • φ) x = φ (q • x)`. Over a principal ideal domain
  -- some `L` has the same annihilator as the whole module.
  let h_module : Module k[X] (Dual k (k[X] ⧸ I)) :=
    compHom _ (R := k[X]ᵈᵐᵃ) (.toOpposite (.id k[X]) .all)
  obtain ⟨L, hL⟩ : ∃ L : Dual k (k[X] ⧸ I), (toSpanSingleton k[X] (Dual k (k[X] ⧸ I)) L).ker =
      Module.annihilator k[X] (Dual k (k[X] ⧸ I)) :=
    exists_ker_toSpanSingleton_eq_annihilator k[X] (Dual k (k[X] ⧸ I))
  refine ⟨L, .ofSeparatingLeft ?_⟩
  rintro ⟨q⟩ hq
  -- If `q` pairs to zero with everything then `q • L = 0`, so `q` kills every linear form `φ`;
  -- evaluating `q • φ = 0` at `1` shows that `φ` vanishes on the class of `q`.
  have h_ann : q ∈ Module.annihilator k[X] (Dual k (k[X] ⧸ I)) := hL.le (LinearMap.ext hq)
  refine (forall_dual_apply_eq_zero_iff k _).mp fun φ ↦ ?_
  have h_smul_eq_zero : q • φ = 0 := Module.mem_annihilator.mp h_ann φ
  have h_eval : φ (q • 1) = 0 := LinearMap.congr_fun h_smul_eq_zero 1
  -- The class of `q` is `q • 1`.
  rwa [← mul_one q]

/-- Every endomorphism of a finite-dimensional space over a finite field is similar to its
transpose. -/
lemma simClassOf_eq_dualMap : simClassOf g = simClassOf g.dualMap := by
  classical
  -- By the structure theorem `V` is a product of cyclic modules `k[X] ⧸ (p i ^ n i)`, with `g`
  -- acting as `X`.
  obtain ⟨ι, h_fintype, p, -, n, ⟨e⟩⟩ :=
    equiv_directSum_of_isTorsion (AEval.isTorsion_of_finiteDimensional k V g)
  let E : V ≃ₗ[k] ∀ i, k[X] ⧸ k[X] ∙ p i ^ n i :=
    AEval'.of g ≪≫ₗ (e ≪≫ₗ DFinsupp.linearEquivFunOnFintype).restrictScalars k
  have h_fin : ∀ i, Module.Finite k (k[X] ⧸ k[X] ∙ p i ^ n i) := Finite.pi_iff.mp (.equiv E)
  -- Each factor is identified with its dual by a pairing `L i (x * y)`; summing over the factors
  -- identifies `V` with its dual.
  choose L hL using fun i ↦ exists_nondegenerate_mul_form (k[X] ∙ p i ^ n i)
  let D : V ≃ₗ[k] Dual k V :=
    E ≪≫ₗ piCongrRight (fun i ↦ toDual _ (hL i)) ≪≫ₗ lsum k _ k ≪≫ₗ E.dualMap
  -- Multiplication by `X` is self-adjoint for these pairings, so `D` carries `g` to its transpose.
  refine simClassOf_eq_of_equiv D ?_
  simp [D, toDual, LinearMap.ext_iff, E, ← AEval'.X_smul_of]

open scoped Classical in
/-- For finite `k`, the induction product makes the class functions a commutative ring. -/
instance : CommRing (Hall k) := by
  refine' { mul_assoc := _, .. } <;> intros <;> ext _ g
  -- The laws of `0` and distributivity hold term by term; in `1 * a` only `W = ⊥` contributes,
  -- in `a * 1` only `W = ⊤`.
  any_goals solve
    | simp [simClassOf_endOnQuot (g' := g) 1 _ ⊥ surjective_id rfl,
        finsum_eq_sum_of_fintype, finrank_zero_iff,
        subsingleton_iff_eq_bot, Subtype.coe_eq_iff, mul_add, sum_add_distrib, add_mul]
  · -- Associativity. Both sides are sums over chains `U ≤ W` of stable subspaces: those of `W`
    -- are those of the whole space below `W`, those of a quotient are those above its kernel.
    have h_sums_sub (W : g.invtSubmodule) :=
      invtSubmodule_sum_comap
        (g := g.restrict (g.mem_invtSubmodule_iff_forall_mem_of_mem.mp W.property))
        W.val.subtype (congrFun rfl)
    have h_sums_quot (W : g.invtSubmodule) :=
      invtSubmodule_sum_comap (g := g)
        (g' := W.val.mapQ W.val g (g.mem_invtSubmodule.mp W.property)) W.val.mkQ (fun _ ↦ rfl)
    simp_all only [ker_subtype, bot_le, filter_true, range_subtype, Subtype.coe_le_coe, sum_filter,
      Subtype.forall, ker_mkQ, range_mkQ, le_top, Hall.mul_simClassOf, finsum_eq_sum_of_fintype,
      Subtype.coe_eta, simClassOf_endOnSub_comap, sum_mul, ite_mul, mul_assoc, zero_mul, sum_comm,
      mul_sum]
    -- For `U ≤ W`, the quotient of `W` by `U` is the image of `W` in the quotient by `U`.
    congr!
    all_goals try solve
      | apply simClassOf_endOnQuot_comap
        exact range_eq_top.mpr (mkQ_surjective _)
    apply simClassOf_endOnQuot ((mkQ _).submoduleComap _) ?h_comm _ ?h_surj
    case h_comm => tauto
    case h_surj =>
      rintro ⟨⟨x⟩⟩
      tauto
    simp [submoduleComap, ker_restrict]
    rfl
  · -- For the right unit, the quotient has dimension zero exactly at the top subspace.
    have h_dim (W : g.invtSubmodule) : finrank k (_ ⧸ W.val) = 0 ↔ W = ⊤ := by
      rw [Submodule.finrank_quotient, Nat.sub_eq_zero_iff_le]
      refine ⟨fun h ↦ Subtype.ext (eq_top_of_finrank_eq ((finrank_le _).antisymm h)), ?_⟩
      rintro rfl
      exact (finrank_top k _).ge
    have h_top : simClassOf (g.restrict (g.mem_invtSubmodule_iff_forall_mem_of_mem.mp
        (⊤ : g.invtSubmodule).property)) = simClassOf g :=
      simClassOf_eq_of_equiv topEquiv fun _ ↦ rfl
    simp only [Hall.mul_simClassOf, finsum_eq_sum_of_fintype, Hall.one_apply, dim_simClassOf,
      h_dim, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true, h_top]
  · -- Commutativity. Replace `g` by its transpose on the right. Taking annihilators matches the
    -- stable subspaces of `g` and of its transpose, and exchanges restriction and quotient up to
    -- transposition.
    nth_rw 2 [simClassOf_eq_dualMap]
    rw [Hall.mul_simClassOf, Hall.mul_simClassOf, finsum_eq_sum_of_fintype,
      finsum_eq_sum_of_fintype]
    let annihilator (U : g.invtSubmodule) : Module.End.invtSubmodule g.dualMap :=
      ⟨U.val.dualAnnihilator, (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem g.dualMap).mpr
        fun φ hφ ↦ (U.val.mem_dualAnnihilator _).mpr fun v hv ↦
          (U.val.mem_dualAnnihilator φ).mp hφ _ (U.property hv)⟩
    let coannihilator (U : Module.End.invtSubmodule g.dualMap) : g.invtSubmodule :=
      ⟨U.val.dualCoannihilator, g.mem_invtSubmodule_iff_forall_mem_of_mem.mpr
        fun v hv ↦ (mem_dualCoannihilator _).mpr fun φ hφ ↦
          (mem_dualCoannihilator v).mp hv _ (U.property hφ)⟩
    refine sum_nbij' annihilator coannihilator ?_ ?_ ?_ ?_ ?_
    all_goals simp_intro W [annihilator, coannihilator, Subspace.dualCoannihilator_dualAnnihilator_eq]
    let U := annihilator W
    have h_sub :
        simClassOf (g.dualMap.restrict
          ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem g.dualMap).mp U.property)) =
          simClassOf (W.val.mapQ W.val g (g.mem_invtSubmodule.mp W.property)).dualMap :=
      simClassOf_endOnSub (g' := g.dualMap) (U := U) W.val.mkQ.dualMap (fun _ ↦ rfl)
        (dualMap_injective_of_surjective (mkQ_surjective _)) (range_dualMap_mkQ_eq _)
    have h_quot :
        simClassOf (U.val.mapQ U.val g.dualMap
          ((Module.End.mem_invtSubmodule g.dualMap).mp U.property)) =
          simClassOf (g.restrict (g.mem_invtSubmodule_iff_forall_mem_of_mem.mp W.property)).dualMap :=
      simClassOf_endOnQuot (g := g.dualMap) W.val.subtype.dualMap (fun _ ↦ rfl) U
        (dualMap_surjective_of_injective (Submodule.injective_subtype _)) rfl
    dsimp only [U, annihilator] at h_sub h_quot
    rw [simClassOf_eq_dualMap, mul_comm, simClassOf_eq_dualMap, h_sub, h_quot]

/-! ### The constant function 1 is a unit -/

/-- The m-th power of 1 − 𝟙, where 1 is the unit and 𝟙 the constant function, vanishes in
dimensions below m. -/
lemma Hall.one_sub_constOne_pow_apply_eq_zero (m : ℕ) :
    ∀ c : SimClass k, c.dim < m → ((1 - constOne : Hall k) ^ m) c = 0 := by
  -- `1 - constOne` vanishes in dimension `0`, and such bounds add under products.
  have h_zero (c : SimClass k) (hc : c.dim < 1) : (1 - constOne : Hall k) c = 0 := by
    have h_dim : c.dim = 0 := by omega
    simp [sub_eq_add_neg, h_dim]
  induction m with
  | zero =>
    intro c hc
    exact absurd hc (Nat.not_lt_zero _)
  | succ m ih =>
    intro c hc
    rw [pow_succ]
    exact mul_apply_eq_zero_of_dim_lt ih h_zero c hc

/-- The class functions form a `ℂ`-algebra: scalars act pointwise. -/
instance : Algebra ℂ (Hall k) := by
  -- At each class, a scalar comes out of every term of the finite sum defining the product.
  refine Algebra.ofModule ?_ ?_ <;>
    aesop (add simp [mul_sum, finsum_eq_sum_of_fintype]) (add 1% (by ring))

/-- Over a finite field `k`, the constant function `𝟙` on similarity classes of square matrices of
all sizes is invertible for the induction product. -/
lemma Hall.isUnit_constOne : IsUnit (constOne : Hall k) := by
  -- `(1 - constOne) ^ i` vanishes in dimensions below `i`, so the geometric series in
  -- `1 - constOne` is a finite sum at each class; its sum inverts `constOne = 1 - (1 - constOne)`.
  have h_sum : Summable fun i : ℕ ↦ (1 - constOne : Hall k) ^ i := by
    refine Pi.summable.mpr fun c ↦ summable_of_ne_finset_zero (s := Finset.range (c.dim + 1))
      fun i hi ↦ ?_
    exact one_sub_constOne_pow_apply_eq_zero i c (by simpa [Nat.succ_le_iff] using hi)
  -- The product is continuous: each of its values is a finite sum of products of values.
  have h_topRing : IsTopologicalRing (Hall k) := by
    refine { continuous_mul := continuous_pi fun c ↦ ?_ }
    rw [← simClassOf_out c]
    simp only [mul_simClassOf, finsum_eq_sum_of_fintype]
    fun_prop
  have h_geom : constOne * ∑' i : ℕ, (1 - constOne : Hall k) ^ i = 1 := by
    simpa only [sub_sub_cancel] using h_sum.one_sub_mul_tsum_pow
  exact .of_mul_eq_one _ h_geom

end

end HallAlgebra

end FiniteGL

end
