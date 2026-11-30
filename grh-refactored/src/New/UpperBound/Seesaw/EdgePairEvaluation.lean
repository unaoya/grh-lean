module

public import Lib.Adelic.Adeles.AdelicPairSplitCore
public import Lib.General.LinearAlgebra.HermiteAlgorithm
public import Lib.Weil.DualPair.TwoEdges
public import Lib.Weil.MixedModel.AdaptedSplitting
public import Lib.Weil.Periods.ConstantTerm
public import New.UpperBound.Objects.Rows

/-!
# Finite zero terms and the evaluation of pairs of edges in the tower of spaces `Y_k`

For a splitting `D` of a hermitian space `V`, the zero term `D.zeroTerm` along its isotropic frame
is split into a real and a finite part, `New.Seesaw.zeroTermFinAt D g`. For spaces presented by
`New.Grading` as a definite part plus a string of basis vectors, the part of grade zero gives
splittings. On `V⁻ ⊕ V''` this leads to a splitting down to `Hom (X', X⁻ ⊕ X'')` and an evaluation
of finite data, and both are equivariant for `New.Seesaw.tripleWeil`. This evaluation is then
applied to the tower `New.Data.spaceY k`, `k ≤ m = 2 ϱ + 2`, two lifts at a time; here `m` and `ϱ`
are the natural numbers `New.Data.m` and `New.Data.ϱ`.

## Main definitions and results

Throughout, a *string* of a grading is the block of basis vectors outside the definite part, and
`DoubleLiftData` records two successive steps `Y → Y' → Y''` where the first step makes the string
one shorter and the second, unless the string is already empty, makes it shorter by one.

* `New.Seesaw.zeroTermFinAt`: the finite part of the zero term. At an adapted point it is nonzero
  on the vacuum (`New.Seesaw.zeroTermFin_vacElem_ne_zero`).
* `New.Seesaw.GradeZeroPart`, `New.Seesaw.GradeZeroPart.splitting`: the part of grade zero, and the
  splitting it gives.
* `New.Seesaw.DoubleLiftData`: the part of grade zero of `V⁻ ⊕ V''` is `X⁻ ⊕ X''` plus hyperbolic
  planes. `New.Seesaw.middleDoubleLift` (one plane) and `New.Seesaw.lastDoubleLift` (none) are the
  two instances.
* `New.Seesaw.DoubleLiftData.splitting`, `New.Seesaw.DoubleLiftData.finEval`: the splitting down to
  `Hom (X', X⁻ ⊕ X'')` and the evaluation of finite data.
  `New.Seesaw.DoubleLiftData.zeroTerm_splitting_tripleWeil` and
  `New.Seesaw.DoubleLiftData.finEval_arrowProduct_equivariant` show that both are equivariant.
* `New.Data.doubleLiftEvalY`: the evaluation of the pair `Y_{2i} → Y_{2i+1} → Y_{2i+2}`, by
  `New.Seesaw.middleDoubleLift` for `i < ϱ` and `New.Seesaw.lastDoubleLift` for `i = ϱ`.
* `New.Data.translatedPointDatumY`, `New.Data.evaluatedDatum`: the data `New.Data.pointDatumY` moved
  by finite adelic points of the unitary groups, and their evaluation.

Notions from other files:
* `New.Space E n s`: a hermitian space with a point, given by a matrix `J` over `E` and `x` in
  `GL_n(𝔸)` with `xᴴ J x` equal to `diag s` at the infinite places and `1` at the finite places.
  `𝒮 V` is its space of data, with the Weil operators `V.ω g` and the Heisenberg operators `V.ϱ y`.
* `New.Space.Splitting`: dual isotropic frames `l`, `k` with columns indexed by `p` and an isometry
  `i : V₀ → V` onto their orthogonal complement.
* `New.Space.Splitting.zeroTerm`: the bounded map `𝒮 V → 𝒮 V₀` that sends `f` to the function whose
  value at `y` is the mean of `f (i y + k b)` over `b` in `𝔸 ^ p` modulo `E ^ p`.
* `New.Space.finHeisenbergOp`: the Heisenberg operator of a finite adelic vector `x` on `𝒮 V`; it
  translates by `α x`, with `α` the finite idele of `New.WeilData`.
* `New.Data.spaceY`: the hermitian space `Y_k` with its adelic frame, chosen as in
  `New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt`.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work. See `Lib.Weil.MixedModel.ZeroTerm` for
sources.
-/

@[expose] public section

noncomputable section

namespace New.Seesaw

/-!
## The finite part of the zero term and the support of its translates

* `New.Seesaw.zeroTermFinAt_mem_finitePart`, `New.Seesaw.zeroTermAt_rho_integrated_eq`:
  `zeroTermFinAt D g` preserves the finite parts and computes `D.zeroTerm` on pure tensors.
* `New.Seesaw.zeroTermFin_finHeisenbergOp_add_spec`: its values on the finite translates of the
  vacuum.
* `New.Seesaw.mem_zeroTermLattice_iff_selfDualAddChar`,
  `New.Seesaw.zeroTermVacuumScale_spec`: the lattice `New.Seesaw.zeroTermLattice D` is
  unimodular, and the value at the vacuum is a multiple of a sum of translates of the vacuum by
  vectors of this lattice.

`V.integrated v f` is the tensor of a real Fock vector `v` with `f`, `V.finHeisenbergOp x` the
Heisenberg operator of a finite adelic vector `x`, `V.finitePart` the span of the
`V.finHeisenbergOp x`-translates of the vacuum, and `New.stdLattice` the standard lattice `Ô ^ n`.
-/

section FiniteZeroTerm

open Matrix Prod Space Splitting stdLattice Fock

variable {E n n₀ p : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n₀]
  [DecidableEq n₀] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : Space E n s}
  {V₀ : Space E n₀ s₀} [WeilData E]

/-- Number pairs by applying the natural-number pairing to the two supplied index numbers. -/
def productIndexNumber {a b : Type*} (u : a ↪ ℕ) (v : b ↪ ℕ) : (a × b) ↪ ℕ :=
  (u.prodMap v).trans Nat.pairEquiv.toEmbedding

/-- Number the two summands by even and odd numbers, respectively. -/
def sumIndexNumber {a b : Type*} (u : a ↪ ℕ) (v : b ↪ ℕ) : (a ⊕ b) ↪ ℕ :=
  (u.sumMap v).trans ⟨Sum.elim (2 * ·) (fun n ↦ 2 * n + 1), by
    intro x y h
    rcases x with x | x <;> rcases y with y | y <;> simp at h ⊢ <;> omega⟩

/-- The two sign vectors of an adapted frame have equal negative counts. -/
lemma adaptedFrame_negCount_eq (D : V.Splitting V₀ p) :
    Exchange.negCount (hyperbolicSigns p ⊕ᵥ s₀) = Exchange.negCount s := by
  obtain ⟨e, he⟩ := D.exists_adaptedIndexEquiv
  exact Fintype.card_congr (e.subtypeEquiv fun i ↦ by
    rw [← congrFun he i]
    rfl)

lemma adaptedFrame_card_eq (D : V.Splitting V₀ p) :
    Fintype.card ((p ⊕ p) ⊕ n₀) = Fintype.card n := by
  obtain ⟨e, -⟩ := D.exists_adaptedIndexEquiv
  exact Fintype.card_congr e

/-- Form the adapted point by matching the signs in the supplied coordinate orders.
Rewritten from `New.Space.Splitting.exists_isAdapted_and_frame_eq`. -/
noncomputable def orderedZeroTermPoint (D : V.Splitting V₀ p) (ambient : n ↪ ℕ)
    (isotropic : p ↪ ℕ) (remainder : n₀ ↪ ℕ) : G E s :=
  let source := sumIndexNumber (sumIndexNumber isotropic isotropic) remainder
  letI := LinearOrder.lift' source source.injective
  letI := LinearOrder.lift' ambient ambient.injective
  let e := equivOfNegCountEq (adaptedFrame_card_eq D) (adaptedFrame_negCount_eq D)
  D.adaptedPoint 1 e
    (equivOfNegCountEq_spec (adaptedFrame_card_eq D) (adaptedFrame_negCount_eq D))

/-- The adapted point formed using the coordinate orders has the desired splitting at `1`. -/
lemma orderedZeroTermPoint_isAdapted (D : V.Splitting V₀ p) (ambient : n ↪ ℕ)
    (isotropic : p ↪ ℕ) (remainder : n₀ ↪ ℕ) :
    D.IsAdapted (orderedZeroTermPoint D ambient isotropic remainder) 1 := by
  unfold orderedZeroTermPoint
  exact (D.adaptedPoint_spec 1 _ _).1

/-- The finite part of the zero term evaluated at the Fock vacuum transported by `g`.
Rewritten from `New.Seesaw.zeroTermFin`. -/
@[local simp]
noncomputable def zeroTermFinAt (D : V.Splitting V₀ p) (g : G E s) : 𝒮 V →L[ℂ] 𝒮 V₀ :=
  D.zeroTerm ∘L V.integrated (realWeil (blockU g.1) Fock.vacVector)

/-- The finite evaluation undoes the finite part of `g`, projects on the real vacuum, applies
the Weil operator and takes the zero term. Rewritten from `New.Seesaw.zeroTermFin_eq`. -/
lemma zeroTermFinAt_eq (D : V.Splitting V₀ p) (g : G E s) (f : 𝒮 V) :
    zeroTermFinAt D g f = D.zeroTerm (V.ω g (V.projReal (V.ω (1, g⁻¹.2) f))) := by
  simp [zeroTermFinAt, omega_integrated, rep_apply_apply, mk_one_one]

/-- At an adapted point the finite zero term is nonzero on the Weil translate of the vacuum.
Rewritten from `New.Seesaw.exists_zeroTermFin_ne_zero`. -/
lemma zeroTermFinAt_omega_vacElem_ne_zero (D : V.Splitting V₀ p) (g : G E s)
    (hg : D.IsAdapted g 1) : zeroTermFinAt D g (V.ω (1, g.2) V.vacElem) ≠ 0 := by
  -- At `ω (1, g_f) vacElem` it is the zero term of `ω g vacElem`, a nonzero multiple of the vacuum.
  let c := D.sliceVacuumCoefficient g
  have hc_ne := hg.sliceVacuumCoefficient_ne_zero
  have hc := hg.sliceVacuumCoefficient_spec 0
  intro h_zero
  have h_value : zeroTermFinAt D g (V.ω (1, g.2) V.vacElem) = c • V₀.vacElem := by
    rw [zeroTermFinAt_eq D g, rep_apply_apply, ← slice_zero]
    simp [mk_one_one, hc, c, vacuumFn]
  have h_vac : V₀.vacElem = 0 := (smul_eq_zero.1 (h_value.symm.trans h_zero)).resolve_left hc_ne
  simpa [h_vac] using V₀.dataInner_vacElem_vacElem

unseal finitePart in
/-- Let `D` be a splitting of `V` over `V₀`, with isotropic frame `k` indexed by `p`. The finite
part `zeroTermFinAt D g : 𝒮 V → 𝒮 V₀` of the zero term along `k` sends `V.finitePart`, the span of the
finite Heisenberg translates of the vacuum, into `V₀.finitePart`.
Rewritten from `New.Seesaw.zeroTermFinAt_mem_finitePart`. -/
lemma zeroTermFinAt_mem_finitePart (D : V.Splitting V₀ p) (g : G E s) (hg : D.IsAdapted g 1) {f : 𝒮 V} (hf : f ∈ V.finitePart) :
    zeroTermFinAt D g f ∈ V₀.finitePart := by
  -- For the adapted point `g`, the mixed model of `ω g vacElem` is a multiple of `vacElem`. So the
  -- zero term of `ω g` of a finite translate of `vacElem` is a multiple of such a translate.
  have hc := hg.sliceVacuumCoefficient_spec
  have h_translate (x : n → 𝔸f E) :
      D.zeroTerm (V.ω g (V.finHeisenbergOp x V.vacElem)) ∈ V₀.finitePart := by
    simp only [finHeisenbergOp, _root_.smul_apply, map_smul, omega_rho, mulVec_finVec, ← slice_zero,
      isMixedLaw_slice, hc]
    exact Submodule.smul_mem _ _ <| Submodule.smul_mem _ _ <| Submodule.smul_mem _ _ <|
      rho_finVec_mem_finitePart _ vacElem_mem_finitePart
  have h_le : V.finitePart ≤ V₀.finitePart.comap (D.zeroTerm ∘L V.ω g).toLinearMap := by
    simpa [finitePart, Submodule.span_le, Set.range_subset_iff] using h_translate
  rw [zeroTermFinAt_eq D g, projReal_eq_self_of_mem_finitePart (omega_mem_finitePart _ hf)]
  exact h_le (omega_mem_finitePart _ hf)

/-- The real Fock factor is obtained by translating, transporting by the inverse
archimedean point, and applying the bounded map of the splitting.
Rewritten from `New.Seesaw.exists_zeroTerm_rho_integrated_eq`. -/
noncomputable def zeroTermRealFactor (D : V.Splitting V₀ p) (g : G E s)
    (y : n → 𝔸 E) (v : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E s))) :
    Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E s₀)) :=
  D.vacuumPreservingFockSlice g 1 (realWeil (blockU g⁻¹.1) (rhoIntegratedVector y v))

/-- The real factor and the finite evaluation at the same point give the zero term
of a translated pure tensor.
Rewritten from `New.Seesaw.exists_zeroTerm_rho_integrated_eq`. -/
lemma zeroTermAt_rho_integrated_eq (D : V.Splitting V₀ p) (g : G E s) (hg : D.IsAdapted g 1)
    (y : n → 𝔸 E) (v : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E s))) (f : 𝒮 V) :
    D.zeroTerm (V.ϱ y (V.integrated v f)) =
      V₀.integrated (zeroTermRealFactor D g y v)
        (zeroTermFinAt D g (V.finHeisenbergOp (finCoord y) f)) := by
  let w := rhoIntegratedVector y v
  have h_integrated_eq_omega (F : 𝒮 V) :
      V.integrated w F = V.ω g (V.integrated (realWeil (blockU g⁻¹.1) w) (V.ω (1, g⁻¹.2) F)) := by
    rw [← V.omega_integrated]
    simp [rep_apply_apply]
  rw [V.rhoIntegratedVector_spec, h_integrated_eq_omega, zeroTermFinAt_eq D g, ← slice_zero,
    hg.vacuumPreservingFockSlice_spec D.isMixedLaw_slice]
  rfl

/-- Let `D` be a splitting of `V` over `V₀`, with isotropic frame `k`, dual frame `l` and embedding
`i` of `V₀`. In `D.finFrameVector g t a w b` the frame is moved by `g` and `t`; with both equal to
`1` and `a = 0` it is the vector `z = i w + k b`. Then `zeroTermFinAt D g`, the finite part of the zero
term along `k`, carries translation of `V` by `z` to translation of `V₀` by `w`.
Rewritten from `New.Seesaw.zeroTermFin_finHeisenbergOp_finFrameVector`. -/
lemma zeroTermFinAt_finHeisenbergOp_finFrameVector (D : V.Splitting V₀ p) (g : G E s) (b : p → 𝔸f E)
    {z : n → 𝔸f E} {w : n₀ → 𝔸f E} (hz : z = D.finFrameVector 1 1 0 w b) (f : 𝒮 V) :
    zeroTermFinAt D g (V.finHeisenbergOp z f) = V₀.finHeisenbergOp w (zeroTermFinAt D g f) := by
  have h_char : semichar z = semichar w := by simp [semichar, hz, star_dot_finFrameVector]
  have h_real (v : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E s))) :
      V.integrated v (V.ϱ (finVec z) f) = V.ϱ (finVec z) (V.integrated v f) :=
    (V.rho_integrated v f fun _ ↦ rfl).symm
  -- The law of the mixed model, where `z` has coordinates `w`, `b` and `0` in the frame.
  have h_law (f' : 𝒮 V) : D.zeroTerm (V.ϱ (finVec z) f') = V₀.ϱ (finVec w) (D.zeroTerm f') := by
    simp [hz, ← slice_zero, frameAt, finFrameVector, ← RingHom.coe_snd, fromCols_map,
      mulVec_finVec, mulVec_add, ← Matrix.map_mul]
  simp [finHeisenbergOp, zeroTermFinAt, h_char, h_real, h_law]

/-- The integral-lattice component of the translate. Rewritten from
`New.Seesaw.exists_sub_orthogonal_of_zeroTermFin_ne_zero`. -/
noncomputable def zeroTermFinLatticeComponent (D : V.Splitting V₀ p)
    (rows : List n) (cols : List p) (hr : ∀ i, i ∈ rows) (hc : ∀ i, i ∈ cols)
    (hn : cols.Nodup) (M M' : Matrix n n (𝔸f E)) (hM : M * M'ᴴ = 1)
    (y : n → 𝔸f E) : n → 𝔸f E :=
  let k := D.kAdelic.map snd
  let X := M'ᴴ * k
  let L₀ := D.kCoord.map snd * M
  have h_left : L₀ * X = 1 := by
    simp [X, L₀, k, ← M.mul_assoc, hM, ← RingHom.coe_snd, Matrix.mul_assoc, ← Matrix.map_mul]
  let split := ValuationPairOps.finAdele (E := E)
  let t := split.primitiveMultiplier rows cols hr hc hn X L₀ h_left
  let L := split.primitiveLeftInverse rows cols X
  Lᴴ *ᵥ (star t.val *ᵥ kᴴ *ᵥ y)

/-- Let `D` be a splitting of `V`, `k = D.kAdelic.map snd` the finite part of its isotropic frame
and `k^⊥` the kernel of `kᴴ`. Let `M * M'ᴴ = 1` and let `f` be fixed by the finite Heisenberg
operators of all `M x` with `x` in the standard lattice `Ô ^ n`. If `zeroTermFinAt D g`, the finite part
of the zero term along `k`, does not vanish at the translate of `f` by `y`, then
the computed component lies in the lattice and subtracting it gives an orthogonal vector.
Rewritten from `New.Seesaw.exists_sub_orthogonal_of_zeroTermFin_ne_zero`.
Rewritten from `New.Seesaw.zeroTermFinLatticeComponent_spec`. -/
lemma zeroTermFinAtLatticeComponent_spec (D : V.Splitting V₀ p) (g : G E s)
    (rows : List n) (cols : List p) (hr : ∀ i, i ∈ rows) (hc : ∀ i, i ∈ cols)
    (hn : cols.Nodup) (M M' : Matrix n n (𝔸f E))
    {f : 𝒮 V} {y : n → 𝔸f E} (h_ne : zeroTermFinAt D g (V.finHeisenbergOp y f) ≠ 0)
    (hM : M * M'ᴴ = 1)
    (hf : ∀ x ∈ stdLattice E n, V.finHeisenbergOp (M *ᵥ x) f = f) :
    let l := zeroTermFinLatticeComponent D rows cols hr hc hn M M' hM y
    l ∈ stdLattice E n ∧ (D.kAdelic.map snd)ᴴ *ᵥ (y - M' *ᵥ l) = 0 := by
  -- Rescale the isotropic frame `k` by `t` so that `M'ᴴ * k * t` is integral with an integral left
  -- inverse `L`. Then `v = (k * t)ᴴ *ᵥ y` is integral, and `l = Lᴴ *ᵥ v` works.
  set k : Matrix n p (𝔸f E) := D.kAdelic.map snd with hk
  have h_left : D.kCoord.map snd * M * (M'ᴴ * k) = 1 := by
    simp [hk, ← M.mul_assoc, hM, ← RingHom.coe_snd, Matrix.mul_assoc, ← Matrix.map_mul]
  let split := ValuationPairOps.finAdele (E := E)
  let t := split.primitiveMultiplier rows cols hr hc hn (M'ᴴ * k) (D.kCoord.map snd * M) h_left
  let L := split.primitiveLeftInverse rows cols (M'ᴴ * k)
  obtain ⟨-, h_int, hL, h_inv⟩ :=
    split.primitiveMultiplier_leftInverse_spec rows cols hr hc hn _ _ h_left
  set v : p → 𝔸f E := star t.val *ᵥ kᴴ *ᵥ y with hv
  change Lᴴ *ᵥ v ∈ stdLattice E n ∧ kᴴ *ᵥ (y - M' *ᵥ (Lᴴ *ᵥ v)) = 0
  have hv_mem : v ∈ stdLattice E p := by
    -- The lattice is its own dual: it suffices that `selfDualAddChar E (star x ⬝ᵥ v) = 1` for
    -- integral `x`.
    refine mem_stdLattice_iff_selfDualAddChar.2 fun x hx ↦ ?_
    -- The isotropic vector `z` is a period of `f` and of `zeroTermFinAt D g`, so its commutator with
    -- `y` fixes the nonzero vector `zeroTermFinAt D g (V.finHeisenbergOp y f)`.
    set z : n → 𝔸f E := k *ᵥ t.val *ᵥ x with hz
    have h_period : V.finHeisenbergOp z f = f := by
      simpa [hz, ← M.mul_assoc, hM] using hf _ (h_int.mulVec hx)
    have hz_frame : z = D.finFrameVector 1 1 0 0 (t.val *ᵥ x) := by
      simp [hz, hk, frameAt, finFrameVector, fromCols_map]
    have h_zeroTermFin_invariant (f' : 𝒮 V) :
        zeroTermFinAt D g (V.finHeisenbergOp z f') = zeroTermFinAt D g f' := by
      rw [zeroTermFinAt_finHeisenbergOp_finFrameVector D g _ hz_frame]
      simp [finHeisenbergOp, semichar]
    have h_comm : V.finHeisenbergOp y f = selfDualAddChar E (star z ⬝ᵥ y) • V.finHeisenbergOp z
      (V.finHeisenbergOp y f) := by
      rw [← V.finHeisenbergOp_comm, h_period]
    have h_dot : star x ⬝ᵥ v = star z ⬝ᵥ y := by
      simp [hv, hz, star_mulVec, ← dotProduct_mulVec, star_eq_conjTranspose]
    have h_fixed : selfDualAddChar E (star x ⬝ᵥ v) • zeroTermFinAt D g (V.finHeisenbergOp y f) =
        (1 : ℂ) • zeroTermFinAt D g (V.finHeisenbergOp y f) := by
      rw [h_dot, one_smul]
      conv_rhs => rw [h_comm, map_smul, h_zeroTermFin_invariant]
    exact smul_left_injective ℂ h_ne h_fixed
  have h_solve : star t.val *ᵥ kᴴ *ᵥ M' *ᵥ Lᴴ *ᵥ v = v := by
    have h_adjoint : star t.val * (kᴴ * (M' * Lᴴ)) = 1 := by
      simpa [Matrix.mul_assoc, star_eq_conjTranspose] using congrArg conjTranspose h_inv
    simp only [mulVec_mulVec, h_adjoint, one_mulVec]
  refine ⟨hL.conjTranspose.mulVec hv_mem,
    mulVec_injective_of_isUnit t.isUnit.star ?_⟩
  simp only [mulVec_sub, ← hv, h_solve, sub_self, mulVec_zero]

/-- The finite part of the embedding of `V₀` in `V`, in the coordinates of the lattices. -/
noncomputable abbrev _root_.New.Space.Splitting.iFin (D : V.Splitting V₀ p) :
    Matrix n n₀ (𝔸f E) :=
  D.iAdelic.map snd

/-- The finite part of the isotropic frame, in the coordinates of the lattice. Its columns span the
isotropic subspace `I`. -/
noncomputable abbrev _root_.New.Space.Splitting.isotropicBasisFin (D : V.Splitting V₀ p) :
    Matrix n p (𝔸f E) :=
  D.kAdelic.map snd

/-- The lattice `L'` of `V₀ = I^⊥ / I`: the image of `L ∩ I^⊥`, where `L` is the standard lattice
of `V` and `I` is spanned by the columns of `k = D.isotropicBasisFin`. A vector of `I^⊥` is written
`i w + k b` with `i = D.iFin`, and `w` is its class. -/
noncomputable def zeroTermLattice (D : V.Splitting V₀ p) : AddSubgroup (n₀ → 𝔸f E) where
  carrier := {w : n₀ → 𝔸f E |
    ∃ b : p → 𝔸f E, D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b ∈ stdLattice E n}
  add_mem' := fun ⟨b, hb⟩ ⟨b', hb'⟩ ↦
    ⟨b + b', by simpa [mulVec_add, add_add_add_comm] using add_mem hb hb'⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨b, hb⟩ ↦ ⟨-b, by simpa [mulVec_neg, add_comm] using neg_mem hb⟩

section

omit [WeilData E]

/-- With `g = 1`, `t = 1` and no component `a` along the dual frame `l`, `D.finFrameVector` is
`D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b`, the finite vector `i w + k b`. -/
lemma finFrameVector_zero (D : V.Splitting V₀ p) (w : n₀ → 𝔸f E) (b : p → 𝔸f E) :
    D.finFrameVector 1 1 0 w b = D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b := by
  simp [finFrameVector, frameAt, fromCols_map, iFin, isotropicBasisFin, add_comm]

/-- For the vector `D.finFrameVector 1 1 a w b = l a + i w + k b`, the coordinates `a` along the
dual frame `l` and `w` along `V₀` are its products with the columns of `k = D.isotropicBasisFin` and
of `i = D.iFin`. -/
lemma conjTranspose_isotropicBasisFin_iFin_mulVec_finFrameVector (D : V.Splitting V₀ p)
    (a b : p → 𝔸f E) (w : n₀ → 𝔸f E) :
    D.isotropicBasisFinᴴ *ᵥ D.finFrameVector 1 1 a w b = a ∧
      D.iFinᴴ *ᵥ D.finFrameVector 1 1 a w b = w := by
  have h_coord : ((D.frameAt 1 1).map snd)ᴴ *ᵥ D.finFrameVector 1 1 a w b = b ⊕ᵥ a ⊕ᵥ w :=
    D.adjoint_mulVec_finFrameVector 1 1 a w b
  generalize D.finFrameVector 1 1 a w b = z at h_coord ⊢
  obtain ⟨⟨-, h_dual⟩, h_class⟩ :
      ((D.lAdelic.map snd)ᴴ *ᵥ z = b ∧ D.isotropicBasisFinᴴ *ᵥ z = a) ∧ D.iFinᴴ *ᵥ z = w := by
    simpa [frameAt, fromCols_map, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      Sum.elim_eq_iff] using h_coord
  exact ⟨h_dual, h_class⟩

/-- A vector orthogonal to the isotropic frame is recovered from its residual and isotropic
coordinates. Rewritten from `New.Seesaw.exists_eq_iFin_add_isotropicBasisFin_of_mulVec_eq_zero`. -/
lemma eq_iFin_add_isotropicBasisFin_of_mulVec_eq_zero (D : V.Splitting V₀ p)
    {z : n → 𝔸f E} (hz : D.isotropicBasisFinᴴ *ᵥ z = 0) :
    z = D.iFin *ᵥ D.finFrameResidualCoord 1 1 z +
      D.isotropicBasisFin *ᵥ D.finFrameIsotropicCoord 1 1 z := by
  have h_frame := D.eq_finFrameVector 1 1 z
  have h_dual : D.finFrameDualCoord 1 1 z = 0 := by
    rw [h_frame] at hz
    exact ((conjTranspose_isotropicBasisFin_iFin_mulVec_finFrameVector D _ _ _).1).symm.trans hz
  rw [h_dual, finFrameVector_zero] at h_frame
  exact h_frame

end

/-- The lattice component of a vacuum translate and the two components of its orthogonal
part. Rewritten from `New.Seesaw.exists_eq_add_of_zeroTermFin_ne_zero`. -/
noncomputable def zeroTermFinVacuumComponents (D : V.Splitting V₀ p)
    (rows : List n) (cols : List p) (hr : ∀ i, i ∈ rows) (hc : ∀ i, i ∈ cols)
    (hn : cols.Nodup) (y : n → 𝔸f E) : (n → 𝔸f E) × (n₀ → 𝔸f E) × (p → 𝔸f E) :=
  let l := zeroTermFinLatticeComponent D rows cols hr hc hn 1 1 (by simp) y
  (l, D.finFrameResidualCoord 1 1 (y - l), D.finFrameIsotropicCoord 1 1 (y - l))

/-- The components of a translate with nonzero vacuum zero term recover that translate.
Rewritten from `New.Seesaw.exists_eq_add_of_zeroTermFin_ne_zero`. -/
lemma zeroTermFinVacuumComponents_spec (D : V.Splitting V₀ p) (gₐ : G E s)
    (rows : List n) (cols : List p) (hr : ∀ i, i ∈ rows) (hc : ∀ i, i ∈ cols)
    (hn : cols.Nodup) {y : n → 𝔸f E}
    (h_ne : zeroTermFinAt D gₐ (V.finHeisenbergOp y V.vacElem) ≠ 0) :
    let f := zeroTermFinVacuumComponents D rows cols hr hc hn y
    f.1 ∈ stdLattice E n ∧ y = D.iFin *ᵥ f.2.1 + D.isotropicBasisFin *ᵥ f.2.2 + f.1 := by
  let l := zeroTermFinLatticeComponent D rows cols hr hc hn 1 1 (by simp) y
  have h_period (x : n → 𝔸f E) (hx : x ∈ stdLattice E n) :
      V.finHeisenbergOp ((1 : Matrix n n (𝔸f E)) *ᵥ x) V.vacElem = V.vacElem := by
    rw [one_mulVec, finHeisenbergOp_vacElem hx]
  obtain ⟨hl, h_perp⟩ := zeroTermFinAtLatticeComponent_spec
    D gₐ rows cols hr hc hn 1 1 h_ne (by simp) h_period
  change l ∈ stdLattice E n at hl
  have h_zero : D.isotropicBasisFinᴴ *ᵥ (y - l) = 0 := by simpa [isotropicBasisFin] using h_perp
  have h_z := eq_iFin_add_isotropicBasisFin_of_mulVec_eq_zero D h_zero
  refine ⟨hl, ?_⟩
  change y = D.iFin *ᵥ D.finFrameResidualCoord 1 1 (y - l) +
    D.isotropicBasisFin *ᵥ D.finFrameIsotropicCoord 1 1 (y - l) + l
  rw [← h_z, sub_add_cancel]

/-- The central character factor of a lattice shift of the finite vacuum.
Extracted from the Heisenberg multiplication law. -/
def vacuumShiftPhase (x l : n → 𝔸f E) : ℂ :=
  selfDualAddChar E (star traceOneAdele * star l ⬝ᵥ x)

/-- The translates of the vacuum under the finite Heisenberg operators of `x` and of `x + l`, with
`l` in the standard lattice `Ô ^ n`, agree up to a root of unity.
Rewritten using the explicit lattice-shift phase. -/
lemma finHeisenbergOp_add_vacElem_spec (W : Space E n s) (x : n → 𝔸f E) {l : n → 𝔸f E}
    (hl : l ∈ stdLattice E n) :
    IsOfFinOrder (vacuumShiftPhase x l) ∧
      W.finHeisenbergOp x W.vacElem = vacuumShiftPhase x l • W.finHeisenbergOp (x + l) W.vacElem := by
  -- `selfDualAddChar E` is a multiplicative shift of `ψf E`, so its values have finite order.
  unfold vacuumShiftPhase
  refine ⟨isOfFinOrder_ψf _, ?_⟩
  rw [← W.finHeisenbergOp_finHeisenbergOp, finHeisenbergOp_vacElem hl]

/-- For `y = i w + k b + l` with `l` in the standard lattice, `i = D.iFin` and
`k = D.isotropicBasisFin`, the finite zero term of the vacuum translated by `y` is a root of unity
times the translate by `w` of the finite zero term of the vacuum.
Rewritten using the explicit lattice-shift phase. -/
lemma zeroTermFin_finHeisenbergOp_add_spec (D : V.Splitting V₀ p) (gₐ : G E s) (w : n₀ → 𝔸f E)
    (b : p → 𝔸f E) {l : n → 𝔸f E} (hl : l ∈ stdLattice E n) :
    let ζ := vacuumShiftPhase (D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b + l) (-l)
    IsOfFinOrder ζ ∧
      zeroTermFinAt D gₐ (V.finHeisenbergOp (D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b + l) V.vacElem) =
        ζ • V₀.finHeisenbergOp w (zeroTermFinAt D gₐ V.vacElem) := by
  dsimp only
  obtain ⟨hζ, h_shift⟩ := finHeisenbergOp_add_vacElem_spec V
    (D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b + l) (neg_mem hl)
  refine ⟨hζ, ?_⟩
  rw [h_shift, add_neg_cancel_right, map_smul,
    zeroTermFinAt_finHeisenbergOp_finFrameVector D gₐ b (finFrameVector_zero D w b).symm]

/-- The finite part `zeroTermFinAt D g` of the zero term along a splitting `D` does not vanish at the
vacuum `V.vacElem`.
Rewritten using the explicit lattice-shift phase. -/
lemma zeroTermFin_vacElem_ne_zero (D : V.Splitting V₀ p) (gₐ : G E s) (hgₐ : D.IsAdapted gₐ 1) : zeroTermFinAt D gₐ V.vacElem ≠ 0 := by
  -- Otherwise it would vanish on all finite translates of the vacuum, which span the finite part.
  intro h_zero
  have h_translate (y : n → 𝔸f E) : zeroTermFinAt D gₐ (V.finHeisenbergOp y V.vacElem) = 0 := by
    by_contra h_ne
    obtain ⟨rows, -, hr⟩ := ValuationPairOps.exists_fullOrder n
    obtain ⟨cols, hn, hc⟩ := ValuationPairOps.exists_fullOrder p
    let f := zeroTermFinVacuumComponents D rows cols hr hc hn y
    obtain ⟨hl, heq⟩ := zeroTermFinVacuumComponents_spec D gₐ rows cols hr hc hn h_ne
    obtain ⟨-, hζ⟩ := zeroTermFin_finHeisenbergOp_add_spec D gₐ f.2.1 f.2.2 hl
    rw [← heq] at hζ
    simp [-zeroTermFinAt, hζ, h_zero] at h_ne
  have h_le : V.finitePart ≤ LinearMap.ker (zeroTermFinAt D gₐ).toLinearMap := by
    simpa [finitePart, Submodule.span_le, Set.range_subset_iff] using h_translate
  exact zeroTermFinAt_omega_vacElem_ne_zero D gₐ hgₐ
    (h_le (omega_mem_finitePart _ vacElem_mem_finitePart))

/-- For a splitting `D` of `V` over `V₀`, the translations by vectors of the lattice
`zeroTermLattice D` of `V₀` fix the value of the finite zero term `zeroTermFinAt D g` at the vacuum. -/
lemma finHeisenbergOp_zeroTermFin_vacElem (D : V.Splitting V₀ p) (gₐ : G E s) {x : n₀ → 𝔸f E}
    (hx : x ∈ zeroTermLattice D) :
    V₀.finHeisenbergOp x (zeroTermFinAt D gₐ V.vacElem) = zeroTermFinAt D gₐ V.vacElem := by
  obtain ⟨b, hb⟩ := hx
  rw [← zeroTermFinAt_finHeisenbergOp_finFrameVector D gₐ b (finFrameVector_zero D x b).symm,
    finHeisenbergOp_vacElem hb]

/-- Scalar of the finite Weil operator on the vacuum in the lattice translate basis.
Rewritten from `exists_omega_vacElem_eq_sum`. -/
noncomputable def omegaVacuumScale (g : Gf E n) : ℂ := finMultiplier g / ‖finMultiplier g‖ ^ 2

/-- Let `W` be a hermitian space over `E` with a point, `s` the signs of its form at the infinite
places, and let `g` be in `Gf E n`, the finite adelic unitary group. Thus `(1, g)` is the adelic
point with trivial infinite part and `W.ω (1, g)` is its Weil operator. Let `Λ = Ô ^ n` be the
standard lattice and let the `r a` be representatives of `g Λ` modulo `g Λ ∩ Λ`. Then this operator
sends the vacuum to a nonzero multiple of the sum of the finite Heisenberg translates of the vacuum
by the `r a`. Rewritten from `exists_omega_vacElem_eq_sum`. -/
lemma omegaVacuumScale_spec (W : Space E n s) {g : Gf E n} {R : Type*} [Fintype R]
    {r : R → n → 𝔸f E}
    (hr_mem : ∀ a : R, r a ∈ (stdLattice E n).map (DistribSMul.toAddMonoidHom (n → 𝔸f E) g))
    (hr_rep : ∀ z ∈ (stdLattice E n).map (DistribSMul.toAddMonoidHom (n → 𝔸f E) g),
      ∃! a : R, z - r a ∈ stdLattice E n) :
    omegaVacuumScale g ≠ 0 ∧ W.ω (1, g) W.vacElem = omegaVacuumScale g • ∑ a : R, W.finHeisenbergOp (r a) W.vacElem := by
  -- Write `r a = g (x a)`. The `x a` represent `Λ` modulo `H = Λ ∩ g⁻¹ Λ`.
  let H : AddSubgroup (stdLattice E n) :=
    ((stdLattice E n).comap g.val.val.mulVecLin).addSubgroupOf (stdLattice E n)
  have h_mem (a : R) : g⁻¹ • r a ∈ stdLattice E n := by
    obtain ⟨v, hv, h⟩ := hr_mem a
    change g • v = r a at h
    simpa [← h] using hv
  let x (a : R) : stdLattice E n := ⟨g⁻¹ • r a, h_mem a⟩
  have hx (a : R) : g.val.val *ᵥ (x a).val = r a :=
    smul_inv_smul g _
  have h_class (a : R) (z : stdLattice E n) :
      (x a : stdLattice E n ⧸ H) = z ↔ g.val.val *ᵥ z.val - r a ∈ stdLattice E n := by
    rw [QuotientAddGroup.eq, ← hx, ← mulVec_sub, sub_eq_neg_add]
    rfl
  have h_bij : Function.Bijective fun a : R ↦ (x a : stdLattice E n ⧸ H) := by
    refine (Function.bijective_iff_existsUnique _).2 fun q ↦ ?_
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
    simp only [h_class]
    exact hr_rep _ ⟨z, z.property, rfl⟩
  refine ⟨by simp [omegaVacuumScale, finMultiplier_ne_zero], ?_⟩
  rw [omega_vacElem_sum, ← finsum_comp _ h_bij, finsum_eq_sum_of_fintype]
  simp [W.finHeisenbergOp_mulVec_out_vacElem (x := x _) rfl, hx, omegaVacuumScale]

section

omit [WeilData E]

/-- Let `i = D.iFin` be the embedding of `V₀` and `k = D.isotropicBasisFin` the isotropic frame. For
`B = i g + k c` with `g` unitary, the adjoint of `B` sends `i w + k b` to `g⁻¹ w`. -/
lemma conjTranspose_mulVec_iFin_add_isotropicBasisFin {D : V.Splitting V₀ p} {g : Gf E n₀}
  {c : Matrix p n₀ (𝔸f E)}
    {B : Matrix n n₀ (𝔸f E)} (hB_def : B = D.iFin * (g : Matrix n₀ n₀ (𝔸f E)) + D.isotropicBasisFin
      * c)
    (w : n₀ → 𝔸f E) (b : p → 𝔸f E) :
    Bᴴ *ᵥ (D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b) = (↑g⁻¹ : Matrix n₀ n₀ (𝔸f E)) *ᵥ w := by
  obtain ⟨h_perp, h_class⟩ : D.isotropicBasisFinᴴ *ᵥ D.finFrameVector 1 1 0 w b = 0 ∧
      D.iFinᴴ *ᵥ D.finFrameVector 1 1 0 w b = w :=
        conjTranspose_isotropicBasisFin_iFin_mulVec_finFrameVector D 0 b w
  rw [← finFrameVector_zero, hB_def, U.inv_val_eq_conjTranspose]
  simp [add_mulVec, ← mulVec_mulVec, h_perp, h_class]

/-- Let `D` be a splitting of `V` over `V₀`, with finite parts `i = D.iFin` of the embedding of `V₀`
and `k = D.isotropicBasisFin` of the isotropic frame. If `g` is unitary and `B = i g + k c` has
entries in `Ô`, then `zeroTermLattice D` contains `g Ô ^ n₀`. -/
lemma map_stdLattice_le_zeroTermLattice {D : V.Splitting V₀ p} {g : Gf E n₀}
    {c : Matrix p n₀ (𝔸f E)} {B : Matrix n n₀ (𝔸f E)}
    (hB_def : B = D.iFin * (g : Matrix n₀ n₀ (𝔸f E)) + D.isotropicBasisFin * c)
      (hB : IsIntMatrix (Ô E) B) :
    (stdLattice E n₀).map (DistribSMul.toAddMonoidHom (n₀ → 𝔸f E) g) ≤ zeroTermLattice D := by
  -- For `x` integral, `B x` is a lattice vector of class `g x`.
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨c *ᵥ x, ?_⟩
  change D.iFin *ᵥ (g : Matrix n₀ n₀ (𝔸f E)) *ᵥ x + D.isotropicBasisFin *ᵥ c *ᵥ x ∈ stdLattice E n
  rw [mulVec_mulVec, mulVec_mulVec, ← add_mulVec, ← hB_def]
  exact hB.mulVec hx

/-- Let `D` be a splitting of `V` over `V₀`, with finite parts `i = D.iFin` of the embedding of `V₀`
and `k = D.isotropicBasisFin` of the isotropic frame. The lattice `zeroTermLattice D` consists of
the `w` with `i w + k b ∈ Ô ^ n` for some `b`. If `g` is unitary and `B = i g + k c` has entries in
`Ô`, then this lattice is `g Ô ^ n₀`: a vector `w` lies in it if and only if `g⁻¹ w ∈ Ô ^ n₀`. -/
lemma mem_zeroTermLattice_iff {D : V.Splitting V₀ p} {g : Gf E n₀} {c : Matrix p n₀ (𝔸f E)}
    {B : Matrix n n₀ (𝔸f E)} (hB_def : B = D.iFin * (g : Matrix n₀ n₀ (𝔸f E)) + D.isotropicBasisFin
      * c)
    (hB : IsIntMatrix (Ô E) B) {w : n₀ → 𝔸f E} :
    w ∈ zeroTermLattice D ↔ (↑g⁻¹ : Matrix n₀ n₀ (𝔸f E)) *ᵥ w ∈ stdLattice E n₀ := by
  constructor
  · -- The integral matrix `Bᴴ` sends a lattice vector of class `w` to `g⁻¹ w`.
    rintro ⟨b, hb⟩
    rw [← conjTranspose_mulVec_iFin_add_isotropicBasisFin hB_def w b]
    exact hB.conjTranspose.mulVec hb
  · exact fun hx ↦ map_stdLattice_le_zeroTermLattice hB_def hB ⟨_, hx, smul_inv_smul g w⟩

end

/-- The finite radical correction to the middle block of the inverse adapted frame.
Rewritten from `New.Seesaw.exists_isIntMatrix_iFin_mul_add_isotropicBasisFin_mul`. -/
def adaptedZeroTermCorrection (c : Matrix n₀ p (𝔸 E)) (g : G E s₀) :
    Matrix p n₀ (𝔸f E) :=
  (cᴴ * stdForm E s₀ * g.adeleMatrix).map snd

/-- The middle block of the inverse adapted frame is integral. The radical correction and the
finite part of the Levi factor give its two summands.
Rewritten from `New.Seesaw.exists_isIntMatrix_iFin_mul_add_isotropicBasisFin_mul`. -/
lemma isIntMatrix_iFin_mul_add_adaptedZeroTermCorrection (D : V.Splitting V₀ p)
    {c : Matrix n₀ p (𝔸 E)} {b : Matrix p p (𝔸 E)} {a : GL p (𝔸 E)}
    {g : G E s₀} {h : G E s} (h_adapted : D.IsAdapted h 1)
    (h_one : 1 = D.radicalElement c b * D.levi (a, g) * h) :
    IsIntMatrix (Ô E) (D.iFin * (g.2 : Matrix n₀ n₀ (𝔸f E)) +
      D.isotropicBasisFin * adaptedZeroTermCorrection c g) := by
  have h_inv : D.radicalElement c b * D.levi (a, g) = h⁻¹ := eq_inv_of_mul_eq_one_left h_one.symm
  set c' : Matrix p n₀ (𝔸 E) := cᴴ * stdForm E s₀ * g.adeleMatrix with hc'
  have h_col : h⁻¹.adeleMatrix * D.iAdelic = D.iAdelic * g.adeleMatrix + D.kAdelic * c' := by
    rw [← h_inv, G.adeleMatrix_mul, Matrix.mul_assoc, levi_mul_iAdelic,
      ← Matrix.mul_assoc, radicalElement_mul_iAdelic, Matrix.add_mul, hc',
        Matrix.mul_assoc D.kAdelic]
  intro i j
  have h_entry : (D.iFin * (g.2 : Matrix n₀ n₀ (𝔸f E)) + D.isotropicBasisFin * c'.map snd) i j =
      ((h⁻¹.adeleMatrix * D.iAdelic) i j).2 := by
    rw [h_col]
    simp [Matrix.mul_apply, Prod.snd_sum]
  change (D.iFin * (g.2 : Matrix n₀ n₀ (𝔸f E)) + D.isotropicBasisFin * c'.map snd) i j ∈ Ô E
  simpa [h_entry, frameAt, Matrix.mul_fromCols] using h_adapted.2 i (Sum.inr j)

omit [WeilData E] in
/-- An integral frame identifies the zero-term lattice with the image of the standard lattice.
Rewritten from `New.Seesaw.exists_zeroTermLattice_eq_map`. -/
lemma zeroTermLattice_eq_map_of_intFrame {D : V.Splitting V₀ p} {g : Gf E n₀}
    {c : Matrix p n₀ (𝔸f E)}
    (hB : IsIntMatrix (Ô E) (D.iFin * (g : Matrix n₀ n₀ (𝔸f E)) + D.isotropicBasisFin * c)) :
    zeroTermLattice D = (stdLattice E n₀).map (DistribSMul.toAddMonoidHom (n₀ → 𝔸f E) g) :=
  le_antisymm (fun w hw ↦ ⟨g⁻¹ • w, (mem_zeroTermLattice_iff rfl hB).1 hw,
    smul_inv_smul g w⟩) (map_stdLattice_le_zeroTermLattice rfl hB)

/-- For a finite point `g` of the unitary group, the image `g Ô ^ n` of the standard lattice is its
own dual: it consists of the `w` with `selfDualAddChar E (x* w) = 1` for all `x` in it. Here
`selfDualAddChar E` is the character of the finite adeles for which `Ô` is self-dual. -/
lemma mem_map_stdLattice_iff_selfDualAddChar (g : Gf E n) {w : n → 𝔸f E} :
    w ∈ (stdLattice E n).map (DistribSMul.toAddMonoidHom (n → 𝔸f E) g) ↔
      ∀ x ∈ (stdLattice E n).map (DistribSMul.toAddMonoidHom (n → 𝔸f E) g),
        selfDualAddChar E (star x ⬝ᵥ w) = 1 := by
  -- The standard lattice is its own dual, and `g` keeps the pairing.
  obtain ⟨v, rfl⟩ : ∃ v : n → 𝔸f E, g • v = w := MulAction.surjective g w
  have h_dot (y : n → 𝔸f E) : star (g • y) ⬝ᵥ g • v = star y ⬝ᵥ v := by
    change star ((g : Matrix n n (𝔸f E)) *ᵥ y) ⬝ᵥ (g : Matrix n n (𝔸f E)) *ᵥ v = star y ⬝ᵥ v
    simp [star_mulVec, ← dotProduct_mulVec, ← U.inv_val_eq_conjTranspose]
  have h_mem : g • v ∈ (stdLattice E n).map (DistribSMul.toAddMonoidHom (n → 𝔸f E) g) ↔
      v ∈ stdLattice E n :=
    AddSubgroup.mem_map_iff_mem (MulAction.injective g)
  rw [h_mem, mem_stdLattice_iff_selfDualAddChar]
  simp [h_dot]

/-- The lattice `L' = zeroTermLattice D` is unimodular: it consists of the `w` with
`selfDualAddChar E (x* w) = 1` for all `x` in `L'`. -/
lemma mem_zeroTermLattice_iff_selfDualAddChar (D : V.Splitting V₀ p) {w : n₀ → 𝔸f E} :
    w ∈ zeroTermLattice D ↔ ∀ x ∈ zeroTermLattice D, selfDualAddChar E (star x ⬝ᵥ w) = 1 := by
  obtain ⟨c, b, a, g, h, h_adapted, h_one⟩ := D.exists_eq_radicalElement_mul_levi_mul_isAdapted 1
  have h_frame := isIntMatrix_iFin_mul_add_adaptedZeroTermCorrection D h_adapted h_one
  have h_map := zeroTermLattice_eq_map_of_intFrame h_frame
  simpa only [h_map] using mem_map_stdLattice_iff_selfDualAddChar g.2

/-- If `L' = zeroTermLattice D` contains the image of the standard lattice under a unitary element,
the two lattices are equal, because each is its own dual. -/
lemma zeroTermLattice_eq_map_of_le (D : V.Splitting V₀ p) {g : Gf E n₀}
    (h_le : (stdLattice E n₀).map (DistribSMul.toAddMonoidHom (n₀ → 𝔸f E) g) ≤
      zeroTermLattice D) :
    zeroTermLattice D = (stdLattice E n₀).map (DistribSMul.toAddMonoidHom (n₀ → 𝔸f E) g) :=
  le_antisymm (fun _ hw ↦ (mem_map_stdLattice_iff_selfDualAddChar g).2 fun x hx ↦
    (mem_zeroTermLattice_iff_selfDualAddChar D).1 hw x (h_le hx)) h_le

/-- For `g` unitary and `Λ` the standard lattice, `g Λ ∩ Λ` has finite index in `g Λ`. -/
lemma relIndex_map_stdLattice_ne_zero (g : Gf E n) :
    (stdLattice E n).relIndex
      ((stdLattice E n).map (DistribSMul.toAddMonoidHom (n → 𝔸f E) g)) ≠ 0 := by
  -- The index is the squared norm of the nonzero number `finMultiplier g`.
  intro h_zero
  have h_norm : ‖finMultiplier g‖ ^ 2 = (stdLattice E n).relIndex
      ((stdLattice E n).map (DistribSMul.toAddMonoidHom (n → 𝔸f E) g)) := by
    rw [norm_finMultiplier_sq, AddSubgroup.relIndex_comap]
    rfl
  simp [h_zero, finMultiplier_ne_zero] at h_norm

/-- The finite zero-term coefficient in the lattice translates of the vacuum.
Rewritten from `New.Seesaw.exists_zeroTermFin_vacElem_eq_sum`. -/
noncomputable def zeroTermVacuumScale (D : V.Splitting V₀ p) (gₐ : G E s) (g : Gf E n₀) : ℂ :=
  omegaVacuumCoefficient g (zeroTermFinAt D gₐ V.vacElem) * omegaVacuumScale g

/-- Let `D` be a splitting of `V` over `V₀`, with embedding `i = D.iFin` and isotropic frame
`k = D.isotropicBasisFin`. Let `L' = zeroTermLattice D` be the lattice of the `w` with
`i w + k b ∈ Ô ^ n` for some `b`, and let the `r a` be representatives of `L'` modulo `L' ∩ Ô ^ n₀`.
Then `zeroTermFinAt D g` sends the vacuum of `V` to a nonzero multiple of the sum of the finite
Heisenberg translates of the vacuum of `V₀` by the `r a`.
Rewritten from `New.Seesaw.exists_zeroTermFin_vacElem_eq_sum`. -/
lemma zeroTermVacuumScale_spec (D : V.Splitting V₀ p) (gₐ : G E s)
    (hgₐ : D.IsAdapted gₐ 1) (g : Gf E n₀)
    (hg : zeroTermLattice D = (stdLattice E n₀).map (DistribSMul.toAddMonoidHom (n₀ → 𝔸f E) g))
    {R : Type*} [Fintype R] {r : R → n₀ → 𝔸f E} (hr_mem : ∀ a : R, r a ∈ zeroTermLattice D)
    (hr_rep : ∀ z ∈ zeroTermLattice D, ∃! a : R, z - r a ∈ stdLattice E n₀) :
    zeroTermVacuumScale D gₐ g ≠ 0 ∧ zeroTermFinAt D gₐ V.vacElem =
      zeroTermVacuumScale D gₐ g • ∑ a : R, V₀.finHeisenbergOp (r a) V₀.vacElem := by
  -- A vector fixed by the translations by `L' = g L°` is a multiple of `ω g` of the vacuum.
  let C := omegaVacuumCoefficient g (zeroTermFinAt D gₐ V.vacElem)
  have hC : zeroTermFinAt D gₐ V.vacElem = C • V₀.ω (1, g) V₀.vacElem :=
    omegaVacuumCoefficient_spec (zeroTermFinAt_mem_finitePart D gₐ hgₐ vacElem_mem_finitePart) fun x hx ↦
      finHeisenbergOp_zeroTermFin_vacElem D gₐ (hg.ge ⟨x, hx, rfl⟩)
  have hC_ne : C ≠ 0 := fun hC_zero ↦ zeroTermFin_vacElem_ne_zero D gₐ hgₐ (by rw [hC, hC_zero, zero_smul])
  rw [hg] at hr_mem hr_rep
  obtain ⟨hc_ne, hc⟩ := omegaVacuumScale_spec V₀ hr_mem hr_rep
  refine ⟨mul_ne_zero hC_ne hc_ne, ?_⟩
  change _ = (C * omegaVacuumScale g) • _
  rw [hC, hc, mul_smul]

open scoped Classical in
/-- The phase for a finite vacuum translate under the zero term. The two character factors
come from shifting the input and output by their respective lattice vectors.
Rewritten from `New.Seesaw.exists_zeroTermFin_finHeisenbergOp_eq_smul`. -/
noncomputable def zeroTermFinVacuumPhase (D : V.Splitting V₀ p) (gₐ : G E s) (g : Gf E n₀)
    (B : Matrix n n₀ (𝔸f E)) (rows : List n) (cols : List p)
    (hr : ∀ i, i ∈ rows) (hc : ∀ i, i ∈ cols) (hn : cols.Nodup) (y : n → 𝔸f E) : ℂ :=
  if zeroTermFinAt D gₐ (V.finHeisenbergOp y V.vacElem) = 0 then 0 else
    let f := zeroTermFinVacuumComponents D rows cols hr hc hn y
    let x := g.val.val *ᵥ Bᴴ *ᵥ f.1
    vacuumShiftPhase y (-f.1) * selfDualAddChar E (star traceOneAdele * star x ⬝ᵥ f.2.1)

/-- An integral lifting matrix gives the zero term by the lattice-shift phase and a translate of
the zero term of the vacuum. -/
lemma zeroTermFinVacuumPhase_spec {D : V.Splitting V₀ p} (gₐ : G E s) {g : Gf E n₀}
    {c : Matrix p n₀ (𝔸f E)} {B : Matrix n n₀ (𝔸f E)}
    (hB_def : B = D.iFin * (g : Matrix n₀ n₀ (𝔸f E)) + D.isotropicBasisFin * c)
    (hB : IsIntMatrix (Ô E) B) (rows : List n) (cols : List p)
    (hr : ∀ i, i ∈ rows) (hc : ∀ i, i ∈ cols) (hn : cols.Nodup) (y : n → 𝔸f E) :
    let ζ := zeroTermFinVacuumPhase D gₐ g B rows cols hr hc hn y
    (ζ = 0 ∨ IsOfFinOrder ζ) ∧ zeroTermFinAt D gₐ (V.finHeisenbergOp y V.vacElem) =
      ζ • V₀.finHeisenbergOp (g.val.val *ᵥ Bᴴ *ᵥ y) (zeroTermFinAt D gₐ V.vacElem) := by
  dsimp only
  by_cases h_zero : zeroTermFinAt D gₐ (V.finHeisenbergOp y V.vacElem) = 0
  · rw [zeroTermFinVacuumPhase, ite_eq_left h_zero, h_zero]
    exact ⟨Or.inl rfl, (zero_smul ℂ _).symm⟩
  rw [zeroTermFinVacuumPhase, ite_eq_right h_zero]
  let f := zeroTermFinVacuumComponents D rows cols hr hc hn y
  let x := g.val.val *ᵥ Bᴴ *ᵥ f.1
  obtain ⟨hl, h_eq⟩ := zeroTermFinVacuumComponents_spec D gₐ rows cols hr hc hn h_zero
  obtain ⟨hζ, h_class⟩ := zeroTermFin_finHeisenbergOp_add_spec D gₐ f.2.1 f.2.2 hl
  change y = D.iFin *ᵥ f.2.1 + D.isotropicBasisFin *ᵥ f.2.2 + f.1 at h_eq
  rw [← h_eq] at h_class hζ
  -- The projected vectors differ by the image of the lattice component of the input.
  have hx : x ∈ zeroTermLattice D := by
    have h_int : Bᴴ *ᵥ f.1 ∈ stdLattice E n₀ := hB.conjTranspose.mulVec hl
    simpa [x, mem_zeroTermLattice_iff hB_def hB] using h_int
  have h_sum : g.val.val *ᵥ Bᴴ *ᵥ y = f.2.1 + x := by
    conv_lhs => rw [h_eq]
    rw [mulVec_add, conjTranspose_mulVec_iFin_add_isotropicBasisFin hB_def, mulVec_add]
    simp [x]
  refine ⟨Or.inr (hζ.mul (isOfFinOrder_ψf _)), ?_⟩
  rw [h_class, h_sum, mul_smul, ← V₀.finHeisenbergOp_finHeisenbergOp,
    finHeisenbergOp_zeroTermFin_vacElem D gₐ hx]

end FiniteZeroTerm

/-!
## Grade zero parts and equivariant splittings of the seesaw

Three hermitian spaces `V, V', V''` are each presented (`New.Grading`) as a definite part `X`, `X'`,
`X₀` plus a string of basis vectors. They are graded by `New.Grading.gradeOf`, which is zero on the
definite part. The three unitary groups act on data on `Hom (V', V⁻ ⊕ V'')` by
`New.Seesaw.tripleWeil`. For a splitting `D` of a space (`New.Space.Splitting`), `D.zeroTerm` is the
constant term along its isotropic frame, and `New.Seesaw.zeroTermFinAt D g` is its finite part.
-/

section EdgePair

open Matrix Kronecker Space Fintype Function Exchange Grading Splitting

variable {E ι ι' ι'' X X' X'' X₀ q : Type} [Field E] [CMType E] [WeilData E] [Fintype ι]
  [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype ι''] [DecidableEq ι''] [Fintype X]
  [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X''] [Fintype X₀]
  [DecidableEq X₀] [Fintype q] [DecidableEq q] {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ}
  {s s' s'' : ℕ} {V : Space E ι ε} {V' : Space E ι' ε'} {V'' : Space E ι'' ε''} {N p : E}
  (Y : Grading V N X s) (Y' : Grading V' N X' s') (Y'' : Grading V'' N X₀ s'')

variable (V V'') in
/-- For integer weights (grades) on the basis of `V`, with `V.J` pairing only opposite weights: a
rational isometry from `V''` onto the span of the basis vectors of weight zero. -/
structure GradeZeroPart (wt : ι → ℤ) where
  /-- An injection that labels the indices of grade zero by the basis indices of `V''`. -/
  index : ι'' ↪ ι
  /-- The image of the injection is the set of indices of grade zero. -/
  mem_range_index (incl : ι) : incl ∈ Set.range index ↔ wt incl = 0
  /-- The matrix of the inclusion of `V''` in `V`. -/
  incl : Matrix ι ι'' E
  /-- The inclusion has no component along basis vectors of nonzero grade. -/
  incl_eq_zero (a : ι) (b : ι'') : wt a ≠ 0 → incl a b = 0
  /-- The inclusion pulls the Gram matrix of `V` back to that of `V''`. -/
  gram_incl : inclᴴ * V.J * incl = V''.J
  /-- The Gram matrix of `V` pairs two basis vectors only if their grades add up to zero. -/
  grade_add_eq_zero (a b : ι) : V.J a b ≠ 0 → wt a + wt b = 0

omit [WeilData E] in
/-- In rational coordinates, a pair of unitary points acts on `V ⊕ V'` by a block diagonal
matrix. -/
lemma ratCoordMatrix_sum (g : G E ε × G E ε') :
    (V.sum V').ratCoordMatrix (.sum g) =
      fromBlocks (V.ratCoordMatrix g.1) 0 0 (V'.ratCoordMatrix g.2) := by
  simp [ratCoordMatrix_eq, sum, blockGL, fromBlocks_multiply]

variable {w : ι → ℤ} (X'' q)

section

omit [WeilData E]

/-- The Gram matrix of `V` vanishes at two indices whose weights are not opposite. -/
lemma GradeZeroPart.J_eq_zero_of_add_ne_zero (Z : GradeZeroPart V V'' w) {a b : ι}
    (hab : w a + w b ≠ 0) : V.J a b = 0 :=
  by_contra fun h_ne ↦ hab (Z.grade_add_eq_zero a b h_ne)

/-- The Gram matrix pairs weight `a` only with weight `-a`, so it intertwines the projections to the
positive and to the negative weights. -/
lemma GradeZeroPart.proj_pos_mul_J (Z : GradeZeroPart V V'' w) :
    (diagonal fun i : ι ↦ if 0 < w i then 1 else 0) * V.J =
      V.J * diagonal fun i : ι ↦ if w i < 0 then 1 else 0 := by
  ext a b
  by_cases hab : w a + w b = 0
  · simp [show 0 < w a ↔ w b < 0 by omega]
  · simp [Z.J_eq_zero_of_add_ne_zero hab]

/-- The inverse of the Gram matrix of `V` vanishes at two indices of positive weight. -/
lemma GradeZeroPart.inv_J_apply_eq_zero_of_pos (Z : GradeZeroPart V V'' w) {a b : ι} (ha : 0 < w a)
    (hb : 0 < w b) : V.J⁻¹ a b = 0 := by
  set P : Matrix ι ι E := diagonal fun i : ι ↦ if 0 < w i then 1 else 0 with hP
  set Q : Matrix ι ι E := diagonal fun i : ι ↦ if w i < 0 then 1 else 0 with hQ
  have h_conj : V.J⁻¹ * P = Q * V.J⁻¹ := calc
    V.J⁻¹ * P = V.J⁻¹ * (P * V.J * V.J⁻¹) := by simp [Matrix.mul_assoc]
    _ = Q * V.J⁻¹ := by simp [show P * V.J = V.J * Q from Z.proj_pos_mul_J, Matrix.mul_assoc]
  simpa [hP, hQ, hb, ha.not_gt] using congr_fun₂ h_conj a b

/-- There are as many basis indices of positive weight as of negative weight. -/
lemma GradeZeroPart.card_pos_eq_card_neg (Z : GradeZeroPart V V'' w) :
    Fintype.card {i : ι // 0 < w i} = Fintype.card {i : ι // w i < 0} := by
  -- The two projections are conjugate by `V.J`, so they have the same trace.
  set P : Matrix ι ι E := diagonal fun i : ι ↦ if 0 < w i then 1 else 0 with hP
  set Q : Matrix ι ι E := diagonal fun i : ι ↦ if w i < 0 then 1 else 0 with hQ
  have h_trace : trace P = trace Q := calc
    trace P = trace (P * V.J * V.J⁻¹) := by simp [Matrix.mul_assoc]
    _ = trace Q := by simp [show P * V.J = V.J * Q from Z.proj_pos_mul_J, trace_mul_comm _ V.J⁻¹]
  simpa [hP, hQ, card_subtype] using h_trace

end

/-- The splitting of `V` over its weight-zero part `V''` whose isotropic frame `k` consists of the
basis vectors of positive weight; `inclMatrix E u` has the basis vectors `e_{u j}` as columns. -/
def GradeZeroPart.splitting (Z : GradeZeroPart V V'' w) :
    V.Splitting V'' {i : ι // 0 < w i} where
  k := inclMatrix E (Subtype.val : {i : ι // 0 < w i} → ι)
  l := V.J⁻¹ * inclMatrix E (Subtype.val : {i // 0 < w i} → ι)
  i := Z.incl
  gram_kk := by
    simp [inclMatrix, ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply]
    grind [→ Z.grade_add_eq_zero]
  gram_ll := by
    simpa [Matrix.mul_assoc, V.isHermitian_J.inv.eq, ← ext_iff, inclMatrix, Matrix.mul_apply,
      Matrix.one_apply] using fun a ha b hb ↦ Z.inv_J_apply_eq_zero_of_pos ha hb
  gram_lk := by
    simp [Matrix.mul_assoc, V.isHermitian_J.inv.eq, inclMatrix, ← Matrix.ext_iff, Matrix.mul_apply,
      Matrix.one_apply]
  gram_ii := Z.gram_incl
  gram_ik := by
    simp [inclMatrix, ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply]
    grind +splitImp [→ Z.grade_add_eq_zero, Z.incl_eq_zero, star_zero, Finset.sum_eq_zero]
  gram_il := by
    simp [Matrix.mul_assoc, inclMatrix, ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply]
    grind [Z.incl_eq_zero]
  card_eq := by
    -- Count the indices by the sign of their weight.
    have h_total : Fintype.card ι = Fintype.card {i : ι // w i = 0} +
        (Fintype.card {i : ι // w i < 0} + Fintype.card {i : ι // 0 < w i}) := by
      simp [SignType.univ_eq, sign_eq_one_iff, sign_eq_neg_one_iff, card_subtype,
        ← card_congr (.sigmaFiberEquiv (SignType.sign ∘ w))]
    have h_zero : Fintype.card {i : ι // w i = 0} = Fintype.card ι'' := by
      simp [card_subtype, ← Z.mem_range_index, ← card_range Z.index]
    have h_pos_neg : Fintype.card {i : ι // 0 < w i} = Fintype.card {i : ι // w i < 0} :=
      Z.card_pos_eq_card_neg
    omega

/-- If `V''` is the weight-zero part of `V`, all weights are even and `Y'` has a string of even
length, then `Hom(X', V'')` is the weight-zero part of `Hom(V', V)`. -/
def GradeZeroPart.hom (Z : GradeZeroPart V V'' w) (hs' : Even s') (hw : ∀ i : ι, Even (w i)) :
    GradeZeroPart (V'.hom V) ((stdSpace E X').hom V'') fun r : ι × ι' ↦ w r.1 - Y'.gradeOf r.2 where
  index := Z.index.prodMap (.trans .inl Y'.indexEquiv.toEmbedding)
  mem_range_index := by
    -- On the string of `V'` the weights are odd, as `s'` is even, so they differ from those of `V`.
    simp [reindex_equiv Y'.indexEquiv]
    grind [GradeZeroPart]
  incl := Z.incl ⊗ₖ inclMatrix E (Y'.indexEquiv ∘ Sum.inl)
  incl_eq_zero := by
    simp [reindex_equiv Y'.indexEquiv, inclMatrix, Matrix.one_apply]
    grind [Z.incl_eq_zero]
  gram_incl := by
    simp [hom_J, Z.gram_incl, Y'.J_inv_eq_gradedGram, inclMatrix, conjTranspose_kronecker, eq_comm,
      ← mul_kronecker_mul, ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply, gradedGram]
  grade_add_eq_zero := by
    simp [hom_J, Y'.J_inv_eq_gradedGram, gradedGram, reindex_equiv Y'.indexEquiv]
    grind [GradeZeroPart]

/-! ### Pairs of consecutive edges -/

/-- The adelic map (T*, T') from V' to V⁻ ⊕ V'', where T* is the adjoint of
`T = Y.stringMap Y' : V → V'` and `T' = Y'.stringMap Y'' : V' → V''`. -/
def stackedStringMap : Matrix (ι ⊕ ι'') ι' (𝔸 E) :=
  fromRows (V.formAdjoint V' (Y.stringMap Y')) (Y'.stringMap Y'')

/-- The finite part of `New.Seesaw.stackedStringMap`, in the frame coordinates of Hom(V', V⁻ ⊕ V''),
multiplied by α⁻¹. -/
def stackedStringMapFin : (ι ⊕ ι'') × ι' → 𝔸f E :=
  finCoord (V'.homAtPoint (flipSum V V'') (stackedStringMap Y Y' Y''))

omit [WeilData E] in
/-- The map `Y.stringMap Y'` kills `X` and has image in the string, so the groups of `X`, `X'` fix
it. -/
lemma inclX_mul_stringMap_mul_inclX_inv (g : G E (1 : X → ℤˣ)) (g' : G E (1 : X' → ℤˣ)) :
    V'.ratCoordMatrix (Y'.inclX g') * Y.stringMap Y' * V.ratCoordMatrix (Y.inclX g)⁻¹ =
      Y.stringMap Y' := by
  simp [← map_inv, stringMap, reindex_equiv Y.indexEquiv, reindex_equiv Y'.indexEquiv,
    ratCoordMatrix_inclX, ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply]

/-- The strings of `Y`, `Y'`, `Y''` have lengths `s`, `s - 1` and `s - 1 - 1` (truncated
subtraction) with `s` odd, and `Y` and `Y'` have the same constant `genericConst`. -/
structure HasConsecutiveStrings (Y : Grading V N X s) (Y' : Grading V' N X' s')
    (Y'' : Grading V'' N X₀ s'') : Prop where
  /-- The string of `Y` has odd length. -/
  odd_length : Odd s
  /-- The string of `Y'` is one shorter than that of `Y`. -/
  length_middle : s' = s - 1
  /-- The string of `Y''` is one shorter than that of `Y'`, or both are empty. -/
  length_last : s'' = s' - 1
  /-- The gradings `Y` and `Y'` have the same constant for the generic character. -/
  c_eq : Y'.genericConst = Y.genericConst

/-- Data for two consecutive lifts Y → Y' → Y'' with consecutive strings
(`New.Seesaw.HasConsecutiveStrings`) and `card ι + card ι''` even. It identifies the grade-zero part
of V⁻ ⊕ V'' with X⁻ ⊕ X'' plus q hyperbolic planes, compatibly with U(X) × U(X₀) and with
`stackedStringMap`. -/
structure DoubleLiftData extends HasConsecutiveStrings Y Y' Y'' where
  /-- The part of grade zero of `V⁻ ⊕ V''` is the sum of hyperbolic planes indexed by `q` and of
  `I_X⁻ ⊕ I_{X''}`. -/
  zeroPart : GradeZeroPart (flipSum V V'')
    (hyperbolicSum q (flipSum (stdSpace E X) (stdSpace E X''))) (Y.gradeOf ⊕ᵥ Y''.gradeOf)
  /-- The dimensions of `V` and `V''` have even sum. -/
  even_card_add : Even (card ι + card ι'')
  /-- A homomorphism from the adelic unitary group of `I_{X₀}` to that of `I_{X''}`. -/
  embX : G (n := X₀) E 1 →* G (n := X'') E 1
  /-- The homomorphism preserves determinants. -/
  det_embX (k : G E (1 : X₀ → ℤˣ)) : (embX k).det = k.det
  /-- The inclusion of the part of grade zero intertwines `(g, k)`, acting on `V⁻ ⊕ V''` through `X`
  and `X₀`, with the element that is `1` on the planes, `g` on `X` and the image of `k` under the
  homomorphism on `X''`. -/
  intertwines (g : G E (1 : X → ℤˣ)) (k : G E (1 : X₀ → ℤˣ)) :
    fromBlocks (V.ratCoordMatrix (Y.inclX g)) 0 0 (V''.ratCoordMatrix (Y''.inclX k)) *
        zeroPart.incl.map toAdele = zeroPart.incl.map toAdele *
      (G.sum (s := hyperbolicSigns q) (1, G.sum (g.neg, embX k))).adeleMatrix
  /-- An injection of `q` into the basis indices of `V'` of grade one. -/
  gradeOne : q ↪ {l // Y'.gradeOf l = 1}
  /-- In the rows of grade zero, column `gradeOne k` of `stackedStringMap Y Y' Y''` is
  `Y'.genericConst` times the included second basis vector of the `k`-th plane. The columns outside
  the image of `gradeOne` vanish. -/
  stackedStringMap_apply (a : (q ⊕ q) ⊕ X ⊕ X'') (l : ι') :
    stackedStringMap Y Y' Y'' (zeroPart.index a) l = ∑ k : q, if l = gradeOne k then
      toAdele (zeroPart.incl (zeroPart.index a) (Sum.inl (Sum.inr k)) * Y'.genericConst) else 0

variable {X'' q Y Y' Y''}

namespace DoubleLiftData

/-! ### The finite evaluation and its equivariance -/

omit [Fintype X'] in
/-- The string of the middle grading `Y'` has even length, as `s' = s - 1` with `s` odd. -/
lemma even_length_middle (D : DoubleLiftData X'' q Y Y' Y'') : Even s' := by
  simpa only [D.length_middle] using D.odd_length.tsub_odd odd_one

omit [Fintype X'] in
/-- All grades on `V⁻ ⊕ V''` are even: the string of `Y` has odd length, and that of `Y''` has odd
length or is empty. -/
lemma even_gradeOf (D : DoubleLiftData X'' q Y Y' Y'') (i : ι ⊕ ι'') :
    Even ((Y.gradeOf ⊕ᵥ Y''.gradeOf) i) := by
  obtain ⟨h_odd, h_middle, h_last⟩ : Odd s ∧ s' = s - 1 ∧ s'' = s' - 1 :=
    ⟨D.odd_length, D.length_middle, D.length_last⟩
  revert i
  simp [reindex_equiv Y.indexEquiv, reindex_equiv Y''.indexEquiv]
  grind

/-- For a pair `D` of consecutive lifts, `Hom(X', Z)` is the part of grade zero of
`Hom(V', V⁻ ⊕ V'')`, where `Z` is the part of grade zero of `V⁻ ⊕ V''`. -/
def homZeroPart (D : DoubleLiftData X'' q Y Y' Y'') :
    GradeZeroPart (V'.hom (flipSum V V''))
      ((stdSpace E X').hom (hyperbolicSum q (flipSum (stdSpace E X) (stdSpace E X''))))
      fun r : (ι ⊕ ι'') × ι' ↦ (Y.gradeOf ⊕ᵥ Y''.gradeOf) r.1 - Y'.gradeOf r.2 :=
  D.zeroPart.hom Y' D.even_length_middle D.even_gradeOf

/-- The splitting of Hom(V', V⁻ ⊕ V'') that removes first the maps of nonzero degree, then the
maps into the hyperbolic planes, leaving Hom(X', X⁻ ⊕ X''). -/
def splitting (D : DoubleLiftData X'' q Y Y' Y'') : (V'.hom (flipSum V V'')).Splitting
    ((stdSpace E X').hom (flipSum (stdSpace E X) (stdSpace E X'')))
    ({i : (ι ⊕ ι'') × ι' // 0 < (Y.gradeOf ⊕ᵥ Y''.gradeOf) i.1 - Y'.gradeOf i.2} ⊕ q × X') :=
  D.homZeroPart.splitting.comp ((removePlanes q _).homTarget (stdSpace E X'))

/-- The adapted point for a pair of consecutive lifts in the supplied orders. -/
def evaluationPoint (D : DoubleLiftData X'' q Y Y' Y'')
    (ambient : ((ι ⊕ ι'') × ι') ↪ ℕ) (x : X ↪ ℕ) (x' : X' ↪ ℕ) (x'' : X'' ↪ ℕ)
    (plane : q ↪ ℕ) : G E (homSigns ε' (-ε ⊕ᵥ ε'')) :=
  orderedZeroTermPoint D.splitting ambient
    (sumIndexNumber ((Function.Embedding.subtype _).trans ambient) (productIndexNumber plane x'))
    (productIndexNumber (sumIndexNumber x x'') x')

lemma evaluationPoint_isAdapted (D : DoubleLiftData X'' q Y Y' Y'')
    (ambient : ((ι ⊕ ι'') × ι') ↪ ℕ) (x : X ↪ ℕ) (x' : X' ↪ ℕ) (x'' : X'' ↪ ℕ)
    (plane : q ↪ ℕ) : D.splitting.IsAdapted (D.evaluationPoint ambient x x' x'' plane) 1 :=
  orderedZeroTermPoint_isAdapted D.splitting _ _ _

open scoped TensorProduct in
/-- The linear map on joined finite data for `Hom(V, V')` and `Hom(V', V'')`. It translates by (T*,
T'), takes the finite constant term at the adapted point `gₐ` along
`New.Seesaw.DoubleLiftData.splitting`, and splits the result by a left inverse of `arrowTensor`
into data for `Hom(X, X')` and `Hom(X', X'')`. -/
def finEval (D : DoubleLiftData X'' q Y Y' Y'')
    (gₐ : G E (homSigns ε' (-ε ⊕ᵥ ε''))) : 𝒮 (V'.hom (flipSum V V'')) →ₗ[ℂ]
    ((stdSpace E X).hom (stdSpace E X')).finitePart ⊗[ℂ]
      ((stdSpace E X').hom (stdSpace E X'')).finitePart :=
  arrowTensor.leftInverse ∘ₗ
    (zeroTermFinAt D.splitting gₐ ∘L finHeisenbergOp _ (stackedStringMapFin Y Y' Y'')).toLinearMap

/-- `arrowTensor` applied to `D.finEval gₐ (arrowProduct Φ.val Ψ.val)` equals `zeroTermFinAt D.splitting gₐ`
of `arrowProduct Φ.val Ψ.val` after the finite Heisenberg operator of `stackedStringMapFin Y Y' Y''`
on `Hom(V', V⁻ ⊕ V'')` is applied to it. -/
lemma arrowTensor_finEval (D : DoubleLiftData X'' q Y Y' Y'')
    (gₐ : G E (homSigns ε' (-ε ⊕ᵥ ε''))) (hgₐ : D.splitting.IsAdapted gₐ 1)
    (Φ : (V.hom V').finitePart)
    (Ψ : (V'.hom V'').finitePart) :
    arrowTensor (D.finEval gₐ (arrowProduct Φ.val Ψ.val)) = zeroTermFinAt D.splitting gₐ
      ((V'.hom (flipSum V V'')).finHeisenbergOp (stackedStringMapFin Y Y' Y'')
        (arrowProduct Φ.val Ψ.val)) :=
  -- `arrowTensor.leftInverse` inverts `arrowTensor` on its range, the finite part `finitePart`,
  -- which `finHeisenbergOp` and `zeroTermFinAt` preserve.
  LeftInverse.rightInvOn_range leftInverse_arrowTensor <| range_arrowTensor.ge <|
    zeroTermFinAt_mem_finitePart D.splitting gₐ hgₐ <|
      finHeisenbergOp_mem_finitePart _ (range_arrowTensor.le ⟨Φ ⊗ₜ Ψ, rfl⟩)

open Finset in
/-- Let `Z` identify `V''` with the part of weight zero of `V` for even weights `w`: `Z.incl` is the
inclusion, and `ε`, `ε''` are the signs of the two forms at the infinite places. Let `Y'` present
`V'` as the definite space on `X'` plus a string of `s'` further basis vectors, `s'` even, with
`Y'.inclX` the embedding of `U(X')` in `U(V')`. Suppose that, in rational coordinates
(`ratCoordMatrix`), `g` is the identity away from weight zero and acts as `g₀` on `V''`. Then
`Z.hom Y' hs' hw` identifies `Hom (X', V'')` with the part of weight zero of `Hom (V', V)`, and the
zero term along the resulting splitting carries the Weil operator of `(Y'.inclX h, g)` to that of
`(h, g₀)`, times `υ(det g ^ (s' / 2) * (det h)⁻¹ ^ r)⁻¹`. Here `r` is the number of indices of
positive weight and `υ` is the splitting character on the norm-one ideles (`upsilonU1`). -/
lemma _root_.New.Seesaw.GradeZeroPart.zeroTerm_hom_omega (Z : GradeZeroPart V V'' w) (hs' : Even s')
    (hw : ∀ i : ι, Even (w i)) {g : G E ε} {g₀ : G E ε''}
    (h_id : ∀ i l : ι, w i ≠ 0 ∨ w l ≠ 0 → V.ratCoordMatrix g i l = if i = l then 1 else 0)
    (h_comm : V.ratCoordMatrix g * Z.incl.map toAdele = Z.incl.map toAdele * V''.ratCoordMatrix g₀)
    (h : G E (1 : X' → ℤˣ)) (f : 𝒮 (V'.hom V)) :
    (Z.hom Y' hs' hw).splitting.zeroTerm (ω (V'.hom V) (G.onHom (Y'.inclX h, g)) f) =
      (WeilData.upsilonU1.val (g.det ^ (s' / 2) * h.det⁻¹ ^ #{i : ι | 0 < w i}) : ℂ)⁻¹ •
        ω ((stdSpace E X').hom V'') (G.onHom (h, g₀)) ((Z.hom Y' hs' hw).splitting.zeroTerm f) := by
  -- On the columns of positive weight, `G.onHom (Y'.inclX h, g)` agrees with a product `C` of two
  -- block diagonal matrices: `g` acts where the weight of `Y'` is negative, `h⁻¹` where `0 < w`.
  -- The scalar of `zeroTerm_omega_of_inclMatrix` is then the inverse of `upsilonU1` at `det C`.
  let C : Matrix (ι × ι') (ι × ι') (𝔸 E) :=
    blockDiagonal (fun l ↦ if Y'.gradeOf l < 0 then V.ratCoordMatrix g else 1) *
      (blockDiagonal fun i ↦ if 0 < w i then (V'.ratCoordMatrix (Y'.inclX h⁻¹))ᵀ
        else 1).submatrix .swap .swap
  refine zeroTerm_omega_of_inclMatrix (Z.hom Y' hs' hw).splitting rfl (C := C) ?_ ?_ ?_ ?_ f
  -- Split the indices of `V'` along `Y'.indexEquiv` and compare the entries by `h_id`. The second
  -- goal says that `C - 1` vanishes where the row weight is at most `0` and at most the column's.
  iterate 2
    · simp [C, ↓reindex_equiv Y'.indexEquiv, ↓@Sum.forall X', ← map_inv, sum_prod_type, HasDegreeGe,
        blockDiagonal_apply, Matrix.ite_apply, ratCoordMatrix_inclX, Matrix.mul_apply,
        Matrix.one_apply, sub_eq_zero]
      grind
  · -- The weight of `Y'` is negative at `j = s' / 2` indices.
    obtain ⟨j, rfl⟩ := hs'
    simp (disch := omega) [C, det_blockDiagonal _, ↓reindex_equiv Y'.indexEquiv, ↓prod_sum_type,
      ↓Fin.prod_univ_add, prod_ite, ite_eq_right, ← two_mul, apply_ite Matrix.det,
      det_ratCoordMatrix, ← Equiv.coe_prodComm, -inv_pow, det_inclX]
  · -- On the rows of weight `≤ 0` the embedding of the zero part intertwines, by `h_comm`.
    simp [← Matrix.ext_iff, Matrix.mul_apply] at h_comm
    simp [HasDegreeGe, GradeZeroPart.splitting, GradeZeroPart.hom, ↓reindex_equiv Y'.indexEquiv,
      ← map_inv, ← sum_mul, sum_prod_type, ← mul_right_comm _ (toAdele _), apply_ite toAdele,
      ← mul_assoc, h_comm, ratCoordMatrix_inclX, inclMatrix, Matrix.mul_apply, Matrix.one_apply]

open Finset in
/-- Let `Y`, `Y'`, `Y''` present hermitian spaces `V`, `V'`, `V''` as definite spaces on `X`, `X'`,
`X₀` plus strings of `s` (odd), `s' = s - 1` and `s'' = s - 1 - 1` further basis vectors. The data
`D` of this pair of steps identify the part of weight zero of `V⁻ ⊕ V''` with `X⁻ ⊕ X''` plus
hyperbolic planes indexed by `q`, and map `U(X₀)` to `U(X'')` by `D.embX`. For characters `a`, `b`
of `[U(1)]`, the operator `tripleWeil a b (g, g', k)` on `Hom (V', V⁻ ⊕ V'')` is the Weil operator
of `(g', g ⊕ k)` times three scalar characters: that of `(g, g')` made from `a`, that of `(g', k)`
made from `b`, and one made from the splitting character `υ` and the ranks of `V'` and `V`.

The zero term along `D.splitting`, down to `Hom (X', X⁻ ⊕ X'')`, carries this operator at
`(g, g', k)`, embedded by `inclX`, to the same operator of the definite spaces at
`(g, g', D.embX k)`, with no further scalar. -/
lemma zeroTerm_splitting_tripleWeil (D : DoubleLiftData X'' q Y Y' Y'') (a b : AutChar E)
    (g : G E (1 : X → ℤˣ)) (g' : G E (1 : X' → ℤˣ)) (k : G E (1 : X₀ → ℤˣ))
    (f : 𝒮 (V'.hom (flipSum V V''))) :
    D.splitting.zeroTerm (tripleWeil a b (Y.inclX g, Y'.inclX g', Y''.inclX k) f) =
      tripleWeil a b (g, g', D.embX k) (D.splitting.zeroTerm f) := by
  -- The constant term is taken in two stages: to the part of weight zero
  -- (`GradeZeroPart.zeroTerm_hom_omega`), then off the hyperbolic planes
  -- (`homTarget_zeroTerm_pairWeil`). Each stage gives a power of `upsilonU1`; the ranks make the
  -- exponents on both sides agree. For example, let the ranks of `V'`, `X`, `X'`, `X''` be even and
  -- those of `V`, `V''` odd, and let `χ`, `χ''` be the base changes of `a`, `b`. The splitting
  -- characters (source, target) are `(χ⁻¹, χ⁻¹ υ)` for `V' → V⁻` and `(χ'', χ'' υ⁻¹)` for
  -- `V' → V''`, but `(χ⁻¹, χ⁻¹)` for `X' → X⁻` and `(χ'', χ'')` for `X' → X''`; in the product of
  -- the characters of the targets `υ` cancels.
  let r := G.sum (g.neg, D.embX k)
  let P := removePlanes q (flipSum (stdSpace E X) (stdSpace E X''))
  let r' := G.sum (s := hyperbolicSigns q) (1, r)
  obtain ⟨h_k, h_i⟩ : r'.adeleMatrix * P.kAdelic = P.kAdelic ∧
      r'.adeleMatrix * P.iAdelic = P.iAdelic * r.adeleMatrix := by
    constructor <;> simp [P, r', kAdelic, iAdelic, Space.ratMap, removePlanes, hyperbolicSum, sum,
      blockGL, -coe_units_inv, fromRows_map, fromBlocks_mul_fromRows, fromBlocks_multiply]
  have h_planes : ∀ f, (P.homTarget (stdSpace E X')).zeroTerm (ω _ (.onHom (g', r')) f) =
      ((WeilData.upsilonU1.1 g'.det).1 : ℂ) ^ card q •
        ω _ (.onHom (g', r)) ((P.homTarget (stdSpace E X')).zeroTerm f) := by
    simpa [pairWeil, inv_smul_eq_iff₀, r'] using P.homTarget_zeroTerm_pairWeil (stdSpace E X')
      1 1 r' r 1 (by simp [ActsOnFrame, h_k]) (by simp [h_i]) g'
  have h_det : (G.sum ((Y.inclX g).neg, Y''.inclX k)).det = (Y.inclX g).det * (Y''.inclX k).det :=
    Subtype.ext (by simp)
  simp only [splitting, homZeroPart, tripleWeil, _root_.smul_apply, map_smul, zeroTerm_comp]
  rw [GradeZeroPart.zeroTerm_hom_omega, h_det, map_smul, h_planes]
  · -- Only the scalars remain: the exponents of `upsilonU1` at the three determinants match by the
    -- rank formulas, as `s'` and `card ι + card ι''` are even.
    have h_rank : card (ι ⊕ ι'') = card ((q ⊕ q) ⊕ X ⊕ X'') +
        2 * card {i // 0 < (Y.gradeOf ⊕ᵥ Y''.gradeOf) i} := D.zeroPart.splitting.card_eq
    have h_rank' : card (X' ⊕ Fin s') = card ι' := card_congr Y'.indexEquiv
    obtain ⟨h_odd, h_middle, h_last, -⟩ := D.toHasConsecutiveStrings
    have h_par : Even (card ι + card ι'') := D.even_card_add
    simp [smul_smul, D.det_embX, rankTwist, Odd, Even, Fintype.card_subtype,
      det_inclX] at h_rank h_rank' h_odd h_par ⊢
    congr 1
    norm_cast
    refine congrArg _ (Additive.ofMul.injective ?_)
    simp
    match_scalars <;> omega
  · -- The group element is the identity away from weight zero.
    simp [reindex_equiv Y.indexEquiv, reindex_equiv Y''.indexEquiv, ratCoordMatrix_sum,
      ratCoordMatrix_inclX, Matrix.one_apply]
  · -- It is intertwined with `r'` by the embedding, which is `D.intertwines`.
    simp [hyperbolicSum, r', r, D.intertwines, ratCoordMatrix_sum]

/-- Let `Y`, `Y'`, `Y''` present `V`, `V'`, `V''` as definite spaces on `X`, `X'`, `X₀` plus strings
of lengths `s` (odd), `s - 1` and `s - 1 - 1`, and let the data `D` identify the part of weight zero
of `V⁻ ⊕ V''` with `X⁻ ⊕ X''` plus hyperbolic planes indexed by `q`; `D.embX` maps `U(X₀)` to
`U(X'')`. Finite data are elements of `finitePart`, the span of the finite translates of the vacuum.
`arrowProduct` joins such data `Φ` on `Hom (V, V')` and `Φ'` on `Hom (V', V'')`, and `D.finEval gₐ`
sends the result to a tensor of finite data on `Hom (X, X')` and `Hom (X', X'')`.

This evaluation is equivariant: if `Φ`, `Φ'` are moved by finite points `g, g', k` of the unitary
groups of `X, X', X₀`, embedded by `inclXFin`, then the tensor moves by `(g, g')` and `(g', k')`,
where `D.embX (1, k) = (1, k')`. -/
lemma finEval_arrowProduct_equivariant (D : DoubleLiftData X'' q Y Y' Y'')
    (gₐ : G E (homSigns ε' (-ε ⊕ᵥ ε''))) (hgₐ : D.splitting.IsAdapted gₐ 1) (a b : AutChar E)
    {g : Gf E X} {g' : Gf E X'} {k : Gf E X₀} {k' : Gf E X''} (hk' : D.embX (1, k) = (1, k'))
    (Φ : (V.hom V').finitePart) (Φ' : (V'.hom V'').finitePart) :
    D.finEval gₐ (arrowProduct (liftWeilFin a (Y.inclXFin g, Y'.inclXFin g') Φ).val
        (liftWeilFin b (Y'.inclXFin g', Y''.inclXFin k) Φ').val) =
      TensorProduct.map (liftWeilFin a (g, g')) (liftWeilFin b (g', k'))
        (D.finEval gₐ (arrowProduct Φ.val Φ'.val)) := by
  -- Apply `arrowTensor` to the right side and move `tripleWeil` inside the constant term
  -- (`zeroTerm_splitting_tripleWeil`). There it passes `integrated` and the translation by
  -- `stackedStringMapFin`, because the elements `inclX` fix `Y.stringMap Y'` and `Y'.stringMap Y''`
  -- (`inclX_mul_stringMap_mul_inclX_inv`).
  let W := tripleWeil (V := V) (V' := V') (V'' := V'') a b
    (Y.inclX (1, g), Y'.inclX (1, g'), Y''.inclX (1, k))
  -- These elements have trivial real part, so they do not move a Fock vector `v`.
  have h_comm (v f) : W ((V'.hom (flipSum V V'')).integrated v f) =
      (V'.hom (flipSum V V'')).integrated v (W f) := by
    simp [W, tripleWeil, omega_integrated, inclX_inr, G.onHom_eq, G.sum, G.neg, ← Pi.one_def,
      MulEquiv.prodCongr, Prod.mk_one_one]
  -- Hence the finite constant term, too, carries `W` to the operator of the definite spaces.
  have h_equivariant (f : 𝒮 (V'.hom (flipSum V V''))) :
      tripleWeil a b ((1, g), (1, g'), 1, k') (zeroTermFinAt D.splitting gₐ f) =
        zeroTermFinAt D.splitting gₐ (W f) := by
    simp [zeroTermFinAt, ← h_comm, W, D.zeroTerm_splitting_tripleWeil, hk']
  -- The adelic point of `stackedStringMapFin` is the pair of the finite parts of `Y.stringMap Y'`
  -- and `Y'.stringMap Y''`.
  have h_point : finVec (stackedStringMapFin Y Y' Y'') = V'.homAtPoint (flipSum V V'')
      (fromRows (V.formAdjoint V' (((0, 1) : 𝔸 E) • Y.stringMap Y'))
        (((0, 1) : 𝔸 E) • Y'.stringMap Y'')) := by
    ext <;> simp [finVec, stackedStringMapFin, homAtPoint, matrixToVec, stackedStringMap,
      formAdjoint, Prod.fst_sum, Prod.snd_sum, Matrix.mul_apply]
  rw [← leftInverse_arrowTensor (TensorProduct.map _ _ _), arrowTensor_map_liftWeilFin,
    arrowTensor_finEval _ gₐ hgₐ, h_equivariant]
  -- Split the translation over the two factors (`homHeisenbergOp_arrowProduct`,
  -- `arrowProduct_twistedPairWeil`) and commute on each (`pairWeil_homHeisenbergOp`).
  simp [W, finEval, finHeisenbergOp, h_point, homHeisenbergOp_arrowProduct, ← inclX_inr,
    ← arrowProduct_twistedPairWeil, pairWeil_homHeisenbergOp, inclX_mul_stringMap_mul_inclX_inv]

end DoubleLiftData

variable (Y Y' Y'')

/-! ### The two kinds of pairs -/

/-- The pair data for strings of lengths s (odd, s ≠ 1), s − 1 and s − 2, with
`Y'.genericConst = Y.genericConst` and `card ι + card ι''` even: one hyperbolic plane, spanned by
the middle vectors z of Y and z' of Y'', is removed. -/
def middleDoubleLift (h_string : HasConsecutiveStrings Y Y' Y'') (h_card : Even (card ι + card ι''))
    (hs : s ≠ 1) : DoubleLiftData X₀ Unit Y Y' Y'' :=
  have h_odd : Odd s := h_string.odd_length
  have h_middle : s' = s - 1 := h_string.length_middle
  have h_last : s'' = s' - 1 := h_string.length_last
  have h_const : Y'.genericConst = Y.genericConst := h_string.c_eq
  -- `z` and `z'` are the middle string vectors of `V` and `V''`; `j` lists `X` and `X₀`.
  let z (_ : Unit) : ι ⊕ ι'' := Sum.inl (Y.indexEquiv (Sum.inr ⟨s / 2, by grind⟩))
  let z' (_ : Unit) : ι ⊕ ι'' := Sum.inr (Y''.indexEquiv (Sum.inr ⟨s'' / 2, by grind⟩))
  let j := Sum.map (Y.indexEquiv ∘ Sum.inl) (Y''.indexEquiv ∘ Sum.inl)
  { zeroPart :=
      { index := ⟨z ⊕ᵥ z' ⊕ᵥ j, by simp [j, z, z', Injective]⟩
        mem_range_index := by
          simp [j, z, z', ↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv, Fin.ext_iff,
            ← Embedding.toFun_eq_coe, sub_eq_zero]
          grind
        -- The hyperbolic plane has the basis `(z - z') / (2 N)`, `z + z'`.
        incl := fromCols (fromCols ((2 * N)⁻¹ • (inclMatrix E z - inclMatrix E z'))
          (inclMatrix E z + inclMatrix E z')) (inclMatrix E j)
        incl_eq_zero := by
          simp [j, z, z', ↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv, inclMatrix,
            Matrix.one_apply, sub_eq_zero]
          grind
        -- `z` has norm `N` in `V⁻` and `z'` has norm `-N`.
        gram_incl := by
          simp [j, z, z', Y.gram_eq, Y''.gram_eq, inclMatrix,
            conjTranspose_fromCols_eq_fromRows_conjTranspose, flipSpace, gradedGram, hyperbolicSum,
            ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply]
          grind [Y.N_ne_zero_and_star_eq]
        grade_add_eq_zero := by
          simp [↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv, Y.gram_eq, Y''.gram_eq,
            flipSpace, gradedGram]
          grind }
    toHasConsecutiveStrings := h_string
    even_card_add := h_card
    embX := MonoidHom.id (G E (1 : X₀ → ℤˣ))
    det_embX := by simp
    intertwines := by
      simp [j, z, z', ↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv,
        ratCoordMatrix_inclX, inclMatrix, fromCols_map, ← Matrix.ext_iff, Matrix.mul_apply,
        Matrix.one_apply]
    gradeOne := ⟨fun _ ↦ ⟨Y'.indexEquiv (Sum.inr ⟨s'' / 2, by grind⟩), by grind [gradeOf]⟩,
      by simp [Injective]⟩
    stackedStringMap_apply := by
      simp [j, z, z', ↓reindex_equiv Y'.indexEquiv, ↓Y.formAdjoint_apply Y', apply_ite star,
        stackedStringMap, stringMap, ← Embedding.toFun_eq_coe, inclMatrix, Matrix.one_apply,
        gradedGram, stringReversal]
      grind [Y.N_ne_zero_and_star_eq] }

/-- The pair data for s = 1 (so Y' and Y'' have no string), N = pp̄,
`Y'.genericConst = Y.genericConst` and `card ι + card ι''` even: no plane is removed, and z/p, z the
string vector of Y, is adjoined to X₀ as last basis vector of X''. -/
def lastDoubleLift (h_string : HasConsecutiveStrings Y Y' Y'') (h_card : Even (card ι + card ι''))
    (hp : p * star p = N) (hs : s = 1) : DoubleLiftData (X₀ ⊕ Unit) Empty Y Y' Y'' :=
  have h_middle : s' = s - 1 := h_string.length_middle
  have h_last : s'' = s' - 1 := h_string.length_last
  -- All indices have weight zero here: those of `X`, those of `X₀` and the string vector of `V`.
  let j := isEmptyElim ⊕ᵥ (Sum.inl ∘ Y.indexEquiv ∘ Sum.inl ⊕ᵥ (Sum.inr ∘
    Y''.indexEquiv ∘ Sum.inl ⊕ᵥ fun _ : Unit ↦ Sum.inl (Y.indexEquiv (Sum.inr ⟨0, hs.ge⟩))))
  { zeroPart :=
      { index := ⟨j, by simp [j, Injective]⟩
        mem_range_index := by
          simp [j, ↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv,
            ← Embedding.toFun_eq_coe, sub_eq_zero]
          grind
        incl :=
          of fun a b ↦ if a = j b then if b = Sum.inr (Sum.inr (Sum.inr ())) then p⁻¹ else 1 else 0
        incl_eq_zero := by
          simp [j, ↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv, sub_eq_zero]
          grind
        -- The string vector has norm `N = p * star p` in `V⁻`; divided by `p` it has norm `1`.
        gram_incl := by
          simp [j, Y.gram_eq, Y''.gram_eq, apply_ite star, flipSpace, gradedGram, hyperbolicSum,
            ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply]
          grind [Y.N_ne_zero_and_star_eq]
        grade_add_eq_zero := by
          simp [↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv, Y.gram_eq, Y''.gram_eq,
            flipSpace, gradedGram]
          grind }
    toHasConsecutiveStrings := h_string
    even_card_add := h_card
    -- `k` acts on `X₀` and fixes the last basis vector.
    embX := MonoidHom.comp (G.blockEmb (e := Equiv.refl (X₀ ⊕ Unit)) Sum.elim_one_one.symm)
      (MonoidHom.inl (G E (1 : X₀ → ℤˣ)) (G E (1 : Unit → ℤˣ)))
    det_embX := by simp [G.blockEmb, Subtype.ext_iff]
    intertwines := by
      simp [j, ↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv, Finset.univ_eq_empty,
        ratCoordMatrix_inclX, G.blockEmb, ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply]
    gradeOne := .ofIsEmpty
    stackedStringMap_apply := by
      simp [j, ↓reindex_equiv Y'.indexEquiv, ↓Y.formAdjoint_apply Y', Finset.univ_eq_empty,
        stackedStringMap, stringMap, ← Embedding.toFun_eq_coe, gradedGram, stringReversal]
      grind }

end EdgePair

end New.Seesaw

/-! ## Gradings of the Y_k and evaluation of consecutive pairs of edges -/

namespace New.Data

open Seesaw WeilData NeZero

variable {P : Parameters} {D : Data P}

/-- The grading of `Y_k` as `X_k` plus a string of length `2 ϱ + 1 - k`, indexed by
`D.indexEquivY k`. As `D.m = 2 ϱ + 2`, the hypothesis says `k < D.m` and the length is
`D.m - 1 - k`. The constant of the generic character, `-(j * (D.M * P.deltaE D.towerExp))⁻¹` with
`j` the purely imaginary element of `New.WeilData`, does not depend on `k`. -/
def gradingY (k : ℕ) (hk : k ≤ 2 * D.ϱ + 1 := by omega) :
    Grading (D.spaceY k) D.N (D.X k) (2 * D.ϱ + 1 - k) where
  indexEquiv := D.indexEquivY k (by grind)
  gram_eq := D.spaceY_gram_eq k (by grind)
  N_ne_zero_and_star_eq := by simp [ne]
  -- `genericConst` is nonzero as `P.deltaE D.towerExp` generates the different, and fixed by
  -- conjugation as `j` and `P.deltaE D.towerExp` are both purely imaginary
  genericConst := ⟨-(j * (D.M * P.deltaE D.towerExp) : D.E)⁻¹, by
               simp [ne, ne_zero_of_differentIdeal_eq_span P.differentIdeal_eq_span_deltaE,
                 ← coe_star_ringOfIntegers, P.star_deltaE, j_ne_zero]⟩

/-- For `M = D.m`, the grading of `Y_M` (whose Gram matrix is `1`) as `D.InitIndex M`, a set of
`n_M - 1` indices in grade 0, plus a string of length 0. -/
def lastGrading {M : ℕ} (e : D.m = M) : Grading (D.spaceY M) D.N (D.InitIndex M) 0 :=
  e ▸ { indexEquiv := (Equiv.sumEmpty (D.InitIndex D.m) (Fin 0)).trans D.lastIndexEquiv.symm
        gram_eq := D.isStd_spaceY_last.std_induction
          (funext₂ (by simp [gradedGram, Matrix.one_apply]))
        N_ne_zero_and_star_eq := by simp [ne]
        genericConst := ⟨1, by simp⟩ }

/-- Number the basis indices of `Y_j` by its initial rows and the sizes of its blocks. -/
def yCoordinateNumber (j : ℕ) : D.Y j ↪ ℕ :=
  (BlockIndex.equivSum D.basisNumber j).toEmbedding.trans
    (sumIndexNumber ⟨Fin.val, Fin.val_injective⟩
      (productIndexNumber ⟨Fin.val, Fin.val_injective⟩ ⟨Fin.val, Fin.val_injective⟩))

/-- Number the basis indices of `X_j` by its initial indices and its last index. -/
def xCoordinateNumber (j : ℕ) : D.X j ↪ ℕ :=
  sumIndexNumber ⟨Fin.val, Fin.val_injective⟩ ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- Fix the grading and the hyperbolic plane for the middle double lift. -/
def middlePairData (i : ℕ) (hi : i < D.ϱ) :=
  middleDoubleLift (D.gradingY (2 * i)) (D.gradingY (2 * i + 1)) (D.gradingY (2 * i + 2))
    (by constructor <;> (try simp [gradingY]) <;> grind) (by simp; grind) (by grind)

/-- Fix the grading and scaling for the last double lift. -/
def lastPairData (i : ℕ) (hi : D.ϱ = i) :=
  lastDoubleLift (D.gradingY (2 * i)) (D.gradingY (2 * i + 1))
    (D.lastGrading (M := 2 * i + 2) (by rw [D.m_eq_two_mul_varrho_add_two, hi]))
    (by constructor <;> (try simp [gradingY]) <;> grind) (by simp; grind) congr($D.piN_mul_star)
    (by grind)

/-- The middle and last double lift use the same prescribed orders on the ambient basis. -/
def pairAmbientNumber (i : ℕ) : ((D.Y (2 * i) ⊕ D.Y (2 * i + 2)) × D.Y (2 * i + 1)) ↪ ℕ :=
  productIndexNumber (sumIndexNumber (D.yCoordinateNumber (2 * i)) (D.yCoordinateNumber (2 * i + 2)))
    (D.yCoordinateNumber (2 * i + 1))

/-- The adapted point for the middle double lift. -/
def middlePairPoint (i : ℕ) (hi : i < D.ϱ) :=
  (D.middlePairData i hi).evaluationPoint (D.pairAmbientNumber i) (D.xCoordinateNumber (2 * i))
    (D.xCoordinateNumber (2 * i + 1)) (D.xCoordinateNumber (2 * i + 2))
    ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- The adapted point for the last double lift. -/
def lastPairPoint (i : ℕ) (hi : D.ϱ = i) :=
  (D.lastPairData i hi).evaluationPoint (D.pairAmbientNumber i) (D.xCoordinateNumber (2 * i))
    (D.xCoordinateNumber (2 * i + 1)) (D.xCoordinateNumber (2 * i + 2))
    ⟨Empty.elim, fun x ↦ x.elim⟩

/-- The finite evaluation of the double lift from `Y_{2i}` through `Y_{2i+1}` to `Y_{2i+2}`.
Rewritten to use the adapted point given by the coordinate orders. -/
def doubleLiftEvalY (i : ℕ) :
    𝒮 ((D.spaceY (2 * i + 1)).hom (flipSum (D.spaceY (2 * i)) (D.spaceY (2 * i + 2)))) →ₗ[ℂ]
      TensorProduct ℂ (D.homX (2 * i)).finitePart (D.homX (2 * i + 1)).finitePart :=
  if hi : i < D.ϱ then
    (D.middlePairData i hi).finEval (D.middlePairPoint i hi)
  else if hi : D.ϱ = i then
    (D.lastPairData i hi).finEval (D.lastPairPoint i hi)
  else 0

/-- The natural number `M ^ (f n²)`, with `M = p₀ p₁`, `f` the number of infinite places of `E` and
`n = n_m` the rank `D.n D.m`. -/
abbrev residueMatrixCount : ℕ := D.M ^ (D.f * D.n D.m ^ 2)

/-- For finite adelic points `y k` of the unitary groups, the datum `New.Data.pointDatumY ϑ k` on
Hom(Y_k, Y_{k+1}) moved by `(y k, y (k + 1))` under the finite Weil representation
`New.Seesaw.liftWeilFin` with the character `D.chainChar ϑ (k + 1)` of lift `k + 1`. -/
def translatedPointDatumY (ϑ : D.TameChar) (y : ∀ _ : ℕ, _) (k : ℕ) :=
  liftWeilFin (D.chainChar ϑ (k + 1)) (y k, y (k + 1)) (pointDatumY ϑ k)

/-- The finite evaluation `New.Data.doubleLiftEvalY` of pair i on the data of lifts 2i+1 and 2i+2,
moved by (y_{2i}, y_{2i+1}) and (y_{2i+1}, y_{2i+2}) as in `New.Data.translatedPointDatumY`. -/
def evaluatedDatum (ϑ : D.TameChar) y (i : ℕ) :=
  D.doubleLiftEvalY i
    (arrowProduct (translatedPointDatumY ϑ y (2 * i)).1 (translatedPointDatumY ϑ y (2 * i + 1)).1)

end New.Data

end
