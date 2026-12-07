module

public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.GluedLattices
public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts.KernelPeriodVanishing
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.DeterminantTwistedSchur
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.SchurMatrix
public import Representations.FiniteGL.Green.HallAlgebra

/-!
# Vanishing class sums against point and product forms

The real action on the coordinates of a conjugate kernel vector gives the kernel periods on the
second block. The finite action preserves the pairing on the specified levels. These formulas
apply to point forms and to the second block of a divided lattice.

## Relation to the literature

Source: undetermined. The class sums use kernel period vanishing for a divided splitting.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil Weil

@[expose] public section

open ThetaLift

open Exchange

open Exchange


open FiniteGL

section MemberOrthogonality

namespace ThetaLift.Rows
open AutomorphicForm.Rows MatrixAlgebra.Rows ThetaLift.Rows UnitaryGroups.Rows Weil.Rows

open Matrix MeasureTheory ComplexConjugate Sum Fintype SiegelWeil Exchange Space DescentPair
  WeilData Fock Gf G ThetaKernel AutChar Prod

variable {E r n N ι l : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] [Fintype N] [DecidableEq N] [Fintype l] [DecidableEq l] [WeilData E]
  {O : DescentPair E r n}

variable {l₀ : NumberField.InfinitePlace E → r → ℤ} [Nonempty r]

open NumberField (InfinitePlace RingOfIntegers)

/-- The Weil datum of a coordinate of the conjugate kernel vector. -/
noncomputable def kernelVectorDatum (O : DescentPair E r n) (𝔪 : Modulus E)
    (Ψ : Matrix l r 𝔪.ResidueRing → ℂ) (κ : InfinitePlace E → ℕ → ℕ)
    (j : WeylIndex l κ) : 𝒮 (O.W.hom (stdSpace E l)) :=
  modDatum O.W (stdSpace E l) 𝔪 Ψ
    (polyVector _ (fockLetters O.signs O.numbering (-1) (nablaBasis ℂ _ κ j)))

omit [DecidableEq n] [Nonempty r] in
/-- Acting on the kernel vector by the inverse real point evaluates its coordinate kernel at
that real point, with the same finite component. -/
lemma kernelVector_conjWeylRep_inv_apply (b : AutChar E) (𝔪 : Modulus E)
    (Ψ : Matrix l r 𝔪.ResidueRing → ℂ) (κ : InfinitePlace E → ℕ → ℕ)
    (g : G E O.signs) (u : GInf E (1 : l → ℤˣ)) (h : Gf E l) (j : WeylIndex l κ) :
    conjWeylRep κ 0 u⁻¹ (kernelVector O b 𝔪 Ψ κ g h) j =
      conj (pairTheta O.W (stdSpace E l) O.charW b (kernelVectorDatum O 𝔪 Ψ κ j) (g, u, h)) := by
  have h_def (i : WeylIndex l κ) : kernelVector O b 𝔪 Ψ κ g h i =
      conj (pairTheta O.W (stdSpace E l) O.charW b (kernelVectorDatum O 𝔪 Ψ κ i) (g, 1, h)) := rfl
  have h_rep : conjWeylRep κ 0 u⁻¹ (kernelVector O b 𝔪 Ψ κ g h) j =
      (conjWeylMatrix κ 0 u⁻¹ *ᵥ kernelVector O b 𝔪 Ψ κ g h) j := rfl
  simp only [h_rep, pairTheta, kernelVectorDatum, modDatum,
    (by simp : (g, u, h) = (g, 1, h) * (1, u, 1)),
    ← rep_apply_apply, pairWeil_integrated_right, realPairWeil_fockLetters]
  simp [h_def, pairTheta, kernelVectorDatum, modDatum, weylRep, schur_map, -map_inv, mulVec,
    dotProduct]

omit [DecidableEq n] [Nonempty r] in
/-- A standard-level element fixes the kernel vector if its inverse reduction fixes the finite
theta datum by left multiplication. -/
lemma kernelVector_mul_stdLevel_eq_self (b : AutChar E) (𝔪 : Modulus E)
    (Ψ : Matrix l r 𝔪.ResidueRing → ℂ) (κ : InfinitePlace E → ℕ → ℕ)
    (g : G E O.signs) (h : Gf E l) (k : stdLevel E l)
    (hΨ : ∀ T, Ψ ((𝔪.reductionGL k⁻¹).val * T) = Ψ T) :
    kernelVector O b 𝔪 Ψ κ g (h * k) = kernelVector O b 𝔪 Ψ κ g h := by
  have hΨk (T : Matrix l r 𝔪.ResidueRing) : Ψ ((𝔪.reductionGL k).val⁻¹ * T) = Ψ T := by
    simpa [-map_mul] using hΨ T
  funext i
  simp [kernelVector_apply, modKernel_mul_stdLevel_right, hΨk]

open scoped Classical in
/-- The case of `stdClassSum_gramForm_eq_zero` in which `ϑ h` is `kernelVector O b 𝔪 Ψ κ g h`, the
vector of the values at `(g, h)` of the conjugate theta kernels of the pair `O.W, I_l`, one for each
basis polynomial of weight `κ`, with the finite datum `Ψ` modulo the ideal `𝔪`, whose places lie in
the level `O.places`. Let the archimedean parameter `l₀` on `W = O.W` correspond to that on `I_n`
(`O.FitsParams`), and let the residue characters `O.tamePart` be nontrivial at the twist places. Let
the form `Ξ` on `U(I_n)` be killed by the hyperplane sums at the chosen places, by the theta descent
to `W`, and by the Hecke polynomial at the number `O.liftHeckeRoot w` for a split place `w` off the
level. Let `ε` split `I_n = I_N ⊕ I_l` with `2 #r + 2 #N + 3 < #n`, let `C` be conjugate-linear and
equivariant for the real points of the block `I_l` acting by `conjWeylRep`, and let `x` be supported
on `O.places`. If the level `K` fixes `Ψ` and its conjugate by `x` fixes `Ξ`, then the class sum
over `K` of the invariant inner product `gramForm` of `C (ϑ h)` with `Ξ ((h₁, h) x)` is zero. -/
lemma stdClassSum_gramForm_kernelVector_eq_zero (hO_fits : O.FitsParams l₀)
    (h_twist : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1) {Ξ : O.FormV}
    (h_reflect : O.HyperplaneSumsAnnihilate Ξ) (hθ : O.normalizedDescent Ξ = 0)
    {w : FinPlace E} {hw : star w ≠ w} {hw_off : w ∉ O.places.conjClosure}
    (h_hecke : O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w) Ξ = 0)
    (h_rank : 2 * card r + 2 * card N + 3 < card n) (ε : N ⊕ l ≃ n) {κ : InfinitePlace E → ℕ → ℕ}
    (C : (WeylIndex l κ → ℂ) →ₗ⋆[ℂ] WeylIndex n O.columnCount → ℂ)
    (hC : ∀ (u : GInf E (1 : l → ℤˣ)) (ζ : WeylIndex l κ → ℂ),
      conjWeylRep O.columnCount O.detExp (secondBlockReal ε u) (C ζ) =
        C (conjWeylRep κ 0 u ζ))
    (b : AutChar E) {𝔪 : Modulus E} (h𝔪 : 𝔪.places ⊆ O.places) {Ψ : Matrix l r 𝔪.ResidueRing → ℂ}
    (g : G E O.signs) (h₁ : Gf E N) {x : Gf E n} (hx : x ∈ supportedOn n O.places)
    {K : Subgroup (Gf E l)} [hK : IsLevel K]
    (hΨ : ∀ k : stdLevel E l, (k : Gf E l) ∈ K → ∀ T : Matrix l r 𝔪.ResidueRing,
      Ψ ((𝔪.reductionGL k⁻¹).val * T) = Ψ T)
    (hΞ : ∀ k ∈ K, algFormRep O.columnCount O.detExp (x⁻¹ * U.block ε (1, k) * x) Ξ.val = Ξ.val) :
    stdClassSum K (fun h : Gf E l ↦
      gramForm (C (kernelVector O b 𝔪 Ψ κ g h)) (Ξ (U.block ε (h₁, h) * x))) = 0 := by
  -- The datum of the coordinate `j` is that of the basis polynomial `j`.
  let datum := kernelVectorDatum O 𝔪 Ψ κ
  have h_vacuum (j : WeylIndex l κ) : projOn _ O.places.conjClosureᶜ (datum j) = datum j := by
    have h_disj : Disjoint 𝔪.places.conjClosure O.places.conjClosureᶜ :=
      Set.disjoint_compl_right_iff_subset.2 fun v hv ↦ hv.imp (h𝔪 ·) (h𝔪 ·)
    simp only [datum, kernelVectorDatum, modDatum, projOn_integrated, projOn_schrodingerOp_vacElem _ h_disj]
  -- It remains to show that `K` fixes the pairing: it fixes the kernel and the value of `Ξ`.
  refine (stdClassSum_gramForm_eq_zero hO_fits h_twist h_reflect hθ h_hecke h_rank ε C hC _
    (fun _ ↦ 1) (fun _ ↦ g) (fun _ ↦ b) datum h_vacuum
    (fun j u h ↦ by
      simpa only [one_mul] using (kernelVector_conjWeylRep_inv_apply b 𝔪 Ψ κ g u h j))
    h₁ hx).2 K fun k hk h ↦ ?_
  lift k to stdLevel E l using hK.le hk
  have h_kernel := kernelVector_mul_stdLevel_eq_self b 𝔪 Ψ κ g h k (hΨ k hk)
  have h_form : Ξ (U.block ε (h₁, h * k) * x) = Ξ (U.block ε (h₁, h) * x) := by
    simpa [← mul_assoc, ← (U.block ε).map_mul, -map_mul] using
      congrArg (fun φ : AlgForm n O.columnCount O.detExp ↦ φ.val (U.block ε (h₁, h) * x)) (hΞ k hk)
  simp only [h_kernel, h_form]

/-- In rank one the idempotent `labelIdem` that the polynomial `X - 1` labels in the group algebra
of `GL_1(k)` is the mean over the group: each coefficient is the inverse of the group order. -/
lemma coeff_labelIdem_X_sub_one {k : Type} [Field k] [Finite k] (g : GL Unit k) :
    (labelIdem Unit (Polynomial.X - 1 : Polynomial k)).coeff g = (Nat.card (GL Unit k) : ℂ)⁻¹ := by
  -- The root `1` names the trivial character.
  have h_label : IsLabel (card Unit) (Polynomial.X - 1 : Polynomial k) :=
    ⟨Polynomial.monic_X_sub_C 1, (Polynomial.irreducible_X_sub_C 1).squarefree,
      Polynomial.natDegree_X_sub_C 1, by simp⟩
  have h_char : labelChar (faithfulChar k) (Polynomial.X - 1 : Polynomial k) =
      (detChar 1).rankPart 1 := by
    simpa using labelChar_X_sub_C (faithfulChar k) (1 : MulChar k ℂ)
  have h_value (s : GL Unit k) :
      (labelChar (faithfulChar k) (Polynomial.X - 1 : Polynomial k)).evalGL s = 1 := by
    simpa [h_char, Hall.rankPart, detChar, -Matrix.det_unique,
      Matrix.det_eq_sign_charpoly_coeff] using MulChar.one_apply (R' := ℂ) s.det_ne_zero.isUnit
  simp only [labelIdem, ite_eq_left h_label, h_value]
  simp [groupAlgElem]

/-- Let `k` be a finite field, `χ ≠ 1` a character of `kˣ` and `l ≠ 0` a row of length one. The
hyperplane sum `∑ χ(det s)⁻¹ s` over the invertible `s = 1 + u l`, an element of the group algebra
of `GL_1(k)`, annihilates the idempotent of the label `X - 1`, the mean over the group. -/
lemma hyperplaneSum_mul_labelIdem_X_sub_one {k : Type} [Field k] [Finite k] {χ : MulChar k ℂ}
    (hχ : χ ≠ 1) {l : Unit → k} (hl : l ≠ 0) :
    hyperplaneSum χ l * labelIdem Unit (Polynomial.X - 1 : Polynomial k) = 0 := by
  classical
  -- The group fixes its mean, so a character sum remains.
  have : Fintype (GL Unit k) := .ofFinite _
  have h_sum : ∑ s : GL Unit k, (hyperplaneSum χ l).coeff s = 0 :=
    calc _ = ∑ s : GL Unit k with s ∈ hyperplaneGroup l, χ⁻¹ (s : Matrix Unit Unit k).det := by
          simp [coeff_hyperplaneSum_eq_ite, Finset.sum_filter]
      _ = 0 := (Finset.sum_subtype _ (by simp) _).trans (sum_inv_det_hyperplaneGroup_eq_zero hχ hl)
  ext x
  simp [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype, coeff_labelIdem_X_sub_one,
    ← Finset.sum_mul, h_sum]

open scoped Classical in
omit [WeilData E] in
/-- Let `O` be a descent pair `(W, I_n)` with `W` a line (index type `Unit`), and let the residue
characters `χ_w = O.tamePart w` be nontrivial at the chosen places `w`. The product of the groups
`GL_1(k_w)` acts on the forms on `U(I_n)` by `O.formAction`. Let `Ξ` lie in the image of the mean
over this product, which is the idempotent `tupleIdem` of the labels `X - 1`. Then `Ξ` is killed by
every tensor product (`piTensorElem`) of hyperplane sums `∑ χ_w(det s)⁻¹ s`, over the invertible
`s = 1 + u (v w)`, in which one row `v i` is not `0`. -/
lemma hyperplaneSum_apply_eq_zero_of_rank_one {O : DescentPair E Unit n}
    (h_chosen : ∀ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) ≠ 1) {Ξ : O.FormV}
    (hΞ : Ξ ∈ (O.groupAlgAction (tupleIdem Unit fun _ : O.ChosenIndex ↦ Polynomial.X - 1)).range)
    (i : O.ChosenIndex) (v : ∀ i : O.ChosenIndex, Unit → ResField (O.chosenPlace i))
    (hv : v i ≠ 0) :
    O.formAction.asAlgebraHom
      (piTensorElem fun i : O.ChosenIndex ↦ hyperplaneSum (O.tamePart (O.chosenPlace i)) (v i)) Ξ =
      0 := by
  obtain ⟨y, rfl⟩ := hΞ
  have h_zero : (piTensorElem fun i ↦ hyperplaneSum (O.tamePart (O.chosenPlace i)) (v i)) *
      tupleIdem Unit (fun _ ↦ Polynomial.X - 1) = 0 :=
    piTensorElem_mul_eq_zero i (hyperplaneSum_mul_labelIdem_X_sub_one (h_chosen i) hv)
  rw [← Module.End.mul_apply, ← map_mul, h_zero, map_zero, LinearMap.zero_apply]

set_option backward.isDefEq.respectTransparency false in -- for rewriting products in `Gf`
omit [WeilData E] [Nonempty r] in
/-- Conjugates of the second block fix forms. Let `ε` split `I_n = I_N ⊕ I_l`, with `U.block ε` the
block diagonal embedding; `reduceAt` is reduction to the residue field and `inclMatrix e` the matrix
of the columns `e` of `1`. Let `A` in the maximal level `stdLevel E n` have columns `O.incl` equal
to `Y` at the chosen places, and rows `e'`, which lie in the block `N` through `rowInBlock`, equal
to the rows `O.incl` of `1` at the twist places. If `x` is supported at the chosen places and
`x⁻¹ (1, k) x` lies in `stdLevel E n` and fixes `Y`, then right translation (`algFormRep`) by the
conjugate of `(1, k)` by `x * A` fixes every form `Ξ`. -/
lemma algFormRep_conj_block_apply_eq_self (Ξ : O.FormV) (ε : N ⊕ l ≃ n) {x : Gf E n}
    (hx : x ∈ supportedOn n (.range O.chosenPlace)) {e' : r ↪ n} {rowInBlock : r → N}
    (he' : ⇑e' = ε ∘ inl ∘ rowInBlock) {A : stdLevel E n}
    {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (inl i)))}
    (hA_col : ∀ i : O.ChosenIndex, (stdLevel.reduceAt (O.placeAt (inl i)) A).val *
      inclMatrix (ResField (O.placeAt (inl i))) O.incl = Y i)
    (hA_row : ∀ i : O.TwistIndex, (stdLevel.reduceAt (O.placeAt (inr i)) A).valᵀ *
      inclMatrix (ResField (O.placeAt (inr i))) e' =
        inclMatrix (ResField (O.placeAt (inr i))) O.incl)
    (k : stdLevel E l) (h_mem : x⁻¹ * U.block ε (1, k) * x ∈ stdLevel E n)
    (h_fixY : ∀ i : O.ChosenIndex,
      (stdLevel.reduceAt (O.placeAt (inl i)) ⟨_, h_mem⟩).val * Y i = Y i) :
    algFormRep O.columnCount O.detExp ((x * A.val)⁻¹ * U.block ε (1, k) * (x * A.val)) Ξ.val =
      Ξ.val := by
  let c : stdLevel E n := A⁻¹ * ⟨_, h_mem⟩ * A
  -- At the chosen places the columns `O.incl` of `c` are those of `1`, as `x⁻¹ (1, k) x` fixes `Y`.
  have h_col (i : O.ChosenIndex) :
      (stdLevel.reduceAt (O.placeAt (inl i)) c).1 * inclMatrix _ O.incl = inclMatrix _ O.incl := by
    simp [c, hA_col, h_fixY, inv_mul_eq_iff_eq_mul_of_invertible, -elim_inl, Matrix.mul_assoc]
  -- At the twist places the point `x` is trivial, so `x⁻¹ (1, k) x` reduces to the block matrix
  -- `(1, k)`; it fixes the rows `e'`. So the rows `O.incl` of `c` are those of `1`.
  have h_row (i : O.TwistIndex) :
      (stdLevel.reduceAt (O.placeAt (inr i)) c).1ᵀ * inclMatrix _ O.incl = inclMatrix _ O.incl := by
    have h_blk := block_mem_stdLevel ε 1 k
    have h_red :
      stdLevel.reduceAt (O.twistPlace i) ⟨_, h_blk⟩ =
        reindexGL ε (blockGL (1, stdLevel.reduceAt (O.twistPlace i) k)) := by
      simpa using! map_stdLevel_block (reduceAt (O.twistPlace i)) ε 1 k
    have h_eq : stdLevel.reduceAt (O.twistPlace i) ⟨_, h_mem⟩ = stdLevel.reduceAt (O.twistPlace i)
      ⟨_, h_blk⟩ :=
      (MonoidHom.eq_iff _).2
        (stdLevel.reduceAt_eq_one_of_atPlace (by simp [atPlace_twistPlace_eq_one hx]))
    have h_fix_rows : (stdLevel.reduceAt (O.twistPlace i) ⟨_, h_mem⟩).1ᵀ * inclMatrix _ e' =
        inclMatrix _ e' := by
      rw [h_eq.trans h_red, mul_inclMatrix]
      simp [← ext_iff, reindex_equiv ε, he', eq_comm (α := N), Matrix.one_apply]
    -- Cancel `A` on both sides; `O.placeAt (inr i)` is `O.twistPlace i` by definition.
    simpa [c, ← hA_row, transpose_nonsing_inv, Matrix.mul_right_inj_of_invertible, -elim_inr,
      Matrix.mul_assoc] using! h_fix_rows
  -- By `smul_chosenGLRep_eq_apply_of_triangular`, `c` then acts on `Ξ` as the block `1`.
  simpa [c, mul_assoc, ← Pi.one_def] using (O.smul_chosenGLRep_eq_apply_of_triangular Ξ c 1
    (fun i ↦ by simpa using h_col i) (fun i ↦ by simpa using h_row i)).symm

open scoped Classical in
/-- Periods against point forms vanish. Let `O` be a descent pair `(W, I_n)`; its level `O.places`
consists of the chosen places and the twist places. Let the archimedean parameter `l₀` on `W`
correspond to that on `I_n` (`O.FitsParams`), and let the residue characters `O.tamePart` be
nontrivial at the twist places. Let the form `Ξ` on `U(I_n)` be killed by three things: the
hyperplane sums (character sums over the matrices `1 + u λ`) at the chosen places, the theta descent
`O.normalizedDescent` to `W`, and the Hecke polynomial `O.heckePolyOnForms` at the number
`O.liftHeckeRoot w` for a split place `w` off the level. Let `ε` split `I_n = I_N ⊕ I_l` with
`2 #r + 2 #N + 3 < #n`. Let `C`, from vectors of weight `κ` to vectors of weight `O.columnCount`, be
conjugate-linear and equivariant (`conjWeylRep`) for the real points of the second block. Let `x` be
supported at the chosen places. Let the level `K` fix the datum `Ψ` modulo the ideal `𝔪`, and after
conjugation by `x` fix the matrices `Y i`, each with independent columns. The places of `𝔪` lie in
`O.places` and the rows `e'` in the block `I_N`. Let `f h` be the inner product of `Ξ` with the
point form at `(h₁, h) x`. This form is supported on the class of `(h₁, h) x A` with value
`C (kernelVector O b 𝔪 Ψ κ g h)` there. Here `A = pointLift hY e'` is an integral point with columns
`Y` at the chosen places. The vector `kernelVector O b 𝔪 Ψ κ g h` lists the values at `(g, h)` of
the conjugate theta kernels of the pair `W, I_l` with datum `Ψ`, twisted by `b`, one for each basis
polynomial of weight `κ`. Then the class sum of `f` over `K` (the sum over the double cosets
weighted by `1 / #Aut`) is zero. -/
lemma stdClassSum_period_eq_zero (hO_fits : O.FitsParams l₀)
    (h_twist : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1) {Ξ : O.FormV}
    (h_reflect : O.HyperplaneSumsAnnihilate Ξ) (hθ : O.normalizedDescent Ξ = 0)
    {w : FinPlace E} {hw : star w ≠ w} {hw_off : w ∉ O.places.conjClosure}
    (h_hecke : O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w) Ξ = 0)
    (h_rank : 2 * card r + 2 * card N + 3 < card n) (ε : N ⊕ l ≃ n) {κ : InfinitePlace E → ℕ → ℕ}
    {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (inl i)))} {e' : r ↪ n}
    (hY : ∀ i : O.ChosenIndex, Function.Injective (Y i).mulVec)
    (C : (WeylIndex l κ → ℂ) →ₗ⋆[ℂ] WeylIndex n O.columnCount → ℂ)
    (hC : ∀ (g : GInf E (1 : n → ℤˣ)) (y : GInf E (1 : l → ℤˣ)) (ζ : WeylIndex l κ → ℂ),
      (∀ τ : InfinitePlace E, (g τ : GL n ℂ) = reindexGL ε (blockGL (1, y τ))) →
        conjWeylRep O.columnCount O.detExp g (C ζ) = C (conjWeylRep κ 0 y ζ))
    {b : AutChar E} {𝔪 : Modulus E} (h𝔪 : 𝔪.places ⊆ O.places) {Ψ : Matrix l r 𝔪.ResidueRing → ℂ}
    {g : G E O.signs} {h₁ : Gf E N} {x : Gf E n} (hx : x ∈ supportedOn n (.range O.chosenPlace))
    {K : Subgroup (Gf E l)} [hK : IsLevel K] {f : Gf E l → ℂ}
    (hf : ∀ h : Gf E l, f h = inner ℂ
      (pointForm (Y := Y) (U.block ε (h₁, h) * x) hY e' (C (kernelVector O b 𝔪 Ψ κ g h))) Ξ)
    {rowInBlock : r → N} (he' : ⇑e' = ε ∘ inl ∘ rowInBlock)
    (hK_fix : ∀ k : stdLevel E l, (k : Gf E l) ∈ K →
      (∀ T : Matrix l r 𝔪.ResidueRing, Ψ ((𝔪.reductionGL k⁻¹).val * T) = Ψ T) ∧
      ∃ h_mem : x⁻¹ * U.block ε (1, k) * x ∈ stdLevel E n, ∀ i : O.ChosenIndex,
        (stdLevel.reduceAt (O.placeAt (inl i)) ⟨_, h_mem⟩).val * Y i = Y i) :
    stdClassSum K f = 0 := by
  -- The point form evaluates `Ξ` at `(h₁, h) x * A` for the integral element
  -- `A = pointLift hY e'`: its columns are `Y` at the chosen places, its rows `e'` the rows
  -- `O.incl` of `1` at the twist places.
  let A : stdLevel E n := pointLift hY e'
  obtain ⟨hA_on, hA_col, hA_row⟩ := isPointLift_pointLift hY e'
  have h_value (h : Gf E l) : f h =
      gramForm (C (kernelVector O b 𝔪 Ψ κ g h)) (Ξ (U.block ε (h₁, h) * (x * A.val))) := by
    rw [hf, inner_pointForm, mul_assoc]
  have h_supp : x * A.val ∈ supportedOn n O.places :=
    mul_mem (supportedOn_mono (by simp) hx) hA_on
  have hΨ (k : stdLevel E l) (hk : (k : Gf E l) ∈ K) (T : Matrix l r 𝔪.ResidueRing) :
      Ψ ((𝔪.reductionGL k⁻¹).val * T) = Ψ T :=
    (hK_fix k hk).1 T
  -- The conjugate of the level by `x * A` fixes `Ξ`.
  have hΞ (k : Gf E l) (hk : k ∈ K) :
      algFormRep O.columnCount O.detExp ((x * A.val)⁻¹ * U.block ε (1, k) * (x * A.val)) Ξ.val =
        Ξ.val := by
    lift k to stdLevel E l using hK.le hk
    obtain ⟨-, h_mem, h_fixY⟩ := hK_fix k hk
    exact algFormRep_conj_block_apply_eq_self Ξ ε hx he' hA_col hA_row k h_mem h_fixY
  rw [funext h_value]
  exact stdClassSum_gramForm_kernelVector_eq_zero hO_fits h_twist h_reflect hθ h_hecke h_rank
    ε C (fun u ζ ↦ hC _ u ζ fun _ ↦ rfl) b h𝔪 g h₁ h_supp hΨ hΞ

omit [WeilData E] [Nonempty r] in
/-- Forms are fixed by the second block near the point of a divided lattice. A `DividedSplitting`
`V` is a splitting `V.ε` of `I_n = I_N ⊕ I_l` with the indices of `W` and those of a further index
type `ι` embedded in `N`; the embedding `z` is a parameter without conditions. A divided lattice `L`
is a lattice `γ 𝒪ⁿ`, with `γ = L.point` supported at the chosen places of `O`, that lies between
`ϖ 𝒪ⁿ` and `𝒪ⁿ` there, for the idele `ϖ = O.genIdele`. Every form `Ξ` in `O.FormV` on `U(I_n)` is
fixed by right translation (`algFormRep`) by `γ⁻¹ (1, k) γ`, with `(1, k) = U.block V.ε (1, k)`, if
the integral point `k` of the second block `I_l` is `1` modulo the square of the product of the
chosen places (`O.chosenModulusSq`). -/
lemma DividedSplitting.algFormRep_conj_block_eq_self {z : r ↪ l} (V : DividedSplitting N l ι O z)
    {Ξ : O.FormV} (L : DividedLattice O) (k : stdLevel E l)
    (hk : O.chosenModulusSq.reductionGL k = 1) :
    algFormRep O.columnCount O.detExp (L.point⁻¹ * U.block V.ε (1, k) * L.point) Ξ.val = Ξ.val := by
  -- The block `(1, k)` is integral, and it is `1` modulo the square of the chosen places.
  have h_mem := block_mem_stdLevel V.ε 1 k
  have h_block := map_stdLevel_block O.chosenModulusSq.reduction V.ε 1 k
  have h_one : O.chosenModulusSq.reductionGL ⟨_, h_mem⟩ = 1 := by
    rw [Modulus.reductionGL] at hk ⊢
    rw [h_block, hk, map_one, mk_one_one, map_one, map_one]
  -- The conjugate is integral and `1` modulo the chosen places; at the twist places it fixes the
  -- first block.
  have h_mem' := L.conj_mem_stdLevel _ h_one
  have h_conj := L.reduceAt_conj _ h_one
  have h_incl : ⇑O.incl = V.ε ∘ inl ∘ V.fixedEmb := (funext V.equiv_inl_fixedEmb).symm
  have h_fixY (i : O.ChosenIndex) : (stdLevel.reduceAt (O.placeAt (inl i)) ⟨_, h_mem'⟩).1 *
      inclMatrix _ O.incl = inclMatrix _ O.incl := by
    have h_red : stdLevel.reduceAt (O.placeAt (inl i)) ⟨_, h_mem'⟩ = 1 := h_conj i
    rw [h_red]
    exact Matrix.one_mul _
  -- So `algFormRep_conj_block_apply_eq_self` applies with `A = 1`.
  have h_col (i : O.ChosenIndex) : (stdLevel.reduceAt (O.placeAt (inl i)) (1 : stdLevel E n)).1 *
      inclMatrix (ResField (O.placeAt (inl i))) O.incl = inclMatrix _ O.incl := by
    rw [map_one, Units.val_one, Matrix.one_mul]
  have h_row (i : O.TwistIndex) : (stdLevel.reduceAt (O.placeAt (inr i)) (1 : stdLevel E n)).1ᵀ *
      inclMatrix (ResField (O.placeAt (inr i))) O.incl = inclMatrix _ O.incl := by
    rw [map_one, Units.val_one, transpose_one, Matrix.one_mul]
  simpa using algFormRep_conj_block_apply_eq_self Ξ V.ε L.mem_supportedOn h_incl h_col h_row k
    h_mem'
    h_fixY

open scoped Classical in
/-- For `η_h = star (kernelVector … g h)`, the class sum of
`h ↦ ⟪V.productForm L (x, h) y η_h, Ξ⟫` at `principalLevel l ϖSq` is zero.

Let `O` be a descent pair `(W, I_n)`, and
let `V` split `I_n = I_N ⊕ I_l` with the indices of `W` and those of a further index type `ι`
embedded in `N`. Let `L` be a divided lattice `γ 𝒪ⁿ`, with `γ = L.point` supported at the chosen
places. Let the archimedean parameter `l₀` on `W` correspond to that on `I_n` (`O.FitsParams`), and
let the residue characters `O.tamePart` be nontrivial at the twist places. Let the form `Ξ` on
`U(I_n)` be killed by the hyperplane sums at the chosen places, by the theta descent to `W` and by
the Hecke polynomial at the number `O.liftHeckeRoot w`, for a split place `w` off the level, and let
`2 #r + 2 #N + 3 < #n`. Let `ϖSq` be an integer generator of `O.chosenModulusSq.ideal`. The product
form `V.productForm L (x, h) y η` is supported on the class of `(x, h) γ`, with value the Cartan
product of `y`, of weight `O.colsPlus`, and `η`, of weight `O.colsMinus`. Take for `η` the conjugate
of `kernelVector … g h`, the vector of the conjugate theta kernels at `(g, h)` of the pair `W, I_l`
with any datum `Ψ` modulo `ϖSq`. -/
lemma DividedSplitting.stdClassSum_inner_productForm_eq_zero {z : r ↪ l}
    (V : DividedSplitting N l ι O z) (hO_fits : O.FitsParams l₀)
    (h_twist : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1) {Ξ : O.FormV}
    (h_reflect : O.HyperplaneSumsAnnihilate Ξ) (hθ : O.normalizedDescent Ξ = 0)
    {w : FinPlace E} {hw : star w ≠ w} {hw_off : w ∉ O.places.conjClosure}
    (h_hecke : O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w) Ξ = 0)
    (h_rank : 2 * card r + 2 * card N + 3 < card n) {ϖSq : RingOfIntegers E} [Fact (ϖSq ≠ 0)]
    (h_generator : O.chosenModulusSq.ideal = Ideal.span {ϖSq}) (L : DividedLattice O)
    (x : Gf E N) (y : WeylIndex N O.colsPlus → ℂ) (b : AutChar E)
    (Ψ : Matrix l r O.chosenModulusSq.ResidueRing → ℂ) (g : G E O.signs) :
    stdClassSum (principalLevel l ϖSq) (fun h : Gf E l ↦ inner ℂ (V.productForm L (x, h) y
      (star (kernelVector O b O.chosenModulusSq Ψ O.colsMinus g h))) Ξ) = 0 := by
  -- Apply the vanishing of periods to the conjugate-linear map `ζ ↦ y · conj ζ` and the point `γ`.
  let C : (WeylIndex l O.colsMinus → ℂ) →ₗ⋆[ℂ] WeylIndex n O.columnCount → ℂ :=
    cartanProduct V.ε 1 y ∘ₛₗ (starLinearEquiv ℂ).1
  -- `C` is equivariant for the real group of the second block.
  have hC (g : GInf E (1 : n → ℤˣ)) (u : GInf E (1 : l → ℤˣ)) (ζ : WeylIndex l O.colsMinus → ℂ)
      (hg : ∀ τ : InfinitePlace E, (g τ : GL n ℂ) = reindexGL V.ε (blockGL (1, u τ))) :
      conjWeylRep O.columnCount O.detExp g (C ζ) = C (conjWeylRep O.colsMinus 0 u ζ) := by
    have h_inv (τ : InfinitePlace E) : (g τ).1.1⁻¹ = (g τ).1.1ᴴ := by
      simpa using U.form_mul_inv_eq (g τ)
    -- In the first block the columns of `conj g` are those of `1`; in the second those of its
    -- inverse transpose, which is `g`, are given by `u`.
    have h_first (τ : InfinitePlace E) : ((g τ).1.1.map conj).submatrix id (V.ε ∘ inl) =
        (1 : Matrix n n ℂ).submatrix id (V.ε ∘ inl) := by
      simp [hg, ← ext_iff, reindex_equiv V.ε, Matrix.one_apply]
    have h_second (τ : InfinitePlace E) : ((g τ).1.1ᴴ.map conj)ᵀ.submatrix id (V.ε ∘ inr) =
        (1 : Matrix n n ℂ).submatrix id (V.ε ∘ inr) * (u τ).1.1.map (conj ∘ conj) := by
      simp [hg, ← ext_iff, Matrix.mul_apply, reindex_equiv V.ε, Matrix.one_apply]
    -- `conjWeylRep` acts through the conjugate matrix `gc`, which `weylRep_mulVec_cartanProduct`
    -- moves into `cartanProduct`; there it acts on the two factors by the Schur maps of those
    -- columns.
    let gc (τ : InfinitePlace E) : GL n ℂ := GeneralLinearGroup.map conj (g τ).1
    suffices h_factors : cartanProduct V.ε gc y (star ζ) =
        cartanProduct V.ε 1 y (star (conjWeylRep O.colsMinus 0 u ζ)) by
      simpa [gc, C, conjWeylRep, weylRep_mulVec_cartanProduct, V.hasColumnsBelow,
        HasColumnsBelow] using! h_factors
    simp [gc, conjWeylRep, cartanProduct, weylRep, star_mulVec, ← mulVec_transpose,
      conjTranspose_transpose, V.hasColumnsBelow.2.schur_mul_schur, ← map_inv, h_inv, h_first,
      h_second]
  have C_apply (ζ : WeylIndex l O.colsMinus → ℂ) : C ζ = cartanProduct V.ε 1 y (star ζ) := rfl
  simp_rw [DividedSplitting.productForm, LinearMap.comp_apply, inner_classForm, ← C_apply]
  refine stdClassSum_gramForm_kernelVector_eq_zero hO_fits h_twist h_reflect hθ h_hecke h_rank V.ε
    C (fun u ζ ↦ hC _ u ζ fun _ ↦ rfl) b (by simp [places_levelModulus_false]) g x
    (supportedOn_mono (by simp) L.mem_supportedOn)
    (fun k hk ↦ by simp [(Modulus.mem_principalLevel_iff h_generator k).1 hk]) fun k hk ↦ ?_
  lift k to stdLevel E l using principalLevel_le_stdLevel hk
  exact V.algFormRep_conj_block_eq_self L k ((Modulus.mem_principalLevel_iff h_generator k).1 hk)

end ThetaLift.Rows

end MemberOrthogonality
