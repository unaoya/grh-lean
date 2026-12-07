module

public import AutomorphicTheory.Weil.DualPairIntegrals.MixedModel
public import AutomorphicTheory.ThetaLift.Weil.Unramified.HeckeTransfer
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import NumberTheory.ClassField.HeckeL.NormOneEulerProductProperties
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicLeviRadical
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicSplitting
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.WittTheorem

/-!
# Lagrangians and their zero terms

For hermitian spaces `S` and `T`, a complete splitting of `S` into hyperbolic planes determines a
Lagrangian. The zero term of a Lagrangian is the mean of `θ (ϱ z f)` over adelic maps `z : S → T`
vanishing on that Lagrangian, modulo the rational maps. This file defines the zero term and proves
that it is independent of the choice of splitting.

* `ThetaLift.SiegelWeil.CompleteSplitting S p` is a splitting of `S` into `p` hyperbolic
  planes. Every Lagrangian comes from a splitting
  (`ThetaLift.SiegelWeil.Lagrangian.exists_completeSplitting`), and one is chosen for each
  (`ThetaLift.SiegelWeil.Lagrangian.chosenSplitting`).
* `ThetaLift.SiegelWeil.mixedValue` is the value `f[x]` in the model of a splitting.
  `ThetaLift.SiegelWeil.Lagrangian.zeroTerm` is its value `f[0]` and depends on the Lagrangian
  alone (`ThetaLift.SiegelWeil.zeroTerm_lagrangian_eq_theta`).
* `ThetaLift.SiegelWeil.theta_normalisedTorus_le` gives an integrable bound for theta,
  uniform along `ThetaLift.SiegelWeil.normalisedTorus`, when `rank T > rank S`.

## Relation to the literature

Source: undetermined.

See `AutomorphicTheory.ThetaLift.SiegelWeil.Formula.WeilRange` for the
references for Weil's range.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

namespace UnitaryGroups.Space
end UnitaryGroups.Space
namespace UnitaryGroups.Space.Splitting
end UnitaryGroups.Space.Splitting
namespace ThetaLift.SiegelWeil.CompleteSplitting
end ThetaLift.SiegelWeil.CompleteSplitting
namespace ThetaLift.SiegelWeil.Lagrangian
end ThetaLift.SiegelWeil.Lagrangian

@[expose] public section

open Weil


open Exchange


noncomputable section

/-!
## Splittings, Lagrangians and zero terms

A splitting `D : S.Splitting S₁ p` consists of dual isotropic frames `D.k`, `D.l` and an isometry
`D.i` from `S₁` to their complement; `θ _` on the space of rank zero turns a vector into a number.
-/

section Lagrangians

namespace ThetaLift.SiegelWeil
open FormalSeries.SiegelWeil UnitaryGroups.SiegelWeil Weil.SiegelWeil

open Matrix WeilData Space Splitting ENNReal Fintype Filling Subsingleton NumberFields.Core UnitaryGroups.Core MeasureTheory

variable {E n m n₁ r : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] [Fintype n₁] [DecidableEq n₁] [Fintype r] [DecidableEq r]
  {s : n → ℤˣ} {t : m → ℤˣ} {s₁ : n₁ → ℤˣ} (S : Space E n s) {S₁ : Space E n₁ s₁} (T : Space E m t)
  (p : Type) [Fintype p] [DecidableEq p]

/-- The type of splittings of `S` into `p` hyperbolic planes with zero-dimensional complement, that
is, of decompositions `S = l E ^ p ⊕ k E ^ p` with dual isotropic frames `l`, `k`. -/
abbrev CompleteSplitting : Type := S.Splitting (stdSpace E Empty) p

/-- The Weil representation of the pair `(S, T)` on the function space of `Hom(S, T)`, twisted by
the character `upsilonU1 ^ (n / 2)` of `det h`, where `n` is the rank of `S` and `n / 2` is rounded
down. In `splitWeil S T (g, h)` the element `g` is in the group of `S` and `h` in that of `T`. For
split `S` this twist makes the group of `T` act on slices by substitution alone
(`ThetaLift.SiegelWeil.mixedValue_splitWeil`). -/
abbrev splitWeil : G E s × G E t →* 𝒮 (S.hom T) →L[ℂ] 𝒮 (S.hom T) :=
  pairWeil S T (1 * upsilonU1 ^ (card n / 2)) 1

/-- The type of Lagrangians of `S`: subspaces `L` of `E ^ n` that are equal to their own orthogonal
complement for the form `x* J y` of `S`. -/
abbrev Lagrangian : Type :=
  {L : Submodule E (n → E) // ∀ y : n → E, y ∈ L ↔ ∀ x ∈ L, star x ⬝ᵥ S.J *ᵥ y = 0}

variable {S p} (D₁ : S.Splitting S₁ r) {A : Matrix n r E}

lemma homSlice_zero : D₁.homSlice T 0 = (D₁.homSource T).zeroTerm := by
  ext
  simp [homSlice]

attribute [scoped simp] homSlice_zero

omit [WeilData E] [DecidableEq n] [DecidableEq r] in
@[local simp↓]
lemma forall_colSpan_dot_eq_zero_iff {y : n → E} :
    (∀ x ∈ colSpan A, star x ⬝ᵥ y = 0) ↔ Aᴴ *ᵥ y = 0 := by
  classical
  refine ⟨fun h ↦ funext fun j ↦ h (A.col j) ⟨Pi.single j 1, A.mulVec_single_one j⟩, ?_⟩
  rintro h _ ⟨a, rfl⟩
  simp [star_mulVec_dotProduct, h]

/-- Let `D₁` be a splitting of `S` over `S₁`, with isotropic frame `k` and embedding `i` of `S₁`.
Every vector orthogonal to the columns of `k` has the form `k a + i w`. -/
private lemma exists_mulVec_add_mulVec_of_orthogonal (y : n → E) (hy : D₁.kᴴ *ᵥ S.J *ᵥ y = 0) :
    ∃ (a : r → E) (w : n₁ → E), D₁.k *ᵥ a + D₁.i *ᵥ w = y := by
  -- The frame `(l, k, i)` has an invertible Gram matrix and is square, so it spans. Write
  -- `y = l b + k a + i w`; orthogonality to `k` gives `b = 0`.
  let M : Matrix n ((r ⊕ r) ⊕ n₁) E := fromCols (fromCols D₁.l D₁.k) D₁.i
  have h_gram : IsUnit (Mᴴ * S.J * M) := by simp only [M, D₁.gram_eq_hyperbolicSum, isUnit_J]
  obtain ⟨X, hXM⟩ : HasLeftInv M := .of_isUnit_gram h_gram
  have hMX : M * X = 1 :=
    (mul_eq_one_comm_of_card_eq _ _ _ (by simp +arith [D₁.card_eq])).1 hXM
  obtain ⟨b, a, w, rfl⟩ :
      ∃ (b a : r → E) (w : n₁ → E), D₁.l *ᵥ b + D₁.k *ᵥ a + D₁.i *ᵥ w = y := by
    have h_span : M *ᵥ X *ᵥ y = y := by rw [mulVec_mulVec, hMX, one_mulVec]
    rw [fromCols_mulVec, fromCols_mulVec] at h_span
    exact ⟨(X *ᵥ y) ∘ .inl ∘ .inl, (X *ᵥ y) ∘ .inl ∘ .inr, (X *ᵥ y) ∘ .inr, h_span⟩
  have hb : b = 0 := by simpa [mulVec_add, ← Matrix.mul_assoc] using hy
  exact ⟨a, w, by simp [hb]⟩

variable (P : CompleteSplitting S p) (L : Lagrangian S) (γ : U S.J) (x : p → ℕ)

/-- For a complete splitting `P` of `S` and an adelic matrix `x`, the continuous functional
`f ↦ f[x]`: the slice of `f` at `x`, which is a number, the value at `x` in the Schrödinger model
attached to `P`. -/
def mixedValue (x : Matrix m p (𝔸 E)) : 𝒮 (S.hom T) →L[ℂ] ℂ :=
  θ ((stdSpace E Empty).hom T) ∘L P.homSlice T x

/-- The Lagrangian `k E ^ p` spanned by the columns of the frame `k` of a complete splitting `P`. -/
def CompleteSplitting.lagrangian : Lagrangian S :=
  ⟨colSpan P.k, by simpa [iff_def, forall_and, eq_zero P.i] using
                     exists_mulVec_add_mulVec_of_orthogonal P⟩

omit [WeilData E] in
lemma Lagrangian.eq_of_le {L L' : Lagrangian S} (h_le : L.val ≤ L') : L = L' :=
  Subtype.ext (h_le.antisymm fun y hy ↦
    (L.property y).2 fun x hx ↦ (L'.property y).1 hy x (h_le hx))

open Lagrangian CompleteSplitting

/-- Every Lagrangian `L` of `S` is the span of the isotropic frame `k` of a splitting `P` of `S`
into `r` hyperbolic planes, for some natural number `r`. -/
private lemma Lagrangian.exists_completeSplitting (L : Lagrangian S) :
    ∃ (r : ℕ) (P : CompleteSplitting S (Fin r)), P.lagrangian = L := by
  -- Extend a basis `k` of `L` to a splitting `S = ⟨k, l⟩ ⊥ V`. The space `V` is orthogonal to
  -- `L`, so lies in `L`; then its invertible Gram matrix is zero, and `V` has rank zero.
  obtain ⟨k, k_linv, k_range⟩ := exists_hasLeftInv_colSpan_eq L.val
  have mem_iff {y : n → E} : y ∈ colSpan k ↔ (kᴴ * S.J) *ᵥ y = 0 := by
    rw [← mulVec_mulVec, ← forall_colSpan_dot_eq_zero_iff, k_range]
    exact L.property y
  have isotropic : kᴴ * S.J * k = 0 :=
    ext_col fun j ↦ mem_iff.1 ⟨Pi.single j 1, k.mulVec_single_one j⟩
  refine (Fintype.truncEquivFin n).induction_on fun order ↦ ?_
  classical
  have h_count (ε : ℤˣ) : card (Fin (Module.finrank E L.val)) ≤ card {i : n // s i = ε} :=
    (S.card_le_card_preimage_of_isotropic k_linv isotropic ε).trans_eq
      (card_congr (Equiv.subtypeEquivRight fun i ↦ by simp))
  obtain ⟨d, ε, V, D, rfl⟩ : ∃ (d : ℕ) (ε : Fin d → ℤˣ) (V : Space E (Fin d) ε)
      (D : S.Splitting V (Fin (Module.finrank E L.val))), D.k = k :=
    ⟨_, _, _, S.exists_splitting_of_orders order.symm (finCongr (by simp))
      h_count k_linv isotropic⟩
  cases d with
  | zero =>
    let P : CompleteSplitting S (Fin (Module.finrank E L.val)) := by
      use D.k, D.l, 0 <;> simp [D.card_eq, ← ext_iff]
    exact ⟨Module.finrank E L.val, P, Subtype.ext k_range⟩
  | succ d =>
    let solve := (D.lᴴ * S.J).mulVecLin
    let c := Filling.columnPreimages solve D.i
    have hc : D.k * c = D.i :=
      Filling.columnPreimages_spec solve
        (fun v ↦ by
          have h_left : solve (D.k *ᵥ v) = v := by
            change (D.lᴴ * S.J) *ᵥ (D.k *ᵥ v) = v
            rw [mulVec_mulVec, D.gram_lk, one_mulVec]
          rw [h_left])
        (fun j ↦ mem_iff.2 (congrArg (col · j) D.gram_ki))
    have h_zero : V.J = 0 :=
      calc V.J = D.iᴴ * S.J * (D.k * c) := by rw [hc, D.gram_ii]
        _ = 0 := by rw [← Matrix.mul_assoc, D.gram_ik, Matrix.zero_mul]
    exact absurd h_zero V.isUnit_J.ne_zero

/-- A natural number `r` and a splitting of `S` into `r` hyperbolic planes whose isotropic frame `k`
spans the Lagrangian `L`, chosen once. -/
def Lagrangian.completeSplitting :
    {P : Σ r : ℕ, CompleteSplitting S (Fin r) // P.snd.lagrangian = L} :=
  Nonempty.some <| by
    obtain ⟨r, P, hP⟩ := L.exists_completeSplitting
    exact ⟨⟨r, P⟩, hP⟩

/-- The number of hyperbolic planes in the splitting chosen for the Lagrangian `L`. -/
abbrev Lagrangian.numPlanes : ℕ := L.completeSplitting.val.fst

/-- The complete splitting of `S` chosen for the Lagrangian `L`; its frame `k` spans `L`
(`ThetaLift.SiegelWeil.Lagrangian.lagrangian_chosenSplitting`). -/
abbrev Lagrangian.chosenSplitting : CompleteSplitting S (Fin L.numPlanes) :=
  L.completeSplitting.val.snd

lemma Lagrangian.lagrangian_chosenSplitting (L : Lagrangian S) :
    L.chosenSplitting.lagrangian = L :=
  L.completeSplitting.property

/-- The zero term along a Lagrangian `L`: the value at `0` in the Schrödinger model of the chosen
complete splitting `L.chosenSplitting`, whose frame `k` spans `L`. It sends `f` to the mean of
`θ (ϱ z f)` over the maps `z : S → T` that vanish on `L`, adelic modulo rational
(`UnitaryGroups.Space.Splitting.zeroTerm_apply`). -/
def Lagrangian.zeroTerm : 𝒮 (S.hom T) →L[ℂ] ℂ := mixedValue T L.chosenSplitting 0

/-- For a complete splitting `P` of `S`, the zero term along its Lagrangian is the value `f[0]` in
the Schrödinger model of `P`, so it does not depend on the splitting chosen. Here `P.homSource T` is
the induced splitting of `Hom(S, T)`, and `θ` on the space of rank zero turns a vector into a
number. -/
lemma zeroTerm_lagrangian_eq_theta (f : 𝒮 (S.hom T)) :
    P.lagrangian.zeroTerm T f = θ ((stdSpace E Empty).hom T) ((P.homSource T).zeroTerm f) := by
  -- The frame `P.k` lies in the span of the chosen frame `Q.k`, so is orthogonal to it.
  let Q : CompleteSplitting S (Fin P.lagrangian.numPlanes) := P.lagrangian.chosenSplitting
  have hQ : Q.lagrangian = P.lagrangian := P.lagrangian.lagrangian_chosenSplitting
  let solve := (Q.lᴴ * S.J).mulVecLin
  let c := Filling.columnPreimages solve P.k
  have hc : Q.k * c = P.k :=
    Filling.columnPreimages_spec solve
      (fun v ↦ by
        have h_left : solve (Q.k *ᵥ v) = v := by
          change (Q.lᴴ * S.J) *ᵥ (Q.k *ᵥ v) = v
          rw [mulVec_mulVec, Q.gram_lk, one_mulVec]
        rw [h_left])
      (fun j ↦ (congrArg Subtype.val hQ).ge ⟨Pi.single j 1, mulVec_single_one P.k j⟩)
  have h_orth : Q.kᴴ * S.J * P.k = 0 := by simp [← hc, ← Matrix.mul_assoc]
  have h_congr : (Q.homSource T).zeroTerm = (P.homSource T).zeroTerm :=
    P.zeroTerm_homSource_congr T h_orth (Subsingleton.elim Q.i P.i)
  change mixedValue T Q 0 f = _
  simp [mixedValue, h_congr]

/-- For a rational isometry `γ` of `S`, the splitting of `S` with no hyperbolic planes whose
complement is `S` itself, mapped in by `γ`. -/
def isometrySplitting : S.Splitting S Empty := by
  use 0, 0, γ <;> simp [↓← mem_U, ← ext_iff]

/-- For a rational isometry `γ` of `S`, the zero term on `Hom(S, T)` of the splitting without planes
given by `γ` is the Weil operator of `(γ⁻¹, 1)`, where `S.ratEmbed` embeds the rational points. -/
lemma zeroTerm_isometrySplitting (f : 𝒮 (S.hom T)) :
    ((isometrySplitting γ).homSource T).zeroTerm f = splitWeil S T (S.ratEmbed γ⁻¹, 1) f := by
  -- A rational point acts by a change of variables, and the mean in `zeroTerm` is over a point.
  have h_iCoord : (isometrySplitting γ).iCoord = (S.ratEmbed γ⁻¹).adeleMatrix := by
    rw [map_inv, G.adeleMatrix_inv, iCoord,
      show (isometrySplitting γ).iAdelic = (S.ratEmbed γ).adeleMatrix from rfl]
  ext y
  rw [Splitting.zeroTerm_apply, pairWeil_of_mem_Gamma S T _ _ (by simp [Γ]) (one_mem _),
    homSource_iAdelic, h_iCoord, eq_zero (kAdelic _)]
  simp

/-- Let `P` be a complete splitting of `S` with frame `k` and `γ` a rational isometry. The zero term
along the Lagrangian spanned by `γ k`, that of the splitting `P` moved by `γ`, is the zero term
along the Lagrangian of `P` taken after the Weil operator of `(γ⁻¹, 1)`. -/
lemma zeroTerm_lagrangian_isometrySplitting_comp (f : 𝒮 (S.hom T)) :
    (lagrangian ((isometrySplitting γ).comp P)).zeroTerm T f =
      P.lagrangian.zeroTerm T (splitWeil S T (S.ratEmbed γ⁻¹, 1) f) := by
  rw [zeroTerm_lagrangian_eq_theta, zeroTerm_homSource_comp, zeroTerm_lagrangian_eq_theta,
    ← zeroTerm_isometrySplitting]

omit [WeilData E] [Fintype r] in
/-- For a complete splitting `P` of `S` and an isotropic frame `A` with a left inverse, some
rational isometry `γ` makes the columns of `γ P.k` orthogonal to those of `A`. -/
lemma exists_isometry_orthogonal [Finite r] (hA : HasLeftInv A) (h_isotropic : Aᴴ * S.J * A = 0) :
    ∃ γ : U S.J, Aᴴ * S.J * (γ.val.val * P.k) = 0 := by
  let : Fintype r := Fintype.ofFinite r
  -- `A` extends to a splitting of `S`, which has rank `2 * card p`.
  have card_le : card r ≤ card p := by
    classical
    have hneg := S.card_le_card_preimage_of_isotropic hA h_isotropic (-1)
    have hpos := S.card_le_card_preimage_of_isotropic hA h_isotropic 1
    have hsum := Fintype.card_subtype_compl (fun i : n ↦ s i = -1)
    have hpos' : card r ≤ card {i : n // ¬ s i = -1} := by
      refine hpos.trans_eq (card_congr (Equiv.subtypeEquivRight fun i ↦ ?_))
      rcases Int.units_eq_one_or (s i) with hi | hi <;>
        simp [Set.mem_preimage, hi]
    have hneg' : card r ≤ card {i : n // s i = -1} :=
      hneg.trans_eq (card_congr (Equiv.subtypeEquivRight fun i ↦ by simp))
    have hP : card n = 2 * card p := by simpa using P.card_eq
    omega
  obtain ⟨ι⟩ : Nonempty (r ↪ p) := Function.Embedding.nonempty_of_card_le card_le
  -- By Witt's theorem some `γ` takes the columns `ι` of the isotropic frame `P.k` to `A`.
  let k' : Matrix n r E := P.k.submatrix id ι
  have h_linv : (P.lᴴ * S.J).submatrix ι id * k' = 1 := (show
    (P.lᴴ * S.J * P.k).submatrix ι ι = 1 by simp)
  have h_orth : k'ᴴ * S.J * P.k = 0 := (show (P.kᴴ * S.J * P.k).submatrix ι id = 0 by simp)
  have h_gram : k'ᴴ * S.J * k' = 0 := (show (P.kᴴ * S.J * P.k).submatrix ι ι = 0 by simp)
  obtain ⟨γ, hγ⟩ : ∃ γ : U S.J, γ.val.val * k' = A :=
    S.witt ⟨_, h_linv⟩ hA (h_gram.trans h_isotropic.symm)
  exact ⟨γ, by rw [← hγ, U.gram_invariant, h_orth]⟩

/-- Let `D₁` split `S` over `S₁`, and let `L` be a Lagrangian of `S` that contains the columns of
`D₁.k`. The preimage of `L` under the embedding `D₁.i` is its own orthogonal complement in `S₁`. -/
private lemma mem_comap_iff_forall_dot_eq_zero {L : Lagrangian S} (hL : colSpan D₁.k ≤ L) (y : n₁ → E) :
    y ∈ L.val.comap D₁.i.mulVecLin ↔
      ∀ x ∈ L.val.comap D₁.i.mulVecLin, star x ⬝ᵥ S₁.J *ᵥ y = 0 := by
  have h_isometry (a : r → E) (w : n₁ → E) :
      star (D₁.k *ᵥ a + D₁.i *ᵥ w) ⬝ᵥ S.J *ᵥ D₁.i *ᵥ y = star w ⬝ᵥ S₁.J *ᵥ y := by
    simp [star_mulVec_dotProduct, ← Matrix.mul_assoc]
  rw [Submodule.mem_comap, mulVecLin_apply, L.property]
  refine ⟨fun h w hw ↦ by simpa [← h_isometry 0 w] using h (D₁.i *ᵥ w) hw, fun h x hx ↦ ?_⟩
  -- A vector of `L` is orthogonal to `k`, so is `k a + i w`, and `i w` lies in `L`.
  have h_orth : D₁.kᴴ *ᵥ S.J *ᵥ x = 0 :=
    forall_colSpan_dot_eq_zero_iff.1 fun z hz ↦ (L.property x).1 hx z (hL hz)
  obtain ⟨a, w, rfl⟩ := exists_mulVec_add_mulVec_of_orthogonal D₁ x h_orth
  have hw : D₁.i *ᵥ w ∈ L.val := (add_mem_cancel_left (hL ⟨a, rfl⟩)).1 hx
  rw [h_isometry, h w hw]

/-- Let `D₁` be a Witt decomposition `S = (l E^r ⊕ k E^r) ⊥ S₁` with isotropic frame `D₁.k`. The
Lagrangians of `S₁` are in bijection with the Lagrangians of `S` that contain the columns of `D₁.k`.
The zero term of the image is the zero term in `S₁` composed with the zero term
`𝒮(Hom(S,T)) → 𝒮(Hom(S₁,T))` along the induced splitting `D₁.homSource T`. Here the zero term along
`L` sends `f` to the mean of `θ(ϱ z f)` over the maps `z` vanishing on `L`, adelic modulo
rational. -/
lemma exists_lagrangian_equiv_containing :
    ∃ σ : Lagrangian S₁ ≃ {L : Lagrangian S // colSpan D₁.k ≤ L},
      ∀ (L : Lagrangian S₁) (f : 𝒮 (S.hom T)),
        Lagrangian.zeroTerm T (σ L) f = Lagrangian.zeroTerm T L ((D₁.homSource T).zeroTerm f) := by
  -- A Lagrangian `L₁` of `S₁` goes to the span of `k` and `i L₁`; a Lagrangian `L` that contains
  -- `k` goes back to its preimage under `i`.
  let up (L : Lagrangian S₁) : Lagrangian S := lagrangian (D₁.comp L.chosenSplitting)
  let down (L : {L : Lagrangian S // colSpan D₁.k ≤ L}) : Lagrangian S₁ :=
    ⟨L.val.val.comap D₁.i.mulVecLin, mem_comap_iff_forall_dot_eq_zero D₁ L.property⟩
  have mem_up (L : Lagrangian S₁) (y : n → E) :
      y ∈ (up L).val ↔ ∃ a : r → E, ∃ w ∈ L.val, D₁.k *ᵥ a + D₁.i *ᵥ w = y := by
    conv_rhs => rw [← L.lagrangian_chosenSplitting]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x ∘ .inl, _, ⟨x ∘ .inr, rfl⟩, by simp [Splitting.comp]⟩
    · rintro ⟨a, _, ⟨b, rfl⟩, rfl⟩
      exact ⟨a ⊕ᵥ b, by simp [Splitting.comp]⟩
  have le_up (L : Lagrangian S₁) : colSpan D₁.k ≤ up L :=
    fun _ ⟨a, ha⟩ ↦ (mem_up L _).2 ⟨a, 0, zero_mem _, by simpa using ha⟩
  have down_up (L : Lagrangian S₁) : down ⟨up L, le_up L⟩ = L :=
    (eq_of_le fun w hw ↦ (mem_up L (D₁.i *ᵥ w)).2 ⟨0, w, hw, by simp⟩).symm
  have up_down (L : {L : Lagrangian S // colSpan D₁.k ≤ L}) : up (down L) = L :=
    eq_of_le fun y hy ↦ by
      obtain ⟨a, w, hw, rfl⟩ := (mem_up (down L) y).1 hy
      exact add_mem (L.property ⟨a, rfl⟩) hw
  refine ⟨⟨fun L ↦ ⟨up L, le_up L⟩, down, down_up, fun L ↦ Subtype.ext (up_down L)⟩, fun L f ↦ ?_⟩
  -- The zero term of the composite splitting is taken in two stages.
  change (lagrangian (D₁.comp L.chosenSplitting)).zeroTerm T f = _
  rw [zeroTerm_lagrangian_eq_theta, zeroTerm_homSource_comp]
  simp [Lagrangian.zeroTerm, mixedValue]

/-- Let `P.levi (a, 1)` be the Levi element that acts on the frame `P.k` by `a`, and let `h` be in
the group of `T`. In the Schrödinger model of `P` the pair acts by
`f[x] ↦ χ (det a)⁻¹ √|det a| ^ rank T f[h⁻¹ x a]`, where `χ = AutChar.spaceChar 1 (rank T)` is
a unitary character of the ideles, `|·|` is `ideleAbs` and `h⁻¹.adeleMatrix` is the matrix of
`h⁻¹`. -/
private lemma mixedValue_splitWeil_levi (a : GL p (𝔸 E)) (h : G E t) (x : Matrix m p (𝔸 E))
    (f : 𝒮 (S.hom T)) :
    mixedValue T P x (splitWeil S T (P.levi (a, 1), h) f) =
      (((AutChar.spaceChar 1 (card m)).val a.det : ℂ)⁻¹ * √(ideleAbs a.det) ^ card m) *
        mixedValue T P (h⁻¹.adeleMatrix * x * a.val) f := by
  -- The complement of `P` has rank zero, so `h` acts trivially on its function space.
  have h_trivial (φ : 𝒮 ((stdSpace E Empty).hom T)) :
      pairWeil (stdSpace E Empty) T 1 1 (1, h) φ = φ := by
    simp [pairWeil, eq_one (G.onHom _)]
  simp only [mixedValue, splitWeil, ContinuousLinearMap.comp_apply, homSlice_levi, h_trivial,
    show card n / 2 = card p by simp [P.card_eq], map_smul, smul_eq_mul]

/-- The group of `T` acts in the Schrödinger model by substitution:
`(splitWeil S T (1, h) f)[x] = f[h⁻¹ x]`, where `f[x] = mixedValue T P x f`. -/
lemma mixedValue_splitWeil (h : G E t) (x : Matrix m p (𝔸 E)) (f : 𝒮 (S.hom T)) :
    mixedValue T P x (splitWeil S T (1, h) f) = mixedValue T P (h⁻¹.adeleMatrix * x) f := by
  simpa [Prod.mk_one_one] using mixedValue_splitWeil_levi T P 1 h x f

/-- The theta function in the Schrödinger model of `P`: `θ (splitWeil S T (1, h) f)` is the sum of
the slices `f[h⁻¹ ξ]` over the rational matrices `ξ`, which `T.x⁻¹` puts in standard coordinates. -/
private lemma hasSum_mixedValue_theta_splitWeil (h : G E t) (f : 𝒮 (S.hom T)) :
    HasSum (fun ξ : Matrix m p E ↦ mixedValue T P (h⁻¹.adeleMatrix * (T.x⁻¹.val * ξ.map toAdele)) f)
      (θ (S.hom T) (splitWeil S T (1, h) f)) := by
  simp only [← mixedValue_splitWeil]
  exact P.hasSum_theta_homSlice T _

/-- For `x : p → ℕ`, the operator `2 ^ (-d * rank T * ∑ i, x i) • splitWeil S T (P.levi (δ, 1), 1)`,
where `d` is the number of infinite places and `δ = UnitaryGroups.Core.dyadicDiag x` is diagonal with entries
`2 ^ x i` at the infinite places and `1` at the finite places. -/
def normalisedTorus : 𝒮 (S.hom T) →L[ℂ] 𝒮 (S.hom T) :=
  (((2 ^ Core.numInfPlaces E) ^ ∑ i : p, x i) ^ card m : ℂ)⁻¹ •
    splitWeil S T (P.levi (dyadicDiag (x ·), 1), 1)

/-- For a complete splitting `P` of `S`, the normalised torus operator `normalisedTorus T P x` on
the function space of `Hom(S, T)` is the identity at `x = 0`. -/
@[simp]
lemma normalisedTorus_zero : normalisedTorus T P 0 = 1 := by
  simp [normalisedTorus, dyadicDiag, ← Pi.one_def, Prod.mk_one_one]

/-- The normalising factor of `normalisedTorus T P x` cancels `√|det δ| ^ rank T` for
`δ = UnitaryGroups.Core.dyadicDiag x`: the value at `y` of the image of `f` has the norm of `f[y δ]`. -/
private lemma norm_mixedValue_normalisedTorus (y : Matrix m p (𝔸 E)) (f : 𝒮 (S.hom T)) :
    ‖mixedValue T P y (normalisedTorus T P x f)‖ =
      ‖mixedValue T P (y * (dyadicDiag fun i : p ↦ x i : GL p (𝔸 E)).val) f‖ := by
  simp [normalisedTorus, mixedValue_splitWeil_levi, ideleAbs_det_dyadicDiag_natCast,
    Real.sqrt_sq_eq_abs, Circle.norm_coe, field]

/-- Let `P` be a complete splitting of `S` into `p` planes and let the rank of `T` exceed `2 p`.
There is a measurable function `N` on the group of `T`, with finite integral for `T.quotMeasure`
(the measure that computes integrals over the quotient by the rational points), such that the theta
functional `θ` satisfies `‖θ (splitWeil S T (1, h) (A x f))‖ ≤ N h * ‖f‖` for all `h`, `f` and
`x : p → ℕ`, where `A x = normalisedTorus T P x`. At `x = 0` this is the convergence of the theta
integral in the Siegel–Weil formula; the bound is uniform in the torus element.

Compare Weil's convergence criterion for the theta integral of a unitary dual pair; the hypothesis
here, that `T` has rank above `2 p`, is stronger than Weil's condition on the Witt index of `T`. -/
lemma theta_normalisedTorus_le (hm : 2 * card p < card m) :
    ∃ N : G E t → ℝ≥0∞,
      Measurable N ∧
      ∫⁻ h : G E t, N h ∂T.quotMeasure ≠ ⊤ ∧
      ∀ (h : G E t) (x : p → ℕ) (f : 𝒮 (S.hom T)),
        ‖θ (S.hom T) (splitWeil S T (1, h) (normalisedTorus T P x f))‖ₑ ≤ N h * ‖f‖ₑ := by
  -- Expand `θ` as a sum over rational matrices `ξ`. The term of `ξ` is read at `pt ξ = h⁻¹ ξ δ`
  -- with `δ = dyadicDiag x`, so `exists_tsum_slice_le` bounds the sum by `M * ‖f‖` times the
  -- number of `ξ` with `pt ξ` in a compact set `Ω`. For these, `h⁻¹ ξ` lies in a compact set `B`
  -- independent of `x`.
  obtain ⟨Ω, hΩ, M, hM⟩ :
      ∃ Ω : Set (m × p → 𝔸 E), IsCompact Ω ∧ ∃ M : NNReal,
        ∀ {ι : Type} [AddGroup ι] (φ : ι →+ m × p → 𝔸 E) (f : 𝒮 (S.hom T)),
          ∑' ξ : ι, ‖(P.homSource T).slice (φ ξ) f‖ₑ ≤ (φ ⁻¹' Ω).encard * M * ‖f‖ₑ :=
    (P.homSource T).exists_tsum_slice_le
  let B : Set (Matrix m p (𝔸 E)) := (fun (a, (c : Matrix p p (𝔸 E))) ↦ vecToMatrix a * c) ''
    Ω ×ˢ (Metric.closedBall 0 1 ×ˢ Ô E : Set (𝔸 E)).matrix
  have hB : IsCompact B :=
    (hΩ.prod isCompact_closedBall_prod_integral.matrix).image (by fun_prop [vecToMatrix])
  let near (h : G E t) : Set (Matrix m p E) :=
    {ξ | (T.toRatCoords h).val⁻¹.val * ξ.map toAdele ∈ B}
  have meas_mem (ξ : Matrix m p E) : MeasurableSet {h : G E t | ξ ∈ near h} :=
    (hB.isClosed.preimage_of_continuous
      (f := fun h : G E t ↦ T.x.val * (h⁻¹.adeleMatrix * T.x⁻¹.val) * ξ.map toAdele)).measurableSet
  have meas : Measurable fun h : G E t ↦ ((near h).encard : ℝ≥0∞) :=
    .comp .of_discrete (measurable_encard.comp (measurable_pi_iff.2 fun ξ ↦ (meas_mem ξ).mem))
  refine ⟨fun h ↦ (near h).encard * (‖θ ((stdSpace E Empty).hom T)‖ₑ * M), meas.mul_const _, ?_,
    fun h x f ↦ ?_⟩
  · -- The count has a finite integral by reduction theory; here the rank condition is used.
    rw [lintegral_mul_const _ meas]
    exact mul_ne_top (T.lintegral_encard_ne_top hB fun _ ↦ hm) coe_ne_top
  let δ : GL p (𝔸 E) := dyadicDiag (x ·)
  let pt : Matrix m p E →+ m × p → 𝔸 E :=
    .mk' (fun ξ ↦ matrixToVec ((T.toRatCoords h).val⁻¹.val * ξ.map toAdele * δ.val))
      (by simp [Matrix.map_add, Matrix.mul_add, Matrix.add_mul])
  -- The inverse of `δ` lies in the unit box.
  have preimage_sub : pt ⁻¹' Ω ⊆ near h :=
    fun ξ hξ ↦ ⟨(pt ξ, δ⁻¹.val), ⟨hξ, dyadicDiag_inv_mem x⟩, by simp [pt]⟩
  have term_eq (ξ : Matrix m p E) :
      ‖mixedValue T P (h⁻¹.adeleMatrix * (T.x⁻¹.val * ξ.map toAdele)) (normalisedTorus T P x f)‖ₑ =
        ‖θ ((stdSpace E Empty).hom T) ((P.homSource T).slice (pt ξ) f)‖ₑ := by
    have h_point : h⁻¹.adeleMatrix * (T.x⁻¹.val * ξ.map toAdele) * δ.val =
        T.x⁻¹.val * ((T.toRatCoords h).val⁻¹.val * ξ.map toAdele * δ.val) := by
      simp [toRatCoords, G.adeleMatrix, ← Matrix.mul_assoc]
    rw [← ofReal_norm, norm_mixedValue_normalisedTorus, ofReal_norm, h_point, mixedValue,
      ContinuousLinearMap.comp_apply, homSlice_eq_slice, AddMonoidHom.mk'_apply]
  calc _ ≤ ∑' ξ, ‖θ ((stdSpace E Empty).hom T) ((P.homSource T).slice (pt ξ) f)‖ₑ := by
        grw [← (hasSum_mixedValue_theta_splitWeil T P h _).tsum_eq, enorm_tsum_le_tsum_enorm]
        exact (tsum_congr term_eq).le
    _ ≤ ‖θ ((stdSpace E Empty).hom T)‖ₑ * ((pt ⁻¹' Ω).encard * M * ‖f‖ₑ) := by
        grw [← hM pt, ← ENNReal.tsum_mul_left, ← ContinuousLinearMap.le_opENorm]
    _ ≤ (near h).encard * (‖θ ((stdSpace E Empty).hom T)‖ₑ * M) * ‖f‖ₑ := by
        grw [Set.encard_mono preimage_sub]
        exact le_of_eq (by ring)

end ThetaLift.SiegelWeil

end Lagrangians

end
