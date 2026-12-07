module

public import AutomorphicTheory.AutomorphicForm.LocalGL.Iwahori.SphericalExponents
public import GaloisRepresentations.Selmer.GaloisRep.TaylorWiles
public import KeyTheorems.GoodTwists.AuxiliaryHecke.OnePrime

/-!
# Local choices at Taylor–Wiles primes

The uniformiser, tame generator and logarithm at each auxiliary place determine the diamond
operator. The local action on forms of principal level gives parahoric eigenvectors.
-/

open AutomorphicForm ClassField MatrixAlgebra NumberFields SchurModule Selmer UnitaryGroups Weil

namespace GoodTwists.Patching
end GoodTwists.Patching
namespace Selmer.Patching.TaylorWilesPlaces
end Selmer.Patching.TaylorWilesPlaces
namespace Selmer.Patching.TaylorWilesPlaces.LocalChoice
end Selmer.Patching.TaylorWilesPlaces.LocalChoice
namespace Selmer.Patching.BaseLevel
end Selmer.Patching.BaseLevel
namespace Selmer.Patching.BaseLevel.IsGalRepTwist
end Selmer.Patching.BaseLevel.IsGalRepTwist

@[expose] public section


open GoodTwists

open Pi Fintype Polynomial Nat Group Submodule ComplexOrder

attribute [local instance low] Fintype.ofFinite

-- Ring homomorphisms are additive and multiplicative: the direct instances are tried first.
attribute [local instance 1100] RingHomClass.toAddMonoidHomClass MonoidHomClass.toMulHomClass

namespace GoodTwists
namespace Patching
open AutomorphicForm.Patching Selmer.Patching
end GoodTwists.Patching
namespace Selmer.Patching.BaseLevel
open Patching
end Selmer.Patching.BaseLevel
namespace GoodTwists.Patching
end Patching
end GoodTwists
namespace GoodTwists
namespace Patching
open AutomorphicForm.Patching Selmer.Patching
end GoodTwists.Patching
namespace Selmer.Patching.BaseLevel
open Patching
namespace IsGalRepTwist
end IsGalRepTwist
end Selmer.Patching.BaseLevel
namespace GoodTwists.Patching
end Patching
end GoodTwists
namespace GoodTwists
namespace Patching
open AutomorphicForm.Patching Selmer.Patching
end GoodTwists.Patching
namespace Selmer.Patching.TaylorWilesPlaces
open Patching
end Selmer.Patching.TaylorWilesPlaces
namespace GoodTwists.Patching
end Patching
end GoodTwists
namespace GoodTwists
namespace Patching
open AutomorphicForm.Patching Selmer.Patching
end GoodTwists.Patching
namespace Selmer.Patching.TaylorWilesPlaces
open Patching
namespace LocalChoice
end LocalChoice
end Selmer.Patching.TaylorWilesPlaces
namespace GoodTwists.Patching
end Patching
end GoodTwists

namespace GoodTwists
namespace Patching
section  -- declarations of `Patching.TaylorWilesPlaces`
open Selmer.Patching.TaylorWilesPlaces
open AutomorphicForm.Patching Selmer.Patching
open Selmer.Patching.TaylorWilesPlaces

open Valued

variable {E J : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Algebra E Ω] {m : ℕ}

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.TaylorWilesPlaces in
/-- A local choice at one auxiliary place `w = Q.place j`: a uniformiser `ϖ`, a unit `tameUnit` and
a logarithm `ind` on the units of the residue field, fitted to the Frobenius element `φ` and the
tame generator `γ` of the Frobenius datum `Q.frobData j`. Here `Q` is a family of places, no two
equal or conjugate, with `m ∣ q - 1` for the order `q` of each residue field. -/
structure _root_.Selmer.Patching.TaylorWilesPlaces.LocalChoice (Q : TaylorWilesPlaces E J m) (j : J) where
  /-- A uniformiser that the local Artin map sends to the class of `φ`. -/
  ϖ : (LocField (Q.place j))ˣ
  /-- A unit that the local Artin map sends to the class of `γ`. -/
  tameUnit : (LocField (Q.place j))ˣ
  /-- The logarithm modulo `m` on the units of the residue field, to the base the residue of
  `tameUnit`. -/
  ind : (ResField (Q.place j))ˣ →* Multiplicative (ZMod m)
  /-- `ϖ` is a uniformiser. -/
  v_ϖ : v ϖ.1 = .exp (-1)
  /-- `tameUnit` is a unit of the ring of integers. -/
  v_tameUnit : v tameUnit.1 = 1
  /-- The Artin symbol of `ϖ` is the class of `φ`. -/
  localArtin_ϖ : localArtin Gal(Ω/E) (Q.frobData j).valuationSubring (Q.place j) ϖ =
    ⟦⟨(Q.frobData j).frob, inv_mem_iff.1 (Q.frobData j).isFrob_inv.1⟩⟧
  /-- The Artin symbol of `tameUnit` is the class of `γ`. -/
  localArtin_tameUnit : localArtin Gal(Ω/E) (Q.frobData j).valuationSubring (Q.place j) tameUnit =
    ⟦⟨(Q.frobData j).isPlaceOver.tameGenerator, (Q.frobData j).isPlaceOver.tameGenerator.2.1⟩⟧
  /-- The logarithm of the residue of `tameUnit` is `1`. -/
  ind_tameUnit : ind (residueUnit tameUnit) = .ofAdd 1

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.TaylorWilesPlaces in
/-- Let `Q` be a family of auxiliary places: Frobenius data at finite places of `E`, no two places
equal or conjugate, with `m ∣ q - 1` for the order `q` of each residue field. Each place
`Q.place j` admits a local choice: a uniformiser and a unit whose Artin symbols are the classes of
the Frobenius element and of the tame generator, and a logarithm modulo `m` on the units of the
residue field, to the base the residue of that unit. -/
lemma _root_.Selmer.Patching.TaylorWilesPlaces.nonempty_localChoice (Q : TaylorWilesPlaces E J m) (j : J) : Nonempty (Q.LocalChoice j) := by
  obtain ⟨z, z_tame⟩ : ∃ z : (LocField (Q.place j))ˣ, (Q.frobData j).isPlaceOver.IsTameUnit z :=
    (Q.frobData j).isPlaceOver.exists_isTameUnit
  obtain ⟨hz, art_z, gen_z, v_z⟩ := z_tame
  obtain ⟨ϖ, v_ϖ, art_ϖ⟩ := (Q.frobData j).isPlaceOver.exists_localArtin_eq
    (Q.frobData j).isFrob_inv 1
  let ind := residueLogarithm (Q.dvd_q_sub_one j) gen_z
  have h_ind : ind (residueUnit z.1) = .ofAdd 1 := by
    have residue_eq : (LocInt (Q.place j)).unitGroupToResidueFieldUnits ⟨z, hz⟩ =
        residueUnit z.1 := eq_residueUnit rfl rfl
    rw [← residue_eq]
    exact residueLogarithm_spec (Q.dvd_q_sub_one j) gen_z
  exact ⟨ϖ, z, ind, v_ϖ, v_z, art_ϖ, art_z, h_ind⟩

section  -- declarations of `Patching.TaylorWilesPlaces.LocalChoice`
open Selmer.Patching.TaylorWilesPlaces.LocalChoice
open Selmer.Patching.TaylorWilesPlaces.LocalChoice

variable {Q : TaylorWilesPlaces E J m} {j : J} (P : Q.LocalChoice j) {N : ℕ} [NeZero N]

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.TaylorWilesPlaces Selmer.Patching.TaylorWilesPlaces.LocalChoice in
/-- The logarithm `ind₁ g = ind g₁₁` of the first entry, on the stabiliser in `GL_N(𝔽_w)` of the
line of the first basis vector. -/
noncomputable abbrev _root_.Selmer.Patching.TaylorWilesPlaces.LocalChoice.indLine :
    residueLineStabilizer (ResField (Q.place j)) N →* Multiplicative (ZMod m) :=
  P.ind.comp firstEntry

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.TaylorWilesPlaces Selmer.Patching.TaylorWilesPlaces.LocalChoice in
/-- The logarithm `indDet = ind ∘ det` on `GL_N(𝔽_w)`. -/
noncomputable abbrev _root_.Selmer.Patching.TaylorWilesPlaces.LocalChoice.indDet : GL (Fin N) (ResField (Q.place j)) →* Multiplicative (ZMod m) :=
  P.ind.comp Matrix.GeneralLinearGroup.det

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.TaylorWilesPlaces Selmer.Patching.TaylorWilesPlaces.LocalChoice in
/-- On the line stabilizer, `indLine` applies the logarithm to the first entry. -/
lemma _root_.Selmer.Patching.TaylorWilesPlaces.LocalChoice.indLine_apply
    (k : residueLineStabilizer (ResField (Q.place j)) N) :
    P.indLine k = P.ind (firstEntry k) := rfl

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.TaylorWilesPlaces Selmer.Patching.TaylorWilesPlaces.LocalChoice in
omit [NeZero N] in
/-- On the full residue group, `indDet` applies the logarithm to the determinant. -/
lemma _root_.Selmer.Patching.TaylorWilesPlaces.LocalChoice.indDet_apply
    (k : GL (Fin N) (ResField (Q.place j))) :
    P.indDet k = P.ind (Matrix.GeneralLinearGroup.det k) := rfl

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.TaylorWilesPlaces Selmer.Patching.TaylorWilesPlaces.LocalChoice in
/-- The element `⟨γ⟩ = diag (z, 1, …, 1)` of `GL_N(𝔽_w)`, where `z` is the residue of
`P.tameUnit`. -/
noncomputable def _root_.Selmer.Patching.TaylorWilesPlaces.LocalChoice.diamond : GL (Fin N) (ResField (Q.place j)) :=
  diagGL (Pi.mulSingle 0 (residueUnit P.tameUnit))

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.TaylorWilesPlaces Selmer.Patching.TaylorWilesPlaces.LocalChoice in
/-- The transfer of `ind₁` from the stabiliser of the line to `GL_N(𝔽_w)` is `ind ∘ det`. -/
lemma _root_.Selmer.Patching.TaylorWilesPlaces.LocalChoice.transfer_indLine : (P.indLine (N := N)).transfer = P.indDet :=
  transfer_comp_firstEntry P.ind

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.TaylorWilesPlaces Selmer.Patching.TaylorWilesPlaces.LocalChoice in
/-- The logarithm of the determinant of the diamond element is `1` modulo `m`. -/
lemma _root_.Selmer.Patching.TaylorWilesPlaces.LocalChoice.indDet_diamond : P.indDet (P.diamond (N := N)) = .ofAdd 1 := by
  have h_det : Matrix.GeneralLinearGroup.det (P.diamond (N := N)) = residueUnit P.tameUnit.1 :=
    Units.ext (by simp [diamond, ← Units.coe_prod])
  rw [P.indDet_apply, h_det, P.ind_tameUnit]

end

end
end Patching
end GoodTwists

namespace GoodTwists
namespace Patching
section  -- declarations of `Patching.BaseLevel`
open Selmer.Patching.BaseLevel
open AutomorphicForm.Patching Selmer.Patching
open Selmer.Patching.BaseLevel

section BaseData

variable {p : ℕ} [ThePrime p] [PadicIso p] {E : Type} [Field E] [CMType E]
  [Algebra E Ω] {n : Type} [Fintype n] [DecidableEq n]
  [Nonempty n] {V : Space E n 1} {κ : Weight E} {J : Type} [Fintype J] [DecidableEq J] {ν c : ℕ}
  {D : BaseLevel V κ c} (Q : TaylorWilesPlaces E J (p ^ ν))

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
variable (D) in
/-- The action of the group `GL_n(𝔽_w)` at the auxiliary place `w = Q.place j` on the forms of
principal level. -/
noncomputable def _root_.Selmer.Patching.BaseLevel.placeRep (j : J) :
    GL (Fin (card n)) (ResField (Q.place j)) →* D.integralEnd Q.place :=
  (D.residueRep Q).comp (.mulSingle (fun i : J ↦ GL (Fin (card n)) (ResField (Q.place i))) j)

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
variable (D) in
/-- The action of the stabiliser of a line in `GL_n(𝔽_w)` at the auxiliary place `w = Q.place j`. -/
noncomputable def _root_.Selmer.Patching.BaseLevel.lineRep (j : J) :
    residueLineStabilizer (ResField (Q.place j)) (card n) →* D.integralEnd Q.place :=
  (D.placeRep Q j).comp (residueLineStabilizer (ResField (Q.place j)) (card n)).subtype

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
omit [Nonempty n] [DecidableEq J] in
/-- If the auxiliary places `w j = Q.place j` are off the base level, the Hecke algebra commutes
with `D.residueRep Q`, the action of `∏ GL_n(𝔽_{w j})` on the forms of principal level. -/
lemma _root_.Selmer.Patching.BaseLevel.commute_heckeAction_residueRep (hQ : ∀ j : J, D.IsOffLevel (ℓ := p) ![] (Q.place j))
    (s : D.heckeAlgebra Q.place)
      (g : ∀ j : J, GL (Fin (card n)) (ResField (Q.place j))) :
    Commute (heckeAction s) (D.residueRep Q g) := by
  classical
  -- The elements that commute with `s` form a submonoid that contains each factor.
  suffices g ∈ (Submonoid.centralizer {heckeAction s}).comap (D.residueRep Q) by
    simpa [Submonoid.mem_centralizer_iff, commute_iff_eq] using this
  refine Submonoid.pi_mem_of_mulSingle_mem g fun j ↦ ?_
  simpa [Submonoid.mem_centralizer_iff, commute_iff_eq] using
    localOperators.commute_heckeAction (residueRep_mem_localOperators hQ (g j)) s

section Parahoric

variable {Q}

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
omit [Nonempty n] in
/-- An integral local matrix acts on forms of principal level through its reduction. -/
lemma _root_.Selmer.Patching.BaseLevel.localFormRep_apply_eq_placeRep
    (hQ : ∀ j : J, D.IsOffLevel (ℓ := p) ![] (Q.place j))
    {j : J} (k : localIntGL (Fin (card n)) (Q.place j)) (y : D.FormOfLevel Q.place) :
    localFormRep V κ (Q.apart.star_ne j j) k y = (D.placeRep Q j (reduceGL k)).1 y :=
  (residueRep_mulSingle hQ k y).symm

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
omit [Nonempty n] in
/-- Let the auxiliary places be off the base level. An element `k` of the parahoric subgroup
of the line in `GL_n(E_w)`, `w = Q.place j` (blocks of sizes `1` and `n - 1`), acts on forms of
principal level through its reduction, which stabilises the line. On the left, `localFormRep` is
the action of `GL_n(E_w)` on all forms; on the right, `lineRep` is that of the stabiliser. -/
lemma _root_.Selmer.Patching.BaseLevel.localFormRep_apply_eq_lineRep (hQ : ∀ j : J, D.IsOffLevel (ℓ := p) ![] (Q.place j))
    {j : J} {k : GL (Fin (card n)) (LocField (Q.place j))}
    (hk : k ∈ blockParahoric (min 1)) (y : D.FormOfLevel Q.place) :
    localFormRep V κ (Q.apart.star_ne j j) k y =
      (D.lineRep Q j ⟨reduceGL ⟨k, hk.1⟩, reduceGL_mem_residueLineStabilizer_iff.2 hk⟩).1 y :=
  localFormRep_apply_eq_placeRep hQ ⟨k, hk.1⟩ y

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
/-- Let `V` be the standard hermitian space (`IsStd`), let `E` carry Weil representation data
(`WeilData`), and let the auxiliary places be off the base level. If the elements of the stabiliser
of the line in `GL_n(𝔽_w)`, `w = Q.place j`, with first entry and determinant `1` fix a form `y` of
weight `κ`, then the pro-unipotent Iwahori subgroup `proIwahori` of `GL_n(E_w)` fixes it: `y` lies
in the space `levelSpace` of its fixed vectors for the action `localFormRep` of `GL_n(E_w)` on
forms. -/
lemma _root_.Selmer.Patching.BaseLevel.mem_levelSpace_proIwahori (hQ : ∀ j : J, D.IsOffLevel (ℓ := p) ![] (Q.place j))
    {j : J} {y : D.FormOfLevel Q.place}
    (hy : ∀ k : residueLineStabilizer (ResField (Q.place j)) (card n),
      firstEntry k = 1 → Matrix.GeneralLinearGroup.det k.1 = 1 →
      (D.lineRep Q j k).1 y = y) :
    y.1 ∈ levelSpace (localFormRep V κ (Q.apart.star_ne j j)).ρ proIwahori := by
  rintro ⟨g, hg_iw⟩
  have hg : g ∈ blockParahoric (min 1) := proIwahori_le_blockParahoric (by omega) hg_iw
  obtain ⟨det_one, entry_one⟩ :=
    det_firstEntry_reduceGL_eq_one_of_mem_proIwahori (g := ⟨g, hg.1⟩) hg_iw
  have fixed : localFormRep V κ (Q.apart.star_ne j j) g y = y :=
    (localFormRep_apply_eq_lineRep hQ hg y).trans
      (congrArg Subtype.val (hy _ (entry_one _) det_one))
  simpa using fixed

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
/-- Let `V` be the standard hermitian space, let `E` carry Weil representation data, let the
auxiliary places be off the base level, and let `P` be a local choice at `w = Q.place j`: it has a
logarithm `P.ind` modulo `p ^ ν` on `𝔽_wˣ`, and `P.indLine g = P.ind g₁₁`. A form `y` of weight `κ`
on which the stabiliser of the line in `GL_n(𝔽_w)` acts by `ψ ∘ P.indLine` is fixed by `proIwahori`,
and the parahoric subgroup of the line in `GL_n(E_w)` acts on it by `k ↦ ψ (P.ind k₁₁)`. -/
lemma _root_.Selmer.Patching.BaseLevel.mem_parahoricEigenspace_line (hQ : ∀ j : J, D.IsOffLevel (ℓ := p) ![] (Q.place j))
    {j : J} (P : Q.LocalChoice j) (ψ : AddChar (ZMod (p ^ ν)) ℂ) {y : D.FormOfLevel Q.place}
    (hy : ∀ k : residueLineStabilizer (ResField (Q.place j)) (card n),
      (D.lineRep Q j k).1 y = ψ (P.indLine k).toAdd • y) :
    y.1 ∈ parahoricEigenspace (localFormRep V κ (Q.apart.star_ne j j)) (min 1)
      ((fun s : LocField (Q.place j) ↦ ψ (P.ind (residueUnit s)).toAdd) ∘
        fun k : GL (Fin (card n)) (LocField (Q.place j)) ↦ k 0 0) := by
  refine ⟨mem_levelSpace_proIwahori hQ fun k entry_one _ ↦ by simp [hy, entry_one],
    fun k hk ↦ ?_⟩
  have entry : firstEntry ⟨reduceGL ⟨k, hk.1⟩, reduceGL_mem_residueLineStabilizer_iff.2 hk⟩ =
      residueUnit (k 0 0) :=
    firstEntry_reduceGL (g := ⟨k, hk.1⟩) _
  rw [localFormRep_apply_eq_lineRep hQ hk, hy, P.indLine_apply, entry]
  simp

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
/-- Let `V` be the standard hermitian space, let `E` carry Weil representation data, let the
auxiliary places be off the base level, and let `P` be a local choice at `w = Q.place j`: it has a
logarithm `P.ind` modulo `p ^ ν` on `𝔽_wˣ`, and `P.indDet = P.ind ∘ det`. A form `y` of weight `κ`
on which `GL_n(𝔽_w)` acts by `ψ ∘ P.indDet` is fixed by `proIwahori`, and the maximal compact
subgroup of `GL_n(E_w)` (level function `0`) acts on it by `k ↦ ψ (P.ind (det k))`. -/
lemma _root_.Selmer.Patching.BaseLevel.mem_parahoricEigenspace_det (hQ : ∀ j : J, D.IsOffLevel (ℓ := p) ![] (Q.place j))
    {j : J} (P : Q.LocalChoice j) (ψ : AddChar (ZMod (p ^ ν)) ℂ) {y : D.FormOfLevel Q.place}
    (hy : ∀ k : GL (Fin (card n)) (ResField (Q.place j)),
      (D.placeRep Q j k).1 y = ψ (P.indDet k).toAdd • y) :
    y.1 ∈ parahoricEigenspace (localFormRep V κ (Q.apart.star_ne j j)) 0
      fun k : GL (Fin (card n)) (LocField (Q.place j)) ↦ ψ (P.ind (residueUnit k.1.det)).toAdd := by
  refine ⟨mem_levelSpace_proIwahori hQ fun k _ det_one ↦ by simp [lineRep, hy, det_one],
    fun k hk ↦ ?_⟩
  have h_red : localFormRep V κ (Q.apart.star_ne j j) k y =
      (D.placeRep Q j (reduceGL ⟨k, hk.1⟩)).1 y :=
    localFormRep_apply_eq_placeRep hQ ⟨k, hk.1⟩ y
  have h_ind : P.indDet (reduceGL ⟨k, hk.1⟩) = P.ind (residueUnit k.1.det) :=
    (P.indDet_apply _).trans (congrArg P.ind (det_reduceGL ⟨k, hk.1⟩))
  rw [h_red, hy, h_ind]
  simp

end Parahoric

end BaseData

end
end Patching
end GoodTwists
