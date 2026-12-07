module

public import KeyTheorems.GoodTwists.LiftRepresentations.SelmerHypotheses
public import KeyTheorems.GoodTwists.LocalLoss.CrystallineCocycles

/-!
# Tame classes from roots of unity and lattices read at a place above p

The local properties of a p-adic representation of the Galois group of E pass to lattices
over a coefficient ring O. A finite multiset of roots of unity supplies two polynomials
that certify a tame type.
Conjugate self-dual representations of given level are shown to be trivial on inertia away from p, M
and their level, where M = p₀p₁ is the product of the primes p₀, p₁ of the data.

## Main definitions and results

* `GoodTwists.Selmer.isTameType_of_roots`: a class of polynomials containing those that vanish on a given
  multiset of at most N roots of unity of orders dividing p^a - 1, 1 ≤ a ≤ r, is
  `PadicHodge.Lift.IsTameType`.
* `GoodTwists.Selmer.localLattice`: a lattice restricted to the decomposition group at a place above p.
* `GoodTwists.Selmer.IsConjSelfDualOfLevel.hasJumps_localLattice`: a lattice in a conjugate self-dual
  representation of given level has the jumps of the representation at a place above p.
* `GoodTwists.Selmer.IsConjSelfDualOfLevel.inClass_localLattice`: a lattice in a conjugate self-dual
  representation of given level inherits admissibility at a place above p and, if the place divides
  M, the polynomials that kill inertia.

Notions from other files:
* `AdmissibleData.TowerRanks.E`: The field E = K(ζ), ζ a primitive root of unity of order q₁ = 3^c 2^s q₀, for the
  exponent s of the data.
* `Selmer.AbsGal`: The absolute Galois group of the field E of the data D: automorphisms of an
  algebraic closure of E fixing E.
* `NumberFields.CoeffRing`: Rings of integers of finite Galois extensions of `ℚ_p` inside `ℚ̄_p`.
* `GoodTwists.Selmer.IsConjSelfDualOfLevel`: R is conjugate self-dual, and at every place outside the level
  S or above p M it is of finite type, has the prescribed jumps, and is good away from M.
* `PadicHodge.Lift.InClass`: a lattice over O at a place above p is admissible along the supremum of a
  given filter and the filter near 1, has its jumps in given sets, and inertia elements are killed
  on its periods by given polynomials.

## Relation to the literature

Source: new. Tame classes and local properties of lattices at places above p, in the setting of this
proof.

At a principal level prime, `isTameType_atLevelPrime` applies the root calculation to the
inertia spectrum. The Teichmüller representative in an unramified Witt ring bounds the degree
of each minimal polynomial. The equivariant inclusion of a lattice carries periods and jumps
to those of the ambient representation. These local conditions enter the sum of defects
in `TraceRelations`, which in turn bounds the coefficient of the Ribet element.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

namespace GoodTwists.Selmer
end GoodTwists.Selmer
namespace Selmer.IsLatticeIn
end Selmer.IsLatticeIn

@[expose] public section


open Rows

open GoodTwists

open FiniteGL

namespace GoodTwists
namespace Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer
end GoodTwists.Selmer
namespace Selmer.IsLatticeIn
open Selmer
end Selmer.IsLatticeIn
namespace GoodTwists.Selmer
end Selmer
end GoodTwists

namespace GoodTwists
namespace Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer

open Period Lift Polynomial GaloisRep Multiset minpoly Pi Filter Function

variable {E : Type} [Field E] [CMFieldWithRoot5040 E]
  {p : ℕ} [ThePrime p] {O : CoeffRing p}
  {n : Type} [Fintype n] [DecidableEq n]

/-- Suppose `M` contains at most `N` roots, each of order dividing `p ^ a - 1` for some
`1 ≤ a ≤ r`. Let `e` be the least common multiple of these possible orders
`p ^ a - 1`. The polynomial `X ^ e - 1` vanishes on every element of `M`.
The product of the minimal polynomials of the elements of `M` over `ℤ_[p]` also vanishes
on `M`. It is monic and has degree at most `N * r` since each root is a Teichmüller lift
in a Witt ring of rank at most `r` over `ℤ_[p]`. A property `K` of all polynomials over
`O` vanishing on `M` therefore holds for both witnesses of `IsTameType p r (N * r) K`. -/
lemma isTameType_of_roots {N r : ℕ} {K : O[X] → Prop} {M : Multiset (PadicAlgCl p)}
    (h_card : card M ≤ N) (h_root : ∀ y ∈ M, ∃ a ∈ Set.Icc 1 r, y ^ (p ^ a - 1) = 1)
    (hK : ∀ Q : O[X], (∀ y ∈ M, Q.aeval y = 0) → K Q) :
    Lift.IsTameType p r (N * r) K := by
  -- A root of `y ^ (p ^ a - 1) = 1` is a Teichmüller lift in the unramified ring of degree `a ≤ r`,
  -- so its minimal polynomial over `ℤ_[p]` is monic of degree at most `r`; take their product.
  have h_minpoly (y : PadicAlgCl p) (hy : y ∈ M) :
      (minpoly ℤ_[p] y).Monic ∧ (minpoly ℤ_[p] y).natDegree ≤ r := by
    obtain ⟨a, ⟨ha_pos, ha_le⟩, hya⟩ := h_root y hy
    obtain ⟨x, hx⟩ : ∃ x : flatFq (a.toPNat ha_pos),
        wittToQpBar (WittVector.teichmuller p x) = y :=
      exists_flatFq_teichmuller_eq (f := a.toPNat ha_pos) wittToQpBar.toRingHom y fun _ ↦ hya
    rw [← hx, minpoly.algHom_eq _ wittToQpBar_injective]
    refine ⟨minpoly.monic (.of_finite ℤ_[p] _), ?_⟩
    calc
      _ ≤ Module.finrank ℤ_[p] (WittFq (a.toPNat ha_pos)) := minpoly.natDegree_le _
      _ ≤ a := KummerChart.JumpLattice.finrank_wittFq.le
      _ ≤ r := ha_le
  let q : ℤ_[p][X] := (M.map (minpoly ℤ_[p])).prod
  have hq_monic : q.Monic := monic_multiset_prod_of_monic _ _ fun y hy ↦ (h_minpoly y hy).1
  have hq_natDegree : q.natDegree ≤ N * r :=
    calc
      q.natDegree ≤ ((M.map (minpoly ℤ_[p])).map natDegree).sum := natDegree_multiset_prod_le _
      _ ≤ card M * r := by
        simpa using sum_map_le_sum_map _ (fun _ ↦ r) fun y hy ↦ (h_minpoly y hy).2
      _ ≤ N * r := by gcongr
  refine ⟨hK _ fun y hy ↦ ?_, q, hq_monic, hq_natDegree, hK _ fun y hy ↦ ?_⟩
  · obtain ⟨a, ha, hya⟩ := h_root y hy
    obtain ⟨c, hc⟩ : p ^ a - 1 ∣ (Finset.Icc 1 r).lcm fun i : ℕ ↦ p ^ i - 1 :=
      Finset.dvd_lcm (by simpa)
    simp [hc, pow_mul, hya]
  · simpa [q, map_multiset_prod] using ⟨y, hy, minpoly.aeval ℤ_[p] y⟩

/-- Use the coordinate lattice `m → O` at a place `v` above `p`. An element `s` of the
decomposition group acts by the matrix `ρ s.val` on column vectors. The abbreviation makes
both the coordinate module and this action available by definitional reduction. -/
noncomputable abbrev localLattice {m : Type} [Fintype m] [DecidableEq m]
    (ρ : Gal(Ω/E) →* Matrix m m O) (v : placesDividing E p) :
    Lift.GalLattice O (decompGroup (Gal(Ω/E)) (placeOver v.val)) :=
  matrixLattice (ρ.comp (decompGroup (Gal(Ω/E)) (placeOver v.val)).subtype)

/-- Include an integral vector and act by the supplied lattice basis change. -/
noncomputable def latticeVectorMap (B : GL n (PadicAlgCl p)) :
    (n → ↑O) →ₗ[ℤ_[p]] (n → PadicAlgCl p) :=
  B.toLin.toLinearEquiv.toLinearMap.restrictScalars ℤ_[p] ∘ₗ O.val.val.toLinearMap.compLeft n

/-- The vector map `F` sends the standard basis to the basis transported by `L` and satisfies
`F ((u g).mulVec x) = matrixRep R g (F x)`. It is injective and semilinear for `O.val.val`. -/
lemma latticeVectorMap_spec {u : Gal(Ω/E) →* Matrix n n O} {R : GalRep p E n}
    (B : GL n (PadicAlgCl p))
    (hB : ∀ g : Gal(Ω/E), ↑(B⁻¹ * R g * B) = (u g).map O.val.val) :
    let L := B.toLin.toLinearEquiv
    let F := latticeVectorMap (O := O) B
    (∀ x : n → ↑O, F x = 0 → x = 0) ∧
      (∀ (a : ↑O) (x : n → ↑O), F (a • x) = O.val.val a • F x) ∧
      (∀ i : n, F (basisFun O n i) = ((basisFun (PadicAlgCl p) n).map L) i) ∧
      ∀ (g : Gal(Ω/E)) (x : n → ↑O), F ((u g).mulVec x) = matrixRep R g (F x) := by
  intro L F
  have h_eval (x : n → ↑O) : F x = L (O.val.val ∘ x) := rfl
  refine ⟨by simp [h_eval, funext_iff],
    fun a x ↦ L.map_smul (O.val.val a) (O.val.val ∘ x), fun i ↦ ?_, fun g x ↦ ?_⟩
  · simp [h_eval, funext_iff, single_apply, apply_ite]
  · calc
      F ((u g).mulVec x) = L (((u g).map O.val.val).mulVec (O.val.val ∘ x)) :=
        congrArg L (funext (O.val.val.toRingHom.map_mulVec (u g) x))
      _ = matrixRep R g (L (O.val.val ∘ x)) := by
        -- `-Subalgebra.coe_val` keeps `O.val.val` in the form in which `hB` states it
        simp [← hB, L, matrixRep, mul_assoc, -Subalgebra.coe_val]

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer Selmer.IsLatticeIn in
open Selmer.IsLatticeIn in
/-- Let u be a lattice in R, that is, conjugate to R over ℚ̄_p. Then there is an injective map F
from Oⁿ to ℚ̄_pⁿ that is semilinear for the inclusion `O.val.val` of O, sends the standard basis to
a basis, and carries the action of u to that of R. If a conjugating matrix `B` is supplied,
`latticeVectorMap B` and `latticeVectorMap_spec` give this map and its properties. -/
lemma _root_.Selmer.IsLatticeIn.exists_equivariant_embedding {u : Gal(Ω/E) →* Matrix n n O} {R : GalRep p E n}
    (hu : IsLatticeIn R u) :
    ∃ (F : (n → ↑O) →ₗ[ℤ_[p]] (n → PadicAlgCl p))
      (b : Module.Basis n (PadicAlgCl p) (n → PadicAlgCl p)),
      (∀ x : n → ↑O, F x = 0 → x = 0) ∧
      (∀ (a : ↑O) (x : n → ↑O), F (a • x) = O.val.val a • F x) ∧
      (∀ i : n, F (basisFun O n i) = b i) ∧
      ∀ (g : Gal(Ω/E)) (x : n → ↑O), F ((u g).mulVec x) = matrixRep R g (F x) := by
  obtain ⟨B, hB⟩ := hu
  let b := (basisFun (PadicAlgCl p) n).map B.toLin.toLinearEquiv
  exact ⟨latticeVectorMap B, b, latticeVectorMap_spec B hB⟩

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer Selmer.IsLatticeIn in
open Selmer.IsLatticeIn in
/-- Let u be a lattice in R over O, w a place of E above p, and 𝓕 a filter on the decomposition
group at w that is coarser than `nearOne`, the filter of neighbourhoods of 1 pulled back from
Gal(ℚ̄_p/ℚ_p). A representation on T is admissible along 𝓕 if the elements of B_max ⊗ T fixed by
𝓕-almost all group elements span it over B_max. If R at w is admissible along 𝓕, then so is u at
w. -/
lemma _root_.Selmer.IsLatticeIn.isAdmissible_localLattice {u : Gal(Ω/E) →* Matrix n n O} {R : GalRep p E n}
    (hu : IsLatticeIn R u) {w : placesDividing E p}
    {𝓕 : Filter (decompGroup (Gal(Ω/E)) (placeOver w.val))}
    (h_le : nearOne (decompGroup (Gal(Ω/E)) (placeOver w.val)) ≤ 𝓕)
    (h_adm : Period.IsAdmissible (decompRep R (placeOver w.val)) 𝓕) :
    Period.IsAdmissible (localLattice u w).ρ 𝓕 := by
  obtain ⟨F, -, F_inj, -, -, F_mulVec⟩ := hu.exists_equivariant_embedding
  -- the family of jointly injective maps consists of the single map `F`
  exact .of_jointly_injective h_le (fun _ : Unit ↦ h_adm) (fun _ ↦ F)
    (fun _ ↦ .of_forall fun s ↦ F_mulVec s) fun x hx ↦ F_inj x (hx ())

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer Selmer.IsLatticeIn in
open Selmer.IsLatticeIn in
/-- Let u be a lattice in R over O and w a place of E above p. Let (s, m) be a Weil pair: s, in the
decomposition group at w, acts on the residue field of ℚ̄_p as x ↦ x^(1/p^m). A polynomial kills (s,
m) on a representation ρ on T (`IsKilledBy`) if ρ is potentially crystalline and the polynomial
vanishes at the B_max-linear operator on B_max ⊗ T that extends φ^m s ⊗ ρ(s), with φ the Frobenius,
from the elements fixed by all g near 1. If the polynomial Q over O, read in ℚ̄_p, kills (s, m) on R
at w, then Q kills (s, m) on u at w. The injective map `F` from the lattice to the ambient
representation commutes with the action of the decomposition group and is semilinear for
the inclusion `O → ℚ̄_p`. These properties pass the annihilation relation to the lattice. -/
lemma _root_.Selmer.IsLatticeIn.isKilledBy_localLattice {u : Gal(Ω/E) →* Matrix n n O} {R : GalRep p E n}
    (hu : IsLatticeIn R u) {w : placesDividing E p}
    {s : decompGroup (Gal(Ω/E)) (placeOver w.val)} {m : ℕ} {Q : O[X]}
    (hs : IsWeilPair (OverGp.toGp s : Gp p) m)
    (h_kills : IsKilledBy (decompRep R (placeOver w.val)) s m (Q.map O.val.val)) :
    IsKilledBy (localLattice u w).ρ s m Q := by
  obtain ⟨F, -, F_inj, F_smul, -, F_mulVec⟩ := hu.exists_equivariant_embedding
  -- the family of jointly injective maps consists of the single map `F`, equivariant for all `g`
  exact .of_jointly_injective hs (fun _ ↦ F) (fun _ ↦ .of_forall fun g ↦ F_mulVec g)
    (fun x hx ↦ F_inj x (hx ())) le_top (fun _ : Unit ↦ h_kills) rfl fun _ ↦ F_smul

variable [PadicIso p] {ramifiedPlaces : Set (FinPlace E)}

/-- Fix an isomorphism ℂ ≅ ℚ̄_p (`PadicIso p`), let `ramifiedPlaces` be the specified set of places. Let R be a conjugate self-dual
representation of level S: R is conjugate self-dual up to a twist given by t, and local conditions
hold at the places outside S, above p or in `ramifiedPlaces`, among them the jumps τ, read through this isomorphism.
Then R is trivial on every inertia group above a place of E that is outside S and is outside both `ramifiedPlaces` and the places above p. -/
lemma IsConjSelfDualOfLevel.eq_one_of_mem_inertiaAbove {τ : (E →+* ℂ) → Multiset ℤ} {t : ℕ}
    {S : Set (FinPlace E)} {R : GalRep p E n} (h_selfDual : IsConjSelfDualOfLevel ramifiedPlaces t τ S R) :
    ∀ g ∈ inertiaAbove (placesDividing E p ∪ ramifiedPlaces ∪ S)ᶜ, R g = 1 := by
  -- at such a place `GaloisRep.IsGoodAt R A` holds and `p` is a unit, so `R` is trivial on inertia
  rintro g ⟨v, hv, A, hA, hg⟩
  simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hv
  obtain ⟨⟨hvℓ, hvM⟩, hvS⟩ := hv
  obtain ⟨-, -, h_good⟩ := h_selfDual.local_conditions v (by simp [hvS]) hA
  have h_unit : A.valuation (p : Ω) = 1 := by
    simpa [hA.valuation_natCast_eq_one_iff, placesDividing] using hvℓ
  obtain ⟨h_unramified, -⟩ := h_good hvM
  exact h_unramified h_unit g hg

/-- The complex embedding ι⁻¹ ∘ g⁻¹ ∘ e of E, where e : E → ℚ̄_p is the embedding attached to the
place w above p, g is in Gal(ℚ̄_p/ℚ_p), and ι is the isomorphism ℂ ≅ ℚ̄_p of `PadicIso p`. -/
noncomputable abbrev complexEmbeddingAt (w : placesDividing E p) (g : Gp p) : E →+* ℂ :=
  complexEmbeddingOf ((localChart p E w).e.comp (algebraMap E Ω)) g

/-- The filter `⊥` if the place w above p is in `ramifiedPlaces`, and `⊤` otherwise. A conjugate
self-dual representation of given level is admissible at w along its supremum with the filter near
1: potentially crystalline in the first case, crystalline in the second. -/
noncomputable def crystallinityFilter (ramifiedPlaces : Set (FinPlace E))
    (w : placesDividing E p) :
    Filter (decompGroup (Gal(Ω/E)) (placeOver w.val)) :=
  ⨅ _ : w.val ∈ ramifiedPlaces, ⊥

/-- The place w is in `ramifiedPlaces`, and the polynomial Q over O kills
the pair (s, 0) on every representation in the class 𝓡, restricted to the decomposition group at w
(`PadicHodge.Period.IsKilledBy`). -/
def KillsAboveM (ramifiedPlaces : Set (FinPlace E)) (𝓡 : GalRep p E n → Prop) (w : placesDividing E p)
    (s : decompGroup (Gal(Ω/E)) (placeOver w.val)) (Q : O[X]) : Prop :=
  w.val ∈ ramifiedPlaces ∧
    ∀ R : GalRep p E n, 𝓡 R → IsKilledBy (decompRep R (placeOver w.val)) s 0 (Q.map O.val.val)

/-- The set of members of τ at `complexEmbeddingAt w g`, for a chosen g in Gal(ℚ̄_p/ℚ_p) that
induces the embedding γ of O. -/
noncomputable def jumpSetAt (τ : (E →+* ℂ) → Multiset ℤ) (w : placesDividing E p)
    (γ : O →ₐ[ℤ_[p]] ℂ_[p]) : Finset ℤ :=
  (τ (complexEmbeddingAt w (surjInv coefficientEmbedding_surjective γ))).toFinset

/-- Fix an isomorphism ι : ℂ ≅ ℚ̄_p (`PadicIso p`). Let R be a conjugate self-dual representation of
given level with jumps τ, u a lattice in R over O, w a place of E above p with its chosen embedding
e : E → ℚ̄_p, and g in Gal(ℚ̄_p/ℚ_p). Then the Hodge–Tate jumps of u at w, at the embedding x ↦ g(x)
of O in ℂ_p and with multiplicity, are the value of τ at the complex embedding ι⁻¹ ∘ g⁻¹ ∘ e of E
(`complexEmbeddingAt w g`). -/
lemma IsConjSelfDualOfLevel.hasJumps_localLattice {τ : (E →+* ℂ) → Multiset ℤ}
    {u : Gal(Ω/E) →* Matrix n n O} {R : GalRep p E n} {t : ℕ} {S : Set (FinPlace E)}
    (h_selfDual : IsConjSelfDualOfLevel ramifiedPlaces t τ S R) (hu : IsLatticeIn R u)
    (w : placesDividing E p) (g : Gp p) :
    HasJumps (localLattice u w).ρ (coefficientEmbedding O g) (τ (complexEmbeddingAt w g)) := by
  -- Jumps are unchanged by extension of scalars from `O` to `ℚ̄_p`.
  obtain ⟨-, h_jump, -⟩ := h_selfDual.local_conditions w.val (by simp) w.val.isPlaceOver_placeOver
  obtain ⟨F, b, -, F_smul, F_basis, F_mulVec⟩ := hu.exists_equivariant_embedding
  have F_equivariant (s : decompGroup (Gal(Ω/E)) (placeOver w.val)) (x : n → ↑O) :
      F ((localLattice u w).ρ s x) = decompRep R (placeOver w.val) s (F x) := F_mulVec s x
  intro i
  -- `coefficientEmbedding O g` is the restriction to `O` of the map that reads `ℚ̄_p` in `ℂ_p`
  -- through `g`
  rw [coefficientEmbedding, ← jump_baseChange ⟨F.toAddHom, F_smul⟩ (basisFun O n) b F_basis
    (.of_forall F_equivariant)]
  exact (h_jump (g := g) (fun _ ↦ rfl) i).symm

/-- The allowed set at `γ` is the support of the Hodge–Tate jumps of the lattice at `γ`. -/
lemma mem_jumpSetAt_iff_jump_ne_zero {τ : (E →+* ℂ) → Multiset ℤ}
    {u : Gal(Ω/E) →* Matrix n n O} {w : placesDividing E p}
    {γ : O →ₐ[ℤ_[p]] ℂ_[p]} {a : ℤ}
    (h_jumps : ∀ g : Gp p, HasJumps (localLattice u w).ρ (coefficientEmbedding O g)
      (τ (complexEmbeddingAt w g))) :
    a ∈ jumpSetAt τ w γ ↔ jump (localLattice u w).ρ γ a ≠ 0 := by
  let g : Gp p := surjInv coefficientEmbedding_surjective γ
  have hg : coefficientEmbedding O g = γ := surjInv_eq coefficientEmbedding_surjective γ
  have h_count : jump (localLattice u w).ρ γ a = count a (τ (complexEmbeddingAt w g)) := by
    simpa only [hg] using h_jumps g a
  rw [jumpSetAt, mem_toFinset, ← count_ne_zero, h_count]

/-- Fix an isomorphism ℂ ≅ ℚ̄_p (`PadicIso p`), and specify a set `ramifiedPlaces`. Let R be
a conjugate self-dual representation of level S with jumps τ that belongs to a class 𝓡 of
representations, u a lattice in R over O, and w a place of E above p. Then u at w satisfies the
three conditions of `PadicHodge.Lift.InClass`.
* It is potentially crystalline, and crystalline unless w is in `ramifiedPlaces`.
* At each embedding γ of O in ℂ_p, its Hodge–Tate jumps lie in `jumpSetAt τ w γ`: the set of members
  of the multiset τ at the complex embedding `complexEmbeddingAt w g`, for a chosen g in
  Gal(ℚ̄_p/ℚ_p) that induces γ.
* Suppose w is in `ramifiedPlaces` and s is in the inertia group at w. Let Q be a polynomial over O
  such that every member of 𝓡 is potentially crystalline at w and Q vanishes at its operator of s,
  the B_max-linear map on B_max ⊗ T that extends the action of s on the elements fixed by some open
  subgroup of the Galois group (`KillsAboveM ramifiedPlaces 𝓡 w s Q`; T is the space of the representation, B_max
  the period ring `Bmax`). Then Q vanishes at the operator of s for u. -/
lemma IsConjSelfDualOfLevel.inClass_localLattice {τ : (E →+* ℂ) → Multiset ℤ}
    {u : Gal(Ω/E) →* Matrix n n O} {R : GalRep p E n} {t : ℕ} {S : Set (FinPlace E)}
    {𝓡 : GalRep p E n → Prop} (h_selfDual : IsConjSelfDualOfLevel ramifiedPlaces t τ S R) (hR : 𝓡 R)
    (hu : IsLatticeIn R u) (w : placesDividing E p) :
    InClass (crystallinityFilter ramifiedPlaces w) (KillsAboveM ramifiedPlaces 𝓡 w) (jumpSetAt τ w) (localLattice u w) := by
  refine ⟨?_, fun γ i hi ↦ ?_, fun s Q ⟨_, h_kills⟩ hs ↦ ?_⟩
  · -- `R` is potentially crystalline at `w`, and crystalline if `w` is not in `ramifiedPlaces`
    obtain ⟨⟨-, h_potCrys⟩, -, h_good⟩ :=
      h_selfDual.local_conditions w.val (by simp) w.val.isPlaceOver_placeOver
    refine hu.isAdmissible_localLattice le_sup_left ?_
    by_cases hw : w.val ∈ ramifiedPlaces
    · simp [crystallinityFilter, hw, h_potCrys]
    · obtain ⟨-, h_crys⟩ := h_good hw
      simp [crystallinityFilter, hw, h_crys]
  · -- a jump of nonzero multiplicity at `γ` is a member of `τ` at any `g` that induces `γ`
    exact (mem_jumpSetAt_iff_jump_ne_zero (h_selfDual.hasJumps_localLattice hu w)).2 hi
  · -- `Q` kills `s` on every member of `𝓡`, in particular on `R`
    exact hu.isKilledBy_localLattice hs (h_kills R hR)

/-- Let R be a conjugate self-dual representation of level S with jumps τ that belongs to a class 𝓡
of representations, u a lattice in R over O and w a place of E above p. Then for each g in
Gal(ℚ̄_p/ℚ_p) the Hodge–Tate jumps of u at w, at the embedding x ↦ g(x) of O, are the value of τ at
`complexEmbeddingAt w g`. Also u at w satisfies `PadicHodge.Lift.InClass`: it is potentially crystalline,
and crystalline unless w is in `ramifiedPlaces`; its jumps lie in the sets
`jumpSetAt τ w` of members of τ; and if w is in `ramifiedPlaces`, a polynomial over O that kills an
inertia element on every member of 𝓡 kills it on u. -/
lemma hasJumps_and_inClass_localLattice {τ : (E →+* ℂ) → Multiset ℤ}
    {u : Gal(Ω/E) →* Matrix n n O}
    {R : GalRep p E n} {t : ℕ} {S : Set (FinPlace E)} (w : placesDividing E p)
    {𝓡 : GalRep p E n → Prop} (h_selfDual : IsConjSelfDualOfLevel ramifiedPlaces t τ S R) (hR : 𝓡 R)
    (hu : IsLatticeIn R u) :
    (∀ g : Gp p, HasJumps (localLattice u w).ρ (coefficientEmbedding O g)
      (τ (complexEmbeddingAt w g))) ∧
      InClass (crystallinityFilter ramifiedPlaces w) (KillsAboveM ramifiedPlaces 𝓡 w) (jumpSetAt τ w) (localLattice u w) :=
  ⟨h_selfDual.hasJumps_localLattice hu w, h_selfDual.inClass_localLattice hR hu w⟩

end Selmer
end GoodTwists
