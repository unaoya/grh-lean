module

public import GaloisRepresentations.PadicHodge.Lifting.TameChartData

/-!
# Crystallinity over a tame chart

If `X ^ d.e - 1` kills inertia on the potentially crystalline periods, then inertia in the
chart subgroup acts trivially on them. A lattice in `PadicHodge.Lift.InClass` therefore becomes crystalline
over that subgroup, with the same bounds on its Hodge–Tate jumps. The ramification index used for
tame types is the least common multiple of the `p ^ i - 1` for `1 ≤ i ≤ r`.

## Relation to the literature

Source: undetermined. General facts on crystallinity after restriction to a subgroup killing tame
inertia; no reference is recorded here.
-/

open Analysis AutomorphicForm ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge ThetaFunction UnitaryGroups

@[expose] public section

namespace PadicHodge.Lift
open ClassField.Lift NumberFields.Lift

open Period Polynomial Module Finset KummerChart JumpLattice Function IsLocalRing Topology Selmer
  Filter

variable {p : ℕ} [l : ThePrime p] [Γ : GroupOverGp p] {O : Type} [CommRing O] {r : ℕ}
  [IsDomain O] [IsDiscreteValuationRing O] [PadicIntegerRing O p] {U : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ} (k : KummerChart Γ)

/-- Let `Γ → Gp p` be injective. Restricting a lattice `Y` to the subgroup `k.subgroup` of a chart
does not change the operator `linearFrob` of `(s, m)` on the potentially crystalline periods. -/
lemma KummerChart.linearFrob_comp_subtype (h_inj : Injective Γ.overGp.toGp)
    (Y : GalLattice O Γ) (s : k.subgroup) (m : ℕ) :
    linearFrob (MonoidHom.comp Y.ρ k.subgroup.subtype) s m = linearFrob Y.ρ s m := by
  have Dpcris_eq : Dpcris (MonoidHom.comp Y.ρ k.subgroup.subtype) = Dpcris Y.ρ := by
    rw [Dpcris, Dpcris, ← map_nearOne k.subgroup.subtype h_inj OverGp.isOpen_range]
    rfl
  rw [linearFrob, linearFrob, Dpcris_eq]
  rfl

/-- Let `Γ → Gp p` be bijective, let `d` be a tame chart with subgroup `d.subgroup` and ramification
index `d.e`, and let `Y` be potentially crystalline. The elements `s` of inertia
(`IsWeilPair (toGp s) 0`) act on the periods of `Y` by `linearFrob Y.ρ s 0`. If `X ^ d.e - 1` kills
all these operators (`IsKilledBy`), then those of inertia elements in `d.subgroup` are trivial. -/
lemma TameChart.linearFrob_eq_one (d : TameChart Γ) (h_bij : Bijective Γ.overGp.toGp)
    {Y : GalLattice O Γ} (hY : IsPotentiallyCrystalline Y.ρ)
    (h_killed : ∀ s : Γ, IsWeilPair (toGp s) 0 → IsKilledBy Y.ρ s 0 (X ^ d.e - 1))
    (s : d.subgroup) (hs : IsWeilPair (toGp (s : Γ)) 0) : linearFrob Y.ρ s 0 = 1 := by
  -- On inertia `β = linearFrob Y.ρ · 0` is a homomorphism with open kernel that is killed by `d.e`.
  -- By tame inertia theory it is trivial on the stabiliser of the root `d.ϖ` of the uniformiser
  -- in inertia, which contains the inertia elements of `d.subgroup`.
  let J : Γ.G ≃* Gp p := .ofBijective toGp h_bij
  have toGp_symm (g : Gp p) : toGp (J.symm g) = g := J.apply_symm_apply g
  have weil (g : inertiaGroup (Gp p) (intQpBar p)) : IsWeilPair (toGp (J.symm g)) 0 := by
    simpa only [toGp_symm] using isWeilPair_zero_iff.2 g.prop
  let β : inertiaGroup (Gp p) (intQpBar p) →* End Bmax (TensorProduct ℤ_[p] Bmax Y) :=
    { toFun g := linearFrob Y.ρ (J.symm g) 0
      map_one' := by simpa using linearFrob_pow hY d.isWeilPair_tameGen 0
      map_mul' g g' := by simpa using linearFrob_mul hY (weil g) (weil g') }
  have ker_open : β.ker.IsOpen := by
    refine β.ker.isOpen_of_mem_nhds (g := 1) ?_
    filter_upwards [continuous_subtype_val.tendsto 1
      (mem_comap'.1 hY.eventually_linearFrob_eq_one)] with g hg using hg (toGp_symm g) (weil g)
  have β_pow (g : inertiaGroup (Gp p) (intQpBar p)) : β g ^ d.e = 1 := by
    simpa [β, sub_eq_zero] using (h_killed _ (weil g)).2
  have stabilizer_le : MulAction.stabilizer (inertiaGroup (Gp p) (intQpBar p)) d.ϖ ≤ β.ker :=
    (isLocalGalois_padic.tame_inertia isUniformiser_ell (valuation_natCast_eq_one d.tame)
      d.varpi_pow_eq β ker_open β_pow).left
  simpa [β] using (stabilizer_le (d.apply_varpi s) : β ⟨J s, isWeilPair_zero_iff.1 hs⟩ = 1)

/-- Descent along a tame chart. Let `Γ → Gp p` be a surjective open embedding, `F` any filter on
`Γ`, and `d` a tame chart with subgroup `d.subgroup` and ramification index `d.e`. Let the lattice
`Y` lie in `InClass F K U`: its periods fixed near `1` and on a set of `F` span, its jumps at each
embedding `g` lie in `U g`, and each polynomial allowed by `K s` kills `s` on the periods, for `s`
in inertia. If `K s` allows `X ^ d.e - 1` at every `s` in inertia, then `Y` is crystalline over
`d.subgroup` with jumps in `U`: it lies in the class of the filter of the sets containing
`d.subgroup` and the empty relation `⊥`. -/
lemma TameChart.inClass_of_pow_sub_one [TopologicalSpace Γ]
    (ho : IsOpenEmbedding Γ.overGp.toGp) {F : Filter Γ}
    (d : TameChart Γ) (h_surj : Surjective Γ.overGp.toGp)
    {K : Γ → O[X] → Prop} (hK : ∀ s : Γ, IsWeilPair (toGp s) 0 → K s (X ^ d.e - 1))
    (Y : GalLattice O Γ) (hY : InClass F K U Y) : InClass (map d.subgroup.subtype ⊤) ⊥ U Y := by
  have h_inertia (s : d.subgroup) (hs : IsWeilPair (toGp s) 0) :
      linearFrob (MonoidHom.comp Y.ρ d.subgroup.subtype) s 0 = 1 := by
    rw [d.linearFrob_comp_subtype ho.injective, d.linearFrob_eq_one ⟨ho.injective, h_surj⟩
      hY.isPotentiallyCrystalline (fun t ht ↦ hY.isKilledBy_of_isWeilPair (hK t ht) ht) s hs]
  -- A potentially crystalline lattice on which inertia acts trivially is crystalline.
  have h_adm : IsAdmissible Y.ρ (map d.subgroup.subtype ⊤) :=
    (isAdmissible_comp_iff d.subgroup.subtype OverGp.isOpen_range).1
      ((hY.isPotentiallyCrystalline.comp d.subgroup.subtype).isCrystalline_of_inertia_fixes
        h_inertia)
  exact ⟨h_adm.mono (sup_le d.nearOne_le le_rfl), hY.mem_of_jump_ne_zero, fun _ _ ↦ False.elim⟩

/-- If `Γ` maps onto `Gp p` and the number `r` is less than the prime `p`, there is a tame chart
whose ramification index is the least common multiple of the `p ^ i - 1` for `1 ≤ i ≤ r`. -/
lemma exists_tameChart_e_eq_lcm (h_surj : Surjective Γ.overGp.toGp) (hr : r < p) :
    ∃ d : TameChart Γ, d.e = (Icc 1 r).lcm fun i : ℕ ↦ p ^ i - 1 := by
  refine exists_tameChart h_surj ⟨r.factorial, r.factorial_pos⟩
    (fun h_dvd ↦ hr.not_ge (l.out.dvd_factorial.1 h_dvd)) (Finset.lcm_dvd fun i hi ↦ ?_)
  exact Nat.pow_sub_one_dvd_pow_sub_one p (Nat.dvd_factorial (by grind) (mem_Icc.1 hi).2)

/-- The number `differentBound` of a tame chart is at most `1`, since `p` does not divide the
ramification index. -/
lemma TameChart.differentBound_le_one (d : TameChart Γ) : d.differentBound ≤ 1 := by
  grind [KummerChart.differentBound, padicValNat.eq_zero_of_not_dvd d.tame]

end PadicHodge.Lift
