module

public import NumberTheory.NumberFields.Adelic.Hecke.Basic

/-!
# Cosets of an open subgroup inside a compact subgroup

A compact subgroup meets finitely many cosets of an open subgroup.
When the open subgroup is contained in the compact one, sums over the quotient
of the compact subgroup can be computed over these ambient cosets.

## Relation to the literature

Source: undetermined.
-/

@[expose] public section


namespace QuotientGroup

open Finset NumberFields

noncomputable section

/-- A finite set of cosets modulo `J` with representatives in `K` has cardinal
at most `[K : K ∩ I]` when `I ≤ J` and the index is finite. -/
theorem card_finset_le_relIndex_of_out_mem {G : Type*} [Group G] {I J K : Subgroup G}
    (hIJ : I ≤ J) (hIndex : I.relIndex K ≠ 0) (T : Finset (G ⧸ J))
    (hOut : ∀ t : T, t.val.out ∈ K) : T.card ≤ I.relIndex K := by
  calc
    T.card = Nat.card T := by simp
    _ ≤ I.relIndex K := by
      refine Finite.card_le_of_injective'
        (f := fun t : T ↦ QuotientGroup.mk (s := I.subgroupOf K) ⟨t.val.out, hOut t⟩) ?_ ?_
      · intro t t' heq
        have hI := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 heq)
        simpa using QuotientGroup.eq.2 (hIJ hI)
      · exact fun h ↦ (hIndex h).elim

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {J K : Subgroup G}

/-- The cosets of the open subgroup `J` meeting the compact subgroup `K`. -/
def compactSubgroupCosets (hJ : IsOpen (J : Set G)) (hK : IsCompact (K : Set G)) : Finset (G ⧸ J) :=
  (finite_quotient_image_of_isCompact hJ hK).toFinset

/-- If `J ≤ K`, a coset modulo `J` meets `K` exactly when its given representative is in `K`. -/
theorem mk_mem_compactSubgroupCosets (hJ : IsOpen (J : Set G)) (hK : IsCompact (K : Set G))
    (h : J ≤ K) {x : G} : (x : G ⧸ J) ∈ compactSubgroupCosets hJ hK ↔ x ∈ K := by
  rw [compactSubgroupCosets, Set.Finite.mem_toFinset]
  exact ⟨fun ⟨y, hy, heq⟩ ↦ (mul_mem_cancel_left (inv_mem hy)).1 (h (QuotientGroup.eq.1 heq)),
    fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- Sum a right-`J`-invariant function on `K / J` using representatives in the ambient group. -/
theorem sum_quotient_subgroupOf_eq_sum_compactSubgroupCosets {W : Type*} [AddCommMonoid W]
    (hJ : IsOpen (J : Set G)) (hK : IsCompact (K : Set G)) (h : J ≤ K)
    [Fintype (K ⧸ J.subgroupOf K)] {f : G → W}
    (hf : ∀ x : G, ∀ u ∈ J, f (x * u) = f x) :
    ∑ q : K ⧸ J.subgroupOf K, f q.out =
      ∑ c ∈ compactSubgroupCosets hJ hK, f c.out := by
  have hOut (x : G) : f (x : G ⧸ J).out = f x := by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul J x
    rw [hu, hf x u u.2]
  refine sum_bij (fun q _ ↦ ↑(q.out : G))
    (fun q _ ↦ (mk_mem_compactSubgroupCosets hJ hK h).2 q.out.2)
    (fun q _ q' _ heq ↦ ?_) (fun c hc ↦ ?_) fun q _ ↦ (hOut q.out).symm
  · rw [← q.out_eq', ← q'.out_eq']
    exact QuotientGroup.eq.2 (QuotientGroup.eq.1 heq :)
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    let y : K := ⟨x, (mk_mem_compactSubgroupCosets hJ hK h).1 hc⟩
    have hy : (y : K ⧸ J.subgroupOf K).out⁻¹ * y ∈ J.subgroupOf K :=
      QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
    exact ⟨y, mem_univ _, QuotientGroup.eq.2 hy⟩

end

end QuotientGroup
