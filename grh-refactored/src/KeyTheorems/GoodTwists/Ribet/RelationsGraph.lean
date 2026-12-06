module

public import GaloisRepresentations.Selmer.GaloisRep.Main.SelmerModules

/-!
# Cocycles preserving matrix-difference relations and the Artin–Rees graph

A cocycle obeys the relations if a linear combination of matrix differences that vanishes also
gives a zero combination of the cocycle values. The graph records the resulting equivariant map.
Artin–Rees gives a power of the modulus for which the matrix component determines the graph.

## Relation to the literature

Source: new. Cocycles obeying matrix-difference relations and their Artin–Rees graph, for Ribet's
method in this proof.
-/

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields Selmer ThetaFunction UnitaryGroups

namespace GoodTwists.Selmer
end GoodTwists.Selmer

@[expose] public section


open Rows


noncomputable section

namespace GoodTwists.Selmer
open MatrixAlgebra.Selmer NumberFields.Selmer Selmer

open Matrix LinearMap Module Submodule Finsupp Ideal

open scoped Pointwise

section Cocycles

variable {O X G σ d : Type*} [CommRing O] [Group G] [Fintype σ] [DecidableEq σ] [Fintype d]
  [DecidableEq d] (u : X → G →* Matrix σ σ O) (ρ : G →* Matrix d d O)

/-- The cocycles `c : G → B ^ d` for `ρ`, with values in any `O`-module `B`, that obey the linear
relations among the families `(u x g - 1)_x`: for finitely supported `θ : G → O`, if
`∑ θ g • (u x g - 1) = 0` for all `x`, then `∑ θ g • c g = 0`. -/
def ribetCocyclesIn (B : Type*) [AddCommGroup B] [Module O B] : Submodule O (G → d → B) where
  carrier := {c ∈ obeying (cocycleRelations ρ) B | ∀ θ : G →₀ O,
    linearCombination O (fun (g : G) (x : X) ↦ u x g - 1) θ = 0 → linearCombination O c θ = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro c c' ⟨h_coc, h_rel⟩ ⟨h_coc', h_rel'⟩
    refine ⟨add_mem h_coc h_coc', fun θ hθ ↦ ?_⟩
    simpa [h_rel θ hθ, h_rel' θ hθ] using (bilinearCombination O O).map_add₂ c c' θ
  smul_mem' := by
    rintro s c ⟨h_coc, h_rel⟩
    refine ⟨smul_mem _ s h_coc, fun θ hθ ↦ ?_⟩
    exact ((bilinearCombination O O).map_smul₂ s c θ).trans (smul_eq_zero_of_right s (h_rel θ hθ))

/-- The cocycles `c : G → (O / a) ^ d` for `ρ` that obey the linear relations among the families
`(u x g - 1)_x`: the case `B = O / a` of `ribetCocyclesIn`. -/
abbrev ribetCocycles (a : O) : Submodule O (G → d → QuotSpan a) :=
  ribetCocyclesIn u ρ (QuotSpan a)

variable {u ρ} in
/-- A cocycle with values in the quotient satisfies the relations if each linear dependence
among the matrix differences gives the same dependence among its values. -/
lemma mem_ribetCocycles {a : O} {c : G → d → QuotSpan a} :
    c ∈ ribetCocycles u ρ a ↔
      (∀ g h : G, c (g * h) = c g + ρ g • c h) ∧
      ∀ θ : G →₀ O,
        linearCombination O (fun (g : G) (x : X) ↦ u x g - 1) θ = 0 → linearCombination O c θ = 0 :=
  and_congr_left' mem_obeying_cocycleRelations

/-- The Artin–Rees lemma supplies a stabilization index for the matrix differences. -/
lemma exists_graphStabilizationIndex [Finite X] [IsNoetherianRing O] (a : O) :
    let L : (G →₀ O) →ₗ[O] X → Matrix σ σ O := linearCombination O fun g x ↦ u x g - 1
    ∃ k : ℕ, ∀ n ≥ k, a ^ n • (⊤ : Submodule O (X → Matrix σ σ O)) ⊓ L.range =
      a ^ (n - k) • (a ^ k • ⊤ ⊓ L.range) := by
  intro L
  simpa only [span_singleton_pow, ideal_span_singleton_smul] using
    (span {a}).exists_pow_inf_eq_pow_smul L.range

/-- The graph map sends `(θ, v)` to `(L θ + a ^ e • v, C θ)`, where `L` adds the matrix
differences and `C` adds the corresponding cocycle values. -/
noncomputable def ribetCocycles.graphMap (a : O) (e : ℕ) (c : G → d → QuotSpan a) :
    (G →₀ O) × (X → Matrix σ σ O) →ₗ[O] (X → Matrix σ σ O) × (d → QuotSpan a) :=
  let L : (G →₀ O) →ₗ[O] X → Matrix σ σ O := linearCombination O fun g x ↦ u x g - 1
  let C : (G →₀ O) →ₗ[O] d → QuotSpan a := linearCombination O c
  (L.prod C).coprod (a ^ e • inl O (X → Matrix σ σ O) (d → QuotSpan a))

/-- The image of `graphMap` as a subrepresentation of the product representation. -/
noncomputable def ribetCocycles.graphSubrepresentation {a : O} (e : ℕ) {c : G → d → QuotSpan a}
    (hc : c ∈ ribetCocycles u ρ a) :
    Subrepresentation ((actionRep O (X → Matrix σ σ O) (MonoidHom.pi u)).prod
      (actionRep O (d → QuotSpan a) ρ)) :=
  let N := graphMap u a e c
  have h_coc := (mem_ribetCocycles.1 hc).1
  let shift (g : G) : End O ((G →₀ O) × (X → Matrix σ σ O)) :=
    prodMap (lsum O fun h ↦ lsingle (g * h) - lsingle g) (mulLeft O fun x ↦ u x g)
  have h_shift (g : G) :
      ((actionRep O (X → Matrix σ σ O) (MonoidHom.pi u)).prod (actionRep O (d → QuotSpan a) ρ)) g
        ∘ₗ N = N ∘ₗ shift g := by
    ext <;> simp [N, graphMap, shift, h_coc, mul_sub]
  ⟨N.range, by
    rintro g _ ⟨z, rfl⟩
    exact ⟨shift g z, (LinearMap.congr_fun (h_shift g) z).symm⟩⟩

/-- If the Artin–Rees intersections stabilize at `k`, the graph at `k + 1` is determined
by the matrix component and contains every prescribed pair. -/
lemma ribetCocycles.graphSubrepresentation_spec [Finite X] [IsNoetherianRing O] {a : O}
    {c : G → d → QuotSpan a} (hc : c ∈ ribetCocycles u ρ a) {k : ℕ}
    (hk : let L : (G →₀ O) →ₗ[O] X → Matrix σ σ O := linearCombination O fun g x ↦ u x g - 1
      ∀ n ≥ k, a ^ n • (⊤ : Submodule O (X → Matrix σ σ O)) ⊓ L.range =
        a ^ (n - k) • (a ^ k • ⊤ ⊓ L.range)) :
    let Y := graphSubrepresentation u ρ (k + 1) hc
    Function.Injective (fun y : Y.toSubmodule ↦ y.val.fst) ∧
    ∀ (g : G) (v : X → Matrix σ σ O), ((fun x : X ↦ u x g - 1) + a ^ (k + 1) • v, c g) ∈ Y := by
  let L : (G →₀ O) →ₗ[O] X → Matrix σ σ O := linearCombination O fun g x ↦ u x g - 1
  let C : (G →₀ O) →ₗ[O] d → QuotSpan a := linearCombination O c
  let N := graphMap u a (k + 1) c
  have h_ker : ∀ θ : G →₀ O, L θ = 0 → C θ = 0 := (mem_ribetCocycles.1 hc).2
  change Function.Injective (fun y : N.range ↦ y.val.fst) ∧
    ∀ (g : G) (v : X → Matrix σ σ O), ((fun x : X ↦ u x g - 1) + a ^ (k + 1) • v, c g) ∈ N.range
  refine ⟨?_, fun g v ↦ ?_⟩
  · -- a point `N (θ, v)` of `Y` with first component zero is zero
    refine (injective_iff_map_eq_zero
      (domRestrict (fst O (X → Matrix σ σ O) (d → QuotSpan a)) N.range)).2 ?_
    rintro ⟨_, ⟨θ, v⟩, rfl⟩ (h_fst : (N (θ, v)).fst = 0)
    have hv : L θ = a ^ (k + 1) • -v := by simpa [N, graphMap, add_eq_zero_iff_eq_neg] using h_fst
    -- by `hk`, `L θ = L (a • η)` for some `η`; so `C θ = a • C η = 0`
    have h_mem : L θ ∈ a ^ (k + 1) • (⊤ : Submodule O (X → Matrix σ σ O)) ⊓ L.range :=
      ⟨⟨-v, Submodule.mem_top, hv.symm⟩, L.mem_range_self θ⟩
    rw [hk (k + 1) k.le_succ] at h_mem
    obtain ⟨w, ⟨-, η, hw : L η = w⟩, hη : a ^ (k + 1 - k) • w = L θ⟩ := h_mem
    have h_aη : a • C η = 0 := funext fun i : d ↦ smul_quot_eq_zero_of_dvd dvd_rfl (C η i)
    have h_snd : C θ = 0 := by simpa [h_aη] using h_ker (a • η - θ) (by simp [← hη, hw])
    exact Subtype.ext (Prod.ext h_fst (by simpa [N, graphMap, L, C] using h_snd))
  · exact ⟨(.single g 1, v), by simp [N, graphMap]⟩

/-- For some depth `e`, two elements with equal matrices modulo `a ^ e` have equal cocycle
values. At the Artin–Rees depth, the matrix component determines the value in the graph. -/
lemma ribetCocycles.exists_forall_apply_eq_of_reduction_eq [Finite X] [IsNoetherianRing O]
    {a : O} {c : G → d → QuotSpan a} (hc : c ∈ ribetCocycles u ρ a) :
    ∃ e : ℕ, ∀ ⦃g g' : G⦄,
      (fun x ↦ (u x g').map (span {a ^ e}).mkQ) =
      (fun x ↦ (u x g).map (span {a ^ e}).mkQ) → c g' = c g := by
  obtain ⟨k, hk⟩ := exists_graphStabilizationIndex u a
  obtain ⟨h_inj, h_graph⟩ := graphSubrepresentation_spec u ρ hc hk
  refine ⟨k + 1, fun g g' h_red ↦ ?_⟩
  have h_diff :
      (fun x i j ↦ u x g' i j - u x g i j) ∈
        Set.range (Pi.map fun _ : X ↦ Pi.map fun _ : σ ↦ Pi.map fun _ : σ ↦
          (a ^ (k + 1) * ·)) := by
    simp only [Set.range_piMap, Set.mem_pi, Set.mem_univ, true_implies]
    intro x i j
    obtain ⟨v, hv⟩ := mk_span_eq_iff_dvd_sub.1 (congrFun₃ h_red x i j)
    exact ⟨v, hv.symm⟩
  obtain ⟨v, hv⟩ := h_diff
  let V : X → Matrix σ σ O := fun x ↦ Matrix.of (v x)
  have h_coord :
      (fun x ↦ u x g' - 1) + a ^ (k + 1) • 0 = (fun x ↦ u x g - 1) + a ^ (k + 1) • V := by
    ext x i j
    have h_entry : a ^ (k + 1) * V x i j = u x g' i j - u x g i j := congrFun₃ hv x i j
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Pi.zero_apply, Matrix.zero_apply, mul_zero, add_zero, h_entry]
    abel
  exact congrArg (Prod.snd ∘ Subtype.val)
    (h_inj (a₁ := ⟨_, h_graph g' 0⟩) (a₂ := ⟨_, h_graph g V⟩) h_coord)

end Cocycles

end GoodTwists.Selmer

end
