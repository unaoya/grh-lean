module

public import NumberTheory.NumberFields.Adelic.Adeles.AdelicPairSplitCore
public import NumberTheory.NumberFields.Adelic.Adeles.Modulus

/-! # Pair splitting in semilocal products and finite quotients -/

open Analysis ClassField Existence MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

namespace NumberFields
end NumberFields
namespace MatrixAlgebra.ValuationPairOps
open NumberFields

open NumberField

variable {E : Type} [Field E] [NumberField E]

/-- Split each component of a finite product of completions. -/
noncomputable def locProd (P : Finset (FinPlace E)) :
    ValuationPairOps (SemilocalField.O : Subring (LocProd P)) :=
  fun a b ↦
    let s (w : P) := ofValuationSubring (LocInt w.val) (a w) (b w)
    ⟨⟨fun w ↦ (s w).e, fun w _ ↦ (s w).e.property⟩,
      ⟨fun w ↦ (s w).x, fun w _ ↦ (s w).x.property⟩,
      ⟨fun w ↦ (s w).z, fun w _ ↦ (s w).z.property⟩,
      Subtype.ext (funext fun w ↦ congrArg Subtype.val (s w).idem),
      funext fun w ↦ (s w).left_eq,
      funext fun w ↦ (s w).right_eq⟩

/-- Search the triples in an explicitly enumerated residue ring. The span property certifies
that the search succeeds. -/
noncomputable def residueRingOfOrder [IsCMField E] (𝔪 : Modulus E)
    (entries : List 𝔪.ResidueRing) (h_entries : ∀ i, i ∈ entries) :
    ValuationPairOps (⊤ : Subring 𝔪.ResidueRing) :=
  let triples := entries.flatMap fun e ↦ entries.flatMap fun x ↦ entries.map (fun z ↦ (e, x, z))
  ofSearch triples (fun a b ↦ by
    obtain ⟨e, h_idem, h_le⟩ := 𝔪.isValuationPair_residueRing a b
    obtain ⟨⟨x, hx⟩, z, hz⟩ :
        (a - e.val * (a - b) ∣ a) ∧ (a - e.val * (a - b) ∣ b) := by
      simpa [dvd_def] using h_le
    have h_mem : (e.val, x, z) ∈ triples :=
      List.mem_flatMap.2 ⟨_, h_entries _, List.mem_flatMap.2
        ⟨_, h_entries _, List.mem_map.2 ⟨_, h_entries _, rfl⟩⟩⟩
    have h_valid : checkTriple a b (e.val, x, z) = true :=
      decide_eq_true ⟨h_idem, hx, hz⟩
    cases h_find : triples.find? (checkTriple a b) with
    | none => exact (List.find?_eq_none.1 h_find _ h_mem h_valid).elim
    | some t => simp)

end MatrixAlgebra.ValuationPairOps
namespace NumberFields
end NumberFields
