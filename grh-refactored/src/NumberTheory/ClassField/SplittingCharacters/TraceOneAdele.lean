module

public import NumberTheory.ClassField.SplittingCharacters.WeilData
public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleCompletions
public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleTopology

/-! # The trace-one integer as a finite adele -/

open NumberFields

@[expose] public section

noncomputable section

namespace Weil.stdLattice

open NumberField WeilData

variable {E : Type*} [Field E] [CMType E] [WeilArithmeticData E]

/-- The integer c₀ of the Weil data (c₀ + c̄₀ = 1), viewed as a finite adele of E. -/
def traceOneAdele : 𝔸f E := (WeilData.traceOne : E)

lemma traceOneAdele_mem : traceOneAdele ∈ Ô E := algebraMap_mem_Ô.mpr isIntegral_traceOne

@[simp]
lemma traceOneAdele_add_star : traceOneAdele + star traceOneAdele = (1 : 𝔸f E) := by
  simp [traceOneAdele, WeilData.traceOne, ← map_add, ← add_div]

attribute [grind .] traceOneAdele_add_star

end Weil.stdLattice

end
