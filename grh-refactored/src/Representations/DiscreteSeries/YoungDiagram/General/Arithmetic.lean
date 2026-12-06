module

public import Foundations.LinearAlgebra.Speed

/-! # Counts and interlacing for arithmetic blocks -/

open MatrixAlgebra

@[expose] public section


namespace AdmissibleData
end AdmissibleData

namespace DiscreteSeries
end DiscreteSeries
namespace DiscreteSeries
section  -- declarations of `AdmissibleData`
open AdmissibleData
open AdmissibleData

open Finset

/-- The number of entries above `x` of the falling block `A, A - 2, …` of length `n` is
`⌊(A + 1 - x) / 2⌋`, clamped to the interval `[0, n]`. -/
lemma _root_.AdmissibleData.sum_ite_lt_sub_two_mul (x A : ℤ) (n : ℕ) :
    ∑ b : Fin n, (if x < A - 2 * b then 1 else 0 : ℤ) = max 0 (min (n : ℤ) ((A + 1 - x) / 2)) := by
  induction n with
  | zero => simp
  | succ n ih => grind [Fin.sum_univ_castSucc]

/-- The number of entries above `x` of the rising block `A, A + 2, …` of length `n` is
`⌊(A + 2 n - 1 - x) / 2⌋`, clamped to the interval `[0, n]`. -/
lemma _root_.AdmissibleData.sum_ite_lt_add_two_mul (x A : ℤ) (n : ℕ) :
    ∑ b : Fin n, (if x < A + 2 * b then 1 else 0 : ℤ) =
      max 0 (min (n : ℤ) ((A + 2 * n - 1 - x) / 2)) := by
  induction n with
  | zero => simp
  | succ n ih => grind [Fin.sum_univ_castSucc]

/-- Two blocks with step `2` and the same centre `c`, of lengths `n + 1` and `n`, interlace. The
left side is the number of entries above `x` of the longer block, less that of the shorter one. It
is `1` if `x` is below an integer `low ≤ c - n`, it is `0` if `x` is not below an integer
`high ≥ c + n`, and it is always `0` or `1`. -/
lemma _root_.AdmissibleData.max_min_succ_sub_max_min_mem_Icc (x : ℤ) {n c low high : ℤ} (hn : 0 ≤ n)
    (h_low : low ≤ c - n) (h_high : c + n ≤ high) :
    max 0 (min (n + 1) ((c + n + 1 - x) / 2)) - max 0 (min n ((c + n - x) / 2)) ∈
      Icc (if x < low then 1 else 0 : ℤ) (if x < high then 1 else 0) := by
  grind

end
end DiscreteSeries
namespace DiscreteSeries
end DiscreteSeries
