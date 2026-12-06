module

public import Foundations.LinearAlgebra.Speed

/-! # Signs of base indices -/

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

/-- The sign `(-1) ^ (o + a + min (a - o) j)`, with the subtraction truncated at zero
(`AdmissibleData.entrySign_eq_neg_one_pow`). In `AdmissibleData.gridSigns` it is the sign, at the node `(i, j)`
with offset `o`, of the base index with number `n`, where `a = n + 1 - k` (truncated at zero) and
`k` is the rank `D.k`. The first branch, for `j = 0` and positive `o`, agrees with the formula. It
makes the signs for `o + 1` the negatives of those for `o` by definition, as the passage to the
opposite space in `AdmissibleData.gridSpace` requires. -/
def _root_.AdmissibleData.entrySign : (o j a : ℕ) → ℤˣ
  | o + 1, 0, a => -entrySign o 0 a
  | o, j, a => (-1) ^ (o + a + min (a - o) j)

/-- Closed form of `entrySign`, the sign `±1` of a basis vector of the hermitian space at a node
`(i, j)` of a grid or triangle. Here `offset` is the offset of the node, `j` is its second
coordinate, and `excess = n + 1 - k` for the basis vector with number `n` and the rank `k = D.k`.
The sign is `(-1) ^ (offset + excess + min (excess - offset) j)`, with subtraction truncated at
zero. -/
lemma _root_.AdmissibleData.entrySign_eq_neg_one_pow (offset j excess : ℕ) :
    entrySign offset j excess = (-1) ^ (offset + excess + min (excess - offset) j) := by
  cases j with
  | succ j => cases offset <;> rfl
  | zero =>
    induction offset with
    | zero => rfl
    | succ offset ih =>
      calc entrySign (offset + 1) 0 excess = -entrySign offset 0 excess := rfl
        _ = (-1) ^ (offset + 1 + excess + min (excess - (offset + 1)) 0) := by
          simp [ih, add_right_comm offset 1, pow_succ]

variable (o : ℕ)

/-- The sign `entrySign o j a` is `-1` if `o + a + min (a - o) j` is odd and `1` otherwise, the
subtraction being truncated at `0`. -/
lemma _root_.AdmissibleData.entrySign_eq_ite (j a : ℕ) :
    entrySign o j a = (if (o + a + min (a - o) j) % 2 = 1 then -1 else 1) := by
  grind [entrySign_eq_neg_one_pow, neg_one_pow_eq_ite]

end
end DiscreteSeries
namespace DiscreteSeries
end DiscreteSeries
