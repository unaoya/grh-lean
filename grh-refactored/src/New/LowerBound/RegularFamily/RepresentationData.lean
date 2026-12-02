module

public import New.GoodTwists.LiftRepresentations.LevelAndWeights
public import New.GoodTwists.LiftRepresentations.RowsAndColumnsFromLabels

/-!
# Representation hypotheses for the admissible data
-/

@[expose] public section

namespace New.Data

open Selmer

variable {P : Parameters} (D : Data P)

/-- The weights and level hypotheses for the representations of the lifts in `D`. -/
noncomputable def liftRepresentationData : LiftRepresentationData D.E where
  r := D.r
  t := D.t
  m := D.m
  k := D.k
  halfGap := D.halfGap
  weight := D.liftWeight
  rank_add_one := D.r_add_one
  r_pos := D.nat_le_of_hasLogBound
  k_pos := D.k_pos
  r_odd := D.r_odd
  t_odd := D.t_odd
  k_even := D.k_even
  r_add_six_le_t := D.r_add_six_le_t
  k_add_t_add_one_le_halfGap := D.k_add_t_add_one_le_halfGap
  hundred_mul_m_le_k := D.hundred_mul_m_le_k
  levelPrime := D.levelPrime
  levelPrime_prime := D.levelPrime_prime
  levelPrime_injective := D.levelPrime_injective
  chosenPlaces := D.finite_isChosen.toFinset
  chosen_conj_disjoint w hw := fun hw_star ↦
    (D.finite_isChosen.mem_toFinset.1 hw).not_star (D.finite_isChosen.mem_toFinset.1 hw_star)
  chosen_above_level w hw := by
    obtain ⟨i, -, hi⟩ := D.isChosen_iff.1 (D.finite_isChosen.mem_toFinset.1 hw)
    exact ⟨i, hi⟩
  above_level_chosen_or_conj w i hi := by
    by_cases hw : D.IsChosen w
    · exact Or.inl (D.finite_isChosen.mem_toFinset.2 hw)
    · exact Or.inr (D.finite_isChosen.mem_toFinset.2 ((D.isChosen_star_iff hi).2 hw))
  norm_eq_levelPrime _ _ := D.q_eq_levelPrime
  chosenRepresentative i := (D.chosenEquiv i 1).val
  chosenRepresentative_mem i := D.finite_isChosen.mem_toFinset.2 (D.chosenEquiv i 1).prop.1
  chosenRepresentative_above i := (D.chosenEquiv i 1).prop.2
  tamePart := D.chiMLocal
  characterOrder := P.q₂ D.towerExp
  tamePart_eq_one w hw := D.chiMLocal_eq_one_of_not_isChosen
    (fun hw' ↦ hw (D.finite_isChosen.mem_toFinset.2 hw'))
  orderOf_tamePart w hw := D.orderOf_chiMLocal (D.finite_isChosen.mem_toFinset.1 hw)
  three_dvd_characterOrder :=
    dvd_pow ((Nat.dvd_trans (by norm_num) P.dvd_q₀).mul_right P.d) (by omega)
  characterOrder_sq_dvd := D.dvd_levelPrime_sub_one
  rank_is_pow_three := ⟨rankPowerIndex 3 D.r, D.ternaryPowerIndex_spec⟩
  characterOrder_not_dvd p hp j hj u hu b := by
    let _ : Fact p.Prime := ⟨hp⟩
    let _ : ThePrime p := ⟨⟩
    exact not_q₂_dvd_mul_pow_mul (D := D) hj hu b
  chosenGroupOrder := D.chosenGroupOrder
  chosenGroupOrder_pos := Nat.pos_of_ne_zero (NeZero.ne _)
  levelPrime_pow_sub_one_dvd i d hd hd_le :=
    levelPrime_pow_sub_one_dvd_chosenGroupOrder D
      ⟨hd, hd_le.trans (D.nat_le_of_hasLogBound : D.r ≤ D.r * D.t)⟩

end New.Data
