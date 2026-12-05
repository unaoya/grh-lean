module

public import New.ThetaLift.SingleLifts.ChainGoodLifts

/-!
# The lift from a row space

`Data.singleLift` takes forms on `W_j` to the definite target `V_j`.
`Data.adjoint_singleLift_comp_eq` gives its Gram operator and
`Data.singleLift_injective` gives injectivity. The restriction to the good
forms is `Data.goodLift`, whose range is controlled by
`LinearMap.range_domRestrict_sum_asAlgebraHom_le`.
-/
