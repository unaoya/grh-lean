module

public import New.AutomorphicForm.Spaces.Forms

/-!
# Spaces of the theta lifts

| Space | Form and index data |
|---|---|
| `X_j` | The standard definite space `UnitaryGroups.stdSpace` on `Data.X j`. |
| `Y_j` | `Data.spaceY`, with signs `Data.signsY j` and doubled parameter `Data.paramY j`. |
| `W_j` | `Data.spaceW`, on `Data.RowIndex` with signs `Data.signsW j` and doubled parameter `Data.paramW`. |
| `V_j` | The standard definite space on `Data.RowIndex ⊕ Fin D.t`, common to all `j`. |

The index types and signs are defined in `New.YoungDiagram.Indices.RowIndices`
and `New.YoungDiagram.Grids.Parameters`. The graded models for `Y_j` are in
`New.AutomorphicForm.Spaces.GradedLiftSpaces` and
`New.AutomorphicForm.Spaces.LiftTowerGrading`.
-/
