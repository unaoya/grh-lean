# Contents

`New` is listed by folder, from the bottom layer up, `Lib` by subject. Inside a folder, a file comes after the files it imports. The number is the count of code lines. The list was brought up to date with the sources of the snapshot named in `REFACTORED.md`. A file listed as "(no heading)" was added by the refactoring and has no head yet.

The heads of these files give an overview of a theory: `NumberTheory/ClassField/Global/ArtinReciprocity`, `GaloisRepresentations/Selmer/GaloisRep/Main/TraceLimit`, `GaloisRepresentations/Selmer/Cyclotomic/Kolyvagin/OddSha`, `GaloisRepresentations/PadicHodge/Kisin/FrameTheorem`, `GaloisRepresentations/Existence/Cohomology/HodgeTateTrace/WoodsHole`, `GaloisRepresentations/Existence/PadicComparison/Crystalline/CrystallineFrobenius`, `GaloisRepresentations/Existence/Shimura/HeckeEigenspaces/Eigenspace`, `GaloisRepresentations/Selmer/GaloisRep/Main/AllRanks`.

## New

The folders are layers, listed from the bottom; see `GUIDE.md`.

### Setting: The data: parameters, admissible data, magnitudes, constants of the CM curve


**`CMConstants`**


### NumberTheory: The field and its places, levels and twists, prime sums and losses, marked places, L-values, zeros and the prime number theorem


**`Fields`**


**`Fields/ChosenPlaces`**


**`Fields/DataExistence`**


**`Fields/FieldSizes`**


**`Fields/SplitLevel`**


**`LValues/TwistRatio`**


**`Size`**


**`Twist`**


**`Zeros`**


### Lattice: Twisted lattices, colength, heights, graded lattices


### ElementaryDivisors: Elementary divisors of a Hecke operator on polynomial forms over a local ring (no automorphic forms)


### YoungDiagram: Labels and index types, weights, parameters, identities for the diagrams


**`RegularParameters`**


### AutomorphicForm: Spaces and spaces of forms, levels, source forms and ramified source forms, short forms, good forms, integrals as coset sums

- `New/AutomorphicForm/Forms` (4): Principal, good, target and source forms
- `New/AutomorphicForm/Dimensions` (4): Dimensions of spaces of automorphic forms
- `New/AutomorphicForm/PoincareMap` (95): The Poincaré map
- `New/AutomorphicForm/Spaces` (2): Spaces of the theta lifts

**`ClassCounts`**


**`Levels`**

- `New/AutomorphicForm/Levels/ChosenLevel` (55): The level at the chosen places and its stabilisers
- `New/AutomorphicForm/Levels/GluedLevel` (114): Congruence levels inside the stabilizer of a glued lattice
- `New/AutomorphicForm/Levels/SourceLevel` (62): Levels of the source spaces
- `New/AutomorphicForm/Levels/SourceLevelMembership` (30): Membership in the level of the source spaces
- `New/AutomorphicForm/Levels/TwistLevels` (138): Levels at the chosen and twisting places
- `New/AutomorphicForm/Levels/SourceForms` (17): Algebraic source forms
- `New/AutomorphicForm/Levels/ExchangeModuli` (84): Twist levels for the exchange
- `New/AutomorphicForm/Levels/FirstFactorModulus` (56): Level modulus bound for the first factors
- `New/AutomorphicForm/Levels/TwistLevelContainment` (22): The chosen level and trivial components at twisting places
- `New/AutomorphicForm/Levels/ChosenLevelPlaces` (52): Chosen places of the level and triviality of the tame part

**`RamifiedSourceForms`**


**`Spaces`**

- `New/AutomorphicForm/Spaces/GradedLiftSpaces` (183): Hermitian spaces for the lift and its target
- `New/AutomorphicForm/Spaces/LiftTowerGrading` (101): Grading of the spaces in the lift tower
- `New/AutomorphicForm/Spaces/Forms` (59): Forms on the column and row spaces

### ThetaFunction: The formal group and the exponential factor, the integral vacuum

**`FormalGroup`**


**`Vacuum`**


### ThetaLift: Chains of lifts on the two sides, descent pairs, norms of lifts, the target lattice, pairs of edges and neighbour lattices


**`Chain`**


**`Descent`**


**`EdgePairs`**


**`GoodLifts`**


**`HeckeValues`**


**`Norms`**


**`PairLifts`**

- `New/ThetaLift/PairLifts/CriticalCharacterPairLift` (132): Galois conjugates of character pair lifts
- `New/ThetaLift/PairLifts/PairLiftLocalFactors` (145): Local factors in the norm of the character pair lift
- `New/ThetaLift/PairLifts/CharacterLiftNorm` (220): The lift of a character and its squared norm as a Hecke L-value
- `New/ThetaLift/PairLifts/AlgebraicPart` (137): Algebraic part of the pair lift
- `New/ThetaLift/PairLifts/NormalizedPairLiftExpansion` (97): Expansion of the normalized pair lift in kernel values
- `New/ThetaLift/PairLifts/TameCharacterMeasures` (25): Integral measures evaluated at tame characters
- `New/ThetaLift/PairLifts/AlgebraicPartIntegrality` (212): The lift of a character: denominators, and one group ring element for all twists
- `New/ThetaLift/PairLifts/PairLiftGaloisEquivariance` (76): Conjugation of the pair lift
- `New/ThetaLift/PairLifts/PairLiftConjugateNorm` (275): Galois conjugates of the squared norm of a pair lift
- `New/ThetaLift/PairLifts/AlgebraicPartJetBounds` (196): Jet estimates for the algebraic part
- `New/ThetaLift/PairLifts/RankOneProjectionBound` (72): Projection denominators for lifts from U(1)
- `New/ThetaLift/PairLifts/CentralAction` (51): (no heading)
- `New/ThetaLift/PairLifts/CentralTranslations` (202): Central translations of lifts from U(1)
- `New/ThetaLift/PairLifts/CharacterPairLift` (266): Pair lift of critical characters
- `New/ThetaLift/PairLifts/MonomialWeylCoefficients` (148): Integral Weyl coefficients of monomials

**`SecondMoment`**


### JetEstimates: Size, divisibility and sharpness of the derivatives of theta functions; Hecke values


**`Divisibility`**


**`HeckeValues`**


**`Kernels`**


**`Sharpness`**


**`Vacuum`**


### Exchange: The exchange identity


**`DeterminantProducts`**


**`ExplicitMatching`**


### PoincareMap: The Poincaré map: Bessel functions, local densities, Poincaré series, the remaining terms, the near isometry, and that the target is not zero

**`Abstract`**


**`BesselFunctions`**


**`BesselFunctions/Basic`**


**`BesselFunctions/Periods`**


**`LocalDensities/FinitePlaces`**


**`LocalDensities/FinitePlaces/FiniteDepth`**


**`LocalDensities/FinitePlaces/StandardLevel`**


**`LocalDensities/Places`**


**`LocalDensities/RealPlace`**


**`NearIsometry`**


**`PoincareSeries`**


**`RemainingTerms`**


**`RemainingTerms/Count`**


**`RemainingTerms/Data`**


**`RemainingTerms/Lattices`**


**`RemainingTerms/Links`**


**`RemainingTerms/OpenCell`**


**`RemainingTerms/Schur`**


**`RemainingTerms/Schur/Size`**


**`SecondMoment`**


**`Terms/Cells`**


**`Terms/Contributing`**


**`Terms/Cutoffs`**


**`Terms/Setting`**


**`Terms/Setting/Box`**


**`Terms/Setting/FillingLevel`**


### UpperBound: Theorem A: the seesaw identity, the size of the composite lift, its divisibility

- `New/UpperBound/ProjectedPoincare` (34): The projected Poincaré map
- `New/UpperBound/ProjectedPoincareNorm` (71): Squared norm of the projected Poincaré lift
- `New/UpperBound/TheoremASpanning` (28): Integral ramified forms with bounded projected lifts
- `New/UpperBound/GainExponentBounds` (36): Support and rounding of the integral gains
- `New/UpperBound/ProjectedPoincareIndex` (50): Local integrality of projected Poincaré lifts
- `New/UpperBound/ProjectedPoincareMinors` (170): Local integrality and minor norms of the projected Poincaré forms
- `New/UpperBound/ProjectedPoincareLocalBounds` (101): Source colengths and target minor bounds for Theorem A(b)
- `New/UpperBound/SpanningSignatures` (96): Seesaw, norm, and spanning signatures
- `New/UpperBound/StandardSpanningComponents` (75): Specializations at the standard theta tower

**`Divisibility`**

- `New/UpperBound/Divisibility/PrimeLossTotals` (266): Allowed losses by kind of prime
- `New/UpperBound/Divisibility/LocalDivisibility` (136): The divisibility of the composite lift at each prime
- `New/UpperBound/Divisibility/StandardLiftValuation` (45): Divisibility of a lift with a standard datum
- `New/UpperBound/Divisibility/RestrictedChainValuation` (82): Gauge bounds for the restricted chain of lifts
- `New/UpperBound/Divisibility/DiagramComparison` (261): Divisibility from diagram weights and partner places
- `New/UpperBound/Divisibility/GainComparison` (176): A lower bound for the divisibility bound by the gain
- `New/UpperBound/Divisibility/NeighborLiftValuation` (354): Divisibility of one lift at a neighboring point
- `New/UpperBound/Divisibility/SourceMinorCoordinates` (133): Source coordinates and the norm of a local colength

**`Divisibility/ExceptionalPrimes`**

- `New/UpperBound/Divisibility/ExceptionalPrimes/MarkOperator` (97): Elementary divisors of one scaled Hecke operator on the integral source forms
- `New/UpperBound/Divisibility/ExceptionalPrimes/ValuationAtNonSplitPrimes` (225): Valuations of lifts at non-split primes
- `New/UpperBound/Divisibility/ExceptionalPrimes/ExceptionalSourceValuation` (106): Composite-lift gauge at an exceptional prime
- `New/UpperBound/Divisibility/ExceptionalPrimes/ExceptionalMinorCoordinates` (362): Coordinates of the marked Hecke image at exceptional primes
- `New/UpperBound/Divisibility/ExceptionalPrimes/SourceValueColength` (57): The edge colength bound in source value coordinates

**`Divisibility/LevelPrime`**

- `New/UpperBound/Divisibility/LevelPrime/ColengthAtLevel` (13): Colength at the level prime
- `New/UpperBound/Divisibility/LevelPrime/LevelPrimeLiftValuation` (140): Gauge bounds for direct data at the level prime
- `New/UpperBound/Divisibility/LevelPrime/ValuationAtLevel` (61): Divisibility of the composite lift at the level prime
- `New/UpperBound/Divisibility/LevelPrime/LevelPrimeMinorCoordinates` (103): Source coordinates for the level-prime Up operator

**`Seesaw`**

- `New/UpperBound/Seesaw/EdgePairEvaluation` (120): Finite edge pair evaluation in the tower of spaces
- `New/UpperBound/Seesaw/Sandwich` (165): Bounds for the lattices of points on graded spaces
- `New/UpperBound/Seesaw/UnfoldingStageEvaluation` (247): Unfolding the chain of lifts: double lifts and the functions of the unfolding
- `New/UpperBound/Seesaw/UnfoldingStages` (132): Local support bounds for the unfolding of the chain of lifts
- `New/UpperBound/Seesaw/WeightedLevelClasses` (269): The outer variables: finitely many classes, with weights
- `New/UpperBound/Seesaw/AdmissibleChainData` (266): Evaluated data as admissible combinations of glued translates of the vacuum
- `New/UpperBound/Seesaw/SeesawIdentity` (250): The seesaw identity

**`Size`**

- `New/UpperBound/Size/ChainSize` (109): Archimedean size of the chain on the upper column
- `New/UpperBound/Size/CompositeLiftSize` (148): Archimedean bounds for restricted chains and composite lifts

### Spanning: Theorem B: few translates of the image of the Poincaré map span almost all of the target


**`Abstract`**


**`LocalDensities/FinitePlaces`**


**`MainTerm`**


**`SecondMoment`**


**`SecondMoment/MomentBounds`**


### GoodTwists: Regular families of twists exist: congruences, Galois representations, Selmer groups, the local loss, lifting


**`Auxiliary`**


**`FirstOrder`**


**`GaloisRepresentations`**


**`Lifting`**


**`LocalLoss`**


**`Selmer`**


### LowerBound: Theorem C: the norm of a chain of lifts, the comparison operator, false lifts, twisted ratios, auxiliary forms


**`AuxiliaryForms`**

- `New/LowerBound/AuxiliaryForms/RationalLineColumns` (156): Rational columns in a unitary space with an added line
- `New/LowerBound/AuxiliaryForms/QuotientPeriods` (60): Unfolding periods over rational cosets
- `New/LowerBound/AuxiliaryForms/DeepLevelPeriods` (315): Periods of Poincaré series of deep level
- `New/LowerBound/AuxiliaryForms/DeepLevelRestriction` (296): Vanishing from deep-level restriction
- `New/LowerBound/AuxiliaryForms/DeepLevelVanishing` (95): Vanishing at the first grid node
- `New/LowerBound/AuxiliaryForms/FirstColumnDiagonalPeriods` (334): Diagonal periods of the first columns
- `New/LowerBound/AuxiliaryForms/GridFirstColumns` (340): Path data for the first columns
- `New/LowerBound/AuxiliaryForms/FirstPath` (247): The maps `Θ^♭` and `res^♭`, and the first path
- `New/LowerBound/AuxiliaryForms/TurnedPathData` (389): Turning a path datum
- `New/LowerBound/AuxiliaryForms/TurnPeriodTransfer` (309): Turning path data, and turns off the diagonal
- `New/LowerBound/AuxiliaryForms/DiagonalTurnKernels` (453): The kernel identity for a diagonal turn
- `New/LowerBound/AuxiliaryForms/DiagonalTurns` (73): Transfer of periods along successive path turns
- `New/LowerBound/AuxiliaryForms/LastPathPeriods` (140): The branching pairing and the periods on the last path
- `New/LowerBound/AuxiliaryForms/LowerChainPairings` (219): Lower-chain pairings from the last-path period
- `New/LowerBound/AuxiliaryForms/SpanningForms` (147): Spanning by scaled short lifts
- `New/LowerBound/AuxiliaryForms/DeepLevelDecay` (202): Decay and majorants for deep-level restriction
- `New/LowerBound/AuxiliaryForms/LastPathBounds` (264): Denominator and norm bounds for the last-path period
- `New/LowerBound/AuxiliaryForms/LastPathData` (464): Interlacing weights and the last path datum
- `New/LowerBound/AuxiliaryForms/LastPathClassSums` (262): # The last path: the sum over classes

**`Chain`**

- `New/LowerBound/Chain/Moduli` (310): Ratios of Hecke values and heights of functions of the twist

**`ComparisonHeights`**


**`ComparisonOperator`**


**`Exchange`**


**`FalseLifts`**

- `New/LowerBound/FalseLifts/HyperplaneSums` (137): Block calculations and hyperplane sums
- `New/LowerBound/FalseLifts/FiniteAdelicCosets` (287): Finite adelic coverings and residue cosets
- `New/LowerBound/FalseLifts/DescentPointActions` (353): Residue data and the action on descent points
- `New/LowerBound/FalseLifts/DescentKernelAverages` (167): Descent pairings and finite averages
- `New/LowerBound/FalseLifts/InitialDescentVanishing` (169): Descent at the bottom of the tower
- `New/LowerBound/FalseLifts/HyperbolicPlaneStep` (375): Vanishing of theta descents from W to W plus hyperbolic planes
- `New/LowerBound/FalseLifts/DescentTowerVanishing` (108): Vanishing descents up the hyperbolic tower
- `New/LowerBound/FalseLifts/KernelPeriodVanishing` (189): Vanishing theta kernel periods of a false lift
- `New/LowerBound/FalseLifts/PeriodVanishing` (275): Vanishing class sums against point and product forms

**`HeckeValues`**


**`Multiplicities`**


**`Twist`**


**`TwistRatios`**


### The main inequality and the last files

- `New/Criterion` (60): The one-sided criterion for a zero-free half-plane
- `New/OneSidedBound` (205): The one-sided bound, and the theorem in half-plane form
- `New/Main` (34): From non-vanishing in Re s > 1/2 to zeros on the critical line

## Lib


### Adelic: Adeles, unitary groups and automorphic forms


**Adeles**: Adeles of number fields, characters and approximation


**AutomorphicForms**: Automorphic, cuspidal and algebraic forms


**Hecke**: Hecke operators and class sums


**QuotientMeasure**: Measures on quotients and unfolding


**Reduction**: Reduction theory for adelic unitary groups


**TraceFormula**: Trace formula for unitary groups of hermitian spaces


**Unitary**: Adelic unitary groups and hermitian spaces


**Witt**: Witt's theorem, Eichler maps and Iwasawa decomposition


**FiniteAdeles**: Finite adeles, their norm and the additive character


**AdelicMatrixSpaces**: Matrix spaces over the adeles


**HermitianIsometries**: Isometries of hermitian lattices: Iwasawa decomposition, Landherr and Witt theorems


**SemilocalAnalysis**: Semilocal fields and local factors


**UnitaryArithmetic**: Adelic unitary groups: rational points, congruence levels and weak approximation


### Analytic: Analytic number theory

- `Lib/Analytic/PolyaVinogradov` (148): Gauss sums of primitive characters and the Pólya–Vinogradov bound
- `Lib/Analytic/DirichletTheta` (375): Theta series of Dirichlet characters, Poisson summation, and `L(s, χ)` as a Mellin transform
- `Lib/Analytic/Landau` (181): Landau's lemma
- `Lib/Analytic/QuadraticTwist` (622): A prime `d` in a class whose quadratic twists have no zero in a box

**PrimeNumberTheorem**: The prime number theorem in progressions


### CM: Complex multiplication


**FormalGroup**: The formal group of a CM curve


**Integrality**: Integrality of expansions of theta functions


**Sigma**: Sigma, theta and Weierstrass functions of lattices


### ClassField: Class field theory and Galois cohomology


**Avatar**: ℓ-adic avatars of algebraic Hecke characters


**GaloisCohomology**: Continuous Galois cohomology


**Global**: Global class field theory


**GreenbergWiles**: Greenberg–Wiles counting of Selmer groups


**HeckeCharacter**: Hecke characters and characters of U(1)


**HeckeL**: Hecke L-functions


**Local**: Local class field theory: invariant map and Artin map


**LocalDuality**: Local Tate duality and finiteness of local cohomology


**Places**: Places, Galois groups, decomposition groups and ideles


**CyclicIndex**: Index formulas for cyclic actions


**GaloisActions**: Vocabulary of Galois actions on places


**SplittingCharacters**: Splitting characters of a CM field


**SelmerConditions**: Selmer modules and tame Selmer cocycles


### Cohomology: Cohomology of schemes


**Etale**: Étale-type cohomology of functors of points


**Hodge**: Hodge cohomology, symbols and the fixed point formula


**PointClass**: Hodge–Tate images of classes of points


**ProjectiveLine**: The projective line formula and Chern class of O(1)


**ProperBaseChange**: Proper base change for ℤ/ℓ-cohomology on test rings


**ChernClasses**: The first Chern class on the projective line


**SmoothBaseChange**: Smooth base change


**TorsionCoefficients**: Cohomology theories with torsion coefficients


**HodgeTateTrace**: The Woods Hole trace formula on Hodge classes


### Cyclotomic: Cyclotomic fields


**Kolyvagin**: Kolyvagin cocycles, reciprocity laws and class bounds


### DiscreteSeries: Discrete series of U(p,q)


**Bessel**: Bessel models of the real unitary group


**Bruhat**: Floors and Bruhat decomposition of unitary groups


**Character**: Characters and orbital integrals of discrete series


**FlenstedJensen**: Flensted-Jensen's construction of discrete series


**Haar**: Haar measure on unitary groups


**Holomorphic**: Holomorphic discrete series and holomorphic forms


**Rigidity**: Rigidity of highest vectors in the discrete series


**Theta**: Local theta correspondence for unitary dual pairs


**ArchimedeanCells**: Coordinates and measures at the complex place


**FlagIntegrals**: Integrals over unitary groups and flag varieties


**HarishChandra**: Harish-Chandra parameters


**OscillatorActions**: Oscillator actions on Fock space


**HighestWeightCoefficients**: Coefficients of highest vectors and their holomorphic extension


**UnitaryLieActions**: Lie algebra actions on unitary representations


### GLn: Polynomial representations of GL(n)


**SchurModule**: Schur modules and representations of GL(n)


### GaloisRep: Galois representations


**BaseChange**: Cyclic base change for definite unitary groups


**LocalGlobal**: Local-global compatibility at split places


**Main**: Galois representations for definite unitary eigenforms


**QuadraticDescent**: Quadratic steps with prescribed splitting


### General: General lemmas


**Algebra**: Commutative algebra, cohomology and p-adic algebra


**Analysis**: Real and complex analysis


**Geometry**: Schemes through points, line bundles and charts


**Groups**: Matrix groups, characters and group algebras


**LinearAlgebra**: Linear algebra and matrix analysis


**Measure**: Measure theory, Haar measures and integration


**NumberTheory**: Number fields, local fields, adeles and lattices


**ComplexGaussians**: Matrix norm estimates and the complex Gaussian integral


**MatrixMinors**: Gram determinants and products of minors


### LocalGL: GL(n) over finite and local fields


**Green**: Green's characters of general linear groups over finite fields


**Iwahori**: Iwahori subgroups, Hecke operators and exponents


**Shintani**: Shintani descent and lifting over finite fields


### PadicComparison: p-adic comparison theorems


**Crystalline**: The crystalline comparison theorem


**Descent**: p-adic tests and almost v-descent


**Duality**: Duality and good pairs for compared theories


**HodgeTate**: The Hodge–Tate map and Hodge–Tate weights


**Primitive**: The primitive comparison theorem


### PadicHodge: p-adic Hodge theory


**Crystalline**: Crystalline representations and Hodge–Tate jumps


**Kisin**: Charts, period matrices and Kisin modules


**Limit**: Limits of crystalline and Galois representations


**PeriodRings**: Fontaine's period rings A_inf, A, B and B_dR


**HeckeAvatars**: p-adic avatars of Hecke characters


**PeriodRatios**: Ratios of periods


**CrystallineRegularity**: Regularity of period rings and crystalline descent


**KummerCharts**: Kummer charts and their existence


### Shimura: Moduli of abelian varieties


**AbelianScheme**: Abelian schemes over a base and their isogenies


**CongruenceRelation**: The congruence relation at split places


**Deformation**: First-order deformations and the tangent space bound


**GoodReduction**: Good reduction of theta tori


**HeckeTower**: Hecke operators on a tower of Kuga–Sato varieties


**IntegralModel**: Construction of the integral model of the moduli tower


**ThetaModuli**: Moduli of abelian schemes embedded by theta coordinates


**ThetaNormality**: Integral theta functions and their good reduction


**TraceFormula**: Trace formula on the definite side and its comparison


**Transfer**: Transfer of Hecke eigensystems via the Lefschetz formula


**Uniformisation**: Complex uniformisation of abelian varieties and moduli points


**ThetaFamilies**: Families of theta objects over moduli


**MarkedOrbits**: Marked pairs in the count of points


**ThetaNorms**: Sizes of theta functions at torsion points


**TorsionReduction**: Reduction of isogeny kernels


**HeckeEigenspaces**: Eigenquotients for Hecke eigensystems


### SiegelWeil: Siegel–Weil and Rallis formulas


**Formula**: The Siegel–Weil formula for split hermitian spaces


**OneVector**: Siegel's formula for representation numbers


**SingularForms**: Fourier coefficients and singular automorphic forms


**Tower**: The theta tower and constant terms of theta integrals


**LineParabolics**: Line parabolics and terms along lines


**LatticeNeighbours**: Neighbours of the standard lattice


### Weil: The Weil representation and theta lifts


**CompactLift**: Theta lifts between definite unitary groups


**Construction**: Construction of the adelic Weil representation


**DualPair**: Dual pairs of unitary groups and their theta kernels


**Fock**: The Fock model of the real Weil representation


**MixedModel**: Mixed Schrödinger models, zero terms and named data


**Periods**: Bessel periods and unfolding of theta integrals


**Unramified**: Hecke operators at unramified places and theta lifts


**DualPairIntegrals**: Theta integrals and mixed models of a dual pair


**HeisenbergRepresentation**: The Heisenberg representation and Weil operators


**HolomorphicTheta**: Holomorphic data and theta kernels as level multipliers


**LineSlices**: Slices and zero terms in the mixed model


**OscillatorData**: Operations on the Fock dual pair


**ThetaFunctionals**: The canonical theta functional


**ThetaExpansions**: Fourier inversion, the theta dictionary and jets of theta functions


