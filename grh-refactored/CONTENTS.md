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


**`ClassCounts`**


**`Levels`**


**`RamifiedSourceForms`**


**`Spaces`**

- `New/AutomorphicForm/Spaces/GradedLiftSpaces` (109): Hermitian spaces for the lift and its target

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

- `New/UpperBound/TheoremASpanning` (264): Integral ramified forms with bounded projected lifts
- `New/UpperBound/ProjectedPoincareLocalInputs` (113): Inputs for the local bounds on the projected Poincaré map
- `New/UpperBound/ProjectedPoincareLocalBounds` (646): Source colengths and target minor bounds for Theorem A(b)

**`Divisibility`**


**`Divisibility/ExceptionalPrimes`**


**`Divisibility/LevelPrime`**


**`Seesaw`**


**`Size`**

- `New/UpperBound/Size/ChainSize` (56): Archimedean size of the chain on the upper column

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


**`Chain`**


**`ComparisonHeights`**


**`ComparisonOperator`**


**`Exchange`**


**`FalseLifts`**


**`HeckeValues`**


**`Multiplicities`**


**`Twist`**


**`TwistRatios`**


### The main inequality and the last files

- `New/Main` (35): From non-vanishing in Re s > 1/2 to zeros on the critical line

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


