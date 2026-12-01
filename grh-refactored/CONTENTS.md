# Contents

`New` is listed in the order of the argument, `Lib` by subject. Inside a folder, a file comes after the files it imports. The number is the count of code lines. The list was brought up to date with the sources of the snapshot named in `REFACTORED.md`. A file listed as "(no heading)" was added by the refactoring and has no head yet.

The heads of these files give an overview of a theory: `Lib/ClassField/Global/ArtinReciprocity`, `Lib/GaloisRep/Main/TraceLimit`, `Lib/Cyclotomic/Kolyvagin/OddSha`, `Lib/PadicHodge/Kisin/FrameTheorem`, `Lib/Cohomology/HodgeTateTrace/WoodsHole`, `Lib/PadicComparison/Crystalline/CrystallineFrobenius`, `Lib/Shimura/HeckeEigenspaces/Eigenspace`, `Lib/GaloisRep/Main/AllRanks`.

## New

### The theorem and its reduction

**From a one-sided bound to the zeros**

- `New/Reduction/Zeros/PrimeError` (290): A weighted prime-counting error term and its poles at zeros of L-functions
- `New/Reduction/Zeros/Criterion` (55): The one-sided criterion for a zero-free half-plane
- `New/Reduction/Zeros/PrimeNumberTheorem` (153): The prime number theorem for the remainders `R_q`

**Lattices, colength and heights**

- `New/Reduction/Lattices/Colength` (163): Colength of modules, and endomorphisms surjective up to a bounded colength
- `New/Reduction/Lattices/Heights` (131): The height of a family over all places: products, monotonicity and the product formula
- `New/Reduction/Lattices/TwistedLattice` (294): Twisted lattices

**The data**

- `New/Reduction/Data/FieldsAndPlaces` (283): The parameters q₀ and d, the field E = K(ζ), its infinite places and its roots of unity
- `New/Reduction/Data/AdmissibleDataCore` (146): Admissible data
- `New/Reduction/Data/DataExistence` (30): Bounds for the lower end of the range of admissible levels
- `New/Reduction/Data/PrimeSums` (12): The weighted prime sum in each direction
- `New/Reduction/Data/AdmissibleData` (6): Admissible data
- `New/Reduction/Data/Magnitudes` (351): Logarithmic bounds for the sizes of the data
- `New/Reduction/Data/Existence` (958): Admissible data exist at every large x

**Three theorems and the main inequality**

- `New/Reduction/IntegralTargetForms` (2): Integral target forms
- `New/Reduction/NearIsometry` (10): Positivity of the target dimension
- `New/Reduction/EnoughForms` (91): Theorem B for the translates of the ramified source
- `New/Reduction/RamifiedSources` (113): The ramified source and the local divisibility loss
- `New/Reduction/NormalizedPoincare` (40): The normalized Poincaré map
- `New/Reduction/TheoremA` (99): Theorem A for the normalized Poincaré map
- `New/Reduction/ShortAndEnough` (12): Theorem A (short forms) and Theorem B (enough forms)
- `New/Reduction/MainInequality` (69): The main inequality
- `New/Reduction/OneSidedBound` (201): The one-sided bound, and the theorem in half-plane form

### Foundation: objects used by several parts

These files were moved here from `New/Derivatives` and `New/UpperBound/Objects` by the refactoring: the parts of the argument that use them come before the upper bound and the derivatives in the order of imports. They import the data of `New/Reduction/Data`, and one file of that folder imports them.

**The field and its places**

- `New/Foundation/Fields/PrimeDecomposition` (538): Different and prime decomposition of the CM field E = K(ζ)
- `New/Foundation/Fields/WeilData` (347): Weil data of the CM field E = K(ζ) and the number s₀
- `New/Foundation/Fields/ChosenPlaces` (265): Chosen places, characters of given weight and sizes of the different
- `New/Foundation/Fields/LevelAndTwists` (179): Weight bounds, the level N, and twists and m-fold twists for chains of lifts
- `New/Foundation/Fields/SizesCore` (49): Bounds for the scales and the tower exponent
- `New/Foundation/Fields/FieldSizes` (51): Sizes of the data
- `New/Foundation/Fields/Sizes` (4): Sizes of the data
- `New/Foundation/Fields/CriticalPairs` (92): Critical pairs and their lift ranks
- `New/Foundation/Fields/IntegralVectorCounts` (26): Counting integral vectors with bounded conjugates

**Labels, parameters, weights and chains of lifts**

- `New/Foundation/Objects/AuxiliaryPair` (639): Descent pairs: descent data for theta lifts to definite unitary groups
- `New/Foundation/Objects/DescentPairSplitPlaces` (16): Split places away from the descent level
- `New/Foundation/Objects/InsertBlock` (194): Inserting a block into a parameter
- `New/Foundation/Objects/ChosenPlaces` (9): The finite family of chosen places
- `New/Foundation/Objects/LabelsAndIndexTypesCore` (194): Good labels, index types of hermitian spaces, the group 𝖦 and idempotent e₀
- `New/Foundation/Objects/LabelsAndIndexTypes` (5): Good labels, index types of hermitian spaces, the group 𝖦 and idempotent e₀
- `New/Foundation/Objects/Weights` (386): Harish-Chandra parameters, weights and lift diagrams of the definite spaces
- `New/Foundation/Objects/SplitLevel` (71): Split levels and reduction modulo the level prime
- `New/Foundation/Objects/LiftLawsModuloNCore` (545): Direct and mirror data modulo `N`, and the operator `Up`
- `New/Foundation/Objects/LiftLawsModuloN` (5): Direct and mirror data modulo `N`, and the operator `Up`
- `New/Foundation/Objects/LiftChainChosenPlaces` (106): Chosen places and the product of residue group orders
- `New/Foundation/Objects/Levels` (51): The level at the chosen places and its stabilisers
- `New/Foundation/Objects/LiftChainSizes` (17): The residue character order bound
- `New/Foundation/Objects/LiftChainSplitLevel` (20): Valuations at the split level prime
- `New/Foundation/Objects/LiftChainsCore` (204): Chains of theta lifts and jointly invariant combinations
- `New/Foundation/Objects/LiftChains` (12): Chains of theta lifts, jointly invariant combinations, and free levels
- `New/Foundation/Objects/Parameters` (681): Index sets, signs and parameters of the grids; the parameters of every step correspond
- `New/Foundation/Objects/SteepParameters` (13): Steep parameters for discrete series

### Derivatives of theta functions

**Derivatives that count primes**

- `New/Derivatives/Divisibility/NullFrames` (380): The change of directions
- `New/Derivatives/Divisibility/Count` (536): Divisibility of the jets of a series with the normal form along products of minors

**The field and its characters**

- `New/Derivatives/Field/PrimeDecomposition` (2): Prime decomposition in the CM tower
- `New/Derivatives/Field/WeilData` (2): Weil data for the CM tower
- `New/Derivatives/Field/ChosenPlaces` (2): Chosen places for the principal level

**The formal group and the exponential factor**

- `New/Derivatives/FormalGroup/FrobeniusCongruence` (305): Frobenius congruence for `θ` and the coefficient of `z ^ (p - 1)` in `x`
- `New/Derivatives/FormalGroup/Exponent` (623): The exponent on one curve
- `New/Derivatives/FormalGroup/Resolution` (136): Resolutions of the identity and power series in the compositions `y(μ_i z)`
- `New/Derivatives/FormalGroup/CMCurve` (16): The CM curve of the parameters
- `New/Derivatives/FormalGroup/NormalForm` (309): Couplings and the normal form
- `New/Derivatives/FormalGroup/ThetaProducts` (311): The normal form of theta products at non-split primes

**The integral vacuum**

- `New/Derivatives/Vacuum/AdelicRepresentatives` (61): Rational representatives for finite adelic congruences
- `New/Derivatives/Vacuum/TightFrames` (596): Scale of theta Taylor series, tight frames, jet series along lines
- `New/Derivatives/Vacuum/CMConstants` (10): Bounds for torsion values on the chosen CM curve
- `New/Derivatives/Vacuum/IntegralVacuumCore` (455): The integral vacuum θ°: integrality and bounds of its values, standard data at p
- `New/Derivatives/Vacuum/IntegralVacuum` (6): The integral vacuum θ°: integrality and bounds of its values, standard data at p
- `New/Derivatives/Vacuum/IntegralVacuumLattice` (11): The standard lattice in the integrality subgroup
- `New/Derivatives/Vacuum/JetIntegralityCore` (197): Integrality of jets of theta products and stability of standard data
- `New/Derivatives/Vacuum/JetIntegrality` (6): Integrality of jets of theta products and stability of standard data
- `New/Derivatives/Vacuum/Scale` (52): The scale of the Taylor series of a vector
- `New/Derivatives/Vacuum/ShortVectors` (603): Tight frames in `𝔞₀`
- `New/Derivatives/Vacuum/StandardDataProducts` (419): Standard data as products of theta functions of the curve
- `New/Derivatives/Vacuum/Divisibility` (144): Integrality and divisibility of the derivatives of standard data

**The bound is attained**

- `New/Derivatives/Sharpness/OneCurve` (318): Derivatives of integral expansions
- `New/Derivatives/Sharpness/LeastValuation` (472): Least valuations of coefficients of theta products
- `New/Derivatives/Sharpness/Couplings` (446): Least valuations along couplings
- `New/Derivatives/Sharpness/NearPairs` (277): Near pairs of `b`-places and the losses in the sharpness bound
- `New/Derivatives/Sharpness/Cases` (449): The valuation bound `v(l!) + val₁₂(l) ≤ S_p + 2 ∑ v(B_τ)` for every prime
- `New/Derivatives/Sharpness/BoundAttained` (346): Sharpness of the valuation bound

### Upper bound: a composite lift

**Theta kernels between definite spaces**

- `New/UpperBound/Kernels/JetConjugateBounds` (565): Galois conjugates of jets of theta functions and archimedean bounds for jets
- `New/UpperBound/Kernels/RegularParameters` (21): Counting boxes in compatible Young diagrams
- `New/UpperBound/Kernels/JetConjugatesAndBounds` (8): Galois conjugates of jets of theta functions and archimedean bounds for jets
- `New/UpperBound/Kernels/ThetaLiftGauge` (326): p-adic gauge bounds for one theta lift and data from functions modulo an ideal
- `New/UpperBound/Kernels/DefiniteKernelSize` (225): Rational equivariance, integrality and size of definite theta kernels
- `New/UpperBound/Kernels/Substitutions` (12): Two-sided substitution in polynomials in matrix entries

**Source forms, target forms and chains of lifts**

- `New/UpperBound/Objects/InsertBlock` (2): Insertion of a block in a lift chain
- `New/UpperBound/Objects/LiftLawsModuloN` (2): Lift laws modulo the level prime
- `New/UpperBound/Objects/AuxiliaryPair` (2): Auxiliary pairs for descent
- `New/UpperBound/Objects/LabelsAndIndexTypes` (2): Labels and indices for lift chains
- `New/UpperBound/Objects/Weights` (2): Weights along the upper-bound lift chain
- `New/UpperBound/Objects/LiftChains` (2): Chains of theta lifts
- `New/UpperBound/Objects/Parameters` (2): Parameters for the upper bound
- `New/UpperBound/Objects/AdmissibleTranslateCombinations` (355): Admissible combinations of translates
- `New/UpperBound/Objects/GradedLattices` (233): Graded lattice bases and Gram matrices
- `New/UpperBound/Objects/SplitLevel` (18): Split squarefree ideles
- `New/UpperBound/Objects/AdmissibleCombinations` (10): Graded lattices, integrality away from q and admissible combinations of translates
- `New/UpperBound/Objects/ScalarFinAtPlace` (12): Local components of central scalars
- `New/UpperBound/Objects/SourceForms` (18): Algebraic source forms
- `New/UpperBound/Objects/SplitLevelFacts` (119): Residues at a split level
- `New/UpperBound/Objects/ColumnLiftData` (485): Column data and restrictions for chains of theta lifts
- `New/UpperBound/Objects/LiftRankIndices` (21): Ranks and the number of lifts
- `New/UpperBound/Objects/Levels` (27): Levels of the source spaces
- `New/UpperBound/Objects/Columns` (17): Levels of the chain, chain data, and the composite lift
- `New/UpperBound/Objects/ChosenIdeles` (33): Ideles for the chosen places
- `New/UpperBound/Objects/ChosenPlaces` (20): Primes in the support of tame twists
- `New/UpperBound/Objects/Spaces` (150): Hermitian spaces for the lift and its target
- `New/UpperBound/Objects/TargetParameter` (34): Gap bounds for the target parameter
- `New/UpperBound/Objects/Forms` (41): Principal, good, and target forms
- `New/UpperBound/Objects/TwistLevels` (43): Levels at the chosen and twisting places
- `New/UpperBound/Objects/RowLiftData` (370): Row data for chains and descent pairs
- `New/UpperBound/Objects/Rows` (12): Spaces Y_j and W_j, the forms on them, and the target parameter
- `New/UpperBound/Objects/RowChain` (304): The chain of theta lifts ι_μ along the spaces Y_j: level, character and 𝖦-equivariance
- `New/UpperBound/Objects/PoincareMap` (77): Linear maps and integrals for the Poincaré map
- `New/UpperBound/Objects/ChosenLevelPlaces` (13): Chosen places of the level and triviality of the tame part
- `New/UpperBound/Objects/LiftChainIdeals` (17): The ideal of the chosen places
- `New/UpperBound/Objects/GoodProjection` (12): The good projection after translation

**The seesaw identity**

- `New/UpperBound/Seesaw/IntegralAsCosetSum` (317): Integrals over a quotient as finite sums over cosets with controlled multiplicity
- `New/UpperBound/Seesaw/StandardLines` (416): The standard lattice of a graded space, line by line
- `New/UpperBound/Seesaw/IntegralMatrixScaling` (37): Integrality after scaling matrix rows and columns
- `New/UpperBound/Seesaw/GluedLevel` (106): Congruence levels inside the stabilizer of a glued lattice
- `New/UpperBound/Seesaw/Sandwich` (166): Bounds for the lattices of points on graded spaces
- `New/UpperBound/Seesaw/Spaces` (16): Grading of the spaces in the lift tower
- `New/UpperBound/Seesaw/EdgePairBounds` (863): Finite zero terms and the evaluation of pairs of edges in the tower of spaces `Y_k`
- `New/UpperBound/Seesaw/EdgePairEvaluation` (9): Finite zero terms and the evaluation of pairs of edges in the tower of spaces `Y_k`
- `New/UpperBound/Seesaw/Frequency` (223): The shift at a nonzero constant term maps lattices into lattices
- `New/UpperBound/Seesaw/Levels` (22): The chosen level and trivial components at twisting places
- `New/UpperBound/Seesaw/ChosenIdeleLattices` (65): Valuations of the chosen ideles, and lattices and levels at the chosen places
- `New/UpperBound/Seesaw/LevelIdeles` (5): Valuations of the chosen ideles, and lattices and levels at the chosen places
- `New/UpperBound/Seesaw/NeighbourLattice` (704): The neighbour lattice of a pair of edges
- `New/UpperBound/Seesaw/NeighbourVacuum` (249): The vacuum of the neighbour lattice
- `New/UpperBound/Seesaw/AdmissibleEvaluation` (528): Finite evaluation of edge pairs takes translates of the vacuum to admissible combinations
- `New/UpperBound/Seesaw/GoodDatum` (405): Evaluated data as admissible combinations of glued translates of the vacuum
- `New/UpperBound/Seesaw/UnfoldingStages` (986): Unfolding the chain of lifts: double lifts and the functions of the unfolding
- `New/UpperBound/Seesaw/Cut` (244): The outer variables: finitely many classes, with weights
- `New/UpperBound/Seesaw/PoincareMap` (85): The Poincaré map
- `New/UpperBound/Seesaw/SeesawIdentity` (493): The seesaw identity and the top of the chain

**Divisibility of the composite lift**

- `New/UpperBound/Divisibility/JetExponent` (366): A lower bound for the divisibility bound by the gain
- `New/UpperBound/Divisibility/AdmissibleData` (11): The order on the infinite places of admissible data
- `New/UpperBound/Divisibility/MarkedPrimeBounds` (342): Marked primes above `p`, full marks and the scaled Hecke operator
- `New/UpperBound/Divisibility/MarkedPrimes` (4): Marked primes above `p`, full marks and the scaled Hecke operator
- `New/UpperBound/Divisibility/ChainValuationBounds` (234): p-adic gauge bounds for chains of theta lifts and restrictions to `Y_m`
- `New/UpperBound/Divisibility/ChosenPlaces` (10): The p-adic size of the chosen-level generator
- `New/UpperBound/Divisibility/ChainValuation` (5): p-adic gauge bounds for chains of theta lifts and restrictions to `Y_m`
- `New/UpperBound/Divisibility/CharactersAtLevel` (79): Characters of the lifts of the chain above the level N
- `New/UpperBound/Divisibility/ValuationAtNonSplitPrimes` (793): Valuations of lifts at non-split primes
- `New/UpperBound/Divisibility/HeckeEdges` (692): Elementary divisor bound for the scaled Hecke operator via edges
- `New/UpperBound/Divisibility/MarkOperator` (323): Elementary divisors of one scaled Hecke operator on the integral source forms
- `New/UpperBound/Divisibility/SetupAtLevel` (218): The places `Σ_N` above N and the set-up at p = N
- `New/UpperBound/Divisibility/ChainDatumExpansion` (286): Two invariant sums of translates attached to a chain datum
- `New/UpperBound/Divisibility/ValuationAtLevel` (386): N-adic valuation of the lifts between the X_j at the level prime N
- `New/UpperBound/Divisibility/ColengthAtLevel` (174): The colength of source forms at p = N
- `New/UpperBound/Divisibility/LocalDivisibility` (303): The divisibility of the composite lift at each prime
- `New/UpperBound/Divisibility/CompositeLiftSize` (83): Archimedean bounds for restricted chains and composite lifts

**Size of the composite lift; short source forms**

- `New/UpperBound/Size/Levels` (30): Membership in the level of the source spaces
- `New/UpperBound/Size/PrimeSumData` (13): Local summands for prime sums
- `New/UpperBound/Size/RamifiedSourceForms` (391): The ramified subspace of source forms
- `New/UpperBound/Size/ShortForms` (188): Short algebraic automorphic forms
- `New/UpperBound/Size/ShortColumnBounds` (160): Short spanning forms and upper-bound exponents
- `New/UpperBound/Size/ShortColumns` (11): Prime-by-prime divisibility measures; short forms span the ramified source forms
- `New/UpperBound/Size/ClassCount` (130): Explicit bound for the number of classes in the genus
- `New/UpperBound/Size/ChosenPlaces` (20): The archimedean norm of the chosen-place product
- `New/UpperBound/Size/ClassCounts` (64): Class counts for admissible data
- `New/UpperBound/Size/FieldSizes` (25): Bounds on the size of the field
- `New/UpperBound/Size/PrimeSumBounds` (78): Bounds for the size of the prime sums
- `New/UpperBound/Size/SizeEstimatesBounds` (122): Prime and diagram estimates for the upper bound
- `New/UpperBound/Size/Estimates` (7): Numerical inequalities between the parameters of the data
- `New/UpperBound/Size/PrimeSums` (172): Prime sums: main amount, expected value and total remainder
- `New/UpperBound/Size/GoodProjectionLifts` (66): Translated projections and the good lift
- `New/UpperBound/Size/ArchimedeanBounds` (182): Archimedean bounds along the lifts
- `New/UpperBound/Size/ArchimedeanSize` (7): Archimedean row sizes and passage to target forms by the good projection

**Elementary divisors of a Hecke operator**

- `New/UpperBound/ElementaryDivisors/TwistingData` (256): Frobenius cycles, the twisted action of GL_k(W), depth and defect
- `New/UpperBound/ElementaryDivisors/RootLemma` (657): Gauss filtrations, Stepanov's count and the root lemma
- `New/UpperBound/ElementaryDivisors/InvariantAverage` (647): An average on polynomials in the entries of a matrix
- `New/UpperBound/ElementaryDivisors/Edges` (464): Edges, halfway lattices and duality
- `New/UpperBound/ElementaryDivisors/Depth` (605): Few forms have only deep translates
- `New/UpperBound/ElementaryDivisors/FrobeniusFactors` (542): The substitution by Frobenius powers of generic matrices; weight and defect
- `New/UpperBound/ElementaryDivisors/AveragingMap` (418): Averaging: removing the terms of large defect in all Levi translates at once
- `New/UpperBound/ElementaryDivisors/PieriCone` (396): The Pieri cone, the step map and the slab: interlacing and volume of the cone
- `New/UpperBound/ElementaryDivisors/DefectCount` (732): The dimension of the forms of bounded defect
- `New/UpperBound/ElementaryDivisors/ElementaryDivisorTheorem` (874): Elementary divisors of the edge Hecke operator

### Spanning: a second moment

**The second moment and the spanning theorem**

- `New/Spanning/SecondMoment/PositiveType` (141): Functions of positive type and singular minors
- `New/Spanning/SecondMoment/HilbertSchmidt` (165): Hilbert–Schmidt norms and orthogonal projections
- `New/Spanning/SecondMoment/FewTranslatesSpanning` (257): Spanning by few translates
- `New/Spanning/SecondMoment/FewTranslates` (5): Few translates fill
- `New/Spanning/SecondMoment/SecondMomentSize` (22): Second moments at individual group elements
- `New/Spanning/SecondMoment/AmplitudeMoments` (744): Moments of the amplitude blocks and the Bessel trace
- `New/Spanning/SecondMoment/SpanningMomentEstimates` (62): Hilbert–Schmidt estimates for spanning
- `New/Spanning/SecondMoment/Moments` (5): The second moments of the operators `P* s P`, and good forms
- `New/Spanning/SecondMoment/NearIsometry` (102): The Poincaré map on good forms
- `New/Spanning/SecondMoment/ParamWOrdering` (10): Order of the row parameter
- `New/Spanning/SecondMoment/PoincareSpanning` (115): Target dimension and the spread of good translates
- `New/Spanning/SecondMoment/SpanningTheorem` (9): The dimension of the target and one good translate of the Poincaré map
- `New/Spanning/SecondMoment/MomentBoundsSpanning` (367): Bounds for the second moment
- `New/Spanning/SecondMoment/MomentBounds` (6): The second moment over the whole group

**Equality of multiplicities**

- `New/Spanning/Multiplicities/HeckeEigensystems` (2): HeckeEigensystems re-export
- `New/Spanning/Multiplicities/EqualMultiplicities` (2): EqualMultiplicities re-export

**Measures and Bessel functions**

- `New/Spanning/Bessel/Basic` (673): Bessel systems at a real place: length and norm bounds, lattice basis, discriminant
- `New/Spanning/Bessel/GramSection` (448): The Gram section γ_Z of the frame Gram matrix map on the unitary group G₁
- `New/Spanning/Bessel/Orthonormality` (150): Normalisation of a Bessel function and of its cut
- `New/Spanning/Bessel/MeanValue` (392): The mean value inequality over the Gram matrix of two frames
- `New/Spanning/Bessel/SobolevBound` (469): Unfolding bounds over G₁ and the L² bound at the section γ_Z via Sobolev
- `New/Spanning/Bessel/Average` (91): The group of the Bessel period at a real place
- `New/Spanning/Bessel/FrameDiscriminant` (14): Invariance of the frame discriminant
- `New/Spanning/Bessel/OpenCellBound` (497): Bounds near a point of Ω and the open cell bound for a Bessel system
- `New/Spanning/Bessel/OpenCellPairing` (181): One pairing on the open cell, at all places together
- `New/Spanning/Bessel/LargeFunction` (574): Bessel systems of discrete series type and a Bessel function large at a point
- `New/Spanning/Bessel/CutTailBound` (332): The Bessel function at a real place: decay and cut
- `New/Spanning/Bessel/SchurBound` (228): Schur's bound for a Bessel function and its derivatives

**Unfolding, and the proof of the moments**

- `New/Spanning/Unfolding/Setup` (350): The data, standing hypotheses and amplitudes of the filling theorem
- `New/Spanning/Unfolding/BesselFiniteDepth` (10): A weight for finite heads
- `New/Spanning/Unfolding/BesselStandardLevel` (19): Unimodularity of the middle Gram matrix
- `New/Spanning/Unfolding/BesselSubgroups` (682): Bessel subgroups, stabilizers, and approximation
- `New/Spanning/Unfolding/BesselLevelStructure` (8): Bessel data: level subgroup, Eichler maps and strong approximation for the unipotent group
- `New/Spanning/Unfolding/AdelicMatrices` (16): Matrices over the finite adeles
- `New/Spanning/Unfolding/Box` (206): The box
- `New/Spanning/Unfolding/Terms` (365): Near terms in the filling theorem: frames, cell ranks, nearness and integrality
- `New/Spanning/Unfolding/Link` (622): Links of isometries, the link isometry Υ_γ, and invariance under `besselU`
- `New/Spanning/Unfolding/BorderedDeterminant` (422): Links, lifts and gauges of a term
- `New/Spanning/Unfolding/ReducedPoints` (618): Eichler-type unipotent elements, colouring bounds and reduced points
- `New/Spanning/Unfolding/Packing` (370): Class cutoffs and counting frames in boxes
- `New/Spanning/Unfolding/CutoffIntegral` (527): The Bessel kernel and the integral of a class cutoff over the real unipotent group
- `New/Spanning/Unfolding/AmplitudeSums` (666): Sums of amplitudes over blocks
- `New/Spanning/Unfolding/Climbing` (797): Residue lifts, lattice charts and common flag vectors: which filling terms contribute
- `New/Spanning/Unfolding/ReducedGroups` (315): The finite groups `Ū`, `H̄` and `R̄`
- `New/Spanning/Unfolding/TermStructure` (524): The structure of a term
- `New/Spanning/Unfolding/PoincareSeries` (677): Poincaré series of fitting spaces, unfolding, Petersson products and source form coordinates
- `New/Spanning/Unfolding/BesselFormula` (277): The Bessel function as an integral over `R(F_∞)`
- `New/Spanning/Unfolding/FillingData` (483): Filling data from admissible data, with Bessel systems at the real places
- `New/Spanning/Unfolding/FrameMass` (177): Masses of spheres and of frames
- `New/Spanning/Unfolding/FillingAdmissible` (518): Filling data for admissible data: fit to Y₀, Bessel bounds, standing hypotheses
- `New/Spanning/Unfolding/SeriesPeriod` (606): The Poincaré map as a Poincaré series of the Bessel function

**The remaining terms**

- `New/Spanning/RemainingTerms/SiegelLemma` (538): Discriminants of sublattices, Siegel's lemma and a height zeta function of subspaces
- `New/Spanning/RemainingTerms/Box` (13): Measurability of boxed points
- `New/Spanning/RemainingTerms/FrameCount` (528): Frames of near terms: short shared vectors and moves between frames
- `New/Spanning/RemainingTerms/ColumnLattice` (215): The covolume of the lattice of columns
- `New/Spanning/RemainingTerms/OneRealPlace` (762): The weight of Schur's test at one real place
- `New/Spanning/RemainingTerms/SchurTest` (216): Schur's test: Cauchy–Schwarz and integration in stages
- `New/Spanning/RemainingTerms/Discriminants` (670): Discriminants of lattices and sums over sublattices
- `New/Spanning/RemainingTerms/OrbitSize` (276): Near terms in the filling theorem: the bound for an orbit, the tail and the open-cell term
- `New/Spanning/RemainingTerms/Data` (68): The data of a term and of a pair of terms
- `New/Spanning/RemainingTerms/OrthogonalLifts` (371): Orthogonal lifts and the two isotropic lists of a link
- `New/Spanning/RemainingTerms/LinkLattice` (682): The lattice of a link
- `New/Spanning/RemainingTerms/FrameParts` (511): The part in `X₀` of a frame, moves, and lifts of a lattice
- `New/Spanning/RemainingTerms/FramesOverLattice` (440): Counting frames over a lattice of small discriminant
- `New/Spanning/RemainingTerms/LatticesOfCorank` (593): Sums over lattices of given corank and small discriminant
- `New/Spanning/RemainingTerms/SchurOrbit` (793): Schur's test for one orbit
- `New/Spanning/RemainingTerms/Denominators` (2): Denominators of the remaining terms
- `New/Spanning/RemainingTerms/LinkVectors` (183): The vectors `z⁺` and `Υ_γ⁻¹ z⁺`
- `New/Spanning/RemainingTerms/Size` (557): The orbit bound: a bound for a block of amplitudes; the second moment of a set of terms
- `New/Spanning/RemainingTerms/Cut` (513): The cut: from the lattice of a link to the vectors common to two links
- `New/Spanning/RemainingTerms/Gain` (728): The gain: a discriminant bound for the common lattice of two terms over one block
- `New/Spanning/RemainingTerms/Count` (139): The sum over pairs of near terms
- `New/Spanning/RemainingTerms/Sum` (614): The remaining terms: a bound for their sum
- `New/Spanning/RemainingTerms/SquareExpansion` (501): The expansion of the squares and the second moment near the Bessel subgroup

**The main term**

- `New/Spanning/MainTerm/SieveSystem` (204): Sieve systems over places: products, positivity and lower semicontinuity
- `New/Spanning/MainTerm/KloostermanSum` (154): The orbital integral at the finite places is a Kloosterman sum
- `New/Spanning/MainTerm/Frequencies` (222): Sums over frequencies
- `New/Spanning/MainTerm/FillingLocalCharacter` (20): The additive character at selected places
- `New/Spanning/MainTerm/GlobalSieveEstimates` (807): The global sieve for filling data
- `New/Spanning/MainTerm/GlobalSieve` (6): One-sided Poisson summation, sums over frequencies, and the sieve over all places
- `New/Spanning/MainTerm/FillingLevelData` (404): Filling data at a finite level
- `New/Spanning/MainTerm/CosetAmplitude` (97): Coset amplitudes and finite entry sets
- `New/Spanning/MainTerm/FillingLevel` (6): The place and level of a set of primes, orbit sums and the set of entries
- `New/Spanning/MainTerm/FillingLevelComparison` (30): Comparison of global and local levels
- `New/Spanning/MainTerm/LocalizedAmplitude` (618): Localizing the amplitude sums
- `New/Spanning/MainTerm/GlobalToLocal` (7): Class sums as orbit sums, and unfolding at a set of primes
- `New/Spanning/MainTerm/SiegelTopBound` (724): Siegel's formula as an upper bound, and domination of class sums by the density at the last entry
- `New/Spanning/MainTerm/FillingChosenPlaces` (96): Chosen places and their conjugates
- `New/Spanning/MainTerm/SieveFixedLines` (588): Fixed lines in the finite sieve
- `New/Spanning/MainTerm/FixedLines` (8): Groups that fix given vectors at chosen places have a small mass integral
- `New/Spanning/MainTerm/FiniteSieveSystem` (215): The sieve system at the finite places
- `New/Spanning/MainTerm/EnergyEstimate` (501): Main-term bound for the second moment over open reductions fixing given vectors
- `New/Spanning/MainTerm/BadTypes` (199): The share of non-allowed polynomials and the bad share

**Two frames at one place**

- `New/Spanning/Frames/Lengths` (344): Sizes, lengths and balanced frames
- `New/Spanning/Frames/TwoGauges` (311): Comparing the lengths at two points; minors and heads
- `New/Spanning/Frames/Levels` (542): Place data, floor measures and depth
- `New/Spanning/Frames/Correlations` (339): The scale, near points and partial correlations
- `New/Spanning/Frames/QuadricVolumes` (398): Volumes on quadrics and on sections
- `New/Spanning/Frames/QuadricPlancherel` (291): Plancherel's formula on quadrics
- `New/Spanning/Frames/Depth` (655): Depth
- `New/Spanning/Frames/Densities` (449): The densities as integrals over pairs of frames
- `New/Spanning/Frames/OneFrame` (597): One frame
- `New/Spanning/Frames/Gains` (775): Two frames: separation and the gains at one position
- `New/Spanning/Frames/Shells` (194): The sum over the shells
- `New/Spanning/Frames/StandardLevel` (849): Place data and gauges at a finite place from the lattice of integral vectors
- `New/Spanning/Frames/BesselVector` (474): The Bessel vector at the finite places
- `New/Spanning/Frames/FiniteDepth` (458): Depth, heads and far positions at the finite places
- `New/Spanning/Frames/FiniteShells` (591): Shells, decay and mass at the finite places
- `New/Spanning/Frames/FiberMeasures` (368): Fiber measures of the standard form, and the top quadric by its last entry
- `New/Spanning/Frames/TopCorrelation` (576): Scaled orbital integrals of the finite Bessel vector on the floor group
- `New/Spanning/Frames/TopFloor` (607): The density at the last entry

**Archimedean estimates**

- `New/Spanning/Archimedean/RealPlaceGauge` (1028): Floor measures at the complex place: Haar measure, place datum and gauge
- `New/Spanning/Archimedean/RealShells` (550): Cut Bessel functions at ℂ: integration of the local estimates over shells
- `New/Spanning/Archimedean/RealBandLimits` (555): The normalized cell integral Ξ and the local bounds at ℂ for cut Bessel functions

### Lower bound: the determinant

**A twist for each prime**

- `New/Determinant/Twist/ChosenPlaces` (16): Chosen places for critical pairs
- `New/Determinant/Twist/GoodLifts` (12): Good theta lifts
- `New/Determinant/Twist/LevelAndTwists` (18): Places in the twist level
- `New/Determinant/Twist/TwistRatio` (12): Algebraic ratio of critical pairs
- `New/Determinant/Twist/Statement` (48): Good twist criteria
- `New/Determinant/Twist/FitTwists` (10): The ratio of twisted to untwisted Hecke L-values, main pairs and regular families of twists
- `New/Determinant/Twist/TargetLatticeCore` (47): Target lattice of a theta lift
- `New/Determinant/Twist/TargetLatticeVolume` (17): Volume and injectivity for the target lattice
- `New/Determinant/Twist/TargetLattice` (5): The target forms as a twisted lattice
- `New/Determinant/Twist/LongForms` (153): Theorem C: integral forms are long

**Norms of theta lifts**

- `New/Determinant/Norms/VectorKernel` (81): The theta kernel of a descent pair with values in the weight representation
- `New/Determinant/Norms/LiftPairings` (19): The Hecke root of a lift
- `New/Determinant/Norms/AdjointThetaLift` (665): The lift Θ_W, its adjoint and its norm

**The exchange identity**

- `New/Determinant/Exchange/NegativeIndices` (405): Theta coefficients vanish off negative forms
- `New/Determinant/Exchange/MatchingPartners` (434): Matched functions, sections over GL cosets and same-section pairs of matrix functions
- `New/Determinant/Exchange/Setup` (30): Conventions for the exchange identity
- `New/Determinant/Exchange/EquivariantDifference` (246): The difference in the exchange identity as an equivariant lift
- `New/Determinant/Exchange/StableSpacesStandardData` (617): Criteria for a function with a matched function to lie in a stable space; vanishing of lifts
- `New/Determinant/Exchange/ConeImage` (345): The image of the cone integral
- `New/Determinant/Exchange/LargeTriple` (838): Parabolic theta terms, equal ranks, and the exchange identity for the large triple
- `New/Determinant/Exchange/RealVectors` (858): Smooth local Witt theorem and the exchange identity for `V' ⊕ W₁` and `V'`
- `New/Determinant/Exchange/RemovingPlanes` (493): Change of point and sign, and descent of the exchange identity by removing hyperbolic planes
- `New/Determinant/Exchange/VanishingDescends` (112): Vanishing of theta integrals descends along hyperbolic planes
- `New/Determinant/Exchange/TheoremForPartners` (796): Exchange of theta integrals for matched functions and for data modulo an ideal
- `New/Determinant/Exchange/SquareLaw` (364): The finite square law for theta lifts: special data, matched functions and Fourier form
- `New/Determinant/Exchange/OneSquare` (759): One square: up then down against down then up

**The norm of a chain of lifts**

- `New/Determinant/Chain/TriangleNorms` (332): Orders of block triangular groups and Gram forms of chains in triangles
- `New/Determinant/Chain/GridPaths` (279): Monotone paths through two square grids, and their turns
- `New/Determinant/Chain/Moduli` (281): Ratios of Hecke values and heights of functions of the twist
- `New/Determinant/Chain/PathData` (456): Moduli, spaces, moves, path data and periods on the two grids
- `New/Determinant/Chain/TriangleLifts` (448): Theta lifts as a triangle of arrows: spaces, lifts, descents and the first lift
- `New/Determinant/Chain/ChainNorms` (583): Norms along the chain of theta lifts and injectivity of ι_ϑ
- `New/Determinant/Chain/GoodLifts` (57): Composition on good form spaces
- `New/Determinant/Chain/RowChain` (18): Row-chain theta lift
- `New/Determinant/Chain/NormOfChainCore` (267): Determinant and norm of the lift chain
- `New/Determinant/Chain/NormOfChain` (6): The volume of ι on the target forms as a product of volumes of theta lifts

**Auxiliary forms**

- `New/Determinant/AuxiliaryForms/RegularParameters` (133): Weights of regular parameters and bounds on boxes
- `New/Determinant/AuxiliaryForms/DeepLevelPeriods` (487): Periods of Poincaré series of deep level
- `New/Determinant/AuxiliaryForms/SteepNumbering` (80): Steep numbering of the grid parameters
- `New/Determinant/AuxiliaryForms/DeepLevelPoincarePeriod` (6): Steep parameters of Y₀ and Ỹ^0_0; periods of Poincaré series of deep level
- `New/Determinant/AuxiliaryForms/DeepLevelVanishing` (554): Vanishing of forms on Y₀ orthogonal to the deep level on Ỹ^0_0
- `New/Determinant/AuxiliaryForms/GridFirstColumns` (533): Periods on the diagonal and path data on the first path
- `New/Determinant/AuxiliaryForms/Turns` (680): Turning path data, and turns off the diagonal
- `New/Determinant/AuxiliaryForms/DiagonalTurns` (527): Turns on the diagonal, and the transfer of periods from the first path to the last
- `New/Determinant/AuxiliaryForms/FirstPath` (248): The maps `Θ^♭` and `res^♭`, and the first path
- `New/Determinant/AuxiliaryForms/LastPath` (849): The branching pairing and the periods on the last path
- `New/Determinant/AuxiliaryForms/SpanningForms` (591): Denominators and sizes on the last path, and the auxiliary forms

**Equal multiplicities and Hecke eigensystems**

- `New/Determinant/Multiplicities/HeckeEigensystems` (302): Spherical Hecke operators away from the level, and eigensystems
- `New/Determinant/Multiplicities/GoodFormMultiplicities` (127): Multiplicities of good forms
- `New/Determinant/Multiplicities/EqualMultiplicitiesCore` (202): Equality of Hecke multiplicities
- `New/Determinant/Multiplicities/EqualMultiplicities` (6): Equality of multiplicities
- `New/Determinant/Multiplicities/LiftHeckePolynomials` (32): Hecke polynomials of a single lift

### Lower bound: one lift

**One lift and Hecke values**

- `New/OneLift/PadicPlaces` (11): Transport of p-adic places
- `New/OneLift/PointForms` (160): Point forms
- `New/OneLift/FalseLifts` (237): False lifts and tested forms
- `New/OneLift/TestedForms` (6): Point forms, Hecke adjoints and false lifts on the definite space of a descent pair
- `New/OneLift/DeterminantProducts` (11): Stacked determinants
- `New/OneLift/LabelsAndIndexTypes` (9): Row indices from numbers
- `New/OneLift/Levels` (35): Twist levels for the exchange
- `New/OneLift/ExchangeDataCore` (284): Data for the comparison operator
- `New/OneLift/ExchangeData` (8): Data of the three exchanges: the carrier, the choices and the functions 𝖥_i

**The comparison operator**

- `New/OneLift/ComparisonOperator/RapidModKernel` (19): Rapid decay of the modified kernel
- `New/OneLift/ComparisonOperator/OneExchangeCore` (346): One exchange for the comparison operator
- `New/OneLift/ComparisonOperator/OneExchange` (6): One exchange, and class sums at the level of a row stabilizer
- `New/OneLift/ComparisonOperator/GluedLattices` (629): Gluing: residue rings, divided lattices, the congruence group and glued lattices
- `New/OneLift/ComparisonOperator/GluedForms` (372): Gluing: the descent of product forms and the denominators
- `New/OneLift/ComparisonOperator/DeterminantProducts` (121): Products of determinants and first-column coordinates under substitution
- `New/OneLift/ComparisonOperator/ThetaKernelEstimates` (694): Decay of Fock matrix coefficients, sparse theta sums and the isolation estimate
- `New/OneLift/ComparisonOperator/LineCoordinates` (496): The polynomial map ζ, the datum Ψ^add and the series Υ; norm, degree and denominator of ζ
- `New/OneLift/ComparisonOperator/Levels` (17): Level modulus bound for the first factors
- `New/OneLift/ComparisonOperator/FirstFactorsCore` (525): First factors in the comparison
- `New/OneLift/ComparisonOperator/FirstFactors` (7): The first factors: P_V along W_j and W^add, integrality and size
- `New/OneLift/ComparisonOperator/ExplicitMatching` (665): Explicit real data: the exchange identity for a definite space with determinant data
- `New/OneLift/ComparisonOperator/FirstExchange` (37): First exchange for the standard space
- `New/OneLift/ComparisonOperator/ThreeExchangesCore` (546): Three exchanges for the comparison operator
- `New/OneLift/ComparisonOperator/ThreeExchanges` (6): Three exchanges: the carrier, the third exchange and its left side as a theta series
- `New/OneLift/ComparisonOperator/ProductsSpan` (607): Products span
- `New/OneLift/ComparisonOperator/PeriodsOfFalseLifts` (525): The tower of descents and the periods of false lifts
- `New/OneLift/ComparisonOperator/GluingMaps` (711): The first factors and the gluing maps

**Periods of false lifts**

- `New/OneLift/FalseLifts/ChosenGLRep` (85): Chosen general-linear representatives
- `New/OneLift/FalseLifts/BottomOfTowerCore` (1034): Descent at the bottom of the tower
- `New/OneLift/FalseLifts/BottomOfTower` (5): The bottom of the tower: from the block datum to all data
- `New/OneLift/FalseLifts/HyperbolicPlaneStep` (374): Vanishing of theta descents from W to W plus hyperbolic planes

**Hecke L-values as squared norms, and their valuations**

- `New/OneLift/HeckeValues/CharacterLiftCore` (419): Pair lift of critical characters
- `New/OneLift/HeckeValues/CharacterLiftConjugation` (83): Conjugation of the pair lift
- `New/OneLift/HeckeValues/CharacterLift` (6): The lift of a character from U(1): kernel, descent and Galois conjugates
- `New/OneLift/HeckeValues/CharacterLiftNorm` (320): The lift of a character and its squared norm as a Hecke L-value
- `New/OneLift/HeckeValues/AlgebraicPartIntegrality` (194): The lift of a character: denominators, and one group ring element for all twists
- `New/OneLift/HeckeValues/AlgebraicPartSizeCore` (345): Jet estimates for the algebraic part
- `New/OneLift/HeckeValues/LiftHeights` (110): Height of the normalized pair lift
- `New/OneLift/HeckeValues/AlgebraicPartSize` (5): Archimedean bounds and heights of squared norms of rank-one theta lifts
- `New/OneLift/HeckeValues/CentralAction` (219): Central action on lifts from U(1) and a rank-one denominator bound
- `New/OneLift/HeckeValues/MonomialWeylCoefficients` (97): Integral Weyl coefficients of monomials
- `New/OneLift/HeckeValues/TwistedValueHeights` (846): Heights of ratios of twisted to untwisted Hecke values via rank-one theta lifts
- `New/OneLift/HeckeValues/PeriodAtOne` (175): The period of a determinant theta kernel (used in rank two for the L-value at z = 1)

**Heights from the comparison operator; ratios under twists**

- `New/OneLift/ComparisonHeights/LiftVolumeHeight` (559): The cost of one lift: a height bound for Z_j(1)/Z_j(ξ^j)
- `New/OneLift/TwistRatios/TwistRatio` (74): Ratios of critical L-values
- `New/OneLift/TwistRatios/AlgebraicPart` (153): Algebraic part of the pair lift
- `New/OneLift/TwistRatios/TwistedValueHeights` (17): Height of a twisted value
- `New/OneLift/TwistRatios/TwistedRatio` (6): The algebraic part as a Hecke L-value, and products of L-values of twists

### Lower bound: congruences

**Congruences and the choice of twists**

- `New/Congruences/FitTwistsExist` (347): All data have regular families of m-fold twists
- `New/Congruences/ClearingBound` (2): Clearing bounds for congruences

**Congruences and Galois representations**

- `New/Congruences/GaloisRepresentations/SelmerHypotheses` (415): Bad places, ℓ-adic avatars and hypotheses on conjugate self-dual representations
- `New/Congruences/GaloisRepresentations/AttachedRepresentations` (479): Lift settings and conjugate self-duality of attached Galois representations
- `New/Congruences/GaloisRepresentations/RowsAndColumnsFromLabels` (538): Main summands and conjugate self-dual representations from type polynomials
- `New/Congruences/GaloisRepresentations/BaseLevelOfLabel` (456): Base data whose forms contain those with given labels in a lift setting
- `New/Congruences/GaloisRepresentations/RowsFromEigensystems` (369): Main summand conditions on Hodge–Tate jumps and existence of main summands for Hecke eigensystems
- `New/Congruences/GaloisRepresentations/LocalLattices` (167): Tame classes from roots of unity and lattices read at a place above ℓ

**Congruences to first order**

- `New/Congruences/FirstOrder/RibetMethod` (482): Amitsur's formula and Ribet's method for matrices over an algebra
- `New/Congruences/FirstOrder/FittingBlock` (558): Modules of functions, Fitting ideals and trace ideals for Ribet's method
- `New/Congruences/FirstOrder/RibetMatrices` (630): Tied rows and the matrices of Ribet's method to first order
- `New/Congruences/FirstOrder/RibetLemma` (498): Ribet's method to first order over a discrete valuation ring
- `New/Congruences/FirstOrder/OnePrime` (595): Norms, logarithms and first-order deformations of the norm
- `New/Congruences/FirstOrder/EvenClasses` (121): Even classes and auxiliary places for Selmer cocycles
- `New/Congruences/FirstOrder/KummerMaps` (620): Kummer maps
- `New/Congruences/FirstOrder/TateTwistCocycles` (191): Cocycles of Tate twists: the even part and the triangle cost
- `New/Congruences/FirstOrder/TiedTraces` (548): Tied traces and the dictionary at one auxiliary place
- `New/Congruences/FirstOrder/TrianglePrimes` (482): Taylor–Wiles places in a triangle for the even classes, with prescribed Frobenii
- `New/Congruences/FirstOrder/AuxiliaryPrimeTie` (508): The family of operators at the auxiliary places
- `New/Congruences/FirstOrder/HeckeStrings` (338): Chains of roots for weak lifts, and Hecke-stable subspaces of forms
- `New/Congruences/FirstOrder/ClearingBound` (18): The local clearing bound for regular families of twists
- `New/Congruences/FirstOrder/TraceRelations` (709): Constants, trace relations, lattices and local defects for Ribet's method
- `New/Congruences/FirstOrder/RibetElement` (280): Ribet's element for conjugate self-dual representations
- `New/Congruences/FirstOrder/DenominatorBound` (1003): The bound for denominators

**Anticyclotomic twists with small Selmer groups**

- `New/Congruences/Selmer/AuxiliaryPrimes` (432): Auxiliary primes, anticyclotomic characters, slopes and ties
- `New/Congruences/Selmer/SelmerData` (415): Selmer data, tied Selmer groups and classes as functions
- `New/Congruences/Selmer/Count` (436): The dual of a tied Selmer group and the count
- `New/Congruences/Selmer/Mirror` (532): Reciprocity at conjugate primes
- `New/Congruences/Selmer/OneSystem` (384): The universal twist and one system of equations for all twists
- `New/Congruences/Selmer/Descent` (526): The descent
- `New/Congruences/Selmer/Untied` (381): The failure to be tied
- `New/Congruences/Selmer/StickelbergerSystems` (164): Stickelberger systems
- `New/Congruences/Selmer/StickelbergerLine` (417): Stickelberger systems on a line
- `New/Congruences/Selmer/Line` (456): Restriction to a line
- `New/Congruences/Selmer/RootsOfUnity` (488): Roots of unity `ζ` with polynomials hardly more divisible at `ζ - 1` than at given points
- `New/Congruences/Selmer/GeneralTheorem` (316): Twisting, general form
- `New/Congruences/Selmer/MainSummands` (247): Main summands are Selmer data
- `New/Congruences/Selmer/ClassSums` (322): L-values of a pair as integral measures, and avatars of tame characters
- `New/Congruences/Selmer/LValueSystems` (288): The Stickelberger systems of the L-values
- `New/Congruences/Selmer/AuxiliaryTwists` (21): Tame generators and auxiliary twists
- `New/Congruences/Selmer/TwistingTheorem` (294): The twisting theorem

**The local loss**

- `New/Congruences/LocalLoss/Basic` (406): Local loss above ℓ: main summand weights, b-places, crystalline relations and crystalline colength
- `New/Congruences/LocalLoss/CrystallineCocycles` (393): Crystalline cocycles and the defect of a crystalline lattice at a place above ℓ
- `New/Congruences/LocalLoss/CrystallineDefect` (454): The defect of the dual of a summand at a place above ℓ
- `New/Congruences/LocalLoss/TateDualBound` (173): A bound for non-crystalline cocycles modulo `ℓ ^ m` by the Tate dual lattice

**Lifting crystalline extension classes in large weight**

- `New/Congruences/Lifting/ExponentLattices` (727): Lattices with prescribed orders, depth steps and the depth lemma
- `New/Congruences/Lifting/HodgeExpansion` (532): Exponents of lattice elements in a Hodge basis and the length of one step on a line
- `New/Congruences/Lifting/CupProductBound` (862): Sides of a pairing, cokernel killers and the pairing lemma for cup products
- `New/Congruences/Lifting/SidePoints` (510): Jump windows, the gap condition and points of the sides of a Kummer chart
- `New/Congruences/Lifting/TameCharts` (460): Tame Kummer charts and the power of p that kills cokernels of Kisin modules
- `New/Congruences/Lifting/LongGap` (324): The long gap lemma for a side of a Kummer chart, by expansion in powers of E
- `New/Congruences/Lifting/SafeMoves` (527): Safe moves and the walk for pairings of sides of a Kummer chart
- `New/Congruences/Lifting/CutExponentBounds` (708): Exponent bounds by cuts for paired sides of a Kummer chart: sparse thick letters, two sizes
- `New/Congruences/Lifting/DeepPoints` (249): Deep points and scaled cup coboundaries for a gap below zero or nonpositive jumps
- `New/Congruences/Lifting/FewLowJumps` (713): Few low jumps: length lost to depth and a submodule cupping to zero
- `New/Congruences/Lifting/CupOrthogonalityBounds` (366): From sides to lattices: few low jumps, b-letters and tame types

**Auxiliary primes**

- `New/Congruences/Auxiliary/PrimeSets` (10): Sets of auxiliary primes

### Supplement

**Discrete series with a large gap**

- `New/Appendix/DiscreteSeries/SteepParameters` (48): Steep parameters and the setting of Laplace's method
- `New/Appendix/DiscreteSeries/Localization` (522): Localizing products of discrete series coefficients near the compact subgroups
- `New/Appendix/DiscreteSeries/MinorSecondOrder` (438): One minor of a product of three exponentials, to second order
- `New/Appendix/DiscreteSeries/Positions` (326): Positions of a smaller unitary group, and the two traces
- `New/Appendix/DiscreteSeries/StationaryPosition` (521): The stationary position
- `New/Appendix/DiscreteSeries/OneMinor` (443): One minor near the identity
- `New/Appendix/DiscreteSeries/GaussianShape` (287): The Gaussian shape of the coefficient
- `New/Appendix/DiscreteSeries/Periods` (367): Lower bounds for periods by Laplace's method
- `New/Appendix/DiscreteSeries/PositionGroup` (605): The group of a position

### The last file

- `New/Main` (34): From non-vanishing in Re s > 1/2 to zeros on the critical line

## Lib

- `Lib/Speed` (58): Speed settings
- `Lib/Base` (9): The adjoint of a matrix for the Hermitian dot product

### Adelic: Adeles, unitary groups and automorphic forms


**Adeles**: Adeles of number fields, characters and approximation

- `Lib/Adelic/Adeles/AdelicPairSplitCore` (18): Explicit pair splitting over valued fields and finite adeles
- `Lib/Adelic/Adeles/IdeleModulus` (347): The module of an idele, Haar measure scaling and the norm map on finite adeles
- `Lib/Adelic/Adeles/AdelicPairSplit` (39): Pair splitting in semilocal products and finite quotients
- `Lib/Adelic/Adeles/CMFields` (117): Criteria for CM fields
- `Lib/Adelic/Adeles/ComplexUnitarySigmaCompact` (9): Sigma-compactness of the complex unitary group

**AutomorphicForms**: Automorphic, cuspidal and algebraic forms

- `Lib/Adelic/AutomorphicForms/Basic` (287): Automorphic forms on adelic unitary groups, the Petersson product and rapid decay
- `Lib/Adelic/AutomorphicForms/RealConvolution` (370): Convolution over real points, cusp kernels, the Petersson product and Poincaré series
- `Lib/Adelic/AutomorphicForms/UnipotentRadical` (304): The mean along a unipotent radical vanishes; reduction in the radical
- `Lib/Adelic/AutomorphicForms/Cuspidality` (623): Cuspidality bounds, unipotent reduction, rapid decay and finite dimension of forms
- `Lib/Adelic/AutomorphicForms/SmoothAlgebraicForms` (297): Algebraic forms on definite unitary groups, their pairing and Harish-Chandra parameters
- `Lib/Adelic/AutomorphicForms/AutomorphicAsAlgebraic` (284): Automorphic forms on standard definite spaces as algebraic forms
- `Lib/Adelic/AutomorphicForms/HeckePolynomials` (18): Hecke polynomials of spherical functions on the adelic unitary group
- `Lib/Adelic/AutomorphicForms/HeckeEigenforms` (278): Algebraic modular forms: delta forms, unitary translation and spanning by Hecke eigenforms
- `Lib/Adelic/AutomorphicForms/BlockPeriods` (156): Periods of algebraic forms over a block subgroup as class sums via branching
- `Lib/Adelic/AutomorphicForms/LevelForms` (245): Algebraic modular forms with a level and character
- `Lib/Adelic/AutomorphicForms/PAdicGauge` (342): The p-adic gauge of algebraic forms, class sums, and integral forms of a level
- `Lib/Adelic/AutomorphicForms/OppositeSigns` (29): Automorphic forms and quotient integrals under opposite signs

**Hecke**: Hecke operators and class sums

- `Lib/Adelic/Hecke/Basic` (242): Level spaces, Hecke operators, stabilisers and class sums
- `Lib/Adelic/Hecke/ClassSums` (484): Class sums as integrals over Γ\G, orbit unfolding and means over compact subgroups
- `Lib/Adelic/Hecke/WeightsAndPolynomials` (59): Weights at infinite places and Hecke polynomials
- `Lib/Adelic/Hecke/SpanProducts` (17): Support of products in a group algebra
- `Lib/Adelic/Hecke/HeckePolynomialCoefficients` (23): Hecke polynomial coefficients and jumps of weights at complex embeddings
- `Lib/Adelic/Hecke/IntegralLatticeFunctions` (97): Hecke functions of the integral linear group
- `Lib/Adelic/Hecke/MatrixWeightsAndSubstitutions` (35): Operations on families of matrix polynomials

**QuotientMeasure**: Measures on quotients and unfolding

- `Lib/Adelic/QuotientMeasure/Basic` (520): Quotient measures via cutoffs: unfolding, covolume, unimodularity, periodic means
- `Lib/Adelic/QuotientMeasure/IwasawaUnfolding` (501): Unfolding over orbits and integration in Iwasawa coordinates
- `Lib/Adelic/QuotientMeasure/MovingTheQuotient` (60): Moving a quotient from one variable to another
- `Lib/Adelic/QuotientMeasure/UnfoldingInStages` (304): Pushing forward quotient measures, unfolding in stages and vanishing criteria
- `Lib/Adelic/QuotientMeasure/PeriodicFourier` (131): Fourier inversion on compact quotients

**Reduction**: Reduction theory for adelic unitary groups

- `Lib/Adelic/Reduction/FirstMinimumShortBases` (644): Transference, first minima and short bases of lattices of hermitian spaces
- `Lib/Adelic/Reduction/MinkowskiTheorems` (547): Adelic Minkowski theorems and counts of rational points in boxes
- `Lib/Adelic/Reduction/FiniteVolume` (497): Adelic reduction theory, Mahler's criterion and finite volume of the arithmetic quotient
- `Lib/Adelic/Reduction/DefiniteClassSums` (237): Mahler's criterion for hermitian spaces and class sums for definite spaces
- `Lib/Adelic/Reduction/LatticeCovolumes` (679): Lattice indices, primitive matrices, Jacobi's identity and covolumes of fundamental domains

**TraceFormula**: Trace formula for unitary groups of hermitian spaces

- `Lib/Adelic/TraceFormula/LineDeterminant` (245): Traces on the range of an idempotent from traces of a raising operator
- `Lib/Adelic/TraceFormula/LevelAlgebra` (62): The elements of a group algebra that keep a level
- `Lib/Adelic/TraceFormula/LineCount` (211): Lines and hyperplanes over a field
- `Lib/Adelic/TraceFormula/TestFunction` (152): Test functions and the two local conditions of the comparison of traces
- `Lib/Adelic/TraceFormula/CuspidalType` (180): An irreducible label in a tuple gives a cuspidal test function
- `Lib/Adelic/TraceFormula/FibreIntegral` (377): Integration over the fibres of a conjugation map
- `Lib/Adelic/TraceFormula/IsotropicStabiliser` (151): The stabiliser of an isotropic subspace
- `Lib/Adelic/TraceFormula/LineStabiliser` (551): The stabiliser of a line at a finite place
- `Lib/Adelic/TraceFormula/OffPlace` (83): Test functions with a deeper level at an auxiliary place
- `Lib/Adelic/TraceFormula/Stretch` (63): Rational points that pair short lattice vectors non-trivially
- `Lib/Adelic/TraceFormula/CoprimeFactors` (667): Coprime factors
- `Lib/Adelic/TraceFormula/LevelCut` (247): Passage to the stabiliser of a line at an auxiliary place
- `Lib/Adelic/TraceFormula/ChangingSigns` (282): Types of frames with a similitude, and the permutation of orbits that changes signs
- `Lib/Adelic/TraceFormula/KernelBound` (244): The sum of a majorant over the rational points
- `Lib/Adelic/TraceFormula/Convergence` (324): Convergence of the geometric side
- `Lib/Adelic/TraceFormula/ReduciblePolynomials` (162): The geometric side, polynomial by polynomial
- `Lib/Adelic/TraceFormula/OrbitalUnfolding` (432): Kernels of levels as forms, and unfolding of orbital integrals
- `Lib/Adelic/TraceFormula/TraceComparison` (499): Comparison of traces of operators on forms for different spaces and signs
- `Lib/Adelic/TraceFormula/CuspidalComparison` (69): Comparison of traces for a cuspidal test function

**Unitary**: Adelic unitary groups and hermitian spaces

- `Lib/Adelic/Unitary/Defs` (358): Adelic unitary groups over a CM field: levels, hermitian spaces, lattices and mass
- `Lib/Adelic/Unitary/StrongApproximation` (443): Standard character, self-duality, strong approximation and one-sided Poisson summation
- `Lib/Adelic/Unitary/GramMatrix` (74): The Gram matrix of a space is invertible and hermitian; group elements from isometries
- `Lib/Adelic/Unitary/GramAtPoint` (13): Gram matrices at adelic points
- `Lib/Adelic/Unitary/OrthoIntegral` (11): Integral orthonormality for standard forms
- `Lib/Adelic/Unitary/SphericalVectors` (11): Spherical vectors at finite places
- `Lib/Adelic/Unitary/StandardSpaces` (14): Standard adelic unitary spaces
- `Lib/Adelic/Unitary/GaloisAction` (10): Galois action on the finite adelic unitary group
- `Lib/Adelic/Unitary/IntegralPermutationMatrices` (8): Integral permutation matrices
- `Lib/Adelic/Unitary/Kronecker` (23): The action x ↦ hxg⁻¹ on matrices as a map of unitary groups
- `Lib/Adelic/Unitary/NegativeSignCounts` (13): Counts of negative signs
- `Lib/Adelic/Unitary/ResidueData` (22): Local reduction and residue data for finite adelic matrices
- `Lib/Adelic/Unitary/FiniteFrameGram` (12): The finite Gram matrix of an adelic frame

**Witt**: Witt's theorem, Eichler maps and Iwasawa decomposition


**FiniteAdeles**: Finite adeles, their norm and the additive character

- `Lib/Adelic/FiniteAdeles/AdditiveCharacter` (310): The additive character, Haar measures and the rational lattice in the adeles
- `Lib/Adelic/FiniteAdeles/Basic` (736): Finite adeles of number fields: topology, idempotents, functoriality and base change
- `Lib/Adelic/FiniteAdeles/IdeleMaps` (19): Maps of ideles and total positivity
- `Lib/Adelic/FiniteAdeles/LocalIdeleComponents` (18): Local components of ideles
- `Lib/Adelic/FiniteAdeles/Norm` (12): Algebra norm of finite adeles

**AdelicMatrixSpaces**: Matrix spaces over the adeles

- `Lib/Adelic/AdelicMatrixSpaces/MatrixConstructions` (97): Constructions on matrices and the diagonal adelic embedding

**HermitianIsometries**: Isometries of hermitian lattices: Iwasawa decomposition, Landherr and Witt theorems

- `Lib/Adelic/HermitianIsometries/IwasawaDecomposition` (467): Maximal compact subgroup, splittings of isotropic frames and the Iwasawa decomposition
- `Lib/Adelic/HermitianIsometries/Landherr` (493): Sums of two squares, Landherr's theorem and the Hasse principle for unitary cocycles
- `Lib/Adelic/HermitianIsometries/SmoothWitt` (122): Smooth families of isometries that carry an isotropic vector to its neighbours
- `Lib/Adelic/HermitianIsometries/WittTheorem` (695): Witt's theorem over fields and over Ô; quasi-reflections, Eichler maps, frames

**SemilocalAnalysis**: Semilocal fields and local factors

- `Lib/Adelic/SemilocalAnalysis/LocalFactors` (266): Idelic generators of ideals, semilocal fields and tame local characters
- `Lib/Adelic/SemilocalAnalysis/SemilocalProducts` (232): Products of completions at finite sets of places and approximation of adeles by elements of E

**UnitaryArithmetic**: Adelic unitary groups: rational points, congruence levels and weak approximation

- `Lib/Adelic/UnitaryArithmetic/BlockEmbeddings` (28): Block embeddings of adelic unitary groups
- `Lib/Adelic/UnitaryArithmetic/ComponentsAndBlockSums` (299): Components of unitary adelic points at places; sums and moves of hermitian spaces
- `Lib/Adelic/UnitaryArithmetic/CongruenceLevels` (347): Principal levels and levels defined by reductions in the finite adelic unitary group
- `Lib/Adelic/UnitaryArithmetic/OpenCongruenceLevels` (18): Openness of local congruence subgroups
- `Lib/Adelic/UnitaryArithmetic/RationalCoordinates` (34): Rational coordinates and adjoints of adelic matrices
- `Lib/Adelic/UnitaryArithmetic/RationalPoints` (145): Rational points and vectors of spaces under sums, moves and block embeddings
- `Lib/Adelic/UnitaryArithmetic/WeakApproximation` (249): Closed matrix embedding of adelic unitary groups, discrete rational points, weak approximation

### Analytic: Analytic number theory

- `Lib/Analytic/ZeroSymmetry` (49): Zeros of L(s, χ) and of L(1 − s, χ⁻¹)
- `Lib/Analytic/PolyaVinogradov` (148): Gauss sums of primitive characters and the Pólya–Vinogradov bound
- `Lib/Analytic/DirichletTheta` (375): Theta series of Dirichlet characters, Poisson summation, and `L(s, χ)` as a Mellin transform
- `Lib/Analytic/EntireLFunction` (125): Quadratic twists, polar functions and logarithmic derivatives of Dirichlet L-functions
- `Lib/Analytic/Landau` (181): Landau's lemma
- `Lib/Analytic/QuadraticTwist` (622): A prime `d` in a class whose quadratic twists have no zero in a box

**PrimeNumberTheorem**: The prime number theorem in progressions

- `Lib/Analytic/PrimeNumberTheorem/LFunctionGrowth` (295): Growth of Dirichlet L-functions near the line `re s = 1`
- `Lib/Analytic/PrimeNumberTheorem/Tauberian` (293): A Tauberian theorem with a power of the logarithm
- `Lib/Analytic/PrimeNumberTheorem/ZeroFreeRegion` (152): A zero-free region for Dirichlet L-functions
- `Lib/Analytic/PrimeNumberTheorem/Primes` (335): Primes congruent to `1` modulo `M ^ k` with logarithm in a prescribed window

### CM: Complex multiplication

- `Lib/CM/KroneckerLimit` (285): Kronecker's first limit formula
- `Lib/CM/ConjugateCurve` (559): Galois conjugates of CM curves: conjugate sections, isogenies and translates of θ
- `Lib/CM/FiniteLattices` (124): Finitely many CM lattices
- `Lib/CM/ChowlaSelberg` (539): Odd class number, ζ_K = ζ·L(s, χ), theta functions with CM and Chowla–Selberg

**FormalGroup**: The formal group of a CM curve

- `Lib/CM/FormalGroup/PrimeNotation` (248): Notation at a prime, and elements of prime-power norm at split primes
- `Lib/CM/FormalGroup/InseparableDegree` (260): The inseparable degree
- `Lib/CM/FormalGroup/FormalParameter` (290): The formal parameter

**Integrality**: Integrality of expansions of theta functions

- `Lib/CM/Integrality/Doubling` (220): Doubling formulas for θ and σ and the quartic forms of doubling
- `Lib/CM/Integrality/GoodReduction` (569): CM lattices as multiples of fractional ideals, and good reduction of CM curves
- `Lib/CM/Integrality/TorsionValues` (263): Integrality of values of sections at torsion points
- `Lib/CM/Integrality/IntegralParameter` (443): Integral series rings 𝔬[[T]], congruence parts of power series, a functional equation
- `Lib/CM/Integrality/IntegralSections` (475): The integrality principle in one variable
- `Lib/CM/Integrality/IsogenyIntegrality` (86): Isogenies and translates act integrally on expansions
- `Lib/CM/Integrality/SeriesGeneratorBounds` (52): Exponential and substitution bounds for integral series in a parameter
- `Lib/CM/Integrality/LogTheta` (447): The logarithm of the theta function of a CM lattice and the integral group law

**Sigma**: Sigma, theta and Weierstrass functions of lattices

- `Lib/CM/Sigma/Basic` (593): Sigma and Weierstrass functions, lattice invariants and lattices with complex multiplication
- `Lib/CM/Sigma/ThetaSections` (566): Theta functions of a CM elliptic curve: Weierstrass equation and spanning monomials

### ClassField: Class field theory and Galois cohomology

- `Lib/ClassField/Grunwald` (603): Grunwald's theorem in prime degree and CM steps with prescribed local behaviour

**Avatar**: ℓ-adic avatars of algebraic Hecke characters

- `Lib/ClassField/Avatar/HeckeBaseChange` (266): Base change of U(1) and Hecke characters, their L-functions and parallel twists
- `Lib/ClassField/Avatar/LocalGlobalCompatibility` (141): Local-global compatibility for the ℓ-adic avatar of an algebraic Hecke character

**GaloisCohomology**: Continuous Galois cohomology

- `Lib/ClassField/GaloisCohomology/ContinuousCocycles` (349): Continuous cohomology of discrete modules: cocycles, H², cyclic classes, local Artin map
- `Lib/ClassField/GaloisCohomology/ProfiniteCharacters` (289): ℚ/ℤ, characters of profinite groups, and extension of homomorphisms
- `Lib/ClassField/GaloisCohomology/ShapiroCorestriction` (234): Shapiro's lemma, corestriction and reduction of H² statements to steps of prime index
- `Lib/ClassField/GaloisCohomology/PadicRepresentations` (39): Representations over p-adic fields and restriction of scalars
- `Lib/ClassField/GaloisCohomology/CartanMap` (412): Higman's criterion, dévissage and multiplicative functions on finite modules (Cartan map)

**Global**: Global class field theory

- `Lib/ClassField/Global/ArtinMap` (199): The global Artin map: product of local symbols, continuity, splitting and norms
- `Lib/ClassField/Global/AlbertBrauerHasseNoether` (485): Real place symbols, the second inequality and Albert–Brauer–Hasse–Noether
- `Lib/ClassField/Global/ArtinReciprocity` (376): Artin's reciprocity law and the sign law
- `Lib/ClassField/Global/NormTheorems` (160): Surjectivity of the Artin map, Hasse's norm theorem and norm groups of cyclic extensions
- `Lib/ClassField/Global/CMConjugation` (22): Complex conjugation in the Galois group of a CM field
- `Lib/ClassField/Global/NormOneCharacters` (16): Galois characters from the norm-one torus
- `Lib/ClassField/Global/CMSplittingCharacters` (579): CM fields: complex conjugation, invariant ideles and splitting characters
- `Lib/ClassField/Global/Chebotarev` (66): Chebotarev: Frobenii at primes of degree one in every nonempty open set
- `Lib/ClassField/Global/ExistenceTheorem` (740): Kummer characters, power indices and the existence theorem for totally complex fields

**GreenbergWiles**: Greenberg–Wiles counting of Selmer groups

- `Lib/ClassField/GreenbergWiles/SelmerLevels` (427): Selmer cocycles, N-units, split places and the equivariant S-unit theorem
- `Lib/ClassField/GreenbergWiles/SplitPrimeReciprocity` (675): Trivialised cocycles and power residue relations at split primes
- `Lib/ClassField/GreenbergWiles/CocycleCounts` (541): Counts of trivialised Galois cocycles for projective modules and central scalars
- `Lib/ClassField/GreenbergWiles/SelmerRelations` (410): Relations at split primes and their number (Greenberg–Wiles)
- `Lib/ClassField/GreenbergWiles/Relations` (429): Relations at split primes
- `Lib/ClassField/GreenbergWiles/RelationsModL` (324): Relations modulo ℓ

**HeckeCharacter**: Hecke characters and characters of U(1)

- `Lib/ClassField/HeckeCharacter/Basic` (622): Characters of U(1) of a CM field: existence, weights and conjugates
- `Lib/ClassField/HeckeCharacter/AlgebraicValues` (271): Values of algebraic Hecke characters
- `Lib/ClassField/HeckeCharacter/SplitTameCharacters` (233): Splitting character on U(1), characters tamely ramified at split places, theta integrals
- `Lib/ClassField/HeckeCharacter/SplittingCharacters` (93): Splitting characters
- `Lib/ClassField/HeckeCharacter/TameModulus` (236): Characters on determinants, local values and characters tame for a modulus

**HeckeL**: Hecke L-functions

- `Lib/ClassField/HeckeL/EulerProduct` (422): Euler products over primes of a number field and densities at primes of degree one
- `Lib/ClassField/HeckeL/IdelicThetaSum` (305): Idelic theta sums over principal ideles as Riemann sums
- `Lib/ClassField/HeckeL/ContinuationAtOne` (665): Analyticity at 1 of L-functions of nontrivial Hecke characters

**Local**: Local class field theory: invariant map and Artin map

- `Lib/ClassField/Local/ArtinMap` (741): Local and global Artin maps, algebraic Hecke characters and tame inertia
- `Lib/ClassField/Local/AdelesAtPlaces` (44): Adelic projections and determinants at finite places
- `Lib/ClassField/Local/AdelicDeterminantComponents` (2): Components of adelic determinants

**LocalDuality**: Local Tate duality and finiteness of local cohomology

- `Lib/ClassField/LocalDuality/KummerFiniteness` (240): Index of l-th powers in a local field and finiteness of Kummer 1-cocycles
- `Lib/ClassField/LocalDuality/InvariantMap` (219): The local invariant Br(k) ≅ Q/Z and its behaviour under restriction and maps of local fields
- `Lib/ClassField/LocalDuality/DualityInequality` (253): The inequality of local Tate duality for orthogonal groups of cocycles
- `Lib/ClassField/LocalDuality/CrystallineDuality` (521): Classes of Galois lattices, pairings and local duality for crystalline cocycles

**Places**: Places, Galois groups, decomposition groups and ideles

- `Lib/ClassField/Places/ProfiniteGalois` (155): Profinite Galois groups: continuity, restriction maps and the Galois correspondence
- `Lib/ClassField/Places/DecompositionCyclotomic` (201): Decomposition and inertia groups, and cyclotomic characters at Frobenii and inertia
- `Lib/ClassField/Places/ValuationSubrings` (351): Valuation subrings over primes, primes from p-adic embeddings, and the efg formula
- `Lib/ClassField/Places/LocalFields` (581): Local fields: Frobenius, uniformisers, normalised valuation, extensions, unramified characters
- `Lib/ClassField/Places/DecompositionCompletion` (550): Decomposition groups of places above p as Galois groups of local fields in ℚ̄_p
- `Lib/ClassField/Places/Ideles` (255): Finite ideles, principal ideles and the class group; finite index of open subgroups
- `Lib/ClassField/Places/KummerCyclicClasses` (440): Cup products, Hilbert 90, Kummer cocycles and cyclic symbols in Galois cohomology
- `Lib/ClassField/Places/TameInertia` (317): Tame inertia, Frobenius on roots of unity over ℚ_p, the cyclotomic character, Weil pairs
- `Lib/ClassField/Places/CMExtensions` (47): CM types over a base field and splitting in imaginary quadratic subfields
- `Lib/ClassField/Places/PadicRootsOfUnity` (39): Powers of p in modules and p-power roots of unity
- `Lib/ClassField/Places/CMBaseChangeSteps` (19): Prime-degree CM base change with a norm character
- `Lib/ClassField/Places/FrobeniusFilters` (37): The filter of most Frobenius elements
- `Lib/ClassField/Places/LargeResidueField` (117): Coefficient rings with a large residue field
- `Lib/ClassField/Places/SUnitsAndClassNumber` (159): Principal ideal powers, S-units and a class number bound

**CyclicIndex**: Index formulas for cyclic actions

- `Lib/ClassField/CyclicIndex/TateIndexFormula` (313): Coker/ker indices and Tate's index formula for cyclic actions of prime order

**GaloisActions**: Vocabulary of Galois actions on places

- `Lib/ClassField/GaloisActions/GaloisDefs` (127): Vocabulary of Galois theory: places, decomposition, Frobenius elements and inertia

**SplittingCharacters**: Splitting characters of a CM field

- `Lib/ClassField/SplittingCharacters/Defs` (15): Splitting characters on the ideles of a CM field

**SelmerConditions**: Selmer modules and tame Selmer cocycles

- `Lib/ClassField/SelmerConditions/SelmerModules` (16): Selmer modules with unramified conditions and linear relations
- `Lib/ClassField/SelmerConditions/TameSelmerCocycles` (189): Selmer groups unramified outside a set and cocycles of tamely ramified actions

### Cohomology: Cohomology of schemes


**Etale**: Étale-type cohomology of functors of points

- `Lib/Cohomology/Etale/Basic` (502): Cohomology of functors as Ext: test rings, points, functoriality, coefficients
- `Lib/Cohomology/Etale/LongExactSequences` (340): Long exact sequences, four and five lemmas, and Ext with disjoint unions and products
- `Lib/Cohomology/Etale/BijectiveComparisons` (548): Criteria for comparison maps of Ext cohomology of functors of points to be bijective
- `Lib/Cohomology/Etale/DenseSubfunctors` (334): Dense subfunctors, Mayer–Vietoris and partitions along idempotents
- `Lib/Cohomology/Etale/FilteredLimits` (550): Continuity of cohomology along filtered limits, via test rings and relatively affine maps
- `Lib/Cohomology/Etale/FunctorTensor` (53): Tensor products of abelian-group-valued functors
- `Lib/Cohomology/Etale/RelativeChains` (302): Relative chains ℤ[V]/ℤ[U]: local isomorphisms, transfer, excision and gluing
- `Lib/Cohomology/Etale/EllAdicCohomology` (120): ℓ-adic cohomology with its Galois action; finiteness and bijectivity from coefficients mod ℓ
- `Lib/Cohomology/Etale/PadicTestAlgebras` (105): Elementary algebra for p-adic tests and Witt vectors
- `Lib/Cohomology/Etale/ChartedSchemes` (73): Charted schemes and bijective comparisons

**Hodge**: Hodge cohomology, symbols and the fixed point formula

- `Lib/Cohomology/Hodge/CupProduct` (367): Pointwise tensor product of functors, total Ext with Yoneda composition, external products
- `Lib/Cohomology/Hodge/Site` (237): Hodge cohomology on algebras with free modules; universal points of charts
- `Lib/Cohomology/Hodge/DepthVanishing` (219): Vanishing of Hodge cohomology with supports below the depth, and Zariski descent
- `Lib/Cohomology/Hodge/ExtSigns` (81): The sign rule for connecting classes in total Ext
- `Lib/Cohomology/Hodge/GrothendieckSymbol` (681): Grothendieck's symbol [dT/T], cut-out loci and Hodge classes of points
- `Lib/Cohomology/Hodge/LerayHirsch` (206): The Leray–Hirsch map as a map of δ-functors, and dévissage from representable functors
- `Lib/Cohomology/Hodge/Kunneth` (253): Künneth formula: Hodge classes on X × X are sums of external products
- `Lib/Cohomology/Hodge/DiagonalClass` (183): The Hodge class of the diagonal of a variety with an atlas, with its local description
- `Lib/Cohomology/Hodge/FixedPointFormula` (696): Reduced coincidences and the fixed point formula in Hodge cohomology

**PointClass**: Hodge–Tate images of classes of points

- `Lib/Cohomology/PointClass/NoetherNormalization` (531): Projective Noether normalisation and homogeneous coordinates of embedded points
- `Lib/Cohomology/PointClass/ProjectiveSpace` (411): Projective space as a functor, and injective pull-back along Noether normalisation
- `Lib/Cohomology/PointClass/ProjectiveNonvanishing` (643): The Hodge–Tate map does not kill point classes of the projective line and space
- `Lib/Cohomology/PointClass/LinearIndependence` (456): The Hodge–Tate map keeps classes of points on a projective variety linearly independent

**ProjectiveLine**: The projective line formula and Chern class of O(1)

- `Lib/Cohomology/ProjectiveLine/PerfectLine` (320): The perfect projective line glued from two perfect discs has the cohomology of a point
- `Lib/Cohomology/ProjectiveLine/TiltedLineFormula` (723): Leray–Hirsch bases and the projective line formula for the tilted theory
- `Lib/Cohomology/ProjectiveLine/ConstantLineFormula` (317): The projective line formula for locally constant ℤ/ℓ coefficients

**ProperBaseChange**: Proper base change for ℤ/ℓ-cohomology on test rings

- `Lib/Cohomology/ProperBaseChange/LineCharts` (461): Mayer–Vietoris for two charts of a line modulo an ideal
- `Lib/Cohomology/ProperBaseChange/PlaceSpace` (327): The space of places of residue fields and its properness over the base
- `Lib/Cohomology/ProperBaseChange/SubringSplitting` (343): Splitting absolutely integrally closed subrings with a Mayer–Vietoris sequence
- `Lib/Cohomology/ProperBaseChange/ProperFunctors` (650): Local-to-global principle, density criteria and proper functors for cohomology on test rings
- `Lib/Cohomology/ProperBaseChange/Theorem` (793): Proper base change over AIC valuation rings and its consequences for ℤ/ℓ-cohomology

**ChernClasses**: The first Chern class on the projective line

- `Lib/Cohomology/ChernClasses/ChernClass` (678): Tate module, Kummer sequence and the first Chern class of O(1) on the projective line
- `Lib/Cohomology/ChernClasses/LineComparison` (52): Naturality of the projective line formula

**SmoothBaseChange**: Smooth base change

- `Lib/Cohomology/SmoothBaseChange/Theorem` (190): Charted varieties, and smooth base change from a valuation ring to its fraction field

**TorsionCoefficients**: Cohomology theories with torsion coefficients

- `Lib/Cohomology/TorsionCoefficients/TorsionTheories` (586): Tensoring degree-two classes; cohomology theories with ℓ-torsion coefficients

**HodgeTateTrace**: The Woods Hole trace formula on Hodge classes

- `Lib/Cohomology/HodgeTateTrace/WoodsHole` (154): Woods Hole (half of Atiyah–Bott): maps killed under λ_h on Hodge classes are h-null

### Cyclotomic: Cyclotomic fields

- `Lib/Cyclotomic/Voronoi` (325): A small nonzero integer in all Stickelberger ideals via Voronoi's congruence
- `Lib/Cyclotomic/Stickelberger` (268): A weak form of Stickelberger's theorem for Gauss sums, and a family of Jacobi-type quotients

**Kolyvagin**: Kolyvagin cocycles, reciprocity laws and class bounds

- `Lib/Cyclotomic/Kolyvagin/DerivativeCocycles` (715): Kolyvagin's derivative cocycles from Gauss sums, for one set of primes
- `Lib/Cyclotomic/Kolyvagin/ReciprocityComponentBounds` (806): Reciprocity laws and Stickelberger and Kolyvagin bounds for odd-part cocycles
- `Lib/Cyclotomic/Kolyvagin/OddSha` (449): Detecting unramified cocycles and a uniform bound for a model of the odd part of Ш

### DiscreteSeries: Discrete series of U(p,q)

- `Lib/DiscreteSeries/CuspKernel` (267): Kernels kill bounded radical-invariant functions; dilations along isotropic subspaces

**Bessel**: Bessel models of the real unitary group

- `Lib/DiscreteSeries/Bessel/Basic` (400): The real unitary group G₁, unipotent coordinates and Bessel functions
- `Lib/DiscreteSeries/Bessel/SchurBound` (446): Traces and L² bounds for Bessel functions
- `Lib/DiscreteSeries/Bessel/UnipotentHaarMeasure` (638): Haar measures on the Bessel unipotent groups 𝖴⁰ ⊆ 𝖴 and σ-finiteness on G₁
- `Lib/DiscreteSeries/Bessel/FrameFibre` (201): Haar measure of G₁ and the fibre measure on frames

**Bruhat**: Floors and Bruhat decomposition of unitary groups

- `Lib/DiscreteSeries/Bruhat/FloorGroups` (632): Floor groups, Weyl elements and the Bessel subgroup of a split unitary group
- `Lib/DiscreteSeries/Bruhat/FloorMeasures` (710): Heisenberg elements, measures of the floors, hyperbolic bases and Plancherel at a place
- `Lib/DiscreteSeries/Bruhat/QuadricBlocks` (196): Solving the equation of a quadric in a block of coordinates
- `Lib/DiscreteSeries/Bruhat/BigCell` (327): The big cell: Bruhat decomposition of terms with non-zero leading minors, and its freeness
- `Lib/DiscreteSeries/Bruhat/FourierKernels` (384): Fourier kernels between solved measures

**Character**: Characters and orbital integrals of discrete series

- `Lib/DiscreteSeries/Character/WeylCharacterFormula` (652): Laurent polynomials on the torus and Weyl's character and dimension formulas
- `Lib/DiscreteSeries/Character/MultiplicityOrbitalIntegral` (592): K-type multiplicities of the discrete series and orbital integrals as Laurent polynomials
- `Lib/DiscreteSeries/Character/OpenOrbitIntegral` (411): Orbital integrals of discrete series coefficients and Weyl characters of U(n)
- `Lib/DiscreteSeries/Character/FormalDegree` (393): Harish-Chandra's formula for formal degrees and stable orbital integrals

**FlenstedJensen**: Flensted-Jensen's construction of discrete series

- `Lib/DiscreteSeries/FlenstedJensen/CasimirEigenfunction` (509): Flensted-Jensen's integral, analyticity of c_λ and its Casimir eigenvalue
- `Lib/DiscreteSeries/FlenstedJensen/PsiKTypes` (312): First properties of c_λ and its K-types
- `Lib/DiscreteSeries/FlenstedJensen/SquareIntegrability` (563): Decay, tail bounds and the L² model of the discrete series coefficient c_λ
- `Lib/DiscreteSeries/FlenstedJensen/KernelFixes` (423): The idempotent e_λ, the operator π(e_λ), and rigidity of highest vectors of type Λ

**Haar**: Haar measure on unitary groups

- `Lib/DiscreteSeries/Haar/CayleyChart` (506): Cayley chart and an explicit Haar measure on the unitary group U(J)
- `Lib/DiscreteSeries/Haar/GramCoordinates` (302): Coordinates for the Gram map
- `Lib/DiscreteSeries/Haar/GramPolar` (304): The polar formula for the Gram map on bases
- `Lib/DiscreteSeries/Haar/TotalMass` (330): Haar measure on U(J): U(n) has mass one, covering bounds for norm balls
- `Lib/DiscreteSeries/Haar/GramFibre` (263): The fibre measure of the Gram map

**Holomorphic**: Holomorphic discrete series and holomorphic forms

- `Lib/DiscreteSeries/Holomorphic/ModelFunction` (461): The holomorphic model function and discrete series coefficients in the holomorphic chamber
- `Lib/DiscreteSeries/Holomorphic/PeaksAwayFromCusp` (443): The peaks of a bounded holomorphic form lie away from the cusps

**Rigidity**: Rigidity of highest vectors in the discrete series

- `Lib/DiscreteSeries/Rigidity/HighestVectorsAndFiltration` (620): K-highest vectors, norm bounds, Casimir growth on the filtration, and analytic vectors

**Theta**: Local theta correspondence for unitary dual pairs

- `Lib/DiscreteSeries/Theta/BlockRule` (294): The block rule for corresponding parameters
- `Lib/DiscreteSeries/Theta/FockJointHarmonics` (448): Weights of matched pairs and uniqueness of joint harmonics in Fock space
- `Lib/DiscreteSeries/Theta/CasimirComparison` (291): The Casimir elements of an oscillator pair
- `Lib/DiscreteSeries/Theta/LocalCorrespondence` (513): Existence of joint harmonics, Howe's argument and the local theta correspondence

**ArchimedeanCells**: Coordinates and measures at the complex place

- `Lib/DiscreteSeries/ArchimedeanCells/ComplexPlace` (287): The place ℂ: polar coordinates, Cartan decomposition and the measure of the hyperboloid
- `Lib/DiscreteSeries/ArchimedeanCells/FloorFibre` (324): Measures of a floor below fibre measures, at the place ℂ
- `Lib/DiscreteSeries/ArchimedeanCells/SphereFibres` (99): The spheres of ℂ^κ as fibres of the standard form

**FlagIntegrals**: Integrals over unitary groups and flag varieties

- `Lib/DiscreteSeries/FlagIntegrals/FlagDensities` (542): Integrals of densities over unitary groups and over the flag variety of `K_ℂ`

**HarishChandra**: Harish-Chandra parameters

- `Lib/DiscreteSeries/HarishChandra/Parameters` (142): Harish-Chandra parameters, c_λ, deg_λ, e_λ and holomorphic discrete series

**OscillatorActions**: Oscillator actions on Fock space

- `Lib/DiscreteSeries/OscillatorActions/FockDualPair` (391): Fock space oscillator actions, joint harmonics and Fischer decomposition

**HighestWeightCoefficients**: Coefficients of highest vectors and their holomorphic extension

- `Lib/DiscreteSeries/HighestWeightCoefficients/HighestVectorExtension` (536): Exponentials in U(diag ε) and holomorphic extension of coefficients of highest vectors
- `Lib/DiscreteSeries/HighestWeightCoefficients/MaximalCompactMinors` (162): Maximal compact subgroup, block diagonal matrices and equivariance of minors

**UnitaryLieActions**: Lie algebra actions on unitary representations

- `Lib/DiscreteSeries/UnitaryLieActions/RepresentationsAndCasimirs` (240): gl_n-modules, unitary representations of U(J) and a Casimir bound on K-highest vectors
- `Lib/DiscreteSeries/UnitaryLieActions/RightDerivatives` (303): Right derivatives and bump convolution for smooth functions on U(p,q)

### GLn: Polynomial representations of GL(n)

- `Lib/GLn/Branching/NormBound` (517): Branching from GL(n+1) to GL(n) × GL(1): the branching vector and the norm bound
- `Lib/GLn/Branching/IntegralMap` (413): Branching from GL(n+1) to GL(n) × GL(1): integral equivariant branching maps
- `Lib/GLn/Dual` (787): Duality of integral GL(n) representations, mixed weights and the Cartan product

**SchurModule**: Schur modules and representations of GL(n)

- `Lib/GLn/SchurModule/Basic` (374): Schur modules: semi-invariants, minors, Fock pairing, Schur and Gram matrices
- `Lib/GLn/SchurModule/MinorBasis` (556): A basis of minor products for Borel semi-invariants over any ring, by induction on rows
- `Lib/GLn/SchurModule/SchurMatrix` (632): Schur matrices, the standard basis of ∇, its weights and the highest vector
- `Lib/GLn/SchurModule/TensorModel` (158): The Weyl module inside the tensors of its diagram
- `Lib/GLn/SchurModule/WeylKernel` (410): The Weyl kernel and its Gram matrix: the hook number bound, positivity, Schur's lemma
- `Lib/GLn/SchurModule/GramMatrix` (399): Fock pairing, Hermitian norm and Cartan products for the Gram matrix of the Weyl kernel
- `Lib/GLn/SchurModule/LeadingRows` (336): Fillings whose columns begin with the leading rows
- `Lib/GLn/SchurModule/SchurOrthogonality` (171): Algebraic representations of GL(n) on unitary groups: Schur orthogonality
- `Lib/GLn/SchurModule/Polarisation` (209): Irreducibility under U(n)^Φ, polarisation and averaging of determinant polynomials
- `Lib/GLn/SchurModule/WeightRepresentation` (14): The Schur weight representation of a rational unitary group
- `Lib/GLn/SchurModule/SchurNorm` (230): Norm bound for Schur matrices and basic facts on the weight representations

### GaloisRep: Galois representations

- `Lib/GaloisRep/Hilbert90/TameActions` (616): Hilbert 90 for GL_n and units under tame actions on Artinian, finite or profinite rings
- `Lib/GaloisRep/Hilbert90/UnitaryGroups` (363): Hilbert 90 for unitary groups over profinite rings and for finite ideles
- `Lib/GaloisRep/Pseudocharacter/SemisimpleRepresentations` (413): Semisimple representations: conjugacy, continuity, cancellation and stable lattices
- `Lib/GaloisRep/Pseudocharacter/Pseudorepresentations` (466): Spanning criteria, limits of traces and pseudorepresentations
- `Lib/GaloisRep/TaylorWiles` (565): Auxiliary places, base level, integral Hecke algebra and operators at the auxiliary places

**BaseChange**: Cyclic base change for definite unitary groups

- `Lib/GaloisRep/BaseChange/Defs` (50): Twisted norms, matching pairs and base change maps for unitary groups
- `Lib/GaloisRep/BaseChange/CommutingHeckeFamilies` (367): Steps E'/E of base change and commuting families of Hecke operators
- `Lib/GaloisRep/BaseChange/StepMatchingPairs` (434): Hecke-stable matching pairs for a step E'/E at split matched places
- `Lib/GaloisRep/BaseChange/GlobalRoot` (758): Idele Hasse principle, unitary roots and rationality of adelic roots up to coboundary
- `Lib/GaloisRep/BaseChange/CongruenceLevelMatching` (624): Matching unit pairs at congruence levels and at unramified places of a step
- `Lib/GaloisRep/BaseChange/TwistedTraceIdentity` (737): Twisted trace identity for a step E'/E of CM fields of prime degree
- `Lib/GaloisRep/BaseChange/PrimeDegreeTransfer` (658): Base change in prime degree for definite U(n): a weak base change eigenform
- `Lib/GaloisRep/BaseChange/ShintaniLift` (289): Base change at an inert place carries a label to its Shintani lift
- `Lib/GaloisRep/BaseChange/OddRank` (336): Attached Galois representations in odd rank and their descent along weak base change

**LocalGlobal**: Local-global compatibility at split places

- `Lib/GaloisRep/LocalGlobal/LocalFormTypes` (232): Local GL_N(E_w)-action on forms, parahoric types and labels at a split place
- `Lib/GaloisRep/LocalGlobal/IwahoriEigenforms` (559): Hilbert 90 for the pro-p Iwahori group and base change of Iwahori eigenforms
- `Lib/GaloisRep/LocalGlobal/IwahoriCompatibility` (493): Local-global compatibility at split places for Iwahori eigencharacters and parahoric types
- `Lib/GaloisRep/LocalGlobal/LabelCompatibility` (333): Tame exponents of inertia and local-global compatibility for labelled forms

**Main**: Galois representations for definite unitary eigenforms

- `Lib/GaloisRep/Main/SelmerModules` (115): Selmer modules, Tate twists, components of cocycles and places above a prime
- `Lib/GaloisRep/Main/DivisibleSelmerModules` (92): Selmer modules with divisible coefficients
- `Lib/GaloisRep/Main/Defs` (97): Weights, Hecke polynomials, eigenforms and the filter of most Frobenii
- `Lib/GaloisRep/Main/LocalConditions` (281): Local conditions on ℓ-adic Galois representations and their passage to retracts
- `Lib/GaloisRep/Main/TraceLimit` (608): Hodge–Tate jumps with bounded denominators and local conditions at limits of traces
- `Lib/GaloisRep/Main/GoodReductionCriterion` (25): Good reduction and inertia for p-adic representations
- `Lib/GaloisRep/Main/CuspidalTypes` (414): Cuspidal types, multiplicity-free sums and the Hodge–Tate cocharacter
- `Lib/GaloisRep/Main/AttachedRepresentations` (228): Attached Galois representations: traces, characteristic polynomials and rank one
- `Lib/GaloisRep/Main/KillingPolynomials` (319): Free cocharacter weights force rank n and identify killing polynomials
- `Lib/GaloisRep/Main/SeedRepresentation` (638): Seed representations: odd rank, a cuspidal type and free jumps
- `Lib/GaloisRep/Main/WeightCongruence` (480): ℓ-adic models of algebraic forms and congruences that change the weight
- `Lib/GaloisRep/Main/SplitCase` (481): Attached Galois representations in odd rank: the split case
- `Lib/GaloisRep/Main/ThetaLift` (326): Theta lift of an algebraic form to a larger definite unitary group and its Hecke polynomials
- `Lib/GaloisRep/Main/AllRanks` (480): Isotypic spaces of eigenforms and attached Galois representations in every positive rank

**QuadraticDescent**: Quadratic steps with prescribed splitting

- `Lib/GaloisRep/QuadraticDescent/QuadraticStep` (347): Split places over ℚ(√−d) and quadratic steps with prescribed splitting

### General: General lemmas

- `Lib/General/Combinatorics` (259): The q-binomial theorem, fibre sums, and Schur polynomials in the coefficients
- `Lib/General/Topology` (211): Open subgroups, a tube lemma, and procyclic images of ℓ-adic characters
- `Lib/General/FullRankLattices` (8): Full-rank lattices in complex vector spaces

**Algebra**: Commutative algebra, cohomology and p-adic algebra

- `Lib/General/Algebra/AbsIntegrallyClosed` (131): Absolutely integrally closed rings and their stability properties; Frobenius powers
- `Lib/General/Algebra/AdicCompletion` (458): Adic completeness: p-adic tools, extension by continuity, topological bases
- `Lib/General/Algebra/SeriesCongruences` (266): Power series with prime power exponents, congruences and convergent sums
- `Lib/General/Algebra/FunctorConstructions` (64): Constructions on set-valued and abelian-group-valued functors
- `Lib/General/Algebra/AbsIntegrallyClosedLocalInstances` (24): Absolutely integrally closed local rings from an algebraically closed field
- `Lib/General/Algebra/MultivariatePolynomials` (327): Multivariate polynomials: cost of vanishing, homogenization, Nullstellensatz, Hensel
- `Lib/General/Algebra/ResidueSums` (60): Sums of residues at simple real poles
- `Lib/General/Algebra/PolynomialOperators` (22): Polynomial pairings, substitutions and indexed matrix sizes
- `Lib/General/Algebra/FockPolynomialOperations` (41): The Fock pairing and changes of coefficients
- `Lib/General/Algebra/IntegralPowerSeries` (188): Integral power series over ℂ_p: jets, the chain rule and the exponential
- `Lib/General/Algebra/FittingIdealsAndLengths` (589): Relations, relative lengths and Fitting ideals for Selmer group estimates
- `Lib/General/Algebra/BlockFittingBound` (152): A matrix of relations with small block determinant valuation
- `Lib/General/Algebra/SeriesBounds` (346): Integrality of exponentials, logarithms and roots of power series
- `Lib/General/Algebra/SharpMinors` (213): Maximal minors and lengths
- `Lib/General/Algebra/AbelianFunctorOperations` (46): Pointwise constructions and exactness for abelian-group-valued functors
- `Lib/General/Algebra/CommutativeAlgebraFunctors` (15): Underlying modules and scalar extension of commutative algebra functors
- `Lib/General/Algebra/DerivedCompleteness` (20): Derived completeness of modules: adic completion, approximation and products
- `Lib/General/Algebra/PositiveDegreeDescent` (62): Polynomial relations from all positive degrees
- `Lib/General/Algebra/PreValuationTestRings` (22): Test rings from prevaluation rings
- `Lib/General/Algebra/RepresentablePointFunctors` (36): Representable functors and points over a ring
- `Lib/General/Algebra/ValuationSubringCoercion` (9): Valuations associated to valuation subrings

**Analysis**: Real and complex analysis

- `Lib/General/Analysis/FiniteFourier` (181): Orthogonality, Fourier inversion and matrix Gauss sums over a finite ring
- `Lib/General/Analysis/FourierTransforms` (81): Decay of Fourier transforms by integration by parts
- `Lib/General/Analysis/HolomorphicIntegrals` (461): Strong operator integrals, analyticity of parameter integrals, and Hua's integral bound
- `Lib/General/Analysis/PackingAndSobolev` (175): Packing bounds for separated points and Sobolev trace inequalities
- `Lib/General/Analysis/MeanValueAndTaylor` (157): Circle means, Taylor series at zero, a power bound, and smooth matrix operations
- `Lib/General/Analysis/RealComplexForms` (6): Continuous real-complex forms

**Geometry**: Schemes through points, line bundles and charts

- `Lib/General/Geometry/LineBundles` (647): Line bundles on schemes via ring-valued points: descent and the Picard group
- `Lib/General/Geometry/ProjectiveSpace` (538): Projective space, linear systems and projective embeddings, with Segre and Veronese
- `Lib/General/Geometry/DenseComplexPoints` (282): Dense families of complex points: reduced closures, separation of maps, and arcs
- `Lib/General/Geometry/SchemesOver` (50): Group objects and affine schemes over a base
- `Lib/General/Geometry/AdditiveSchemes` (34): Additive structures on schemes over a base
- `Lib/General/Geometry/GeometricPoints` (290): Geometric points, specialisation, separating products and integral abelian varieties
- `Lib/General/Geometry/AlgebraPoints` (30): Points of schemes over commutative algebras
- `Lib/General/Geometry/EtaleCharts` (568): Functors of points on algebras: open subfunctors, étale charts and atlases
- `Lib/General/Geometry/ProperFunctors` (30): Proper functors of points
- `Lib/General/Geometry/PointsOfProperSchemes` (348): Functors of points of proper schemes: closed loci, atlases and descent of relations
- `Lib/General/Geometry/SerreTheorem` (88): Absolute Frobenius, Serre's theorem on sections of powers, and projective embeddings
- `Lib/General/Geometry/GaloisCovers` (487): Complex points over countable rings, Zariski generic members and Galois coverings
- `Lib/General/Geometry/SmoothnessCriterion` (340): Smoothness near an arc from an immersive generic family and a bound on the tangent space
- `Lib/General/Geometry/HolomorphicJets` (130): First-order jets of families of complex points

**Groups**: Matrix groups, characters and group algebras

- `Lib/General/Groups/CongruenceSubgroups` (309): Integral, congruence and unitary matrix groups over a ring, with their topology
- `Lib/General/Groups/IndexOfProduct` (11): The index of a product of subgroups is the product of the indices
- `Lib/General/Groups/BesselGroups` (140): Block triangular groups, unipotent Bessel groups, Levi and parahoric subgroups
- `Lib/General/Groups/CharacterTheory` (486): Characters of finite groups: averages, virtual characters and central projections
- `Lib/General/Groups/TwistedNorm` (42): Twisted norms in monoids and groups

**LinearAlgebra**: Linear algebra and matrix analysis

- `Lib/General/LinearAlgebra/TensorChains` (199): Chains of linear maps, tensor products of their data, and separation by forms
- `Lib/General/LinearAlgebra/Eigenvalues` (537): Eigenvalues: traces of powers, common eigenvectors, Amitsur's theorem, Sylvester's law
- `Lib/General/LinearAlgebra/HermitianMatrices` (306): Determinants of positive semidefinite matrices, principal minors and hermitian involutions
- `Lib/General/LinearAlgebra/IntegralLattices` (443): Integral matrices over subrings: Smith normal form, Gelfand's condition and lattices
- `Lib/General/LinearAlgebra/MatricesNearIdentity` (264): Matrices near the identity: Jacobi's formula and norm estimates
- `Lib/General/LinearAlgebra/MatrixPolynomials` (128): Minors, polynomials of matrices and twisted norms
- `Lib/General/LinearAlgebra/IdempotentRadical` (125): The unipotent radical attached to an idempotent matrix
- `Lib/General/LinearAlgebra/HermiteForm` (141): Hermite forms over valuation pairs and integral matrices over valued fields
- `Lib/General/LinearAlgebra/MatrixNormBounds` (71): Auerbach's lemma and ultrametric matrix bounds
- `Lib/General/LinearAlgebra/PartnerAlgebra` (217): Rows and columns of integral matrices, primitive matrices and the law of partners
- `Lib/General/LinearAlgebra/ComplexUnitaryMatrices` (37): Complex unitary matrices and their topology
- `Lib/General/LinearAlgebra/PolarDecomposition` (145): Gram–Schmidt, tight frames, polar decomposition in U(p,q), forms representing one
- `Lib/General/LinearAlgebra/BlockEmbeddings` (315): Extending columns, block matrices and block embeddings
- `Lib/General/LinearAlgebra/ValuationPairBasics` (21): Valuation pairs and valuation subrings
- `Lib/General/LinearAlgebra/PairSplit` (96): Pair splitting with explicit coefficients
- `Lib/General/LinearAlgebra/RowElimination` (96): Elementary row operations and an ordered column sweep
- `Lib/General/LinearAlgebra/HermiteAlgorithm` (228): Ordered Hermite reduction with explicit row operations
- `Lib/General/LinearAlgebra/NormalFormExamples` (34): Executable examples of ordered elimination over finite rings
- `Lib/General/LinearAlgebra/SmithAlgorithm` (321): Smith diagonalization with explicit pivot coefficients
- `Lib/General/LinearAlgebra/ComplexUnitaryMetric` (9): The metric on complex unitary groups

**Measure**: Measure theory, Haar measures and integration

- `Lib/General/Measure/FibreMeasure` (140): Measures below a fibre measure
- `Lib/General/Measure/IdempotentKernel` (123): Fubini and convolution lemmas; idempotent kernels
- `Lib/General/Measure/HaarNormalisation` (155): Uniqueness of Haar measure, integrals over subgroups and Gaussian normalisation of volumes
- `Lib/General/Measure/IntegralOperators` (303): Product measures, layer cake bounds, cocompact subgroups and L² bounds of integral operators
- `Lib/General/Measure/HaarModulus` (316): Pushforward of Haar measures, the modulus of GL_n and the generalised index
- `Lib/General/Measure/QuadricDisintegration` (412): Measures on hermitian quadrics: existence and uniqueness of disintegrations

**NumberTheory**: Number fields, local fields, adeles and lattices

- `Lib/General/NumberTheory/NumberFieldEmbeddings` (60): Infinite-place embeddings and elementary instances for number fields
- `Lib/General/NumberTheory/CMRootsOfUnity` (63): Roots of unity in CM fields
- `Lib/General/NumberTheory/FinitePlaces` (33): Finite places of number fields
- `Lib/General/NumberTheory/FrobeniusOrbits` (156): Frobenius orbits of roots over finite fields and residue fields at self-conjugate places
- `Lib/General/NumberTheory/EmbeddingsAndDifferent` (169): Embeddings, differents and the maximal real subfield of a CM field
- `Lib/General/NumberTheory/ImaginaryQuadraticField` (404): The imaginary quadratic field ℚ(√−d): characters, Frobenius and splitting of primes
- `Lib/General/NumberTheory/CoefficientRings` (121): Coefficient rings of ℓ-adic lattices, and length versus cardinality of modules
- `Lib/General/NumberTheory/PadicAlgebraicClosure` (36): The algebraic closure of the p-adic field and its valuation
- `Lib/General/NumberTheory/CountableEmbeddings` (53): Extensions of embeddings of countable rings
- `Lib/General/NumberTheory/IntegralElementsNorm` (14): Norm bounds for integral elements in ultrametric fields
- `Lib/General/NumberTheory/PadicLimitsValuation` (203): Algebraicity from ℓ-adic bounds, roots of unity as limits, and the ℓ-adic valuation
- `Lib/General/NumberTheory/PrimePowerRootNorms` (22): Norms of prime-power roots of unity in ultrametric fields
- `Lib/General/NumberTheory/GaussValuation` (461): The Gauss valuation of a polynomial over the ring of integers of ℚ̄_ℓ
- `Lib/General/NumberTheory/CoefficientInclusion` (55): Coefficient rings inside the ring of all integral elements
- `Lib/General/NumberTheory/FiniteFieldCharacters` (18): Characters of finite fields and their algebraic closures
- `Lib/General/NumberTheory/PadicGaloisIsometry` (17): Valuations and Galois isometries on the p-adic algebraic closure
- `Lib/General/NumberTheory/PrimePowerArithmetic` (8): Elementary arithmetic of powers of a fixed prime

**ComplexGaussians**: Matrix norm estimates and the complex Gaussian integral

- `Lib/General/ComplexGaussians/GaussianIntegral` (155): Matrix norm estimates, the Ostrowski–Taussky inequality, and the complex Gaussian integral

**MatrixMinors**: Gram determinants and products of minors

- `Lib/General/MatrixMinors/GramDeterminant` (80): Gram determinants
- `Lib/General/MatrixMinors/MinorProducts` (298): Products of principal minors, Fischer's inequality and the Cauchy–Binet formula

### LocalGL: GL(n) over finite and local fields

- `Lib/LocalGL/SphericalChainLemma` (449): Chains of roots of the Hecke polynomial of a spherical vector

**Green**: Green's characters of general linear groups over finite fields

- `Lib/LocalGL/Green/HallAlgebra` (664): Hall algebra of class functions: induction product, Mackey formula, Frobenius reciprocity
- `Lib/LocalGL/Green/CuspidalFunctions` (475): Cuspidal class functions on GL_n over a finite field: μ, supports, values, inner products
- `Lib/LocalGL/Green/TauFunctions` (472): Green's characters of GL_n over a finite field: θ_x, τ_P, labels and their degrees

**Iwahori**: Iwahori subgroups, Hecke operators and exponents

- `Lib/LocalGL/Iwahori/ParahoricStructure` (490): Parahoric and pro-p Iwahori subgroups of GL_n over a local field and U_t operators
- `Lib/LocalGL/Iwahori/QuadraticRelation` (296): Quadratic relation and injectivity of U_t at pro-p Iwahori level
- `Lib/LocalGL/Iwahori/HeckeDegrees` (437): Iwahori degrees, partial Hecke sums and Satake's formula
- `Lib/LocalGL/Iwahori/SortedExponents` (605): Sorted exponents at pro-p Iwahori level
- `Lib/LocalGL/Iwahori/SphericalExponents` (399): Exponents that survive on spherical vectors, and a Hecke operator on parahoric eigenvectors

**Shintani**: Shintani descent and lifting over finite fields

- `Lib/LocalGL/Shintani/CosetRootChoice` (353): Root choices in a coset, induction, and extension of invariant characters
- `Lib/LocalGL/Shintani/CosetDescent` (527): Descent of class functions along a coset and lifts from GL_n(k') ⋊ Gal(k'/k)
- `Lib/LocalGL/Shintani/LabelCharacters` (396): Label characters Ξ_c: orthonormality, central idempotents and twisting by χ∘det
- `Lib/LocalGL/Shintani/LiftingGreenCharacters` (502): Shintani lifting of Green's characters along extensions of prime degree

### PadicComparison: p-adic comparison theorems

- `Lib/PadicComparison/Completion` (301): Derived completeness, adic approximation of comparisons and completed base change
- `Lib/PadicComparison/ToricTower` (510): Wang sequence on C × Bℕ, lines, and root systems of units via periodic sequences

**Crystalline**: The crystalline comparison theorem

- `Lib/PadicComparison/Crystalline/DividedPowerEnvelope` (387): Divided power envelopes, lifts modulo divided powers, and one divided power variable
- `Lib/PadicComparison/Crystalline/ComparisonMap` (796): Crystalline comparison: bijectivity on étale charts and spanning of period cohomology
- `Lib/PadicComparison/Crystalline/CrystallineFrobenius` (542): Crystallinity of p-adic cohomology of charted proper schemes and Frobenius congruences

**Descent**: p-adic tests and almost v-descent

- `Lib/PadicComparison/Descent/TestCategory` (286): Divided power ideal, p-adic test rings, tilt, Witt vectors and reduction modulo p
- `Lib/PadicComparison/Descent/CohomologyBaseChange` (159): Flat base change in functor cohomology, and the base change adjunction for algebras
- `Lib/PadicComparison/Descent/TestCovers` (364): p-adic tests: tilts, Fontaine's map, covers by tests and flat base change
- `Lib/PadicComparison/Descent/PerfectAlgebras` (353): Perfect algebras, étale algebras over perfect rings, and constant Laurent polynomials
- `Lib/PadicComparison/Descent/AlmostDescent` (596): Almost coefficients, v-descent for perfect algebras and acyclicity of tilt points

**Duality**: Duality and good pairs for compared theories

- `Lib/PadicComparison/Duality/LineIntegration` (573): Integration over ℙ¹, compared cohomology theories, and moving kernel classes in (ℙ¹)^d
- `Lib/PadicComparison/Duality/GoodPairs` (481): Good pairs: excision, Thom retraction and Alexander duality for principal opens

**HodgeTate**: The Hodge–Tate map and Hodge–Tate weights

- `Lib/PadicComparison/HodgeTate/ExtCocycles` (85): Ext¹ classes of cocycles of functors, and contraction on exterior algebras
- `Lib/PadicComparison/HodgeTate/Map` (508): The Hodge–Tate maps λ_h on pairs (S, M): construction, properties and restriction
- `Lib/PadicComparison/HodgeTate/GaloisWeight` (147): Galois twists and the weight of the Hodge–Tate map
- `Lib/PadicComparison/HodgeTate/PeriodMap` (222): The period map for ℓ-adic cohomology on p-adic tests, and Hodge–Tate weights

**Primitive**: The primitive comparison theorem

- `Lib/PadicComparison/Primitive/GenericFibre` (284): The ring R[1/p] of a p-adic test and the square-zero extension W(R♭)[1/p]/(ker θ)²
- `Lib/PadicComparison/Primitive/PeriodCoefficients` (410): Tilts and period coefficients of p-adic tests: products, comparisons, theories
- `Lib/PadicComparison/Primitive/Periods` (202): The primitive comparison with period coefficients
- `Lib/PadicComparison/Primitive/ComparisonTheorem` (254): The primitive comparison theorem and finiteness of p-adic cohomology

### PadicHodge: p-adic Hodge theory

- `Lib/PadicHodge/BlochKato` (552): Bloch–Kato crystalline cocycles: reduction modulo p^m, rank and vanishing
- `Lib/PadicHodge/Characters` (566): Local conditions for p-adic twists and characters

**Crystalline**: Crystalline representations and Hodge–Tate jumps

- `Lib/PadicHodge/Crystalline/Basic` (306): Crystalline and potentially crystalline representations and admissibility
- `Lib/PadicHodge/Crystalline/TateSen` (377): Tate's vanishing theorem, Hodge–Tate elimination and the filtration of B_dR
- `Lib/PadicHodge/Crystalline/HodgeTateForms` (105): Semilinear forms of given weight: independence, finiteness, and jumps read off a basis
- `Lib/PadicHodge/Crystalline/HodgeTateJumps` (555): Hodge frames and Hodge–Tate jumps under operations on representations

**Kisin**: Charts, period matrices and Kisin modules

- `Lib/PadicHodge/Kisin/PeriodMatrixBasis` (706): Period matrices over a chart: lattice bases and existence for crystalline lattices
- `Lib/PadicHodge/Kisin/KummerChartDeRham` (293): Kummer charts: the different, the primes φ^a E of A_inf and their images in B_dR
- `Lib/PadicHodge/Kisin/PeriodMatrixFrame` (337): The frame theorem for a period matrix, with Frobenius and Galois action on the frame
- `Lib/PadicHodge/Kisin/ArtinSchreierSequence` (288): W(𝔪^♭), the diagonal tensor module W(C^♭) ⊗ T and the Artin–Schreier sequence
- `Lib/PadicHodge/Kisin/Modules` (381): Kisin modules of Kummer charts: lattices with jump sets, letter projectors, invariant forms
- `Lib/PadicHodge/Kisin/RadiusLemma` (371): The radius lemma: after Frobenius a frame is a constant basis times a unit over A
- `Lib/PadicHodge/Kisin/FrameTheorem` (681): The frame theorem for Kisin modules and stability under normalising Galois elements

**Limit**: Limits of crystalline and Galois representations

- `Lib/PadicHodge/Limit/CrystallineLimit` (456): Uniform period bounds and limits of crystalline lattices with bounded jumps

**PeriodRings**: Fontaine's period rings A_inf, A, B and B_dR

- `Lib/PadicHodge/PeriodRings/AxTheorem` (282): Tilting, Fontaine's θ, the ring O_C and Ax's theorem on Galois invariants in ℂ_p
- `Lib/PadicHodge/PeriodRings/Ainf` (600): The ring A_inf, the elements ε, μ, τ, ξ, the kernel of θ and adic completeness
- `Lib/PadicHodge/PeriodRings/CrystallineRings` (689): The period rings A, B⁺, B and B_dR⁺: θ, Frobenius, domains and contraction
- `Lib/PadicHodge/PeriodRings/DeRhamPeriods` (241): The cyclotomic action on μ, the period t, and the de Rham field B_dR

**HeckeAvatars**: p-adic avatars of Hecke characters

- `Lib/PadicHodge/HeckeAvatars/Characters` (90): p-adic avatars of algebraic Hecke characters

**PeriodRatios**: Ratios of periods

- `Lib/PadicHodge/PeriodRatios/FixedRatios` (260): Bounded poles, φ-fixed elements of B_max, and ratios of periods fixed near 1

**CrystallineRegularity**: Regularity of period rings and crystalline descent

- `Lib/PadicHodge/CrystallineRegularity/Regularity` (472): Regularity of B_max, closure of admissibility, and crystalline descent from inertia

**KummerCharts**: Kummer charts and their existence

- `Lib/PadicHodge/KummerCharts/Bicommutant` (362): The ring S_B of a chart and extension of S-linear maps of A_inf to B^+
- `Lib/PadicHodge/KummerCharts/Charts` (541): Power series charts Λ⟦z⟧ in A_inf: Weierstrass division and fixed elements
- `Lib/PadicHodge/KummerCharts/KummerChartExistence` (292): Witt coefficients, the Frobenius group action and existence of Kummer charts

### Shimura: Moduli of abelian varieties

- `Lib/Shimura/ComplexTheta/AppellHumbertData` (446): Theta functions on complex tori: Appell–Humbert data and factors of automorphy
- `Lib/Shimura/ComplexTheta/DimensionFormula` (512): Theta functions on complex tori: dimension formula, base points, multipliers

**AbelianScheme**: Abelian schemes over a base and their isogenies

- `Lib/Shimura/AbelianScheme/Basic` (229): Abelian schemes: base change, finite kernels and constant functions
- `Lib/Shimura/AbelianScheme/Pairings` (240): Pairings of line bundle classes on abelian schemes and their fpqc descent
- `Lib/Shimura/AbelianScheme/IsogenyFlatness` (190): Isogenies: factorisation of homomorphisms, finiteness and flatness
- `Lib/Shimura/AbelianScheme/TangentCoordinates` (339): Étale coordinates at zero, infinitesimal points and unramified torsion
- `Lib/Shimura/AbelianScheme/ThetaGroup` (305): Lifts of morphisms to sections of line bundles, and theta structures on abelian schemes

**CongruenceRelation**: The congruence relation at split places

- `Lib/Shimura/CongruenceRelation/EichlerShimura` (124): The congruence relation and the trivial action of inertia on ℓ-adic cohomology

**Deformation**: First-order deformations and the tangent space bound

- `Lib/Shimura/Deformation/TangentCount` (370): Counting w-torsion points bounds a space of natural semilinear functions by n − 1
- `Lib/Shimura/Deformation/TangentBound` (574): Drinfeld lifting over k[ε] and a bound on the tangent space of the moduli scheme

**GoodReduction**: Good reduction of theta tori

- `Lib/Shimura/GoodReduction/GaussSums` (267): Hermitian tori with multiplications, Gauss sums and unfolding of the Poincaré kernel
- `Lib/Shimura/GoodReduction/MultiplicativeNorm` (696): Good reduction of theta tori from shift bounds on kernels of multiplications

**HeckeTower**: Hecke operators on a tower of Kuga–Sato varieties

- `Lib/Shimura/HeckeTower/HeckeData` (563): Hecke elements in group rings, marked triples, local terms and neat levels
- `Lib/Shimura/HeckeTower/Model` (564): Properties of a Kuga–Sato tower, Hecke operators at split places, torsion counts and levels
- `Lib/Shimura/HeckeTower/ModelExists` (323): Every full complex object is modelled on a point (g, ℓ)

**IntegralModel**: Construction of the integral model of the moduli tower

- `Lib/Shimura/IntegralModel/PELDataExistence` (338): Existence of PEL data at levels good at all safe places, with the form ξ and a Lagrangian
- `Lib/Shimura/IntegralModel/UniversalFamily` (682): The universal family: models along arcs, rigid fibres and points of linear data
- `Lib/Shimura/IntegralModel/BallImmersion` (321): Balls immerse; holomorphy, arcs and complex points of the covers
- `Lib/Shimura/IntegralModel/HeckeNeighbours` (743): Hecke elements on adelic torsion and reductions of Frobenius twists of Hecke neighbours
- `Lib/Shimura/IntegralModel/TowerExistence` (323): Existence of the model: the tower of Kuga–Sato covers with its congruence relation
- `Lib/Shimura/IntegralModel/FamilyFromPoints` (807): Linear systems and theta families from dense complex points carrying theta tori
- `Lib/Shimura/IntegralModel/UniversalFamilyExistence` (333): Existence of a universal theta family over a smooth projective base

**ThetaModuli**: Moduli of abelian schemes embedded by theta coordinates

- `Lib/Shimura/ThetaModuli/FlatClosure` (641): Flat families of ideals cut out by points and the flat closure of theta points
- `Lib/Shimura/ThetaModuli/PELThetaTori` (675): PEL data, the adelic Riemann form and theta coordinates of polarised period maps
- `Lib/Shimura/ThetaModuli/RiemannRelation` (490): Riemann's theta relation and the reduction of theta functions at a valuation

**ThetaNormality**: Integral theta functions and their good reduction

- `Lib/Shimura/ThetaNormality/NormalGeneration` (446): Orthogonality of theta translates and balls of integral theta functions
- `Lib/Shimura/ThetaNormality/SerreSaturation` (169): Saturation of forms and Serre's theorem on sections of powers

**TraceFormula**: Trace formula on the definite side and its comparison

- `Lib/Shimura/TraceFormula/TestFunction` (261): Test vectors, and the regular Hecke element that does not kill them
- `Lib/Shimura/TraceFormula/DefiniteTrace` (376): Trace formula for algebraic forms, finiteness of signed frame classes, the definite side
- `Lib/Shimura/TraceFormula/MarkedDefiniteSums` (554): For a function with a cuspidal type at one place, marked and definite orbit sums agree

**Transfer**: Transfer of Hecke eigensystems via the Lefschetz formula

- `Lib/Shimura/Transfer/Lefschetz` (373): h-null Hecke elements and the Lefschetz formula as a sum over marked pairs
- `Lib/Shimura/Transfer/WeightOccurs` (496): Coefficient systems from weights and the degrees where Hecke eigensystems occur

**Uniformisation**: Complex uniformisation of abelian varieties and moduli points

- `Lib/Shimura/Uniformisation/AdelicFrames` (328): Adelic frames over a CM field, torsion classes, period lattices and period maps
- `Lib/Shimura/Uniformisation/HolomorphicFamilies` (490): Holomorphic families of complex points, jets, uniformisations and theta coordinates
- `Lib/Shimura/Uniformisation/AppellHumbert` (350): Existence in Appell–Humbert: projective embeddings are given by theta functions
- `Lib/Shimura/Uniformisation/LieExponential` (572): Exponential of compact commutative Lie groups and uniformisation of abelian varieties
- `Lib/Shimura/Uniformisation/ArcExtension` (389): Uniformisations over an arc: theta coordinates, Weil pairing and extension of maps

**ThetaFamilies**: Families of theta objects over moduli

- `Lib/Shimura/ThetaFamilies/BallModel` (673): Period signatures, analytic families of theta tori and the ball chart of moduli points
- `Lib/Shimura/ThetaFamilies/ThetaFamilyRigidity` (348): Theta objects of PEL moduli problems, their pull-backs, and rigidity over local rings
- `Lib/Shimura/ThetaFamilies/TorusModel` (518): Objects modelled on complex tori and their homomorphisms as rational matrices

**MarkedOrbits**: Marked pairs in the count of points

- `Lib/Shimura/MarkedOrbits/MarkedPairs` (126): Eigenline reflections of a separable matrix, and the term of the count at a marked triple

**ThetaNorms**: Sizes of theta functions at torsion points

- `Lib/Shimura/ThetaNorms/TorsionSizes` (297): Sizes of theta functions at torsion points: products, bounds and shift bounds

**TorsionReduction**: Reduction of isogeny kernels

- `Lib/Shimura/TorsionReduction/KernelReduction` (582): Reduction of isogeny kernels: Cartier density, the tangent line and torsion sections

**HeckeEigenspaces**: Eigenquotients for Hecke eigensystems

- `Lib/Shimura/HeckeEigenspaces/Eigenspace` (509): Eigenquotients for Hecke eigensystems and the Galois representations they cut out

### SiegelWeil: Siegel–Weil and Rallis formulas

- `Lib/SiegelWeil/Mass` (297): Masses of definite hermitian lattices and ideal zeta bounds for adelic Gauss sums
- `Lib/SiegelWeil/UnramifiedSeries/VacuumCoefficients` (451): Vacuum coefficients, coset representatives and the weight of steps through neighbours
- `Lib/SiegelWeil/UnramifiedSeries/RallisSeries` (428): The series of translates weighted by the coefficients of the vacuum
- `Lib/SiegelWeil/RallisInner/Doubling` (445): Doubling: clean data, the doubling identity and the inner product formula
- `Lib/SiegelWeil/RallisInner/SharpData` (597): Rallis' inner product formula for sharp data and injectivity of the theta lift
- `Lib/SiegelWeil/RallisInner/Reproduction` (292): Holomorphic Fock vectors and a reproducing formula by theta lifts

**Formula**: The Siegel–Weil formula for split hermitian spaces

- `Lib/SiegelWeil/Formula/LagrangianZeroTerms` (663): Lagrangians, zero terms of the Weil representation and vanishing of dominated functionals
- `Lib/SiegelWeil/Formula/StrongApproximation` (137): Strong approximation and constancy of automorphic functions in equal rank
- `Lib/SiegelWeil/Formula/WeilRange` (581): Siegel sets and the Siegel–Weil formula in Weil's range

**OneVector**: Siegel's formula for representation numbers

- `Lib/SiegelWeil/OneVector/FinitePlaceDensity` (506): Local measure bounds and local densities at a finite place
- `Lib/SiegelWeil/OneVector/ResidueClasses` (44): Classes modulo a lattice at a finite place
- `Lib/SiegelWeil/OneVector/ClassGaussSums` (174): Gauss sums of classes modulo a lattice at a finite place
- `Lib/SiegelWeil/OneVector/SemilocalDensityBounds` (157): Bounds for local densities at finitely many finite places
- `Lib/SiegelWeil/OneVector/StandardQuadrics` (135): The quadrics of the standard form at a finite place
- `Lib/SiegelWeil/OneVector/SiegelClassSum` (663): Siegel–Weil for one vector, Siegel's class sum formula and the ratio of masses

**SingularForms**: Fourier coefficients and singular automorphic forms

- `Lib/SiegelWeil/SingularForms/CentreCoefficients` (513): Fourier coefficients along the centre of a unipotent radical and their partial means
- `Lib/SiegelWeil/SingularForms/UnimodularCoefficients` (535): Singular forms governed by unimodular coefficients

**Tower**: The theta tower and constant terms of theta integrals

- `Lib/SiegelWeil/Tower/PrincipalIdeles` (57): Principal ideles and a majorant on the complex torus
- `Lib/SiegelWeil/Tower/ConstantTerm` (545): The constant term of a theta integral, unfolded along isotropic lines
- `Lib/SiegelWeil/Tower/LineGaussSums` (417): Standard partners, shear invariance, Gauss sums along lines and coefficients of lifts
- `Lib/SiegelWeil/Tower/RealConeIntegral` (162): The real cone integral
- `Lib/SiegelWeil/Tower/FiniteTateIntegral` (236): Products of `L`-values and Tate's integral at the finite places
- `Lib/SiegelWeil/Tower/TestVector` (263): The test vector of the zeta integral
- `Lib/SiegelWeil/Tower/LargeSideConstantTerm` (656): Removing a plane: the constant term on the side of the large space
- `Lib/SiegelWeil/Tower/FunctionalEquation` (313): The functional equation of the `L`-function of a tamely ramified character

**LineParabolics**: Line parabolics and terms along lines

- `Lib/SiegelWeil/LineParabolics/LineTerms` (207): Coordinates on a line parabolic and Poisson's formula for terms along lines

**LatticeNeighbours**: Neighbours of the standard lattice

- `Lib/SiegelWeil/LatticeNeighbours/NeighbourLattices` (477): Neighbours of the standard lattice

### Weil: The Weil representation and theta lifts

- `Lib/Weil/TameGaussSum` (176): Tame local characters, integral frames and the local Gauss sum
- `Lib/Weil/Lift` (647): Theta lifts of forms: products of minors, edges, arrows between spaces of forms
- `Lib/Weil/Seesaw` (505): Theta lifts for families of characters over a real edge and the seesaw of periods

**CompactLift**: Theta lifts between definite unitary groups

- `Lib/Weil/CompactLift/ThetaKernelDefs` (246): The jet matrix of a definite pair is a kernel for algebraic forms
- `Lib/Weil/CompactLift/DefiniteThetaLift` (294): Theta lifts between definite unitary groups and algebraic lifts by jets

**Construction**: Construction of the adelic Weil representation

- `Lib/Weil/Construction/WeilData` (62): Splitting characters, Weil data, and the adelic Heisenberg cocycle and vacuum
- `Lib/Weil/Construction/FiniteMultiplier` (590): Finite Heisenberg datum, its lattice vacuum and the finite multiplier
- `Lib/Weil/Construction/FiniteCocycle` (303): The finite cocycle as a finite Gauss sum, and its triviality
- `Lib/Weil/Construction/AdelicRepresentation` (584): The adelic Weil representation on 𝒮(V) and its theta functional
- `Lib/Weil/Construction/SchwartzBruhat` (420): Schwartz–Bruhat functions on a set of places and the Schrödinger model there
- `Lib/Weil/Construction/VacuumProjections` (561): Vacuum projections and the finite part of the Weil representation
- `Lib/Weil/Construction/ProductsAndTransport` (186): Products of data along a splitting of coordinates, and changes of coordinates
- `Lib/Weil/Construction/TightFrames` (15): Tight frames in the lattice of the Weil data
- `Lib/Weil/Construction/RealThetaFunctions` (133): Real theta functions of Weil data
- `Lib/Weil/Construction/MatrixRepresentations` (22): Lie algebra and unitary representations on complex vector spaces
- `Lib/Weil/Construction/AlgebraicMultiplier` (61): Algebraic values of the finite Weil multiplier

**DualPair**: Dual pairs of unitary groups and their theta kernels

- `Lib/Weil/DualPair/Defs` (358): Hom(S,T), the Weil representation and theta kernel of a pair, and data modulo an ideal
- `Lib/Weil/DualPair/ShortIsotropicVectors` (482): Short isotropic vectors and means of theta functionals over isotropic subspaces
- `Lib/Weil/DualPair/WeilAction` (501): Laws of the Weil action of a pair: translations, real points, levels, rational maps
- `Lib/Weil/DualPair/FiniteAction` (300): Weil representation of unitary pairs: finite action, sums, negation and change of point
- `Lib/Weil/DualPair/ThetaLiftConvergence` (369): Growth of theta kernels and convergence of theta lifts
- `Lib/Weil/DualPair/GaloisLaw` (277): Semilinear maps intertwining the Weil action up to σΔ/Δ
- `Lib/Weil/DualPair/KernelDecay` (454): Rapid decay of theta kernels of unitary dual pairs under support conditions
- `Lib/Weil/DualPair/KernelLaws` (343): Theta kernels of unitary pairs modulo an ideal: formal laws and seesaw identities
- `Lib/Weil/DualPair/Flip` (402): Flipping a dual pair by adjoints: Weil actions and theta kernels modulo ideals
- `Lib/Weil/DualPair/TwoEdges` (175): Two edges V → V′ → V″ joined into one datum of the pair (V′, V⁻ ⊕ V″)
- `Lib/Weil/DualPair/AutomorphicFunctions` (10): Continuous functions invariant under rational points
- `Lib/Weil/DualPair/LevelModulus` (194): Level moduli and residue data as Schwartz–Bruhat functions
- `Lib/Weil/DualPair/WeilMatrixCoefficients` (11): Matrix coefficients of the Weil representation

**Fock**: The Fock model of the real Weil representation

- `Lib/Weil/Fock/Basic` (570): The Fock model of the Weil representation of U(ε) at a real place
- `Lib/Weil/Fock/WeightedNorms` (434): Moments on Fock space, approximation by polynomial vectors, bounds for functionals
- `Lib/Weil/Fock/PolynomialVectors` (270): Polynomial vectors in Fock space: inner product, density and Weil derivative
- `Lib/Weil/Fock/OscillatorPair` (367): Harmonic matrix coefficients of the Weil representation and oscillator pairs on matrices

**MixedModel**: Mixed Schrödinger models, zero terms and named data

- `Lib/Weil/MixedModel/FockSections` (289): Mixed Schrödinger–Fock models and rapid sections with prescribed values
- `Lib/Weil/MixedModel/IsotropicSplitting` (773): Hyperbolic space and splittings of a hermitian space along isotropic subspaces
- `Lib/Weil/MixedModel/NamedData` (364): Data named by Schwartz–Bruhat functions: Heisenberg laws, transport, Weil action
- `Lib/Weil/MixedModel/RealTheta` (240): The real vacuum in a mixed Schrödinger model
- `Lib/Weil/MixedModel/ZeroTerm` (536): Zero term and mixed model of the Weil representation: slices and θ as a sum of slices
- `Lib/Weil/MixedModel/ThetaInvariance` (435): Mixed model of the Weil representation: Levi intertwining and invariance of θ
- `Lib/Weil/MixedModel/AdelicInvolutions` (38): Conjugation on semilocal adelic components

**Periods**: Bessel periods and unfolding of theta integrals

- `Lib/Weil/Periods/Grading` (481): Graded hermitian spaces X ⊕ J_s, Bessel subgroups, the map T, and c_λ in a frame
- `Lib/Weil/Periods/PointLattice` (348): The lattice of a finite point of a graded space
- `Lib/Weil/Periods/GradedLattice` (261): Iwasawa decomposition for the flag of the grades
- `Lib/Weil/Periods/LatticeBounds` (132): Finitely many orbits of lattices satisfy the bounds
- `Lib/Weil/Periods/StringPowers` (109): The string of a graded space as the powers `𝔢 ^ i`
- `Lib/Weil/Periods/BesselIntegral` (572): Integrals over the Bessel subgroup and the orbits surviving unipotent twists
- `Lib/Weil/Periods/Equivariant` (253): The character `ψ_U` and the function `𝒲_φ`
- `Lib/Weil/Periods/ConstantTerm` (576): Constant terms of Weil functions along maps of positive degree
- `Lib/Weil/Periods/RealAndFinitePoints` (139): Real and finite points of the Bessel group
- `Lib/Weil/Periods/DescentVanishing` (660): Vanishing theta descents for unitary groups: Fourier coefficients and periods
- `Lib/Weil/Periods/Unfolding` (411): One step of the seesaw unfolding of the theta integral over the Bessel group

**Unramified**: Hecke operators at unramified places and theta lifts

- `Lib/Weil/Unramified/HeckeGL` (389): Hecke operators of GL_n at a finite place and local criteria for principal level
- `Lib/Weil/Unramified/SplitHecke` (310): Hecke operators and Hecke polynomials at split places; spherical eigenvectors
- `Lib/Weil/Unramified/HeckeTransfer` (482): Hecke polynomials pass through a theta lift

**DualPairIntegrals**: Theta integrals and mixed models of a dual pair

- `Lib/Weil/DualPairIntegrals/MixedModel` (277): Mixed models and zero terms of a pair with one split space: Levi and radical laws
- `Lib/Weil/DualPairIntegrals/ThetaIntegrals` (319): Terms of theta kernels at rational matrices and basic laws of theta integrals
- `Lib/Weil/DualPairIntegrals/AdaptedSplitting` (188): Adapted splittings: hyperbolic polarisation, Hom spaces, composition and stages

**HeisenbergRepresentation**: The Heisenberg representation and Weil operators

- `Lib/Weil/HeisenbergRepresentation/HeisenbergModel` (447): Heisenberg cocycles, vacua, the reproducing model and Schur's lemma
- `Lib/Weil/HeisenbergRepresentation/WeilOperators` (529): Weil operators, orthogonal sums and transport of the reproducing model

**HolomorphicTheta**: Holomorphic data and theta kernels as level multipliers

- `Lib/Weil/HolomorphicTheta/HolomorphicData` (174): Holomorphic data, functions of a level, and theta kernels modulo 𝔪 as level multipliers

**LineSlices**: Slices and zero terms in the mixed model

- `Lib/Weil/LineSlices/Slices` (418): Real, named and finite slices of data in the mixed model of an adapted splitting
- `Lib/Weil/LineSlices/TargetZeroTerm` (249): Zero terms of the mixed models of the Weil representation at the real places

**OscillatorData**: Operations on the Fock dual pair

- `Lib/Weil/OscillatorData/DualPairOperations` (27): Operations on the Fock dual pair

**ThetaFunctionals**: The canonical theta functional

- `Lib/Weil/ThetaFunctionals/CanonicalTheta` (132): Independence of the theta functional of the chosen group element; transport and sums

**ThetaExpansions**: Fourier inversion, the theta dictionary and jets of theta functions

- `Lib/Weil/ThetaExpansions/FourierInversion` (327): Fourier inversion for theta functions
- `Lib/Weil/ThetaExpansions/ThetaDictionary` (336): The dictionary between vectors and theta functions
- `Lib/Weil/ThetaExpansions/ThetaJets` (150): Jet series of theta functions and translation by rational vectors

