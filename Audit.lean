import RandomnessExtraction

open RandomnessExtraction

-- Kernel-level dependency audit for every numbered declaration.
#print axioms paperTheorem1
#print axioms paperCorollary2
#print axioms paperCorollary3
#print axioms paperCorollary4
#print axioms OneShot.paperLemma5
#print axioms SeededHash.paperDefinition6
#print axioms SeededHash.paperLemma7
#print axioms LightAchievability.paperLemma8
#print axioms WaterFilling.paperLemma9
#print axioms ProbabilityRepresentation.paperLemma10
#print axioms TailLimit.paperLemma11
#print axioms paperFact12
#print axioms ConditionalLimit.paperLemma13
#print axioms ConditionalCapped.paperLemma14
#print axioms PerspectiveAggregation.paperLemma15
#print axioms UniformEndpoint.paperLemma16
#print axioms paperProposition17
#print axioms paperProposition18
#print axioms paperLemma19

-- Also check the independent-sum proof, the conversion to upper tails,
-- and the inverse formulas and first-order rate used in the revision.
#print axioms BerryEsseen.berry_esseen_finsetSum_gaussian
#print axioms finiteProduct_berryEsseen_upperTail
#print axioms generatorInverse_spec
#print axioms gaussianProfileInverse_spec
#print axioms gaussianProfileInverse_zero
#print axioms optimalFirstOrderRate

-- Kernel audit of the native-specialization bridges and the repaired
-- operational endpoints.  Any hidden project axiom in these transports
-- would also appear here (and in the corollary audit above).
#print axioms finiteRenyiDivergence_eq_transform
#print axioms optimizedRenyiLeakage_eq_transform
#print axioms optimalFixedRenyiLeakage_eq_transform
#print axioms optimalOptimizedRenyiLeakage_eq_transform
#print axioms fixedRenyi_family_converse
#print axioms optimizedRenyi_family_converse
#print axioms fDivergence_totalVariationGenerator
#print axioms optimalFixedTotalVariationLeakage_eq_fLeakage
#print axioms optimalOptimizedTotalVariationLeakage_eq_fLeakage
#print axioms fixedRenyiLeakageLength_eq_fLength
#print axioms optimizedRenyiLeakageLength_eq_fLength
#print axioms fixedTotalVariationLength_eq_fLength
#print axioms optimizedTotalVariationLength_eq_fLength
