# Paper-to-Lean statement map

The table lists the public Lean declaration for each numbered result or
definition in the manuscript.

| Paper item | TeX label | Lean declaration | Module |
|---|---|---|---|
| Theorem 1 | `thm:main-f` | `RandomnessExtraction.paperTheorem1` | `MainTheorem.lean` |
| Corollary 2 | `cor:fixed-f-leakage` | `RandomnessExtraction.paperCorollary2` | `FixedLeakage.lean` |
| Corollary 3 | `cor:renyi` | `RandomnessExtraction.paperCorollary3` | `Corollaries.lean` |
| Corollary 4 | `cor:total-variation` | `RandomnessExtraction.paperCorollary4` | `Corollaries.lean` |
| Lemma 5 | `lem:oneshot-converse` | `RandomnessExtraction.OneShot.paperLemma5` | `OneShot.lean` |
| Definition 6 | `def:two-universal` | `RandomnessExtraction.SeededHash.paperDefinition6` | `Hashing.lean` |
| Lemma 7 | `lem:two-universal-second-moment` | `RandomnessExtraction.SeededHash.paperLemma7` | `Hashing.lean` |
| Lemma 8 | `lem:light-achievability` | `RandomnessExtraction.LightAchievability.paperLemma8` | `LightAchievability.lean` |
| Lemma 9 | `lem:waterfilling` | `RandomnessExtraction.WaterFilling.paperLemma9` | `WaterFilling.lean` |
| Lemma 10 | `lem:prob-rep` | `RandomnessExtraction.ProbabilityRepresentation.paperLemma10` | `ProbabilityRepresentation.lean` |
| Lemma 11 | `lem:f-tail` | `RandomnessExtraction.TailLimit.paperLemma11` | `TailLimit.lean` |
| Fact 12 | `fact:BE` | `RandomnessExtraction.paperFact12` | `BerryEsseen.lean` |
| Lemma 13 | `lem:conditional-CLT` | `RandomnessExtraction.ConditionalLimit.paperLemma13` | `ConditionalLimit.lean` |
| Lemma 14 | `lem:conditional-capped` | `RandomnessExtraction.ConditionalCapped.paperLemma14` | `ConditionalCapped.lean` |
| Lemma 15 | `lem:perspective-aggregation` | `RandomnessExtraction.PerspectiveAggregation.paperLemma15` | `PerspectiveAggregation.lean` |
| Lemma 16 | `lem:uniform-endpoint` | `RandomnessExtraction.UniformEndpoint.paperLemma16` | `UniformEndpoint.lean` |
| Proposition 17 | `prop:Gaussian-profile` | `RandomnessExtraction.paperProposition17` | `GaussianProfile.lean` |
| Proposition 18 | `prop:Gaussian-profile-down` | `RandomnessExtraction.paperProposition18` | `OptimizedProfile.lean` |
| Lemma 19 | `lem:profile-regularity` | `RandomnessExtraction.paperLemma19` | `ProfileRegularity.lean` |

## Representation conventions

- A finite law is a `FinProb`. A source combines a marginal law on `Y`
  with a conditional law on `X` for every `y`.
- The paper says “finite support.” Public asymptotic declarations present
  `Y` as that support, expressed by `hpY : ∀ y, 0 < P.marginal y`. Zero-mass
  alphabet symbols may first be deleted without changing the law.
- The paper's `o(√n)` fixed-error formulas are stated in the equivalent
  normalized `Tendsto` form.  Output-length suprema have codomain `WithTop ℕ`,
  representing the paper's `ℕ₀ ∪ {+∞}`. The proof establishes eventual
  boundedness before using the finite value.
- Theorem 1 and Corollaries 3–4 explicitly quantify over every
  two-universal family sequence for achievability and every seeded-family
  sequence for the converse.
- Rényi criteria are defined natively from the probability laws.  A zero
  overlap has value `+∞`, and separate theorems prove that optimization over
  reference laws and hash families commutes with the power-to-Rényi
  transform on the relevant domain.
- Total-variation criteria are defined directly from the laws.
  `fDivergence_totalVariationGenerator` proves the equality in (42).
- Fact 12 states the uniform CDF bound (98) as an inequality for every
  threshold with the explicit universal constant 42. Independence is
  represented by a product of potentially different finite laws.
- Lemma 19 gives uniqueness for `f` on `[0,1]` and for `F` on the real line at
  every interior leakage level. `exists_unique_generator_level_open` excludes
  the endpoints for the inverse in Corollary 2. Strict decrease on the
  entire interval is unnecessary.
- `gaussianProfileInverse_zero` proves (185), so the optimized expansion
  in (26) uses `gaussianQuantile (generatorInverse f δ)`. Corollary 3
  evaluates the inverse of the power generator explicitly as in (34).

## Additional statements and scope

The first-order rate remark after (23) is `optimalFirstOrderRate` in
`FixedLeakage.lean`. Theorem 1 and Corollary 2 imply the rate for both
criteria. The variance factor in Appendix A appears as `n * totalVariance P`
in `unconditionalTail_berryEsseen_bound`, using `joint_information_variance`.

The numbered statements define the scope of the correspondence. Lemma 13
uses convergence in probability in (107) and convergence in distribution
in (108). The introductory almost-sure interpretation, the literature
comparisons, the Jensen–Shannon example, the discussion of generators with
infinite endpoint values, and the tail comparison in Appendix B are outside
the 19 numbered statements.

There are no `sorry`, `admit`, or user-defined `axiom` declarations.
