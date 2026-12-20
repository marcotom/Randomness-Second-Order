# Dependency graphs

Arrows point from a prerequisite to a statement that uses it. Unnumbered
technical lemmas are expanded in the graphs below.

## Numbered paper statements

```mermaid
flowchart TD
  D6[Definition 6] --> L7[Lemma 7]
  L7 --> L8[Lemma 8]
  L9[Lemma 9] --> L16[Lemma 16]
  L10[Lemma 10] --> L11[Lemma 11]
  L11 --> L14[Lemma 14]
  F12[Fact 12] --> L13[Lemma 13]
  F12 --> L14
  L13 --> L14
  L13 --> L16
  F12 --> L16
  L13 --> P17[Proposition 17]
  L14 --> P17
  L16 --> P17
  F12 --> P17
  L15[Lemma 15] --> P18[Proposition 18]
  F12 --> P18
  L5[Lemma 5] --> T1[Theorem 1]
  L8 --> T1
  P17 --> T1
  P18 --> T1
  T1 --> C2[Corollary 2]
  L19[Lemma 19] --> C2
  T1 --> C3[Corollary 3]
  C2 --> C3
  T1 --> C4[Corollary 4]
  C2 --> C4
```

Lemmas 5, 9, 10, 15, and 19 follow directly from definitions and
Mathlib. The last graph expands the proof of Fact 12.

## Proof of Theorem 1

```mermaid
flowchart TD
  Finite[finite probability and perspective calculus]
  Hash[Definition 6 + Lemmas 7 and 8]
  Cap[Lemma 5 + water filling]
  CLT[Fact 12 + Lemmas 11--16]
  Fixed[Proposition 17, fixed profile]
  Opt[Proposition 18, optimized profile]
  UH[explicit all-functions two-universal family]
  Rate[moving-rate asymptotics]
  FFamily[fixedFamilyOperationalLimits]
  OFamily[optimizedFamilyOperationalLimits]
  FMain[fixedOperationalLimits]
  OMain[optimizedOperationalLimits]
  T1[paperTheorem1]

  Finite --> Hash
  Finite --> Cap
  Cap --> CLT
  CLT --> Fixed
  CLT --> Opt
  Hash --> FFamily
  Hash --> OFamily
  Fixed --> Rate
  Opt --> Rate
  Rate --> FFamily
  Rate --> OFamily
  Cap --> FFamily
  Cap --> OFamily
  FFamily --> FMain
  OFamily --> OMain
  UH --> FMain
  UH --> OMain
  FFamily --> T1
  OFamily --> T1
  FMain --> T1
  OMain --> T1
```

The constructed all-functions family witnesses the operational infima.
Achievability holds for every sequence of two-universal families.
The converse holds for every sequence of seeded families.

## Fixed-error inversions and specializations

```mermaid
flowchart TD
  DPI[finite perspective data processing]
  Drop[discardOutputBit]
  Mono[monotonicity in output length]
  Ent[V > 0 implies H > 0]
  Round[roundedBitLength_rate]
  Reg[Lemma 19, uniqueness at positive interior levels]
  T1[Theorem 1]
  Inv[leakageLength_inversion]
  C2[Corollary 2]
  Pow[power generator and Rényi transform]
  NativeR[native Rényi divergence + infimum commutation]
  Conv[Gaussian convolution identity]
  NativeTV[native total variation = f-divergence]
  TV[total-variation profile]
  C3[Corollary 3]
  C4[Corollary 4]

  DPI --> Drop --> Mono --> Inv
  Ent --> Round --> Inv
  Reg --> Inv
  T1 --> Inv --> C2
  C2 --> First[Optimal first-order rate]
  Pow --> NativeR --> C3
  C2 --> C3
  Conv --> TV --> C4
  NativeTV --> C4
  C2 --> C4
```

The maximum extractable length is a supremum in `WithTop ℕ`, with `+∞`
for an unbounded feasible set. Uniqueness at the chosen level gives the
strict inequalities in (188)–(189). The upper comparison length eventually
bounds all feasible lengths, and `Nat.sSup_mem` gives their finite maximum.
The proof uses Theorem 1 at two fixed offsets as in (186)–(190).

## Proof of Fact 12

```mermaid
flowchart TD
  Stein[Normal Stein equation] --> BE[Independent finite sums, constant 42]
  Conc[Concentration inequality] --> BE
  Product[Finite product measures and coordinate independence] --> F12[Fact 12, equation 98]
  BE --> F12
  F12 --> Upper[Closed upper tail by negation]
  Upper --> Cond[Conditional Berry–Esseen estimate]
  Upper --> IID[Identically distributed specialization]
  Cond --> L13[Lemma 13]
  Cond --> L14[Lemma 14]
  IID --> L13
  IID --> L16[Lemma 16]
  IID --> P18[Proposition 18]
```

[`IndependentBerryEsseen.lean`](RandomnessExtraction/IndependentBerryEsseen.lean)
proves the bound for independent summands with total variance one.
[`FiniteMeasure.lean`](RandomnessExtraction/FiniteMeasure.lean) identifies
finite expectations with integrals. In
[`BerryEsseen.lean`](RandomnessExtraction/BerryEsseen.lean), the coordinate
variables on the product space are divided by the square root of their total
variance. Their third absolute moments then sum to the ratio in (98).
The proof applies at every real threshold, including atoms of the finite law.
