# Second-Order Expansion of Privacy Amplification Under f-Divergence Criteria

This Lean 4 development accompanies the paper by Mario Berta, Hao-Chung
Cheng, and Marco Tomamichel. It covers all 19 numbered results and
definitions, including a proof of the finite-valued Berry–Esseen inequality
in Fact 12. Mathlib is the only package dependency.

## Build

The project is pinned to Lean and mathlib 4.33.1 by `lean-toolchain` and
`lake-manifest.json`.

```bash
lake build RandomnessExtraction
```

The aggregate import is `RandomnessExtraction.lean`. Run the following
command to print the axioms used by each numbered declaration and selected
supporting results.

```bash
lake env lean Audit.lean
```

To replay the compiled declarations of all project modules through the Lean
kernel, run the checker with the library name.

```bash
lake env leanchecker RandomnessExtraction
```

## Proofs and assumptions

Theorem 1 and Corollaries 2–4 require only the mathematical hypotheses in
the paper. In [`BerryEsseen.lean`](RandomnessExtraction/BerryEsseen.lean),
`paperFact12` proves (98) for independent finite-valued summands with the
universal constant 42. Negating the summands gives the closed upper-tail
estimate used in the conditional argument.

Lemma 19 proves that the generator and the Gaussian profile each attain every
level `0 < δ < f(0)` exactly once. Corollary 2 therefore applies to generators
that can be flat at zero leakage. The remark on the optimal first-order rate
is proved as `optimalFirstOrderRate` in
[`FixedLeakage.lean`](RandomnessExtraction/FixedLeakage.lean).

The source contains no `sorry`, `admit`, or user-defined `axiom`
declarations. `Audit.lean` reports only Lean/mathlib's standard
`propext`, `Classical.choice`, and `Quot.sound` kernel axioms.

## Paper-to-Lean correspondence

The following GitHub-native Mermaid diagram summarizes the one-to-one
correspondence. The complete table, including TeX labels and module names, is
in [`STATEMENT_MAP.md`](STATEMENT_MAP.md).

```mermaid
flowchart LR
  subgraph Headline["Headline results"]
    direction LR
    T1["Theorem 1"] --> LT1["paperTheorem1<br/>MainTheorem.lean"]
    C2["Corollary 2"] --> LC2["paperCorollary2<br/>FixedLeakage.lean"]
    C3["Corollary 3"] --> LC3["paperCorollary3<br/>Corollaries.lean"]
    C4["Corollary 4"] --> LC4["paperCorollary4<br/>Corollaries.lean"]
  end

  subgraph OneShot["One-shot structure"]
    direction LR
    L5["Lemma 5"] --> LL5["OneShot.paperLemma5<br/>OneShot.lean"]
    D6["Definition 6"] --> LD6["SeededHash.paperDefinition6<br/>Hashing.lean"]
    L7["Lemma 7"] --> LL7["SeededHash.paperLemma7<br/>Hashing.lean"]
    L8["Lemma 8"] --> LL8["LightAchievability.paperLemma8<br/>LightAchievability.lean"]
    L9["Lemma 9"] --> LL9["WaterFilling.paperLemma9<br/>WaterFilling.lean"]
    L10["Lemma 10"] --> LL10["ProbabilityRepresentation.paperLemma10<br/>ProbabilityRepresentation.lean"]
  end

  subgraph Asymptotic["Asymptotic analysis"]
    direction LR
    L11["Lemma 11"] --> LL11["TailLimit.paperLemma11<br/>TailLimit.lean"]
    F12["Fact 12"] --> LF12["paperFact12<br/>BerryEsseen.lean"]
    L13["Lemma 13"] --> LL13["ConditionalLimit.paperLemma13<br/>ConditionalLimit.lean"]
    L14["Lemma 14"] --> LL14["ConditionalCapped.paperLemma14<br/>ConditionalCapped.lean"]
    L15["Lemma 15"] --> LL15["PerspectiveAggregation.paperLemma15<br/>PerspectiveAggregation.lean"]
    L16["Lemma 16"] --> LL16["UniformEndpoint.paperLemma16<br/>UniformEndpoint.lean"]
    P17["Proposition 17"] --> LP17["paperProposition17<br/>GaussianProfile.lean"]
    P18["Proposition 18"] --> LP18["paperProposition18<br/>OptimizedProfile.lean"]
    L19["Lemma 19"] --> LL19["paperLemma19<br/>ProfileRegularity.lean"]
  end
```

## Logical relationships

Arrows below point from a prerequisite to a numbered statement that uses it.
Expanded internal graphs for Theorem 1, the fixed-leakage inversions, and the
proof of the Berry–Esseen bound are in
[`DEPENDENCIES.md`](DEPENDENCIES.md).

```mermaid
flowchart TD
  D6["Definition 6"] --> L7["Lemma 7"]
  L7 --> L8["Lemma 8"]
  L9["Lemma 9"] --> L16["Lemma 16"]
  L10["Lemma 10"] --> L11["Lemma 11"]
  L11 --> L14["Lemma 14"]
  F12["Fact 12"] --> L13["Lemma 13"]
  F12 --> L14
  L13 --> L14
  L13 --> L16
  F12 --> L16
  L13 --> P17["Proposition 17"]
  L14 --> P17
  L16 --> P17
  F12 --> P17
  L15["Lemma 15"] --> P18["Proposition 18"]
  F12 --> P18
  L5["Lemma 5"] --> T1["Theorem 1"]
  L8 --> T1
  P17 --> T1
  P18 --> T1
  T1 --> C2["Corollary 2"]
  L19["Lemma 19"] --> C2
  T1 --> C3["Corollary 3"]
  C2 --> C3
  T1 --> C4["Corollary 4"]
  C2 --> C4
```

## Repository layout

```text
.
├── RandomnessExtraction/      # Formalization modules
├── RandomnessExtraction.lean  # Aggregate import
├── Audit.lean                 # Kernel-axiom audit
├── STATEMENT_MAP.md           # Full paper-to-Lean correspondence
├── DEPENDENCIES.md            # Detailed dependency graphs
├── lakefile.toml              # Lake package definition
├── lake-manifest.json         # Pinned dependency manifest
├── lean-toolchain             # Pinned Lean toolchain
├── LICENSE                    # Project license
├── LICENSE-ATLAS              # Upstream license for IndependentBerryEsseen.lean
└── .gitignore
```

## Dependencies and attribution

Every external import begins with `Mathlib`. The proof of the independent-sum
inequality in [`IndependentBerryEsseen.lean`](RandomnessExtraction/IndependentBerryEsseen.lean)
is adapted from the [ATLAS proof by Meta Platforms, Inc. and affiliates](https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/MathlibExt/Probability/BerryEsseen.lean#L3441-L3454).
The adaptation retains the finite-sum proof, generalizes its index type,
and runs on Mathlib 4.33.1. No ATLAS checkout is needed to build the project.

The [MIT license](LICENSE) covers the original project code. The adapted
ATLAS file retains its [upstream license and notice](LICENSE-ATLAS).
