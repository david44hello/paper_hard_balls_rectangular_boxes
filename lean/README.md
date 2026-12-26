<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The ten main results of the paper are proved in the forms described below, given cited theorems from the literature (listed below, zero custom Lean axioms).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proof library builds and its mapped declarations use only the standard axioms. | Passed |
| nanoda | An independent checker verified the proofs of the eight compared statements. | Passed |
| Comparator | The proofs match the eight stated Lean declarations and their definitions. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hard_balls_rectangular_boxes/
<!-- LIVE-LINKS-END -->

# Boltzmann's Ergodic Hypothesis Holds for Equal-Sized Hard Balls in Any Roomy Rectangular Box

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_hard_balls_rectangular_boxes).

## What is proved

The system consists of N ≥ 2 hard balls of one common radius r > 0 and arbitrary positive masses in a rectangular container of dimension ν ≥ 2. Any set of axes has two hard walls at a distance larger than 2r, the other axes are periodic. The positions are taken modulo common translations along the periodic axes, the total momentum along these axes is zero, and the energy is 1/2. Hypothesis (H) of the paper is about the finitely many systems that one gets by keeping at least two of the balls and unfolding any set of the axes with walls into circles. Each of them has to be non-degenerate, and the interior of its configuration space has to be nonempty and connected.

A block of collisions is rich when the signed graph of its symbols is connected and unbalanced on every axis with walls. For two balls of equal mass in a box with walls on all axes, its parities must also not lie in one antipodal pair (Definition 3.2 of the paper). A singular state is simple when it has one tangency with nonzero relative velocity, or exactly two contacts with independent normals. An outgoing velocity then points strictly away from both contacts.

The ten main theorems are stated in [HardBallsBox/Main.lean](HardBallsBox/Main.lean). Five of them use published theorems of others as hypotheses, and five do not.

**Given published theorems of others:**

- **Theorem 1.2** (`theorem_1_2`). Under (H) the reduced billiard flow exists, and it is completely hyperbolic, ergodic, a K-flow and Bernoulli. For roomy containers, in which every side is longer than 2Nr, `theorem_1_2_roomy` states this without (H).
- **Theorem 4.4** (`theorem_4_4`). Two-sided slimness, under (H): in the unfolded phase space of energy 1/2, outside some finite family of resonance hyperplanes of velocities and a slim set, every interior state has at most one singularity, a simple one, and every branch has rich blocks arbitrarily late in at least one direction of time. Lean does not say which resonances the family contains.
- **Theorem 6.16** (`theorem_6_16`). The Chernov-Sinai Ansatz, under (H): almost every simple outgoing singular state has a regular and sufficient forward orbit, and almost every simple incoming one a regular and sufficient backward orbit. Null sets are those of the Hausdorff measure in the dimension of the set of these singular states.
- **Theorem 7.3** (`theorem_7_3`). Under (H), no smooth wall in the interior of the unfolded phase space, where no two balls touch, that is locally invariant under the flow, changes of the speed and common translations separates two ergodic components of the unfolded flow, when its unit conormals (z, w) satisfy Q = ⟨z, w⟩ ≤ -c for some c > 0, with the inner product of the mass metric. As in the paper, the uniform collision bound, the Ansatz and local ergodicity are assumptions of this theorem.
- **Theorem 7.5** (`theorem_7_5`). The induction step, carried out: under (H) the unfolded flow and the physical flow are completely hyperbolic, ergodic, K and Bernoulli.

**Without any result of others:**

- **Proposition 1.3** (`proposition_1_3`). (H) holds when every side is longer than 2Nr.
- **Theorem 3.1** (`theorem_3_1_one`, `theorem_3_1_two`). The orthogonal non-splitting property of a set of collision symbols in terms of its signed graph, for N ≥ 3 and for N = 2.
- **Theorem 5.2** (`theorem_5_2`). The bounds for the semi-barycentric velocities in an isolated cluster of balls, with the printed constants, on the whole segment and just before the critical collision.
- **Theorem 5.5** (`theorem_5_5`). The contraction theorem, under (H), for regular forward orbits of the unfolded system that start in free flight and have rich blocks arbitrarily late.
- **Proposition 6.10** (`proposition_6_10`). On a connected chart of states that follow one fixed list of contacts, the word, look at one past singular flow-out: the states in the first free flight after a simple singularity with given active contacts. No nonempty relatively open part of it lies in the set where the neutral dimension of the word exceeds its minimum on the chart.

Theorems 1.2 (in both forms), 4.4, 5.5, 6.16, 7.3, 7.5 and Proposition 6.10 are compared by `lake comparator` with [RegistryChallenge.lean](RegistryChallenge.lean), which has eight statements. That file is limited to 1,000 lines. Theorem 5.2 needs further definitions that do not fit, and Proposition 1.3 and Theorem 3.1 are supporting results. These three are proved in the library in the same way, but they are not a part of the comparison.

## What is assumed

The nine published theorems listed below are explicit inputs in [HardBallsBox/Definitions.lean](HardBallsBox/Definitions.lean). Their proofs are outside Lean. The five results above that use them take them as theorem parameters. There are no declared axioms for them.

| Hypothesis | Source | Used by |
| --- | --- | --- |
| `semialgebraic`: a bounded semialgebraic set in ℝⁿ⁺¹ without interior points lies in finitely many Lipschitz graphs, and its limit points outside of it are null in dimension n | Kurdyka 1992; Bochnak, Coste, Roy, *Real Algebraic Geometry*, Proposition 2.8.13 | 1.2, 4.4, 6.16, 7.3, 7.5 |
| `collisionBound`: the local bound for the number of collisions among finitely many convex walls that are non-degenerate near a point | Burago, Ferleger, Kononenko, Ann. of Math. 147 (1998), Theorem 2 of the preprint | 1.2, 4.4, 6.16, 7.5 |
| `richWords`: words with enough consecutive non-splitting blocks are sufficient for states arbitrarily near | Simányi, Ergodic Theory Dynam. Systems 22 (2002), Corollary 3.24 and Lemma 4.2 | 1.2, 4.4, 6.16, 7.5 |
| `localErgodicity`: the local ergodicity theorem for semi-dispersing billiards, given the Ansatz | Sinai and Chernov 1987, Theorem 5, as stated by Simányi 2009, Section 2; Bálint, Chernov, Szász, Tóth 2002 | 1.2, 4.4, 6.16, 7.5 |
| `hyperbolicity`: near a sufficient orbit segment all relevant Lyapunov exponents are nonzero almost everywhere, used when almost every orbit is sufficient | Simányi and Szász 1999, Lemma 5.9, after Sinai and Chernov 1987 | 1.2, 4.4, 6.16, 7.5 |
| `kProperty`: the K-property of a semi-dispersing billiard flow follows from its ergodicity | Sinai 1970, as stated by Simányi, arXiv:1512.08272, Remark 3.4 | 1.2, 4.4, 6.16, 7.5 |
| `kFactor`: a factor of a K-flow is a K-flow | Cornfeld, Fomin, Sinai, *Ergodic Theory*, Chapter 10 | 1.2, 7.5 |
| `ornstein`: an invertible factor of a Bernoulli automorphism is Bernoulli | Ornstein, Adv. Math. 5 (1970) | 1.2, 7.5 |
| `bernoulli`: the K-property of a semi-dispersing billiard flow on an ergodic component of positive measure implies the Bernoulli property | Simányi and Szász, Ann. of Math. 149 (1999), page 38, Note 2, attributed there to Chernov and Haskell 1996 and Ornstein and Weiss 1998 | 1.2, 7.5 |

The first six form the structure `InductionTheorems`, and all nine form `PublishedTheorems`. Theorems 4.4 and 6.16 do not use the last three. The hypotheses `localErgodicity`, `hyperbolicity`, `kProperty` and `bernoulli` are stated only for the unfolded system, when its normalized Liouville measure is a probability measure, and when it is non-degenerate and has a uniform collision bound. For every system with (H) Lean proves the first two conditions, derives the uniform collision bound from `collisionBound`, and proves the Ansatz given the six theorems of `InductionTheorems`. `kProperty` and `bernoulli` also ask that the flow is completely hyperbolic and ergodic, and `bernoulli` that it is a K-flow. The induction also uses that a K-flow is mixing. This is proved in [KMixing.lean](HardBallsBox/Proofs/KMixing.lean).

At two places the paper argues further where Lean uses a published statement. For the Bernoulli property the paper checks the section conditions of the general theorem of Chernov and Haskell. For the walls it cuts semialgebraic sets into graphs with bounded derivatives. Several intermediate lemmas are proved in a variant or only in the part that is used. The rows of [CLAIM_MAP.tsv](CLAIM_MAP.tsv) describe them. No computer calculation is taken on trust.

## What to know when you compare Lean and the paper

- A flow is defined up to null sets. `IsBilliardFlow S` says that `S` is jointly measurable and that the orbit of almost every state is the regular billiard trajectory.
- Theorems 4.4, 6.16 and 7.5 are printed as steps of an induction. In Lean the induction is carried out, so they hold for every system with (H). The case of two balls on a torus is included.
- In Theorem 4.4 the excluded hyperplanes are finitely many resonances (`IsResonance`): integer equations between the mass-weighted mean signed velocities of the clusters of a partition of the balls, at least one of them with two balls or more, or between the coordinates of the relative velocity vᵢ - ε vⱼ of one pair, in units of the periods. The period is 2(L - 2r) on an axis with walls and L on a periodic one. On a periodic axis all signs are 1 and the integers of the clusters add up to zero. The hyperplanes of the arrangement 𝒫₀ of the paper have these forms. Lean says that finitely many hyperplanes of these forms suffice, and does not say which.
- A slim set is contained in a countable union of closed null sets A without interior points such that G \ A is connected or empty for every connected open set G. In Theorem 4.4 these are closed sets in the space of all positions in the unfolded torus, also those where balls overlap, and all velocities in 𝒵 of energy 1/2, and null sets are those of the Liouville measure. The trajectories are written in lifted coordinates, and the statement holds for each lift of a state. At a double collision Lean also says that neither order of the two reflections runs into a tangency.
- In Theorem 5.2 the collisions are those in the interval (t₀, t₁], and Lean assumes that the segment is regular for the whole system. The printed theorem asks this only for the collisions inside the cluster. That version follows when the theorem is applied to the cluster as a system of its own, because the constants increase with the mass ratio. A collision at the time t₀ itself is included when the segment begins a little earlier.
- Theorem 7.3 does not need almost sure sufficiency, which the paper lists among its assumptions.

## Not formalized

- In the proof of Theorem 7.5 the paper checks conditions on a transparent section, in order to apply the general theorem of Chernov and Haskell to the Bernoulli property. Lean uses the statement of Simányi and Szász for billiard flows instead, and this check is not in Lean.
- Lemma 6.11 and Lemma 4.2 (3) (b) are not separate statements in Lean. The proofs of Theorems 4.4 and 6.16 replace them.
- Remark 1.4 on the scope of the geometry, Remark 3.3, Examples 6.3, 6.4 and 7.2, and the discussion of earlier work.

[CLAIM_MAP.tsv](CLAIM_MAP.tsv) lists the theorems of the paper and many of its lemmas with their names in Lean. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). The one file with open proofs is `RegistryChallenge.lean`. It states the eight compared theorems with all definitions for the independent check.

## How to verify

Install Lean 4 with [elan](https://github.com/leanprover/elan) and run, in this folder:

```bash
./scripts/check.sh
```

The last line is `PASS Build, source scan and mapped declaration audit.` To print the axioms of the main theorems, run `lake env lean PrintAxioms.lean`. They are `propext`, `Classical.choice` and `Quot.sound`. The comparison with the statement file is `lake comparator --config=comparator.json`. [WHAT_TO_READ.md](WHAT_TO_READ.md) says how to run it with the separate checker nanoda.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
