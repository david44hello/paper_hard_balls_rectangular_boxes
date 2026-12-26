# Kernel axiom audit

Lean reported dependencies for 51 distinct declarations in 39 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `HardBallsBox.Model.Symbol.gram_disjoint` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.Symbol.gram_same` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.Symbol.gram_shared` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.Symbol.lift_relVel` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.Word.massOrtho_neutral` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.Word.two_le_finrank_iff` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.avoiding_null` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.collisionBound_of_physical` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.curvature_kick` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.exists_distortion_majorant` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.exists_endpoint_lift` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.exists_exact_prefix` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.exists_exposed` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.exists_free_ray_hyperplanes` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.exists_free_ray_subspaces` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.exists_phase_folding` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.exists_rank_family` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.exists_retained_prefix` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.exists_singular_chart` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.folding_semiconj` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.insufficiency_wall_exclusion` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.nonrich_insufficient_null` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.oneSidedExclusion_of_smaller` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.physicalCollisionBound_of_local` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.proposition_1_3` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.proposition_6_10` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.quadQ_antitone` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.quadQ_singular` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.stable_duality` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.tangentMap_monotone` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.theorem_1_2` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.theorem_1_2_roomy` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.theorem_3_1_one` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.theorem_3_1_two` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.theorem_4_4` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.theorem_5_2` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.theorem_5_5` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.theorem_6_16` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.theorem_7_3` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.theorem_7_5` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.thin_cluster` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.transverse_of_quadQ` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.Model.unfolded_nondegenerate` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.abs_fold_sub_fold` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.admissible_foldConf_iff` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.exists_fast_collision` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.exists_folding` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.impulses_constant` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.impulses_positive` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.isConnected_interior_unfolded_iff` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardBallsBox.semiBary_conservation` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
