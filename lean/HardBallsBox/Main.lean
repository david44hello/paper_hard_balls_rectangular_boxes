-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.MainTheorem
public import HardBallsBox.Proofs.Onsp
public import HardBallsBox.Proofs.Connected
public import HardBallsBox.Proofs.Coercivity
public import HardBallsBox.Proofs.Contraction
public import HardBallsBox.Proofs.NonCoincidence
public import HardBallsBox.Proofs.PhaseSlim
public import HardBallsBox.Proofs.WallExclusion

/-!
# The main theorems

The theorems of the paper on hard balls in rectangular boxes and mixed periodic containers, with the
numbers of the paper. A system is a term `M : Model ι ν`: the balls are the elements of the finite
type `ι`, with arbitrary positive masses and a common radius, and the axes with walls are the
elements of the finite set `M.box`. Published theorems of others that are used are the hypotheses
`hin : PublishedTheorems` (Theorems 1.2 and 7.5), `hin : InductionTheorems` (Theorems 4.4 and 6.16)
and `hin : SemialgebraicGraphs` (Theorem 7.3).
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

section Main

/-- **Theorem 1.2** (hard balls in rectangular containers), given `PublishedTheorems`, for at least
two balls in dimension at least two under the hypothesis (H). The reduced billiard flow exists, and
each version of it is completely hyperbolic, ergodic, a `K`-flow and Bernoulli. -/
theorem theorem_1_2 (hin : PublishedTheorems) {ι : Type} [Fintype ι] [LinearOrder ι] {ν : ℕ}
    (M : Model ι ν) (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hH : M.HypothesisH) :
    (∃ S : ℝ → M.Phase → M.Phase, M.IsBilliardFlow S) ∧
      ∀ S : ℝ → M.Phase → M.Phase, M.IsBilliardFlow S →
        M.CompletelyHyperbolic S ∧ ErgodicFlow M.liouville S ∧ KFlow M.liouville S ∧
          BernoulliFlow M.liouville S :=
  hard_balls hin M hν hN hH

/-- **Theorem 1.2 for roomy containers** (Theorem 1.2 with Proposition 1.3), given
`PublishedTheorems`. For at least two balls in dimension at least two, when every side is longer
than `2 N r`, the billiard flow exists, and each version of it is completely hyperbolic, ergodic, a
`K`-flow and Bernoulli. -/
theorem theorem_1_2_roomy (hin : PublishedTheorems) {ι : Type} [Fintype ι] [LinearOrder ι]
    {ν : ℕ} (M : Model ι ν) (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    (hL : ∀ s, 2 * Fintype.card ι * M.radius < M.len s) :
    (∃ S : ℝ → M.Phase → M.Phase, M.IsBilliardFlow S) ∧
      ∀ S : ℝ → M.Phase → M.Phase, M.IsBilliardFlow S →
        M.CompletelyHyperbolic S ∧ ErgodicFlow M.liouville S ∧ KFlow M.liouville S ∧
          BernoulliFlow M.liouville S :=
  hard_balls hin M hν hN (M.hypothesisH_of_long hν hN hL)

/-- **Proposition 1.3.** If every side is longer than `2 N r`, then the hypothesis (H) holds. -/
theorem proposition_1_3 {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν) (hν : 2 ≤ ν)
    (hN : 2 ≤ Fintype.card ι) (hL : ∀ s, 2 * Fintype.card ι * M.radius < M.len s) :
    M.HypothesisH :=
  M.hypothesisH_of_long hν hN hL

/-- **Theorem 3.1 (1).** For at least three balls a set of symbols has the orthogonal non-splitting
property if and only if its graph is connected and unbalanced on every axis with walls. -/
theorem theorem_3_1_one {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν) (hν : 2 ≤ ν)
    (hN : 3 ≤ Fintype.card ι) (T : Set M.Symbol) :
    M.HasONSP T ↔ M.SymbolsConnected T ∧ ∀ s ∈ M.box, ¬ M.ParityBalanced T s :=
  M.hasONSP_iff hν hN T

/-- **Theorem 3.1 (2)** for two balls: the normal spaces span the velocity space if and only if the
symbols are unbalanced on every axis with walls (and there is a symbol when some axis is periodic).
When they span, the orthogonal non-splitting property fails exactly for equal masses in a box with
walls on all axes, when all parities lie in one antipodal pair. -/
theorem theorem_3_1_two {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν) (hν : 2 ≤ ν)
    (hN : Fintype.card ι = 2) (T : Set M.Symbol) :
    ((⨆ e ∈ T, e.normalSpace) = M.velSpace ↔
      (∀ s ∈ M.box, ¬ M.ParityBalanced T s) ∧ (M.box ≠ Finset.univ → T.Nonempty)) ∧
    ((⨆ e ∈ T, e.normalSpace) = M.velSpace →
      (¬ M.HasONSP T ↔ M.box = Finset.univ ∧ (∀ i j, M.mass i = M.mass j) ∧
        ∃ ε₀ : Fin ν → ℤˣ, ∀ e ∈ T, e.ε = ε₀ ∨ e.ε = -ε₀)) :=
  ⟨M.iSup_normalSpace_eq_iff hν hN T, M.not_hasONSP_iff hν hN T⟩

/-- **Theorem 4.4** (two-sided slimness), given `InductionTheorems`, for at least two balls in
dimension at least two under the hypothesis (H). In the unfolded phase space of energy `1/2`,
outside finitely many resonance hyperplanes of velocities, of the kinds that form the arrangement
`𝒫₀` of the paper, and countably many closed null sets of topological codimension at least two,
every interior state has at most one singularity, simple if present, and every branch is box-rich
infinitely often in at least one direction of time. -/
theorem theorem_4_4 (hin : InductionTheorems) {ι : Type} [Fintype ι] [LinearOrder ι] {ν : ℕ}
    (M : Model ι ν) (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hH : M.HypothesisH) :
    M.TwoSidedSlimness :=
  twoSidedSlimness_of_lifted (by omega) hN (settled_and_slim hin M hν hN hH).2.2.1

/-- **Theorem 5.2.** On an isolated segment of a cluster `C` whose collisions connect `C` and have
the set `U` of unbalanced axes with walls, the semi-barycentric velocities are bounded by the
constant `K_D` times a bound `a` of the relative velocities before the collisions, `D = |C| + |U|`.
When `D ≥ 2` there is a critical time, the first one at which the collisions form `(C, U)`. It is
the time of a collision in `C`, and the velocity just before it satisfies the bound with `3 K_{D-1}
+ 1`. The constants have the printed closed form and the printed exponential bound. -/
theorem theorem_5_2 {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν) {C : Finset ι}
    (hC : C.Nonempty) {U : Finset (Fin ν)} {τ : Fin ν → ι → ℤˣ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {q v : ℝ → Conf ι ν} (h : IsIsolatedCluster M C U τ t₀ t₁ q v)
    (hform : ClusterFormed M C U q v t₀ t₁) {m₀ : ℝ} (hm₀ : IsLeast (range M.mass) m₀) {a : ℝ}
    (ha : ∀ t ∈ Ioc t₀ t₁, ∀ e vm, (∃ ε > 0, ∀ u ∈ Ioo (t - ε) t, v u = vm) →
      M.UCollision q v t e vm → e.i ∈ C → ‖e.relVel vm‖ ≤ a) :
    (∀ t ∈ Icc t₀ t₁, ∀ p ∈ C, ‖semiBaryVel M C U τ (v t) p‖ ≤
      kConst (√((∑ i, M.mass i) / m₀)) (C.card + U.card) * a) ∧
    (2 ≤ C.card + U.card → ∃ (t : ℝ) (e : M.Symbol) (vm : Conf ι ν),
      IsLeast {t ∈ Icc t₀ t₁ | ClusterFormed M C U q v t₀ t} t ∧ e.i ∈ C ∧ e.j ∈ C ∧
      (∃ ε > 0, ∀ u ∈ Ioo (t - ε) t, v u = vm) ∧ M.UCollision q v t e vm ∧
      ∀ p ∈ C, ‖semiBaryVel M C U τ vm p‖ ≤
        (3 * kConst (√((∑ i, M.mass i) / m₀)) (C.card + U.card - 1) + 1) * a) ∧
    ∀ (μ : ℝ), 1 ≤ μ → ∀ n : ℕ, kConst μ (n + 1) = μ * (((3 * μ) ^ n - 1) / (3 * μ - 1)) ∧
      kConst μ (n + 1) ≤ (3 * μ) ^ n :=
  ⟨(semiBaryVel_le hC ht h hm₀ hform.1 hform.2 ha).1, semiBaryVel_critical hC ht h hm₀ hform ha,
    fun _ hμ n => kConst_formula hμ n⟩

/-- **Theorem 5.5** (contraction), for at least two balls in dimension at least two under the
hypothesis (H). A regular unfolded forward orbit starts at a free time with a velocity in `𝒵` of
energy `1/2`, and box-rich blocks occur arbitrarily late. Then for every `L > 0` some nonzero stable
vector orthogonal to the velocity has at some positive free time a combined mass norm that is less
than `1 / L` times its initial one. -/
theorem theorem_5_5 {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν) (hν : 2 ≤ ν)
    (hN : 2 ≤ Fintype.card ι) (hH : M.HypothesisH) {q v : ℝ → Conf ι ν}
    (hreg : M.IsURegularTrajectoryOn (Ici 0) q v) (h0 : M.IsFree q 0) (hZ : v 0 ∈ M.velSpace)
    (hE : M.kinetic (v 0) = 1 / 2)
    (hrich : ∀ T : ℝ, ∃ a b, T ≤ a ∧ a ≤ b ∧ M.BoxRich (M.symbolsOn (Ioc a b) q v)) {L : ℝ}
    (hL : 0 < L) :
    ∃ t > 0, M.IsFree q t ∧ ∃ A, M.IsTangent q v t A ∧ ∃ p u, M.StableVec q v p u ∧
      M.massInner p (v 0) = 0 ∧ M.massInner u (v 0) = 0 ∧ (p, u) ≠ 0 ∧
      √(M.massInner (A (p, u)).1 (A (p, u)).1 + M.massInner (A (p, u)).2 (A (p, u)).2) <
        L⁻¹ * √(M.massInner p p + M.massInner u u) :=
  box_contraction hν hN hH hreg h0 hZ hE hrich hL

/-- **Proposition 6.10** (non-coincidence). Let the states of the open set `U` with velocity in `𝒵`
and energy `1/2` be connected and follow one fixed list `cs` of contacts. A past singular flow-out
consists of the states in the first free flight after a simple singularity with a given set `a` of
active contacts. No nonempty relatively open part of one flow-out is contained in the set where the
neutral dimension of these contacts exceeds its minimum on this chart. -/
theorem proposition_6_10 {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν) {n : ℕ}
    (cs : Fin n → M.Contact) {U : Set (Conf ι ν × Conf ι ν)} (hU : IsOpen U)
    (hUc : IsPreconnected (U ∩ {x | x.2 ∈ M.velSpace ∧ M.kinetic x.2 = 1 / 2}))
    (hf : ∀ x ∈ U, x.2 ∈ M.velSpace → M.kinetic x.2 = 1 / 2 → FollowsWord cs x)
    {G : Set (Conf ι ν × Conf ι ν)} (hG : IsOpen G) (hGU : G ⊆ U) {a : Set M.Contact}
    (hne : ∃ x ∈ G, x.2 ∈ M.velSpace ∧ M.kinetic x.2 = 1 / 2 ∧ M.PastSingularAt a x) :
    ¬ ∀ x ∈ G, x.2 ∈ M.velSpace → M.kinetic x.2 = 1 / 2 → M.PastSingularAt a x →
      ∃ y ∈ U, y.2 ∈ M.velSpace ∧ M.kinetic y.2 = 1 / 2 ∧ neutralDim cs y < neutralDim cs x :=
  noncoincidence cs hU hUc hf hG hGU hne

/-- **Theorem 6.16** (forward sufficiency, the Ansatz), given `InductionTheorems`, for at least two
balls in dimension at least two under the hypothesis (H). Almost every simple outgoing singular
state has a regular and sufficient forward orbit, and almost every simple incoming one a backward
one. -/
theorem theorem_6_16 (hin : InductionTheorems) {ι : Type} [Fintype ι] [LinearOrder ι] {ν : ℕ}
    (M : Model ι ν) (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hH : M.HypothesisH) : M.Ansatz :=
  (settled_and_slim hin M hν hN hH).1.ansatz

/-- **Theorem 7.3** (exclusion of a separating wall), given `SemialgebraicGraphs`, for at least two
balls in dimension at least two under the hypothesis (H). Let the unfolded flow have the uniform
collision bound, the Ansatz, and local ergodicity at sufficient points with at most one simple
singularity. Then no smooth locally invariant hypersurface patch whose unit conormal `n` has `Q(n) ≤
-c₁ < 0` separates two different ergodic components. -/
theorem theorem_7_3 {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν) (hν : 2 ≤ ν)
    (hN : 2 ≤ Fintype.card ι) (hH : M.HypothesisH) (hin : SemialgebraicGraphs) (hA : M.Ansatz)
    {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀)
    {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (hloc : LocalErgodicity T) :
    WallExclusion T :=
  wall_exclusion hν hN (nondegenerate_of_hypothesisH hH hN).1 hin hA hε₀ hcoll hT hloc

/-- **Theorem 7.5** (the induction step, carried out), given `PublishedTheorems`, for at least two
balls in dimension at least two under the hypothesis (H). The unfolded flow exists, each version of
it is completely hyperbolic, ergodic, a `K`-flow and Bernoulli, and each version of the physical
flow, which exists by Theorem 1.2, has the same properties. -/
theorem theorem_7_5 (hin : PublishedTheorems) {ι : Type} [Fintype ι] [LinearOrder ι] {ν : ℕ}
    (M : Model ι ν) (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hH : M.HypothesisH) :
    (∃ T : ℝ → M.UPhase → M.UPhase, M.IsUBilliardFlow T) ∧
    (∀ T : ℝ → M.UPhase → M.UPhase, M.IsUBilliardFlow T →
      UCompletelyHyperbolic T ∧ ErgodicFlow M.uliouville T ∧ KFlow M.uliouville T ∧
        BernoulliFlow M.uliouville T) ∧
    ∀ S : ℝ → M.Phase → M.Phase, M.IsBilliardFlow S →
      M.CompletelyHyperbolic S ∧ ErgodicFlow M.liouville S ∧ KFlow M.liouville S ∧
        BernoulliFlow M.liouville S := by
  obtain ⟨T, hT, -⟩ := (settled_and_slim hin.toInductionTheorems M hν hN hH).1.flow
  exact ⟨⟨T, hT⟩, fun _ hT' => unfolded_properties hin M hν hN hH hT',
    (hard_balls hin M hν hN hH).2⟩

end Main

end Model

end HardBallsBox
