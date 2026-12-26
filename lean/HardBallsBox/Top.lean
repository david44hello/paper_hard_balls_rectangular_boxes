-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Definitions
public import HardBallsBox.System
public import HardBallsBox.Proofs.Coercivity

/-!
# Ergodic components, walls, slim sets and the statements used in the induction step

All sets of states live in the space of lifted states `(q, V)`, `V ∈ 𝒵`, with arbitrary nonzero
speed. A state determines a point of the unfolded phase space of energy `1/2` by projecting the
position and normalizing the velocity.
-/

@[expose] public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν)

/-- A closed set of lifted states of topological codimension at least two: it has empty interior and
does not disconnect any connected open set. -/
def CodimTwo (A : Set M.LState) : Prop :=
  IsClosed A ∧ interior A = ∅ ∧ ∀ G, IsOpen G → IsPreconnected G → IsPreconnected (G \ A)

/-- Two-sided slimness for the lifted states of all speeds: outside finitely many resonance
hyperplanes of velocities and countably many closed null sets of topological codimension at least
two, every interior state has at most one singularity, simple if present, and every branch is rich
in at least one direction. -/
def LiftedSlimness : Prop :=
  ∃ (P : Set (Submodule ℝ (Conf ι ν))) (C : ℕ → Set M.LState), P.Finite ∧
    (∀ H ∈ P, H < M.velSpace ∧ M.IsResonance H) ∧
    (∀ k, M.CodimTwo (C k) ∧ (Measure.addHaar : Measure M.LState) (C k) = 0) ∧
    ∀ x ∈ M.interiorStates, (∀ H ∈ P, x.2.1 ∉ H) → (∀ k, x ∉ C k) →
      M.AtMostOneSingularity x ∧ ∀ q v, (q 0, v 0) = (x.1, x.2.1) →
        (M.IsURegularTrajectoryOn univ q v ∨ ∃ t₀, M.IsSingularTrajectory q v t₀) →
        M.RichForward q v ∨ M.RichBackward q v

variable {M}

/-- Time reversal of lifted states. -/
def rev (x : M.LState) : M.LState := (x.1, -x.2)

/-- The three kinds of analytic functions in the exceptional family: rank tests for words forward
and backward in time, and singular flow-outs, whose conormals have a nonzero quadratic form. -/
def IsExceptional (O : Set M.LState) (g : M.LState → ℝ) : Prop :=
  IsOpen O ∧ O ⊆ M.interiorStates ∧ AnalyticOnNhd ℝ g O ∧ (∀ x ∈ O, ∃ᶠ y in 𝓝 x, g y ≠ 0) ∧
    ((∃ (m : ℕ) (cs : Fin m → M.Contact), ∀ x ∈ O, FollowsWord cs (x.1, x.2.1) ∧
        (g x = 0 ↔ 1 < neutralDim cs (x.1, x.2.1))) ∨
      (∃ (m : ℕ) (cs : Fin m → M.Contact), ∀ x ∈ O, FollowsWord cs (x.1, -x.2.1) ∧
        (g x = 0 ↔ 1 < neutralDim cs (x.1, -x.2.1))) ∨
      ∀ x ∈ O, g x = 0 → ∃ z ∈ M.velSpace, ∃ w ∈ M.velSpace, M.massInner z w ≠ 0 ∧
        ∀ ξ : M.LState, fderiv ℝ g x ξ = M.massInner z ξ.1 + M.massInner w ξ.2.1)

end Model

end HardBallsBox
