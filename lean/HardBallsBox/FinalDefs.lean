-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.ModeDefs

/-!
# The states with two non-rich tails: definitions
-/

@[expose] public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν)

/-- The set is covered by countably many closed null sets of topological codimension at least two. -/
def SlimCovered (Z : Set M.LState) : Prop :=
  ∃ C : ℕ → Set M.LState,
    (∀ k, M.CodimTwo (C k) ∧ (Measure.addHaar : Measure M.LState) (C k) = 0) ∧ Z ⊆ ⋃ k, C k

/-- At all times at which no contact is active the ranks of the words in the future and in the past are
generic. -/
def GenericOrbit (q v : ℝ → Conf ι ν) : Prop :=
  ∀ t, M.UStrict (q t) → M.GenericRanks (q t, v t) ∧ M.GenericRanks (q t, -v t)

/-- `(q, v)` is a regular trajectory through the state `x` that is rich in no direction of time, with
infinitely many collisions in both directions. -/
def NonrichOrbit (q v : ℝ → Conf ι ν) (x : M.LState) : Prop :=
  M.IsURegularTrajectoryOn univ q v ∧ (q 0, v 0) = (x.1, x.2.1) ∧ ¬ M.RichForward q v ∧
    ¬ M.RichBackward q v ∧ (∀ a : ℝ, (M.symbolsOn (Ioi a) q v).Nonempty) ∧
    ∀ a : ℝ, (M.symbolsOn (Iio a) q v).Nonempty

end Model

end HardBallsBox
