-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Definitions
public import Mathlib

/-!
# Hard balls in rectangular boxes and mixed periodic containers: the model

The objects of the paper's Section 1: the mixed container, the reduced configuration space (a
quotient by lattice translations and by common translations along the periodic axes), the active
constraints and their inward unit normals in the mass metric, the finite inductive family, the
standing Hypothesis (H), regular billiard trajectories, the billiard flow (defined modulo null
sets), the normalized Liouville measure, and the four dynamical conclusions of the main theorem.
-/

@[expose] public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace Model

variable {ι : Type*} {ν : ℕ} (M : Model ι ν)

/-! ### Velocities, regular trajectories and the flow -/

/-- The phase space `M = Q × S^{d-1}` of energy `1/2`. -/
def phaseSpace [Fintype ι] : Set M.Phase := {x | x.1 ∈ M.confSpace ∧ M.kinetic x.2.1 = 1 / 2}

end Model

/-! ### Ergodic, `K` and Bernoulli flows -/

section Flows

variable {X : Type*} [MeasurableSpace X]

end Flows

end HardBallsBox
