-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Definitions
public import HardBallsBox.Defs

/-!
# The unfolded system

The rooftop folding map, the unfolded configuration space with its cylindric scatterers, collision
symbols `(i, j, ε)`, their normal spaces, the signed collision graph, the orthogonal
non-splitting property and regular trajectories of the unfolded system.
-/

@[expose] public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators

/-- The rooftop folding map `φ_a(x) = dist(x, 2 a ℤ)`. -/
noncomputable def fold (a x : ℝ) : ℝ := ⨅ n : ℤ, |x - 2 * n * a|

namespace Model

variable {ι : Type*} {ν : ℕ} (M : Model ι ν)

/-- Folding of lifted configurations: the rooftop map on every axis with walls, the identity on
the periodic axes. -/
noncomputable def foldConf (q : Conf ι ν) : Conf ι ν := fun i =>
  WithLp.toLp 2 fun s => if s ∈ M.box then fold (M.width s) (q i s) else q i s

variable {M}

variable (M)

end Model

end HardBallsBox
