-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Definitions
public import HardBallsBox.Virtual
public import HardBallsBox.Proofs.Slopes
public import HardBallsBox.Proofs.Stable

/-!
# The unfolded flow: measure, flow, sufficiency, singular sections

The phase space of the unfolded reduced system with its normalized Liouville measure, the unfolded
billiard flow modulo null sets, folding of velocities, sufficient and rich time intervals, the
sections of simple singular states with their null sets, and the uniform collision bound.
-/

@[expose] public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace Model

variable {ι : Type*} {ν : ℕ} (M : Model ι ν)

variable [Fintype ι]

/-- The unfolded phase space `Q̃ × S^{d-1}` of energy `1/2`. -/
def uphaseSpace : Set M.UPhase := {x | x.1 ∈ M.uconfSpace ∧ M.kinetic x.2.1 = 1 / 2}

/-- The sign of the slope of the rooftop map to the right of `x`. -/
noncomputable def foldSign (a x : ℝ) : ℝ := if Even ⌊x / a⌋ then 1 else -1

/-- The folded velocity: the coordinates on the axes with walls get the signs of the sheet. -/
noncomputable def foldVel (q V : Conf ι ν) : Conf ι ν := fun i =>
  WithLp.toLp 2 fun s => if s ∈ M.box then foldSign (M.width s) (q i s) * V i s else V i s

variable {M}

/-- The folded state. -/
noncomputable def foldState (M : Model ι ν) (q V : Conf ι ν) : Conf ι ν × Conf ι ν :=
  (M.foldConf q, M.foldVel q V)

variable [LinearOrder ι]

variable (M) in
/-- The same bound for the physical system. -/
def PhysicalCollisionBound (N₀ : ℕ) (ε₀ : ℝ) : Prop :=
  ∀ (q v : ℝ → Conf ι ν) (a b : ℝ), M.IsRegularTrajectoryOn (Icc a b) q v → v a ∈ M.velSpace →
    M.kinetic (v a) = 1 / 2 → ∀ τ : ℕ → ℝ, (∀ i < N₀, τ i ∈ Icc a b ∧ ∃ c, M.Active (q (τ i)) c) →
    (∀ i, i + 1 < N₀ → τ i < τ (i + 1) ∧ ∀ t ∈ Ioo (τ i) (τ (i + 1)), ∀ c, ¬ M.Active (q t) c) →
    ∃ i, i + 1 < N₀ ∧ ε₀ ≤ τ (i + 1) - τ i

end Model

end HardBallsBox
