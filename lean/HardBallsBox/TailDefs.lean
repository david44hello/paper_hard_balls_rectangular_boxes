-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Definitions
public import HardBallsBox.WallDefs

/-!
# Non-rich tails on the singular sections and the published theorems on factors
-/

@[expose] public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν)

/-- The simple outgoing singular states with a regular forward orbit that is not rich. -/
def nonrichOutgoing : Set (Conf ι ν × Conf ι ν) :=
  {x ∈ M.outgoingSection | ∃ q v, M.IsForwardOrbit q v x ∧ ¬ M.RichForward q v}

section Kinds

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {ν : ℕ}

/-- Changes the signs of the coordinates on the axis `s`. -/
noncomputable def signFlip (s : Fin ν) (σ : ι → ℤˣ) (q : Conf ι ν) :
    Conf (Finset.univ : Finset ι) ν := fun i =>
  WithLp.toLp 2 fun s' => if s' = s then ((σ i : ℤ) : ℝ) * q i s' else q i s'

/-- Half of the relative vector `q_i - ε q_j` of two balls, as a configuration of two balls with the
centre of mass at the origin. -/
noncomputable def relHalf (i : ι) (ε : Fin ν → ℤˣ) (j : ι) (q : Conf ι ν) :
    Conf (Finset.univ : Finset ι) ν := fun l =>
  WithLp.toLp 2 fun s => (if (l : ι) = i then (1 : ℝ) else -1) *
    ((q i s - ((ε s : ℤ) : ℝ) * q j s) / 2)

end Kinds

end Model

end HardBallsBox
