-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Definitions
public import HardBallsBox.Neutral

/-!
# Regular words with flight times and their tangent maps

A contact is a collision symbol together with a lattice shift. A state follows a list of contacts
with given flight times when the free flights touch nothing, each flight ends in exactly one
contact, transversally, and the velocity is reflected there. The tangent map of such a segment is
the product of the free flights `(p, w) ↦ (p + s w, w)` and of the collision maps, which consist of
the reflection and the curvature kick.
-/

@[expose] public section

namespace HardBallsBox

open Set
open scoped BigOperators

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν)

variable {M}

/-- The state at the end. -/
noncomputable def endState : Conf ι ν → Conf ι ν → ℝ → List (M.Contact × ℝ) → Conf ι ν × Conf ι ν
  | q, V, s, [] => (q + s • V, V)
  | q, V, s, a :: l => endState (q + s • V) (a.1.out (q + s • V) V) a.2 l

variable (M) in
/-- `A` is the derivative at time `t` of the unfolded flow along the regular trajectory `(q, v)`:
all nearby states have a regular trajectory over the times between `0` and `t`, and the state at
time `t` is a function of the initial state with derivative `A`. -/
def IsUFlowDerivative (q v : ℝ → Conf ι ν) (t : ℝ)
    (A : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν)) : Prop :=
  ∃ F : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν, HasFDerivAt F A (q 0, v 0) ∧
    ∀ᶠ y in nhds (q 0, v 0), ∃ q' v' : ℝ → Conf ι ν, M.IsURegularTrajectoryOn (uIcc 0 t) q' v' ∧
      (q' 0, v' 0) = y ∧ (q' t, v' t) = F y

end Model

end HardBallsBox
