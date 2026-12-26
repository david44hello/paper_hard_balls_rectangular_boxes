-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.ReductionDefs

/-!
# One-sided exclusion: definitions
-/

@[expose] public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν)

/-- One-sided exclusion: every analytic hypersurface of interior states whose conormals have a negative
quadratic form contains a state with a sufficient window in the future. -/
def OneSidedExclusion : Prop :=
  ∀ (W : Set (Conf ι ν × Conf ι ν)) (φ : Conf ι ν × Conf ι ν → ℝ), IsOpen W →
    (∀ x ∈ W, M.UStrict x.1) → AnalyticOnNhd ℝ φ W →
    (∀ x ∈ W, φ x = 0 → M.NegForm (fderiv ℝ φ x)) → (∃ x ∈ W, φ x = 0) →
    ∃ x ∈ W, φ x = 0 ∧ M.HasWindow x

/-- One-sided exclusion holds for all strictly smaller systems of the inductive family. -/
def SmallerExcluded : Prop :=
  ∀ (V : Finset ι) (S : Finset (Fin ν)) (hS : S ⊆ M.box), 2 ≤ V.card →
    (V ≠ Finset.univ ∨ S.Nonempty) → (M.sub V S hS).OneSidedExclusion

/-- A hypersurface with a negative quadratic form that is, in its domain, exactly the set of the states
without a sufficient window in the future. -/
structure IsInsufficiencyWall (W : Set M.LState) (φ : M.LState → ℝ) : Prop where
  isOpen : IsOpen W
  subset : W ⊆ M.interiorStates
  smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ W
  nonempty : ∃ x ∈ W, φ x = 0
  conormal : ∀ x ∈ W, φ x = 0 → ∃ z ∈ M.velSpace, ∃ w ∈ M.velSpace, M.massInner z w < 0 ∧
    M.massInner z x.2.1 = 0 ∧ M.massInner w x.2.1 = 0 ∧
    ∀ ξ : M.LState, fderiv ℝ φ x ξ = M.massInner z ξ.1 + M.massInner w ξ.2.1
  insufficient_iff : ∀ x ∈ W, φ x = 0 ↔ ¬ M.HasWindow (x.1, x.2.1)

end Model

end HardBallsBox
