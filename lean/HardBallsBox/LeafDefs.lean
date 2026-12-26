-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.SlimDefs

/-!
# Leaves that avoid a closed set of states: definitions

The data on one side of time that are used to show that the states with two non-rich tails do not
separate: a closed set of states, a field of flat subspaces, and leaves of the size `ε` that avoid
the closed set, outside sets of small volume.
-/

@[expose] public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν)

/-- An analytic hypersurface of interior states whose conormals have a negative quadratic form. -/
def IsNegHypersurface (K : Set (Conf ι ν × Conf ι ν)) : Prop :=
  ∃ (W : Set (Conf ι ν × Conf ι ν)) (φ : Conf ι ν × Conf ι ν → ℝ), IsOpen W ∧
    (∀ x ∈ W, M.UStrict x.1) ∧ AnalyticOnNhd ℝ φ W ∧
    (∀ x ∈ W, φ x = 0 → M.NegForm (fderiv ℝ φ x)) ∧ K = {x ∈ W | φ x = 0}

/-- A leaf through the state `y`: the graph of a function `V` over the ball of radius `r` around the
position of `y` that avoids the set `S`. Minus its derivative is a symmetric operator that is a
small multiple of the identity on the flat space `N` of the state and has uniform bounds on the
orthogonal complement. -/
def LeafAt (S : Set (Conf ι ν × Conf ι ν)) (N : Conf ι ν × Conf ι ν → Submodule ℝ (Conf ι ν))
    (c C₀ : ℝ) (y : Conf ι ν × Conf ι ν) (r : ℝ) : Prop :=
  ∃ V : Conf ι ν → Conf ι ν, ContDiffOn ℝ 2 V (Metric.ball y.1 r) ∧ V y.1 = y.2 ∧
    ∀ u ∈ Metric.ball y.1 r, (u, V u) ∉ S ∧ ∃ (A : Conf ι ν →ₗ[ℝ] Conf ι ν) (α : ℝ), 0 < α ∧ α ≤ 1 ∧
      (∀ w, fderiv ℝ V u w = -A w) ∧ M.SlopeLike (N (u, V u)) A α c C₀

/-- One side of time near the state `x₀`: the set `S` is closed near `x₀` and null on the analytic
hypersurfaces with a negative quadratic form, the flat spaces `N` depend in a closed way on the
state, and through all states outside sets of small volume there are leaves that avoid `S`. -/
structure LeafData (S : Set (Conf ι ν × Conf ι ν))
    (N : Conf ι ν × Conf ι ν → Submodule ℝ (Conf ι ν)) (x₀ : Conf ι ν × Conf ι ν) (ρ c C₀ : ℝ) :
    Prop where
  pos : 0 < ρ
  slope_pos : 0 < c
  strict : ∀ x ∈ Metric.ball x₀ ρ, M.UStrict x.1
  isOpen_diff : IsOpen (Metric.ball x₀ ρ \ S)
  thin : ∀ K, M.IsNegHypersurface K →
    μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1] {x ∈ K ∩ Metric.ball x₀ ρ | x ∈ S} = 0
  flat_closed : ∀ x ∈ Metric.ball x₀ ρ, ∀ (y : ℕ → Conf ι ν × Conf ι ν) (w : ℕ → Conf ι ν)
    (w₀ : Conf ι ν), Tendsto y atTop (𝓝 x) → (∀ n, w n ∈ N (y n)) → Tendsto w atTop (𝓝 w₀) →
      w₀ ∈ N x
  leaves : ∃ H : ℕ → Set (Conf ι ν × Conf ι ν), (∀ i, M.IsPosHypersurface (H i)) ∧
    ∃ ρ₀ > (0 : ℝ), ∀ ρ' ∈ Ioc 0 ρ₀, ∀ K > (0 : ℝ),
      SmallNear (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) (Metric.ball x₀ ρ')
        (fun ε => {y | ¬ M.LeafAt S N c C₀ y (K * ε)}) H

variable {M}

/-- The state `y` is reached from `x` along the contacts `cs` in the time `b`. -/
def AlongWord (cs : List M.Contact) (b : ℝ) (x y : Conf ι ν × Conf ι ν) : Prop :=
  ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows x.1 x.2 s l ∧ l.map Prod.fst = cs ∧
    totalTime s l = b ∧ endState x.1 x.2 s l = y

/-- The states that the word `cs` carries in the time `b` to the set `S`. -/
def prefixSet (cs : List M.Contact) (b : ℝ) (S : Set (Conf ι ν × Conf ι ν)) :
    Set (Conf ι ν × Conf ι ν) :=
  {x | ∀ y, AlongWord cs b x y → y ∈ S}

open Classical in
/-- The vectors `w` whose parallel displacement stays parallel along the word `cs` during the time `b`
and arrives in the flat space of the final state. -/
noncomputable def prefixSpace (cs : List M.Contact) (b : ℝ)
    (N : Conf ι ν × Conf ι ν → Submodule ℝ (Conf ι ν)) (x : Conf ι ν × Conf ι ν) :
    Submodule ℝ (Conf ι ν) :=
  if h : ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows x.1 x.2 s l ∧ l.map Prod.fst = cs ∧
      totalTime s l = b then
    ((N (endState x.1 x.2 h.choose h.choose_spec.choose)).prod ⊥).comap
      ((tangentMap x.1 x.2 h.choose h.choose_spec.choose).comp (LinearMap.inl ℝ _ _))
  else ⊥

/-- For sets near `x₀` that are open and cover together, in a product box, the complement of `S`:
almost every slice in the directions of the positions belongs to one of them. -/
def SlicesTrivial (S : Set (Conf ι ν × Conf ι ν)) (x₀ : Conf ι ν × Conf ι ν) (ρ : ℝ) : Prop :=
  ∀ Q B : Set (Conf ι ν), IsOpen Q → Convex ℝ Q → IsOpen B → Q ×ˢ B ⊆ Metric.ball x₀ ρ →
    ∀ A A' : Set (Conf ι ν × Conf ι ν), IsOpen A → IsOpen A' → Disjoint A A' →
      (Q ×ˢ B) \ S ⊆ A ∪ A' →
      ∀ᵐ v ∂(Measure.addHaar : Measure (Conf ι ν)), v ∈ B →
        (∀ᵐ q ∂(Measure.addHaar : Measure (Conf ι ν)), q ∈ Q → (q, v) ∈ A) ∨
          ∀ᵐ q ∂(Measure.addHaar : Measure (Conf ι ν)), q ∈ Q → (q, v) ∈ A'

variable (M) in
/-- A skew operator whose rotation field `V ↦ A V` is orthogonal to the flat spaces `F V`. -/
def RotatesFlat (F : Conf ι ν → Submodule ℝ (Conf ι ν)) (A : Conf ι ν →ₗ[ℝ] Conf ι ν) : Prop :=
  (∀ u w, M.massInner (A u) w = -M.massInner u (A w)) ∧
    ∀ V, ∀ w ∈ F V, M.massInner w (A V) = 0

variable (M) in
/-- From every state near `x₀` a small change of the position and a small rotation of the velocity, with a
rotation field that is orthogonal to the flat spaces, lead to a state outside `S`. -/
def RotationEscapes (S : Set (Conf ι ν × Conf ι ν)) (F : Conf ι ν → Submodule ℝ (Conf ι ν))
    (x₀ : Conf ι ν × Conf ι ν) (ρ : ℝ) : Prop :=
  ∀ x ∈ Metric.ball x₀ ρ, ∀ η > (0 : ℝ), ∃ (q' : Conf ι ν) (A : Conf ι ν →ₗ[ℝ] Conf ι ν)
    (γ : ℝ → Conf ι ν), ‖q' - x.1‖ < η ∧ M.RotatesFlat F A ∧ γ 0 = x.2 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (A (γ t)) (Icc 0 1) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - x.2‖ < η) ∧ (q', γ 1) ∉ S

end Model

end HardBallsBox
