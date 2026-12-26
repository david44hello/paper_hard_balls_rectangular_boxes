-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Definitions
public import HardBallsBox.Top

/-!
# Objects of the proof of Theorem 7.3

The states that run into a singularity soon, good incoming singular states, companions of an orbit
near a wall, the rate of descent towards a wall along flat vectors, and the published theorem on
semialgebraic sets that is used for the volume of tubes.
-/

@[expose] public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν)

/-- The position `q` with incoming velocity `V` is singular: some contact is active, but there is not
exactly one contact that is hit transversally. -/
def SingularHit (q V : Conf ι ν) : Prop :=
  (∃ c : M.Contact, ‖c.rel q‖ = 2 * M.radius) ∧
    ¬ ∃ c : M.Contact, c.Only q ∧ inner ℝ (c.rel q) (c.e.relVel V) < 0

variable {M}

/-- The state `(q, V)` flies freely for the time `s`, follows the contacts of the list with the
flight times after them, and the last flight ends in a singular hit. Its incoming state there is
`endState q V s l`. -/
def EndsSingular : Conf ι ν → Conf ι ν → ℝ → List (M.Contact × ℝ) → Prop
  | q, V, s, [] => 0 < s ∧ (∀ u ∈ Ioo 0 s, M.UStrict (q + u • V)) ∧ M.SingularHit (q + s • V) V
  | q, V, s, a :: l => 0 < s ∧ (∀ u ∈ Ioo 0 s, M.UStrict (q + u • V)) ∧ a.1.Only (q + s • V) ∧
      inner ℝ (a.1.rel (q + s • V)) (a.1.e.relVel V) < 0 ∧
      EndsSingular (q + s • V) (a.1.out (q + s • V) V) a.2 l

variable (M) in
/-- The interior states that run into a singularity after at most `N` regular collisions, with a first
free flight of length at least `ℓ₀` and a total path of length at most `ℓ₁`. -/
def singularSoon (N : ℕ) (ℓ₀ ℓ₁ : ℝ) : Set M.LState :=
  {x ∈ M.interiorStates | ∃ (s : ℝ) (l : List (M.Contact × ℝ)), EndsSingular x.1 x.2.1 s l ∧
    l.length ≤ N ∧ ℓ₀ ≤ s * M.massNorm x.2.1 ∧ totalTime s l * M.massNorm x.2.1 ≤ ℓ₁}

variable (M) in
/-- The incoming singular states of energy `1/2` at the end of a free flight. -/
def incomingSingular : Set (Conf ι ν × Conf ι ν) :=
  {z | z.2 ∈ M.velSpace ∧ M.kinetic z.2 = 1 / 2 ∧ M.UAdmissible z.1 ∧ M.SingularHit z.1 z.2 ∧
    ∀ c : M.Contact, ‖c.rel z.1‖ = 2 * M.radius →
      inner ℝ (c.rel z.1) (c.e.relVel z.2) ≤ 0 ∧ c.e.relVel z.2 ≠ 0}

variable (M) in
/-- A good incoming singular state: it is simple, its past is regular and sufficient, there is a branch
of the trajectory after the singularity, every branch has a regular and sufficient future, and at a
double collision no order of the reflections runs into a tangency. -/
def GoodIncoming (z : Conf ι ν × Conf ι ν) : Prop :=
  z ∈ M.incomingSection ∧ M.BackwardSufficient z ∧ (∃ V', M.IsBranch z.1 z.2 V') ∧
    (∀ V', M.IsBranch z.1 z.2 V' → M.ForwardSufficient (z.1, V')) ∧ M.NoInternalTangency z.1 z.2

variable (M) in
/-- `(q, v)` is a regular trajectory over the times in `I` that passes through the lifted state `x` at
the time `0`. -/
def Through (I : Set ℝ) (q v : ℝ → Conf ι ν) (x : M.LState) : Prop :=
  M.IsURegularTrajectoryOn I q v ∧ q 0 = x.1 ∧ v 0 = x.2.1

/-- A companion on the wall `φ = 0` of the orbit with the positions `q`, up to the time `t₁`: its
positions stay within the distance `η`. -/
def WallCompanion (φ : M.LState → ℝ) (x₁ : M.LState) (ρ η t₁ : ℝ) (q : ℝ → Conf ι ν) : Prop :=
  ∃ x ∈ Metric.ball x₁ ρ, φ x = 0 ∧ ∃ q' v', M.Through (Icc 0 t₁) q' v' x ∧
    ∀ t ∈ Icc 0 t₁, M.massNorm (q' t - q t) ≤ η

/-- A companion of the orbit with the positions `q` that has its first singularity at the time `t₀`:
its positions stay within the distance `η` until then. -/
def SingularCompanion (x₁ : M.LState) (ρ η t₀ : ℝ) (q : ℝ → Conf ι ν) : Prop :=
  ∃ p ∈ Metric.ball x₁ ρ, ∃ q' v', M.Through (Ico 0 t₀) q' v' p ∧
    (¬ ∃ q'' v'', M.Through (Icc 0 t₀) q'' v'' p) ∧
    ∀ t ∈ Ico 0 t₀, M.massNorm (q' t - q t) ≤ η

/-- The function `φ` decreases at the state `x` at least at the rate `r` along tangent vectors whose
spatial part stays bounded by `1` as long as the orbit of `x` is regular. -/
def HasRate (φ : M.LState → ℝ) (r : ℝ) (x : M.LState) : Prop :=
  ∀ t₁ > (0 : ℝ), ∀ q v, M.Through (Icc 0 t₁) q v x →
    ∃ ξ : M.LState, fderiv ℝ φ x ξ ≤ -r ∧ M.massNorm ξ.1 ≤ 1 ∧
      ∀ t ≤ t₁, ∀ A, M.IsTangent q v t A → M.massNorm (A (ξ.1, ξ.2.1)).1 ≤ 1

end Model

end HardBallsBox
