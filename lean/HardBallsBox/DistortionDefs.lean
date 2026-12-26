-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Definitions
public import HardBallsBox.TailDefs

/-!
# Two-point coordinates, the Jacobian of the final position and uniform sufficient windows
-/

@[expose] public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- The block `u ↦ (A (0, u)).1` of a tangent map: the variation of the final position for a variation
of the initial velocity. -/
noncomputable def posBlock (A : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)) :
    Conf ι ν →ₗ[ℝ] Conf ι ν :=
  (LinearMap.fst ℝ _ _).comp (A.comp (LinearMap.inr ℝ _ _))

open Classical in
/-- The absolute value of the Jacobian of the position at the time `t` as a function of the initial
velocity, at fixed initial position; zero when the state has no regular segment up to `t` that ends
in the interior. -/
noncomputable def posJac (M : Model ι ν) (t : ℝ) (x : Conf ι ν × Conf ι ν) : ℝ :=
  if h : ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows x.1 x.2 s l ∧ totalTime s l = t then
    |LinearMap.det (posBlock (tangentMap x.1 x.2 h.choose h.choose_spec.choose))|
  else 0

variable (M) in
/-- The interior states, with an arbitrary total momentum, that have a regular segment up to the time `t`
that ends in the interior. -/
def regularTo (t : ℝ) : Set (Conf ι ν × Conf ι ν) :=
  {x | M.UStrict x.1 ∧ ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows x.1 x.2 s l ∧
    totalTime s l = t}

open Classical in
/-- The two-point coordinates of a state for the horizon `t`: its position and its displacement up to
the time `t`. -/
noncomputable def twoPoint (M : Model ι ν) (t : ℝ) (x : Conf ι ν × Conf ι ν) :
    Conf ι ν × Conf ι ν :=
  (x.1, if h : ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows x.1 x.2 s l ∧ totalTime s l = t then
    (endState x.1 x.2 h.choose h.choose_spec.choose).1 - x.1 else 0)

variable (M) in
/-- The velocity without the common drift of all balls along the axes without walls. -/
noncomputable def internalFun (V : Conf ι ν) : Conf ι ν := fun i =>
  WithLp.toLp 2 fun s =>
    V i s - if s ∈ M.box then 0 else (∑ j, M.mass j * V j s) / ∑ j, M.mass j

variable (M) in
/-- The velocity without the common drift, as an element of the velocity space. -/
noncomputable def internal [Nonempty ι] (V : Conf ι ν) : M.velSpace :=
  ⟨M.internalFun V, by
    have hm : 0 < ∑ i, M.mass i := Finset.sum_pos (fun i _ => M.mass_pos i) Finset.univ_nonempty
    intro s hs
    simp only [internalFun, hs, ite_false, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    field_simp
    ring⟩

variable (M) in
/-- The lifted state with the same position and without the common drift. -/
noncomputable def restState [Nonempty ι] (x : Conf ι ν × Conf ι ν) : M.LState :=
  (x.1, M.internal x.2)

variable (M) in
/-- The speed without the common drift, in the mass metric. -/
noncomputable def speed (x : Conf ι ν × Conf ι ν) : ℝ := M.massNorm (M.internalFun x.2)

variable (M) in
/-- `(q, v)` is a regular trajectory over the times in `I` that passes through the state `x`, which may
have an arbitrary total momentum, at the time `0`. -/
def OrbitOf (I : Set ℝ) (q v : ℝ → Conf ι ν) (x : Conf ι ν × Conf ι ν) : Prop :=
  M.IsURegularTrajectoryOn I q v ∧ (q 0, v 0) = x

variable (M) in
/-- The state follows a word whose neutral space is spanned by the velocity without the common drift. -/
def HasWindow (x : Conf ι ν × Conf ι ν) : Prop :=
  ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows x.1 x.2 s l ∧
    Word.neutral (wordOf x.1 x.2 s l) x.2 = Submodule.span ℝ {M.internalFun x.2}

variable (M) in
/-- The state `y` is reached from the state `x` along a regular segment of path length `r`, measured
without the common drift. -/
def AfterPath (r : ℝ) (x y : Conf ι ν × Conf ι ν) : Prop :=
  ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows x.1 x.2 s l ∧ totalTime s l * M.speed x = r ∧
    endState x.1 x.2 s l = y

variable (M) in
/-- The number of the steps `1, ..., k` of path length `h` after which the orbit of `x` is in `U`. -/
noncomputable def pathVisits [Nonempty ι] (U : Set M.UPhase) (h : ℝ) (k : ℕ)
    (x : Conf ι ν × Conf ι ν) : ℕ :=
  {i : ℕ | 1 ≤ i ∧ i ≤ k ∧ ∃ y, M.AfterPath (i * h) x y ∧ M.toPhase (M.restState y) ∈ U}.ncard

variable (M) in
/-- A set of positions that does not change when single balls are shifted by periods. -/
def LatticeInvariant (O : Set (Conf ι ν)) : Prop :=
  ∀ n : ι → Fin ν → ℤ, ∀ q ∈ O, (fun i => q i + M.shiftVec (n i)) ∈ O

variable (M) in
/-- The orbit has at the time `s` a window of length `L` that is uniformly sufficient: tangent vectors
orthogonal to the velocity with a nonnegative pairing at its beginning have a pairing of at least
`κ` times the square of their norm at the end, and the spatial part of those with a nonpositive
pairing at the end is contracted by the factor `θ`. -/
def WindowBound (κ θ L : ℝ) (q v : ℝ → Conf ι ν) (s : ℝ) : Prop :=
  M.IsFree q s ∧ M.IsFree q (s + L) ∧ ∀ A, M.IsTangent (shift q s) (shift v s) L A →
    ∀ p ∈ M.velSpace, ∀ u ∈ M.velSpace, M.massInner p (v s) = 0 → M.massInner u (v s) = 0 →
      (0 ≤ M.massInner p u →
        κ * (M.massInner (A (p, u)).1 (A (p, u)).1 + M.massInner (A (p, u)).2 (A (p, u)).2) ≤
          M.massInner (A (p, u)).1 (A (p, u)).2) ∧
      (M.massInner (A (p, u)).1 (A (p, u)).2 ≤ 0 →
        M.massNorm (A (p, u)).1 ≤ θ * M.massNorm p)

/-- `σ` gives at each hit of the orbit the product of the outgoing normal speed and the diameter. -/
def IsHitSpeed (M : Model ι ν) (q v : ℝ → Conf ι ν) (σ : ℝ → ℝ) : Prop :=
  ∀ (t : ℝ) (c : M.Contact), c.Only (q t) → σ t = inner ℝ (c.rel (q t)) (c.e.relVel (v t))

end Model

/-- A flow is mixing for the measure `μ`. -/
def MixingFlow {X : Type*} [MeasurableSpace X] (μ : Measure X) (T : ℝ → X → X) : Prop :=
  ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
    Tendsto (fun t => μ (A ∩ T t ⁻¹' B)) atTop (𝓝 (μ A * μ B))

/-- The segment from `Ψ x` to `Ψ x + τ a` has a continuous lift in `Ω` that leads from `x` to `y`. -/
def LiftsTo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Ψ : E → E) (Ω : Set E) (a x y : E)
    (τ : ℝ) : Prop :=
  ∃ c : ℝ → E, ContinuousOn c (Icc 0 τ) ∧ c 0 = x ∧ c τ = y ∧
    ∀ s ∈ Icc 0 τ, c s ∈ Ω ∧ Ψ (c s) = Ψ x + s • a

/-- The number of visits of the points `f x, ..., f^n x` to `U`. -/
noncomputable def visitCount {X : Type*} (f : X → X) (U : Set X) (n : ℕ) (x : X) : ℕ :=
  {i : ℕ | 1 ≤ i ∧ i ≤ n ∧ f^[i] x ∈ U}.ncard

end HardBallsBox
