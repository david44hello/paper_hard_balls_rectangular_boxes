-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.ExclusionDefs

/-!
# Two-sided slimness on regular orbits: definitions

Sets that are small near given hypersurfaces, hypersurfaces with a positive quadratic form, states that
come near a singularity, slopes of leaves, and leaves on which the final position is fixed.
-/

@[expose] public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

/-- The sets `Bad ε` have volume `O(ε)` in `B`, and volume `o(ε)` near every closed set that is null on
the hypersurfaces `K i`: when the closed sets `F j` decrease to such a set, the volume of `Bad ε` in
`F j` is at most `δ ε` for a suitable `j` and all small `ε`. -/
def SmallNear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (B : Set E) (Bad : ℝ → Set E) (K : ℕ → Set E) : Prop :=
  (∃ K₀ : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, μ (B ∩ Bad ε) ≤ ENNReal.ofReal (K₀ * ε)) ∧
    ∀ F : ℕ → Set E, (∀ j, IsClosed (F j)) → Antitone F →
      (∀ i, μH[(Module.finrank ℝ E : ℝ) - 1] {y ∈ K i ∩ closure B | ∀ j, y ∈ F j} = 0) →
      ∀ δ > (0 : ℝ), ∃ j, ∀ᶠ ε : ℝ in 𝓝[>] 0, μ (B ∩ F j ∩ Bad ε) ≤ ENNReal.ofReal (δ * ε)

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν)

/-- An analytic hypersurface of interior states whose conormals have a positive quadratic form. -/
def IsPosHypersurface (K : Set (Conf ι ν × Conf ι ν)) : Prop :=
  ∃ (W : Set (Conf ι ν × Conf ι ν)) (φ : Conf ι ν × Conf ι ν → ℝ), IsOpen W ∧
    (∀ x ∈ W, M.UStrict x.1) ∧ AnalyticOnNhd ℝ φ W ∧
    (∀ x ∈ W, φ x = 0 → ∃ z w : Conf ι ν, 0 < M.massInner z w ∧
      ∀ ξ : Conf ι ν × Conf ι ν, fderiv ℝ φ x ξ = M.massInner z ξ.1 + M.massInner w ξ.2) ∧
    K = {x ∈ W | φ x = 0}

/-- The common translations of all balls along the axes without walls. -/
def commonSpace : Submodule ℝ (Conf ι ν) where
  carrier := {w | (∀ s ∈ M.box, ∀ i, w i s = 0) ∧ ∀ s ∉ M.box, ∀ i j, w i s = w j s}
  zero_mem' := ⟨fun s _ i => by simp, fun s _ i j => by simp⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨fun s hs i => by simp [ha s hs i, hb s hs i],
      fun s hs i j => by simp [ha' s hs i j, hb' s hs i j]⟩
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    exact ⟨fun s hs i => by simp [ha s hs i], fun s hs i j => by simp [ha' s hs i j]⟩

/-- The span of the velocity and of the common translations. -/
def flatSpace (V : Conf ι ν) : Submodule ℝ (Conf ι ν) := Submodule.span ℝ {V} ⊔ M.commonSpace

variable {M} in
/-- The orbit of `y` comes near a state that runs into a singularity soon, within the distance `C ε`
contracted by the factor `θ` for each visit to `U` before that time. -/
def NearSingular [Nonempty ι] (U : Set M.UPhase) (h θ C : ℝ) (N : ℕ) (ℓ₀ ℓ₁ ε : ℝ)
    (y : Conf ι ν × Conf ι ν) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∃ z, M.AfterPath (k * h) y z ∧ ∃ b, M.restState b ∈ M.singularSoon N ℓ₀ ℓ₁ ∧
    dist z b ≤ C * ε * θ ^ M.pathVisits U h k y

/-- A symmetric operator that is `α` on the subspace `N` and lies between `c` and `C₀` on its orthogonal
complement, in the mass metric. -/
def SlopeLike (N : Submodule ℝ (Conf ι ν)) (A : Conf ι ν →ₗ[ℝ] Conf ι ν) (α c C₀ : ℝ) : Prop :=
  (∀ u w, M.massInner (A u) w = M.massInner u (A w)) ∧ (∀ u ∈ N, A u = α • u) ∧
    ∀ u, (∀ m ∈ N, M.massInner u m = 0) →
      c * M.massInner u u ≤ M.massInner (A u) u ∧ M.massInner (A u) u ≤ C₀ * M.massInner u u

/-- For every horizon `T ≥ T₀` up to which the orbit of `y` is regular, the states with the same position
at the time `T` form a graph over the ball of radius `r` around the position of `y`, all of them are
regular up to the time `T`, and the slopes of the graph have uniform bounds. -/
def GoodLeaf (c C₀ T₀ : ℝ) (y : Conf ι ν × Conf ι ν) (r : ℝ) : Prop :=
  ∀ T ≥ T₀, y ∈ M.regularTo T → ∃ V : Conf ι ν → Conf ι ν, ContDiffOn ℝ 2 V (Metric.ball y.1 r) ∧
    V y.1 = y.2 ∧ ∀ u ∈ Metric.ball y.1 r, (u, V u) ∈ M.regularTo T ∧
      twoPoint M T (u, V u) = (u, y.1 + (twoPoint M T y).2 - u) ∧
      ∃ A : Conf ι ν →ₗ[ℝ] Conf ι ν, (∀ w, fderiv ℝ V u w = -A w) ∧
        M.SlopeLike (M.flatSpace (V u)) A T⁻¹ c C₀

end Model

end HardBallsBox
