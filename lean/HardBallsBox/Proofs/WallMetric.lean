-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Definitions
public import Mathlib

/-!
# Positive independence implies the metric non-degeneracy

When some direction points strictly out of all walls that touch a point, then near this point the distance
to the intersection of some of these walls is bounded by a multiple of the largest distance to one of
them: the opposite direction leads into all walls with a speed that is bounded below.
-/

public section

namespace HardBallsBox

open Set Filter Topology
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ}

/-- The gradient inequality of a convex function. -/
theorem locm_gradient_le {f : E → ℝ} {y g : E} (hf : ConvexOn ℝ univ f) (hg : HasGradientAt f g y)
    (z : E) : f y + inner ℝ g (z - y) ≤ f z := by
  have h1 : HasDerivAt (fun t : ℝ => f (y + t • (z - y))) (inner ℝ g (z - y)) 0 := by
    have h2 : HasFDerivAt f (InnerProductSpace.toDual ℝ E g) (y + (0 : ℝ) • (z - y)) := by
      rw [zero_smul, add_zero]
      exact hg
    have h3 : HasDerivAt (fun t : ℝ => y + t • (z - y)) (z - y) 0 := by
      have h4 := ((hasDerivAt_id (0 : ℝ)).smul_const (z - y)).const_add y
      simpa using h4
    exact h2.comp_hasDerivAt (0 : ℝ) h3
  have h6 : ∀ t ∈ Ioo (0 : ℝ) 1, (f (y + t • (z - y)) - f y) / t ≤ f z - f y := by
    intro t ht
    have h7 := hf.2 (mem_univ y) (mem_univ z) (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have h8 : (1 - t) • y + t • z = y + t • (z - y) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [h8, smul_eq_mul, smul_eq_mul] at h7
    rw [div_le_iff₀ ht.1]
    linarith
  have h9 := h1.tendsto_slope_zero_right
  have h10 : inner ℝ g (z - y) ≤ f z - f y := by
    refine le_of_tendsto h9 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have := h6 t ht
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    rwa [inv_mul_eq_div]
  linarith

/-- Walls through `x` that a direction `u` leaves strictly are non-degenerate near `x`. -/
theorem locm_nondegenerate {f : Fin n → E → ℝ} {g : Fin n → E → E} (hf : ∀ k, ConvexOn ℝ univ (f k))
    (hg : ∀ k x, HasGradientAt (f k) (g k x) x) (hgc : ∀ k, Continuous (g k)) {x u : E}
    (hx : ∀ k, f k x = 0) (hu : ∀ k, 0 < inner ℝ (g k x) u) :
    ∃ (U : Set E) (C : ℝ), IsOpen U ∧ x ∈ U ∧ 0 < C ∧ NondegenerateWalls f U C := by
  -- a common lower bound `η` of the speeds and a common bound `G` of the gradients near `x`
  obtain ⟨η, hη, hηk⟩ : ∃ η > (0 : ℝ), ∀ k, η < inner ℝ (g k x) u := by
    rcases isEmpty_or_nonempty (Fin n) with h | h
    · exact ⟨1, one_pos, fun k => h.elim k⟩
    · obtain ⟨k₀, hk₀⟩ := Finite.exists_min fun k => inner ℝ (g k x) u
      exact ⟨inner ℝ (g k₀ x) u / 2, half_pos (hu k₀), fun k =>
        (half_lt_self (hu k₀)).trans_le (hk₀ k)⟩
  obtain ⟨G, hG, hGk⟩ : ∃ G > (0 : ℝ), ∀ k, ‖g k x‖ < G := by
    refine ⟨∑ k, ‖g k x‖ + 1, by positivity, fun k => ?_⟩
    have := Finset.single_le_sum (fun j _ => norm_nonneg (g j x)) (Finset.mem_univ k)
    linarith
  have hev : ∀ᶠ y in 𝓝 x, ∀ k, η < inner ℝ (g k y) u ∧ ‖g k y‖ < G := by
    refine eventually_all.2 fun k => ?_
    have h1 : ContinuousAt (fun y => inner ℝ (g k y) u) x := by
      have := hgc k
      fun_prop
    exact (h1.eventually_const_lt (hηk k)).and ((hgc k).norm.continuousAt.eventually_lt_const (hGk k))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hu1 : 0 < ‖u‖ + 1 := by positivity
  have hfc : ∀ k, Continuous (f k) := fun k =>
    continuous_iff_continuousAt.2 fun y => (hg k y).continuousAt
  have hsmall : ∀ᶠ y in 𝓝 x, ∀ k, f k y < η * (ρ / 2) / (‖u‖ + 1) := by
    refine eventually_all.2 fun k => (hfc k).continuousAt.eventually_lt_const ?_
    rw [hx k]
    positivity
  obtain ⟨ρ', hρ', hball'⟩ := Metric.eventually_nhds_iff_ball.1 hsmall
  refine ⟨Metric.ball x (min (ρ / 2) ρ'), η / (G * (‖u‖ + 1)), Metric.isOpen_ball,
    Metric.mem_ball_self (lt_min (half_pos hρ) hρ'), by positivity, ?_⟩
  rintro I - y hy hy0 ⟨j₀, hj₀, hj₀'⟩
  obtain ⟨k, hk, hmax⟩ := I.exists_max_image (fun k => f k y) ⟨j₀, hj₀⟩
  have hy1 : dist y x < ρ / 2 := (Metric.mem_ball.1 hy).trans_le (min_le_left _ _)
  have hyρ : y ∈ Metric.ball x ρ := Metric.mem_ball.2 (hy1.trans (half_lt_self hρ))
  have hpos : 0 < f k y := hj₀'.trans_le (hmax j₀ hj₀)
  refine ⟨k, hk, ?_⟩
  set t := f k y / η with ht
  have ht0 : 0 < t := div_pos hpos hη
  have hlt : f k y < η * (ρ / 2) / (‖u‖ + 1) :=
    hball' y (Metric.mem_ball.2 ((Metric.mem_ball.1 hy).trans_le (min_le_right _ _))) k
  have htu : t * (‖u‖ + 1) < ρ / 2 := by
    rw [lt_div_iff₀ hu1] at hlt
    rw [ht, div_mul_eq_mul_div, div_lt_iff₀ hη]
    linarith
  -- the point `y - t u` lies in all walls of `I`
  have hz : y - t • u ∈ {z | ∀ j ∈ I, f j z ≤ 0} := by
    intro j hj
    have h1 : y - t • u ∈ Metric.ball x ρ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have h2 : ‖y - t • u - x‖ ≤ ‖y - x‖ + ‖t • u‖ := by
        rw [sub_right_comm]
        exact norm_sub_le _ _
      rw [norm_smul, Real.norm_of_nonneg ht0.le] at h2
      rw [dist_eq_norm] at hy1
      nlinarith
    have h3 := locm_gradient_le (hf j) (hg j (y - t • u)) y
    rw [sub_sub_cancel, inner_smul_right] at h3
    have h4 := (hball _ h1 j).1
    have h5 : f j y ≤ t * η := by
      rw [ht, div_mul_cancel₀ _ hη.ne']
      exact hmax j hj
    nlinarith
  have h6 : Metric.infDist y {z | ∀ j ∈ I, f j z ≤ 0} ≤ t * ‖u‖ := by
    refine (Metric.infDist_le_dist_of_mem hz).trans ?_
    rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg ht0.le]
  -- the distance to the wall `k` is at least `f k y / G`
  have h7 : f k y / G ≤ Metric.infDist y {z | f k z ≤ 0} := by
    refine (Metric.le_infDist ⟨_, hz k hk⟩).2 fun z hz' => ?_
    have h8 := locm_gradient_le (hf k) (hg k y) z
    have h9 : -(‖g k y‖ * ‖z - y‖) ≤ inner ℝ (g k y) (z - y) :=
      neg_le_of_abs_le (abs_real_inner_le_norm _ _)
    have h10 : ‖g k y‖ * ‖z - y‖ ≤ G * ‖z - y‖ :=
      mul_le_mul_of_nonneg_right (hball y hyρ k).2.le (norm_nonneg _)
    rw [div_le_iff₀ hG, dist_comm, dist_eq_norm]
    have h11 : f k z ≤ 0 := hz'
    linarith
  refine le_trans ?_ h7
  have h12 : η / (G * (‖u‖ + 1)) * Metric.infDist y {z | ∀ j ∈ I, f j z ≤ 0} ≤
      η / (G * (‖u‖ + 1)) * (t * (‖u‖ + 1)) :=
    mul_le_mul_of_nonneg_left (h6.trans (by nlinarith)) (by positivity)
  refine h12.trans (le_of_eq ?_)
  rw [ht]
  field_simp

end HardBallsBox
