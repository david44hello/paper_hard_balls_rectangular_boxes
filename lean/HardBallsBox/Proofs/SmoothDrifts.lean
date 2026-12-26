-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Drifts with a smooth offset

For almost every drift `b` the points `x_i + f(b) + t_i b` of a torus visit a given open set for
infinitely many `i`. A drift for which this fails has, at the scale `1 / t_i`, a ball of drifts next
to it that visit the open set at the index `i`, so it is not a density point of the set of the
drifts that avoid the open set from some index on.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology Metric
open scoped BigOperators ENNReal

/-- The drift argument of Lemma 6.15 with a smooth offset: for almost every drift `b` the points
`x_i + f(b) + t_i b` of a torus visit a given open set for infinitely many `i`, for arbitrary
`x_i`. -/
theorem drifts_null_offset {κ : Type*} [Fintype κ] {O : Set (κ → ℝ)} (hO : IsOpen O)
    (hO0 : O.Nonempty) (x : ℕ → κ → ℝ) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {U : Set (κ → ℝ)} (hU : IsOpen U) {f : (κ → ℝ) → κ → ℝ} (hf : ContDiffOn ℝ 1 f U) :
    volume {b ∈ U | ∀ᶠ i in atTop, ∀ m : κ → ℤ,
      (fun s => x i s + f b s + t i * b s - m s) ∉ O} = 0 := by
  obtain ⟨y₀, hy₀⟩ := hO0
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hO y₀ hy₀
  have hsub : {b ∈ U | ∀ᶠ i in atTop, ∀ m : κ → ℤ,
      (fun s => x i s + f b s + t i * b s - m s) ∉ O} ⊆
      ⋃ N : ℕ, {b ∈ U | ∀ i ≥ N, ∀ m : κ → ℤ,
        (fun s => x i s + f b s + t i * b s - m s) ∉ O} := by
    rintro b ⟨hbU, hb⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 hb
    exact mem_iUnion.2 ⟨N, hbU, hN⟩
  refine measure_mono_null hsub (measure_iUnion_null fun N => ?_)
  set S : Set (κ → ℝ) := {b ∈ U | ∀ i ≥ N, ∀ m : κ → ℤ,
    (fun s => x i s + f b s + t i * b s - m s) ∉ O} with hSdef
  have hdens := IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div
    (volume : Measure (κ → ℝ)) S (2 / ρ)
  have hmemU : ∀ᵐ b ∂(volume : Measure (κ → ℝ)).restrict S, b ∈ U :=
    ae_restrict_of_ae_restrict_of_subset (fun b hb => hb.1) (ae_restrict_mem hU.measurableSet)
  rw [← Measure.restrict_eq_zero, ← ae_eq_bot, ← eventually_false_iff_eq_bot]
  filter_upwards [hdens, hmemU] with b hb hbU
  -- the nearest lattice points give balls near `b`, of comparable size, that miss `S`
  set n : ℕ → κ → ℤ := fun i s => round (x i s + f b s + t i * b s - y₀ s) with hn
  set z : ℕ → κ → ℝ := fun i s => x i s + f b s + t i * b s - y₀ s - n i s with hz
  have hz1 : ∀ i, ‖z i‖ ≤ 1 := fun i => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun s => by
    have := abs_sub_round (x i s + f b s + t i * b s - y₀ s)
    simp only [hz, hn, Real.norm_eq_abs]
    linarith
  have hinv : Tendsto (fun i => (t i)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ht
  have hδ : Tendsto (fun i => ρ / 2 * (t i)⁻¹) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using hinv.const_mul (ρ / 2)
    · filter_upwards [ht.eventually_gt_atTop 0] with i hi
      exact mem_Ioi.2 (by positivity)
  have hlim := hb (l := atTop) (fun i => b - (t i)⁻¹ • z i) (fun i => ρ / 2 * (t i)⁻¹) hδ (by
    filter_upwards [ht.eventually_gt_atTop 0] with i hi
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hi)]
    calc (t i)⁻¹ * ‖z i‖ ≤ (t i)⁻¹ * 1 := by gcongr; exact hz1 i
      _ = 2 / ρ * (ρ / 2 * (t i)⁻¹) := by field_simp)
  -- the offset is almost constant on these balls
  have hcont : ∀ᶠ c in 𝓝 b, dist (f c) (f b) < ρ / 2 :=
    (hf.continuousOn.continuousAt (hU.mem_nhds hbU)).eventually (ball_mem_nhds _ (half_pos hρ))
  obtain ⟨ε, hε, hεball⟩ := Metric.eventually_nhds_iff.1 hcont
  have hsmall : ∀ᶠ i in atTop, (1 + ρ / 2) * (t i)⁻¹ < ε := by
    have : Tendsto (fun i => (1 + ρ / 2) * (t i)⁻¹) atTop (𝓝 0) := by
      simpa using hinv.const_mul (1 + ρ / 2)
    exact this.eventually (gt_mem_nhds hε)
  have hzero : ∀ᶠ i in atTop, volume (S ∩ Metric.closedBall (b - (t i)⁻¹ • z i)
      (ρ / 2 * (t i)⁻¹)) / volume (Metric.closedBall (b - (t i)⁻¹ • z i) (ρ / 2 * (t i)⁻¹)) =
        0 := by
    filter_upwards [ht.eventually_gt_atTop 0, eventually_ge_atTop N, hsmall] with i hi him his
    have hempty : S ∩ Metric.closedBall (b - (t i)⁻¹ • z i) (ρ / 2 * (t i)⁻¹) = ∅ := by
      refine eq_empty_iff_forall_notMem.2 ?_
      rintro c ⟨hcS, hcb⟩
      refine hcS.2 i him (n i) (hball ?_)
      rw [Metric.mem_closedBall, dist_eq_norm] at hcb
      have hcb2 : dist c b < ε := by
        refine lt_of_le_of_lt ?_ his
        have hzi : ‖(t i)⁻¹ • z i‖ ≤ (t i)⁻¹ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hi)]
          have := inv_pos.2 hi
          nlinarith [hz1 i]
        rw [dist_eq_norm]
        calc ‖c - b‖ = ‖(c - (b - (t i)⁻¹ • z i)) - (t i)⁻¹ • z i‖ := by congr 1; abel
          _ ≤ ‖c - (b - (t i)⁻¹ • z i)‖ + ‖(t i)⁻¹ • z i‖ := norm_sub_le _ _
          _ ≤ (1 + ρ / 2) * (t i)⁻¹ := by linarith
      have hfc : ‖f c - f b‖ < ρ / 2 := by
        rw [← dist_eq_norm]; exact hεball hcb2
      have hsplit : (fun s => x i s + f c s + t i * c s - n i s) - y₀ =
          (f c - f b) + t i • (c - (b - (t i)⁻¹ • z i)) := by
        rw [smul_sub, smul_sub, smul_inv_smul₀ hi.ne']
        ext s
        simp only [hz, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [mem_ball, dist_eq_norm, hsplit]
      have hsc : ‖t i • (c - (b - (t i)⁻¹ • z i))‖ ≤ ρ / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hi]
        calc t i * ‖c - (b - (t i)⁻¹ • z i)‖ ≤ t i * (ρ / 2 * (t i)⁻¹) := by gcongr
          _ = ρ / 2 := by field_simp
      exact (norm_add_le _ _).trans_lt (by linarith)
    rw [hempty, measure_empty, ENNReal.zero_div]
  exact zero_ne_one (tendsto_nhds_unique (tendsto_const_nhds.congr' (hzero.mono fun _ h => h.symm))
    hlim)

end HardBallsBox
