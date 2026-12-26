-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The zero set of a nontrivial real analytic function is a null set

At a point where the function is analytic and not locally zero, its first nonvanishing homogeneous
term is bounded away from zero on a ball, hence the function has no zeros in a sequence of balls
that shrink to the point and are of a size comparable to their distance from it. So such a point is
not a density point of the zero set.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology Metric
open scoped BigOperators ENNReal

/-- An analytic function that is not locally zero has a first nonvanishing homogeneous term. -/
private theorem fpanal_exists_term {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {p : FormalMultilinearSeries ℝ E ℝ} {x : E} (hp : HasFPowerSeriesAt f p x)
    (h : ∃ᶠ y in 𝓝 x, f y ≠ 0) :
    ∃ (k : ℕ) (y₀ : E), p k (fun _ => y₀) ≠ 0 ∧ ∀ i < k, ∀ y, p i (fun _ => y) = 0 := by
  classical
  have hex : ∃ k : ℕ, ∃ y₀ : E, p k (fun _ => y₀) ≠ 0 := by
    by_contra hno
    push Not at hno
    refine h ?_
    filter_upwards [hp.eventually_hasSum_sub] with y hy
    simp only [hno] at hy
    simpa using hy.unique hasSum_zero
  refine ⟨Nat.find hex, (Nat.find_spec hex).choose, (Nat.find_spec hex).choose_spec, ?_⟩
  intro i hi y
  by_contra hne
  exact Nat.find_min hex hi ⟨y, hne⟩

/-- Near a point where an analytic function is not locally zero there are balls, of a size
comparable to their distance from the point, without zeros. -/
private theorem fpanal_exists_balls {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : AnalyticAt ℝ f x) (h : ∃ᶠ y in 𝓝 x, f y ≠ 0) :
    ∃ (y₀ : E) (δ : ℝ), 0 < δ ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ y ∈ closedBall (x + r • y₀) (r * δ), f y ≠ 0 := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨k, y₀, hy₀, hlow⟩ := fpanal_exists_term hp h
  set c : ℝ := |p k (fun _ => y₀)| / 2 with hc
  have hc0 : 0 < c := by positivity
  have hcont : Continuous fun y : E => |p k (fun _ : Fin k => y)| :=
    ((p k).cont.comp (continuous_pi fun _ => continuous_id)).abs
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_lt continuous_const hcont).mem_nhds
      (show c < |p k (fun _ : Fin k => y₀)| by rw [hc]; linarith [abs_pos.2 hy₀]))
  refine ⟨y₀, δ, hδ, ?_⟩
  obtain ⟨C, hC⟩ := (hp.isBigO_sub_partialSum_pow (k + 1)).bound
  set R : ℝ := ‖y₀‖ + δ with hR
  have hR0 : 0 < R := by positivity
  have hsmall : Tendsto (fun r : ℝ => r * R) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun r : ℝ => r * R) (𝓝 0) (𝓝 (0 * R)) := tendsto_id.mul_const R
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hsmall2 : Tendsto (fun r : ℝ => |C| * r * R ^ (k + 1)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun r : ℝ => |C| * r * R ^ (k + 1)) (𝓝 0) (𝓝 (|C| * 0 * R ^ (k + 1))) :=
      (tendsto_id.const_mul _).mul_const _
    rw [mul_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hε, hεball⟩ := Metric.eventually_nhds_iff.1 hC
  filter_upwards [self_mem_nhdsWithin, hsmall.eventually (gt_mem_nhds hε),
    hsmall2.eventually (gt_mem_nhds hc0)] with r hr hr1 hr2 y hy hzero
  have hr0 : 0 < r := hr
  obtain ⟨w, rfl⟩ : ∃ w : E, y = x + r • w := ⟨r⁻¹ • (y - x), by
    rw [smul_inv_smul₀ hr0.ne']; abel⟩
  have hw : w ∈ closedBall y₀ δ := by
    rw [mem_closedBall, dist_eq_norm] at hy ⊢
    have : x + r • w - (x + r • y₀) = r • (w - y₀) := by rw [smul_sub]; abel
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hr0] at hy
    exact le_of_mul_le_mul_left hy hr0
  have hwR : ‖w‖ ≤ R := by
    rw [mem_closedBall, dist_eq_norm] at hw
    calc ‖w‖ = ‖y₀ + (w - y₀)‖ := by congr 1; abel
      _ ≤ ‖y₀‖ + ‖w - y₀‖ := norm_add_le _ _
      _ ≤ R := by rw [hR]; linarith
  have hnorm : ‖r • w‖ ≤ r * R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
    gcongr
  have hbound := hεball (y := r • w) (by
    rw [dist_eq_norm, sub_zero]; exact hnorm.trans_lt hr1)
  have hterm : p.partialSum (k + 1) (r • w) = r ^ k * p k (fun _ => w) := by
    rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
      Finset.sum_eq_zero fun i hi => hlow i (Finset.mem_range.1 hi) _, zero_add]
    have := (p k).map_smul_univ (fun _ => r) (fun _ => w)
    simpa using this
  rw [hzero, hterm, zero_sub, norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hr0 k),
    norm_pow, norm_norm] at hbound
  have hcw : c < |p k (fun _ : Fin k => w)| := hball hw
  have h1 : C * ‖r • w‖ ^ (k + 1) ≤ |C| * (r * R) ^ (k + 1) := by
    gcongr
    exact le_abs_self C
  have h2 : |C| * (r * R) ^ (k + 1) = r ^ k * (|C| * r * R ^ (k + 1)) := by
    rw [mul_pow, pow_succ r k]
    ring
  have h3 : r ^ k * c < r ^ k * |p k (fun _ : Fin k => w)| := by
    have := pow_pos hr0 k
    gcongr
  have h4 : r ^ k * (|C| * r * R ^ (k + 1)) < r ^ k * c := by
    have := pow_pos hr0 k
    gcongr
  linarith

/-- The zero set of an analytic function that vanishes on no open set is a null set. -/
theorem analytic_zero_null {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U) {f : E → ℝ} (hf : AnalyticOnNhd ℝ f U)
    (h : ∀ x ∈ U, ∃ᶠ y in 𝓝 x, f y ≠ 0) : μ (U ∩ {x | f x = 0}) = 0 := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  haveI : SecondCountableTopology E := secondCountable_of_proper
  set S : Set E := U ∩ {x | f x = 0} with hS
  have hSmeas : MeasurableSet S := by
    have hopen : IsOpen (U ∩ f ⁻¹' {0}ᶜ) :=
      hf.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
    have hSeq : S = U \ (U ∩ f ⁻¹' {0}ᶜ) := by
      ext y
      simp only [hS, mem_inter_iff, mem_setOf_eq, Set.mem_sdiff, mem_preimage, mem_compl_iff,
        mem_singleton_iff, not_and, not_not]
      tauto
    rw [hSeq]
    exact hU.measurableSet.diff hopen.measurableSet
  have hdens : ∀ᵐ x ∂μ.restrict S, ∀ K : ℕ, ∀ (w : ℝ → E) (δ : ℝ → ℝ)
      (_ : Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝[>] 0))
      (_ : ∀ᶠ j in 𝓝[>] (0 : ℝ), x ∈ closedBall (w j) (K * δ j)),
      Tendsto (fun j => μ (S ∩ closedBall (w j) (δ j)) / μ (closedBall (w j) (δ j)))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    refine ae_all_iff.2 fun K => ?_
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div μ S K] with x hx w δ h1 h2
    exact hx w δ h1 h2
  rw [← Measure.restrict_eq_zero, ← ae_eq_bot, ← eventually_false_iff_eq_bot]
  filter_upwards [hdens, ae_restrict_mem hSmeas] with x hx hxS
  obtain ⟨y₀, δ, hδ, hno⟩ := fpanal_exists_balls (hf x hxS.1) (h x hxS.1)
  obtain ⟨K, hK⟩ := exists_nat_ge (‖y₀‖ / δ)
  have hlim := hx K (fun r => x + r • y₀) (fun r => r * δ) (by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun r : ℝ => r * δ) (𝓝 0) (𝓝 (0 * δ)) := tendsto_id.mul_const δ
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mem_Ioi.2 (mul_pos hr hδ)) (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : 0 < r := hr
    rw [mem_closedBall, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr0]
    have := (div_le_iff₀ hδ).1 hK
    nlinarith)
  have hzero : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (S ∩ closedBall (x + r • y₀) (r * δ)) /
      μ (closedBall (x + r • y₀) (r * δ)) = 0 := by
    filter_upwards [hno] with r hr
    have hempty : S ∩ closedBall (x + r • y₀) (r * δ) = ∅ :=
      eq_empty_iff_forall_notMem.2 fun y hy => hr y hy.2 hy.1.2
    rw [hempty, measure_empty, ENNReal.zero_div]
  exact zero_ne_one (tendsto_nhds_unique (tendsto_const_nhds.congr' (hzero.mono fun _ h => h.symm))
    hlim)

end HardBallsBox
