-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.ReductionBase
public import HardBallsBox.Proofs.SingularNull
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Null sets and products with a Euclidean space

When the product of a set `A` with a ball of `ℝ^k` is null in the dimension `d + k`, then `A` is null
in the dimension `d`: an economical cover of the product has an economical slice.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

namespace Hprd

/-- An economical cover of `A` is a slice of an economical cover of the product. -/
private theorem hprd_cover {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {k : ℕ} {d : ℝ} (hd : 0 < d) {A : Set X}
    {r : ℝ} (hr : 0 < r) (h : μH[d + k] (A ×ˢ Metric.ball (0 : Fin k → ℝ) r) = 0) {ρ ε : ℝ≥0∞}
    (hρ : 0 < ρ) (hε : 0 < ε) (hεtop : ε ≠ ⊤) :
    ∃ (J : Set ℕ) (t : ℕ → Set X), A ⊆ ⋃ i : J, t i ∧ (∀ i, Metric.ediam (t i) ≤ ρ) ∧
      ∑' i : J, Metric.ediam (t i) ^ d ≤ ε := by
  classical
  set v : ℝ≥0∞ := volume (Metric.ball (0 : Fin k → ℝ) r) with hv
  have hv0 : v ≠ 0 := (Metric.measure_ball_pos volume _ hr).ne'
  have hvtop : v ≠ ⊤ := measure_ball_lt_top.ne
  have h2 : ((2 : ℝ≥0∞) ^ k) ≠ 0 := by positivity
  have h2top : ((2 : ℝ≥0∞) ^ k) ≠ ⊤ := ENNReal.pow_ne_top (by simp)
  obtain ⟨t, δ, hcov, hδ, hsum⟩ := Ssnu.ssnu_exists_cover (d := d + k) (by positivity) h hρ
    (ε := ε * v / 2 ^ k) (ENNReal.div_pos (mul_ne_zero hε.ne' hv0) h2top)
  -- a ball that contains the projection of the piece
  let C : ℕ → Set (Fin k → ℝ) := fun i =>
    if hne : (t i).Nonempty then Metric.closedBall hne.some.2 (δ i) else ∅
  have hCmeas : ∀ i, MeasurableSet (C i) := fun i => by
    by_cases hne : (t i).Nonempty
    · simp only [C, hne, dite_true]; exact Metric.isClosed_closedBall.measurableSet
    · simp only [C, hne, dite_false]; exact MeasurableSet.empty
  have hCvol : ∀ i, volume (C i) ≤ 2 ^ k * ENNReal.ofReal (δ i) ^ (k : ℝ) := fun i => by
    by_cases hne : (t i).Nonempty
    · simp only [C, hne, dite_true]
      rw [Real.volume_pi_closedBall _ (hδ i).1.le, Fintype.card_fin, ENNReal.ofReal_pow
        (by linarith [(hδ i).1]), ENNReal.ofReal_mul (by norm_num), mul_pow, ENNReal.rpow_natCast]
      simp
    · simp only [C, hne, dite_false, measure_empty]; exact zero_le
  have hCmem : ∀ i x y, (x, y) ∈ t i → y ∈ C i := fun i x y hxy => by
    have hne : (t i).Nonempty := ⟨_, hxy⟩
    simp only [C, hne, dite_true, Metric.mem_closedBall]
    have h3 : edist (x, y) hne.some ≤ ENNReal.ofReal (δ i) :=
      (Metric.edist_le_ediam_of_mem hxy hne.some_mem).trans (hδ i).2.2.2
    have h4 : edist y hne.some.2 ≤ ENNReal.ofReal (δ i) := by
      refine le_trans ?_ h3
      rw [Prod.edist_eq]
      exact le_max_right _ _
    rw [edist_dist] at h4
    exact (ENNReal.ofReal_le_ofReal_iff (hδ i).1.le).1 h4
  -- the sum over the pieces that meet a slice
  let f : (Fin k → ℝ) → ℝ≥0∞ := fun y =>
    ∑' i, (C i).indicator (fun _ => ENNReal.ofReal (δ i) ^ d) y
  have hfmeas : Measurable f := Measurable.tsum fun i => measurable_const.indicator (hCmeas i)
  have hint : ∫⁻ y in Metric.ball (0 : Fin k → ℝ) r, f y ≤ ε * v := by
    calc ∫⁻ y in Metric.ball (0 : Fin k → ℝ) r, f y ≤ ∫⁻ y, f y := setLIntegral_le_lintegral _ _
      _ = ∑' i, ENNReal.ofReal (δ i) ^ d * volume (C i) := by
          rw [lintegral_tsum fun i => (measurable_const.indicator (hCmeas i)).aemeasurable]
          exact tsum_congr fun i => by rw [lintegral_indicator_const (hCmeas i)]
      _ ≤ ∑' i, 2 ^ k * ENNReal.ofReal (δ i) ^ (d + k) := by
          refine ENNReal.tsum_le_tsum fun i => ?_
          rw [ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 (hδ i).1).ne' ENNReal.ofReal_ne_top]
          calc _ ≤ ENNReal.ofReal (δ i) ^ d * (2 ^ k * ENNReal.ofReal (δ i) ^ (k : ℝ)) := by
                gcongr; exact hCvol i
            _ = _ := by ring
      _ = 2 ^ k * ∑' i, ENNReal.ofReal (δ i) ^ (d + k) := ENNReal.tsum_mul_left
      _ ≤ 2 ^ k * (ε * v / 2 ^ k) := by gcongr
      _ = ε * v := ENNReal.mul_div_cancel h2 h2top
  obtain ⟨y, hy, hfy⟩ := exists_le_setLAverage (μ := volume) (s := Metric.ball (0 : Fin k → ℝ) r)
    hv0 hvtop hfmeas.aemeasurable
  have hfy2 : f y ≤ ε := by
    refine hfy.trans ?_
    rw [setLAverage_eq]
    exact ENNReal.div_le_of_le_mul hint
  have hdiam : ∀ i, Metric.ediam {x | (x, y) ∈ t i} ≤ ENNReal.ofReal (δ i) := fun i => by
    refine le_trans (Metric.ediam_le fun x hx x' hx' => ?_) (hδ i).2.2.2
    have h5 := Metric.edist_le_ediam_of_mem (s := t i) (x := (x, y)) (y := (x', y)) hx hx'
    rwa [Prod.edist_eq, edist_self, max_eq_left zero_le] at h5
  refine ⟨{i | y ∈ C i}, fun i => {x | (x, y) ∈ t i}, fun a ha => ?_,
    fun i => (hdiam i).trans (hδ i).2.2.1, le_trans ?_ hfy2⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (show (a, y) ∈ A ×ˢ Metric.ball (0 : Fin k → ℝ) r from ⟨ha, hy⟩))
    exact mem_iUnion.2 ⟨⟨i, hCmem i a y hi⟩, hi⟩
  · rw [tsum_subtype {i | y ∈ C i} fun i => Metric.ediam {x | (x, y) ∈ t i} ^ d]
    refine ENNReal.tsum_le_tsum fun i => ?_
    by_cases hi : y ∈ C i
    · rw [indicator_of_mem (show i ∈ {i | y ∈ C i} from hi), indicator_of_mem hi]
      exact ENNReal.rpow_le_rpow (hdiam i) hd.le
    · rw [indicator_of_notMem (show i ∉ {i | y ∈ C i} from hi)]
      exact zero_le

/-- When the product of a set with a Euclidean space is null, then the set is null in the smaller
dimension. -/
theorem hausdorff_null_of_prod {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {k : ℕ} {d : ℝ} (hd : 0 < d) {A : Set X}
    {r : ℝ} (hr : 0 < r) (h : μH[d + k] (A ×ˢ Metric.ball (0 : Fin k → ℝ) r) = 0) : μH[d] A = 0 := by
  have hpos : ∀ n : ℕ, 0 < ((n : ℝ≥0∞) + 1)⁻¹ := fun n =>
    ENNReal.inv_pos.2 (by finiteness)
  have hfin : ∀ n : ℕ, ((n : ℝ≥0∞) + 1)⁻¹ ≠ ⊤ := fun n => ENNReal.inv_ne_top.2 (by positivity)
  choose J t hcov hdiam hsum using fun n : ℕ => hprd_cover hd hr h (hpos n) (hpos n) (hfin n)
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_add_atTop_iff_nat (f := fun n : ℕ => ((n : ℝ≥0∞))⁻¹) 1).2
      ENNReal.tendsto_inv_nat_nhds_zero
    simpa using this
  have hle := Measure.hausdorffMeasure_le_liminf_tsum (d := d) (s := A) (l := atTop)
    (ι := fun n => J n) (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) hlim (fun n i => t n i)
    (Eventually.of_forall fun n i => hdiam n i) (Eventually.of_forall hcov)
  refine nonpos_iff_eq_zero.1 (hle.trans ?_)
  calc liminf (fun n => ∑' i : J n, Metric.ediam (t n i) ^ d) atTop
      ≤ liminf (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop :=
        liminf_le_liminf (Eventually.of_forall hsum)
    _ = 0 := hlim.liminf_eq
    _ ≤ 0 := le_rfl

end Hprd

alias hausdorff_null_of_prod := Hprd.hausdorff_null_of_prod

end Model

end HardBallsBox
