-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Top
public import HardBallsBox.SlimDefs
public import HardBallsBox.Proofs.SingularNull

/-!
# Sets that are small near hypersurfaces: products

A set that is null in the dimension `d + m` in a product with an `m`-dimensional space has null slices
in the dimension `d` over almost every point. Together with dominated convergence along a sequence of
scales this carries the property of being small near hypersurfaces over to products.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

section Slices

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]

/-- The sum over the pieces of an economical cover that meet a slice has a small integral. -/
theorem snpr_cover (μ₂ : Measure E₂) [μ₂.IsAddHaarMeasure] {d : ℝ} (hd : 0 ≤ d)
    (hpos : 0 < d + Module.finrank ℝ E₂) {A : Set (E₁ × E₂)}
    (h : μH[d + Module.finrank ℝ E₂] A = 0) {ρ ε : ℝ≥0∞} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ (J : E₂ → Set ℕ) (t : E₂ → ℕ → Set E₁) (f : E₂ → ℝ≥0∞), Measurable f ∧
      ∫⁻ y, f y ∂μ₂ ≤ μ₂ (Metric.ball 0 1) * ε ∧ ∀ y, {x | (x, y) ∈ A} ⊆ ⋃ i : J y, t y i ∧
        (∀ i, Metric.ediam (t y i) ≤ ρ) ∧ ∑' i : J y, Metric.ediam (t y i) ^ d ≤ f y := by
  classical
  obtain ⟨t, δ, hcov, hδ, hsum⟩ := Model.Ssnu.ssnu_exists_cover hpos h hρ hε
  let C : ℕ → Set E₂ := fun i =>
    if hne : (t i).Nonempty then Metric.closedBall hne.some.2 (δ i) else ∅
  have hCmeas : ∀ i, MeasurableSet (C i) := fun i => by
    by_cases hne : (t i).Nonempty
    · simp only [C, hne, dite_true]; exact Metric.isClosed_closedBall.measurableSet
    · simp only [C, hne, dite_false]; exact MeasurableSet.empty
  have hCvol : ∀ i, μ₂ (C i) ≤ ENNReal.ofReal (δ i) ^ (Module.finrank ℝ E₂ : ℝ) *
      μ₂ (Metric.ball 0 1) := fun i => by
    by_cases hne : (t i).Nonempty
    · simp only [C, hne, dite_true]
      rw [Measure.addHaar_closedBall _ _ (hδ i).1.le, ENNReal.rpow_natCast,
        ENNReal.ofReal_pow (hδ i).1.le]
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
  let f : E₂ → ℝ≥0∞ := fun y => ∑' i, (C i).indicator (fun _ => ENNReal.ofReal (δ i) ^ d) y
  have hfmeas : Measurable f := Measurable.tsum fun i => measurable_const.indicator (hCmeas i)
  have hint : ∫⁻ y, f y ∂μ₂ ≤ μ₂ (Metric.ball 0 1) * ε := by
    calc ∫⁻ y, f y ∂μ₂ = ∑' i, ENNReal.ofReal (δ i) ^ d * μ₂ (C i) := by
          rw [lintegral_tsum fun i => (measurable_const.indicator (hCmeas i)).aemeasurable]
          exact tsum_congr fun i => by rw [lintegral_indicator_const (hCmeas i)]
      _ ≤ ∑' i, μ₂ (Metric.ball 0 1) *
            ENNReal.ofReal (δ i) ^ (d + (Module.finrank ℝ E₂ : ℝ)) := by
          refine ENNReal.tsum_le_tsum fun i => ?_
          rw [ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 (hδ i).1).ne' ENNReal.ofReal_ne_top]
          calc _ ≤ ENNReal.ofReal (δ i) ^ d * (ENNReal.ofReal (δ i) ^ (Module.finrank ℝ E₂ : ℝ) *
                μ₂ (Metric.ball 0 1)) := by gcongr; exact hCvol i
            _ = _ := by ring
      _ = μ₂ (Metric.ball 0 1) * ∑' i, ENNReal.ofReal (δ i) ^ (d + (Module.finrank ℝ E₂ : ℝ)) :=
          ENNReal.tsum_mul_left
      _ ≤ μ₂ (Metric.ball 0 1) * ε := by gcongr
  have hdiam : ∀ y i, Metric.ediam {x | (x, y) ∈ t i} ≤ ENNReal.ofReal (δ i) := fun y i => by
    refine le_trans (Metric.ediam_le fun x hx x' hx' => ?_) (hδ i).2.2.2
    have h5 := Metric.edist_le_ediam_of_mem (s := t i) (x := (x, y)) (y := (x', y)) hx hx'
    rwa [Prod.edist_eq, edist_self, max_eq_left zero_le] at h5
  refine ⟨fun y => {i | y ∈ C i}, fun y i => {x | (x, y) ∈ t i}, f, hfmeas, hint,
    fun y => ⟨fun a ha => ?_, fun i => (hdiam y i).trans (hδ i).2.2.1, ?_⟩⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (show (a, y) ∈ A from ha))
    exact mem_iUnion.2 ⟨⟨i, hCmem i a y hi⟩, hi⟩
  · rw [tsum_subtype {i | y ∈ C i} fun i => Metric.ediam {x | (x, y) ∈ t i} ^ d]
    refine ENNReal.tsum_le_tsum fun i => ?_
    by_cases hi : y ∈ C i
    · rw [indicator_of_mem (show i ∈ {i | y ∈ C i} from hi), indicator_of_mem hi]
      exact ENNReal.rpow_le_rpow (hdiam y i) hd
    · rw [indicator_of_notMem (show i ∉ {i | y ∈ C i} from hi)]
      exact zero_le

/-- Almost every slice of a null set is null in the dimension reduced by that of the base. -/
theorem snpr_slice_null (μ₂ : Measure E₂) [μ₂.IsAddHaarMeasure] {d : ℝ} (hd : 0 ≤ d)
    {A : Set (E₁ × E₂)} (h : μH[d + Module.finrank ℝ E₂] A = 0) :
    ∀ᵐ y ∂μ₂, μH[d] {x | (x, y) ∈ A} = 0 := by
  rcases (add_nonneg hd (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E₂))).eq_or_lt with h0 | hpos
  · have hA : A = ∅ := by
      rw [← h0] at h
      by_contra hne
      obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
      have h1 := measure_mono (μ := μH[0]) (singleton_subset_iff.2 hx)
      rw [h, Measure.hausdorffMeasure_zero_singleton] at h1
      exact absurd h1 (by simp)
    refine Eventually.of_forall fun y => ?_
    simp [hA]
  have hrpos : ∀ n : ℕ, 0 < ((n : ℝ≥0∞) + 1)⁻¹ := fun n => ENNReal.inv_pos.2 (by finiteness)
  obtain ⟨e, he, c, hc, -⟩ := NNReal.exists_pos_sum_of_countable (ε := 1) one_ne_zero ℕ
  have hepos : ∀ n, (0 : ℝ≥0∞) < e n := fun n => by exact_mod_cast he n
  choose J t f hfm hint hprop using fun n : ℕ => snpr_cover μ₂ hd hpos h (hrpos n) (hepos n)
  have hsum : ∫⁻ y, ∑' n, f n y ∂μ₂ ≠ ⊤ := by
    rw [lintegral_tsum fun n => (hfm n).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hint)
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_ne_top measure_ball_lt_top.ne ?_
    rw [ENNReal.tsum_coe_ne_top_iff_summable]
    exact hc.summable
  have hfin := ae_lt_top (Measurable.tsum hfm) hsum
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_add_atTop_iff_nat (f := fun n : ℕ => ((n : ℝ≥0∞))⁻¹) 1).2
      ENNReal.tendsto_inv_nat_nhds_zero
    simpa using this
  filter_upwards [hfin] with y hy
  have hf0 : Tendsto (fun n => f n y) atTop (𝓝 0) := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hy.ne
  have hle := Measure.hausdorffMeasure_le_liminf_tsum (d := d) (s := {x | (x, y) ∈ A}) (l := atTop)
    (ι := fun n => J n y) (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) hlim (fun n i => t n y i)
    (Eventually.of_forall fun n i => (hprop n y).2.1 i)
    (Eventually.of_forall fun n => (hprop n y).1)
  refine nonpos_iff_eq_zero.1 (hle.trans ?_)
  calc liminf (fun n => ∑' i : J n y, Metric.ediam (t n y i) ^ d) atTop
      ≤ liminf (fun n : ℕ => f n y) atTop :=
        liminf_le_liminf (Eventually.of_forall fun n => (hprop n y).2.2)
    _ = 0 := hf0.liminf_eq
    _ ≤ 0 := le_rfl

/-- The same for the codimension one. -/
theorem snpr_slice_codim (μ₂ : Measure E₂) [μ₂.IsAddHaarMeasure] {A : Set (E₁ × E₂)}
    (h : μH[(Module.finrank ℝ E₁ : ℝ) + Module.finrank ℝ E₂ - 1] A = 0) :
    ∀ᵐ y ∂μ₂, μH[(Module.finrank ℝ E₁ : ℝ) - 1] {x | (x, y) ∈ A} = 0 := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E₁) with h0 | hpos
  · have h1 : μH[(0 : ℝ) + Module.finrank ℝ E₂] A = 0 := by
      refine nonpos_iff_eq_zero.1 ((Measure.hausdorffMeasure_mono ?_ A).trans h.le)
      rw [h0]
      push_cast
      linarith
    filter_upwards [snpr_slice_null μ₂ le_rfl h1] with y hy
    have hA : {x | (x, y) ∈ A} = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
      have h1 := measure_mono (μ := μH[0]) (singleton_subset_iff.2 hx)
      rw [hy, Measure.hausdorffMeasure_zero_singleton] at h1
      exact absurd h1 (by simp)
    rw [hA, measure_empty]
  · have h1 : (0 : ℝ) ≤ (Module.finrank ℝ E₁ : ℝ) - 1 := by
      have : (1 : ℝ) ≤ Module.finrank ℝ E₁ := by exact_mod_cast hpos
      linarith
    refine snpr_slice_null μ₂ h1 ?_
    rwa [show (Module.finrank ℝ E₁ : ℝ) - 1 + Module.finrank ℝ E₂
      = (Module.finrank ℝ E₁ : ℝ) + Module.finrank ℝ E₂ - 1 by ring]

/-- One half of the product lemma: the sets that are small in the first factor. -/
theorem snpr_half (μ₁ : Measure E₁) [μ₁.IsAddHaarMeasure] (μ₂ : Measure E₂) [μ₂.IsAddHaarMeasure]
    {B₁ : Set E₁} {B₂ : Set E₂} (hB₁b : Bornology.IsBounded B₁) (hB₂ : IsOpen B₂)
    (hB₂b : Bornology.IsBounded B₂) {Bad₁ : ℝ → Set E₁} {K₁ : ℕ → Set E₁}
    (h₁ : SmallNear μ₁ B₁ Bad₁ K₁) {F : ℕ → Set (E₁ × E₂)} (hF : ∀ j, IsClosed (F j))
    (hanti : Antitone F)
    (hnull : ∀ i, μH[(Module.finrank ℝ E₁ : ℝ) + Module.finrank ℝ E₂ - 1]
      {y : E₁ × E₂ | y.1 ∈ K₁ i ∩ closure B₁ ∧ y.2 ∈ closure B₂ ∧ ∀ j, y ∈ F j} = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ j, ∀ᶠ ε : ℝ in 𝓝[>] 0, (μ₁.prod μ₂) (B₁ ×ˢ B₂ ∩ F j ∩ {y | y.1 ∈ Bad₁ ε}) ≤
      ENNReal.ofReal (δ * ε) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨K₀, hK₀⟩, h₁⟩ := h₁
  -- a sequence of scales
  have hseq : ∀ j : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 / ((j : ℝ) + 1) ∧
      μ₁ (B₁ ∩ Bad₁ ε) ≤ ENNReal.ofReal (|K₀| * ε) ∧
      ENNReal.ofReal (δ * ε) < (μ₁.prod μ₂) (B₁ ×ˢ B₂ ∩ F j ∩ {y | y.1 ∈ Bad₁ ε}) := by
    intro j
    have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo (0 : ℝ) (1 / ((j : ℝ) + 1)) :=
      Ioo_mem_nhdsGT (by positivity)
    obtain ⟨ε, h3, h4, h5⟩ := ((hcon j).and_eventually (h2.and hK₀)).exists
    refine ⟨ε, h4.1, h4.2, h5.trans (ENNReal.ofReal_le_ofReal ?_), h3⟩
    exact mul_le_mul_of_nonneg_right (le_abs_self _) h4.1.le
  choose e he0 he1 heK heδ using hseq
  have hlim : Tendsto e atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall he0⟩
    exact squeeze_zero (fun n => (he0 n).le) (fun n => (he1 n).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  -- measurable hulls
  let H : ℕ → Set E₁ := fun j => toMeasurable μ₁ (B₁ ∩ Bad₁ (e j))
  have hHm : ∀ j, MeasurableSet (H j) := fun j => measurableSet_toMeasurable _ _
  let Z : ℕ → Set (E₁ × E₂) := fun j => F j ∩ H j ×ˢ univ
  have hZm : ∀ j, MeasurableSet (Z j) := fun j =>
    (hF j).measurableSet.inter ((hHm j).prod MeasurableSet.univ)
  let φ : ℕ → E₂ → ℝ≥0∞ := fun j y => μ₁ ((fun x => (x, y)) ⁻¹' Z j)
  have hφm : ∀ j, Measurable (φ j) := fun j => measurable_measure_prodMk_right (hZm j)
  have hne0 : ∀ j, ENNReal.ofReal (e j) ≠ 0 := fun j => (ENNReal.ofReal_pos.2 (he0 j)).ne'
  have hφval : ∀ j y, φ j y = μ₁ (B₁ ∩ {x | (x, y) ∈ F j} ∩ Bad₁ (e j)) := by
    intro j y
    have h6 : IsClosed {x | (x, y) ∈ F j} := (hF j).preimage (by fun_prop)
    have h7 : (fun x => (x, y)) ⁻¹' Z j = H j ∩ {x | (x, y) ∈ F j} := by
      ext x
      simp only [Z, mem_preimage, mem_inter_iff, mem_prod, mem_univ, and_true, mem_ofPred_eq]
      exact and_comm
    simp only [φ]
    rw [h7, Measure.measure_toMeasurable_inter h6.measurableSet
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (heK j))]
    congr 1
    ext x
    simp only [mem_inter_iff]
    tauto
  let ψ : ℕ → E₂ → ℝ≥0∞ := fun j y => (ENNReal.ofReal (e j))⁻¹ * φ j y
  have hψm : ∀ j, Measurable (ψ j) := fun j => (hφm j).const_mul _
  have hψb : ∀ j y, ψ j y ≤ ENNReal.ofReal |K₀| := by
    intro j y
    have h8 : φ j y ≤ ENNReal.ofReal |K₀| * ENNReal.ofReal (e j) := by
      rw [hφval, ← ENNReal.ofReal_mul (abs_nonneg _)]
      exact (measure_mono (by intro x hx; exact ⟨hx.1.1, hx.2⟩)).trans (heK j)
    calc ψ j y ≤ (ENNReal.ofReal (e j))⁻¹ * (ENNReal.ofReal |K₀| * ENNReal.ofReal (e j)) := by
          simp only [ψ]; gcongr
      _ = ENNReal.ofReal |K₀| * ((ENNReal.ofReal (e j))⁻¹ * ENNReal.ofReal (e j)) := by ring
      _ = ENNReal.ofReal |K₀| := by
          rw [ENNReal.inv_mul_cancel (hne0 j) ENNReal.ofReal_ne_top, mul_one]
  -- convergence to zero over almost every point
  have hae : ∀ᵐ y ∂(μ₂.restrict B₂), Tendsto (fun j => ψ j y) atTop (𝓝 0) := by
    have h9 := ae_all_iff.2 fun i => snpr_slice_codim μ₂ (hnull i)
    rw [ae_restrict_iff' hB₂.measurableSet]
    filter_upwards [h9] with y hy hyB
    have h10 := h₁ (fun j => {x | (x, y) ∈ F j}) (fun j => (hF j).preimage (by fun_prop))
      (fun i j hij x hx => hanti hij hx) (fun i => by
        refine measure_mono_null (fun x hx => ?_) (hy i)
        exact ⟨hx.1, subset_closure hyB, hx.2⟩)
    rw [ENNReal.tendsto_atTop_zero]
    intro η hη
    obtain ⟨r, hr0, hrη⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ η := by
      rcases eq_or_ne η ⊤ with rfl | htop
      · exact ⟨1, one_pos, le_top⟩
      · exact ⟨η.toReal, ENNReal.toReal_pos hη.ne' htop, ENNReal.ofReal_toReal_le⟩
    obtain ⟨j₀, hj₀⟩ := h10 r hr0
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually hj₀)
    refine ⟨max N j₀, fun j hj => ?_⟩
    have h11 : φ j y ≤ ENNReal.ofReal r * ENNReal.ofReal (e j) := by
      rw [hφval, ← ENNReal.ofReal_mul hr0.le]
      refine (measure_mono ?_).trans (hN j ((le_max_left _ _).trans hj))
      intro x hx
      exact ⟨⟨hx.1.1, hanti ((le_max_right _ _).trans hj) hx.1.2⟩, hx.2⟩
    calc ψ j y ≤ (ENNReal.ofReal (e j))⁻¹ * (ENNReal.ofReal r * ENNReal.ofReal (e j)) := by
          simp only [ψ]; gcongr
      _ = ENNReal.ofReal r * ((ENNReal.ofReal (e j))⁻¹ * ENNReal.ofReal (e j)) := by ring
      _ = ENNReal.ofReal r := by
          rw [ENNReal.inv_mul_cancel (hne0 j) ENNReal.ofReal_ne_top, mul_one]
      _ ≤ η := hrη
  have hB₂fin : μ₂ B₂ ≠ ⊤ := hB₂b.measure_lt_top.ne
  have hconv := tendsto_lintegral_of_dominated_convergence (μ := μ₂.restrict B₂)
    (fun _ => ENNReal.ofReal |K₀|) hψm (fun j => Eventually.of_forall fun y => hψb j y)
    (by
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB₂fin) hae
  rw [lintegral_zero] at hconv
  obtain ⟨j, hj⟩ := (hconv.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ))).exists
  -- the measure of the bad set is an integral over the second factor
  have hprod : (μ₁.prod μ₂) (B₁ ×ˢ B₂ ∩ F j ∩ {y | y.1 ∈ Bad₁ (e j)}) ≤
      ∫⁻ y in B₂, φ j y ∂μ₂ := by
    have h12 : B₁ ×ˢ B₂ ∩ F j ∩ {y | y.1 ∈ Bad₁ (e j)} ⊆ Z j ∩ univ ×ˢ B₂ := by
      rintro ⟨x, y⟩ ⟨⟨⟨hx, hy⟩, hxF⟩, hxb⟩
      exact ⟨⟨hxF, subset_toMeasurable _ _ ⟨hx, hxb⟩, trivial⟩, trivial, hy⟩
    refine (measure_mono h12).trans (le_of_eq ?_)
    rw [Measure.prod_apply_symm ((hZm j).inter (MeasurableSet.univ.prod hB₂.measurableSet)),
      ← lintegral_indicator hB₂.measurableSet]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ B₂
    · rw [indicator_of_mem hy]
      simp only [φ]
      congr 1
      ext x
      simp [hy]
    · rw [indicator_of_notMem hy]
      convert measure_empty (μ := μ₁)
      ext x
      simp [hy]
  have hψint : ∫⁻ y in B₂, ψ j y ∂μ₂ = (ENNReal.ofReal (e j))⁻¹ * ∫⁻ y in B₂, φ j y ∂μ₂ :=
    lintegral_const_mul _ (hφm j)
  have hlast : ENNReal.ofReal δ ≤ ∫⁻ y in B₂, ψ j y ∂μ₂ := by
    rw [hψint]
    calc ENNReal.ofReal δ = (ENNReal.ofReal (e j))⁻¹ * (ENNReal.ofReal δ * ENNReal.ofReal (e j)) := by
          rw [mul_left_comm, ENNReal.inv_mul_cancel (hne0 j) ENNReal.ofReal_ne_top, mul_one]
      _ ≤ _ := by
          gcongr
          rw [← ENNReal.ofReal_mul hδ.le]
          exact (heδ j).le.trans hprod
  exact absurd hj (not_lt.2 hlast)

end Slices

/-- The property of being small near given hypersurfaces passes to products. -/
theorem smallNear_prod {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    (μ₁ : Measure E₁) [μ₁.IsAddHaarMeasure] (μ₂ : Measure E₂) [μ₂.IsAddHaarMeasure] {B₁ : Set E₁}
    {B₂ : Set E₂} (hB₁ : IsOpen B₁) (hB₁b : Bornology.IsBounded B₁) (hB₂ : IsOpen B₂)
    (hB₂b : Bornology.IsBounded B₂) {Bad₁ : ℝ → Set E₁} {Bad₂ : ℝ → Set E₂} {K₁ : ℕ → Set E₁}
    {K₂ : ℕ → Set E₂} (h₁ : SmallNear μ₁ B₁ Bad₁ K₁) (h₂ : SmallNear μ₂ B₂ Bad₂ K₂) :
    SmallNear (μ₁.prod μ₂) (B₁ ×ˢ B₂) (fun ε => {y | y.1 ∈ Bad₁ ε ∨ y.2 ∈ Bad₂ ε})
      (fun i => if Even i then K₁ (i / 2) ×ˢ univ else univ ×ˢ K₂ (i / 2)) := by
  have hf₁ : μ₁ B₁ ≠ ⊤ := hB₁b.measure_lt_top.ne
  have hf₂ : μ₂ B₂ ≠ ⊤ := hB₂b.measure_lt_top.ne
  constructor
  · obtain ⟨a, ha⟩ := h₁.1
    obtain ⟨b, hb⟩ := h₂.1
    refine ⟨|a| * (μ₂ B₂).toReal + |b| * (μ₁ B₁).toReal, ?_⟩
    filter_upwards [ha, hb, self_mem_nhdsWithin] with ε hεa hεb hε
    have hε0 : (0 : ℝ) < ε := hε
    have hsub : B₁ ×ˢ B₂ ∩ {y : E₁ × E₂ | y.1 ∈ Bad₁ ε ∨ y.2 ∈ Bad₂ ε} ⊆
        (B₁ ∩ Bad₁ ε) ×ˢ B₂ ∪ B₁ ×ˢ (B₂ ∩ Bad₂ ε) := by
      rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, h | h⟩
      · exact Or.inl ⟨⟨hx, h⟩, hy⟩
      · exact Or.inr ⟨hx, hy, h⟩
    calc (μ₁.prod μ₂) (B₁ ×ˢ B₂ ∩ {y : E₁ × E₂ | y.1 ∈ Bad₁ ε ∨ y.2 ∈ Bad₂ ε})
        ≤ (μ₁.prod μ₂) ((B₁ ∩ Bad₁ ε) ×ˢ B₂) + (μ₁.prod μ₂) (B₁ ×ˢ (B₂ ∩ Bad₂ ε)) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = μ₁ (B₁ ∩ Bad₁ ε) * μ₂ B₂ + μ₁ B₁ * μ₂ (B₂ ∩ Bad₂ ε) := by
          rw [Measure.prod_prod, Measure.prod_prod]
      _ ≤ ENNReal.ofReal (|a| * ε) * ENNReal.ofReal (μ₂ B₂).toReal +
          ENNReal.ofReal (μ₁ B₁).toReal * ENNReal.ofReal (|b| * ε) := by
          rw [ENNReal.ofReal_toReal hf₁, ENNReal.ofReal_toReal hf₂]
          gcongr
          · exact hεa.trans (ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right (le_abs_self _) hε0.le))
          · exact hεb.trans (ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right (le_abs_self _) hε0.le))
      _ = ENNReal.ofReal ((|a| * (μ₂ B₂).toReal + |b| * (μ₁ B₁).toReal) * ε) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  · intro F hF hanti hnull δ hδ
    rw [Module.finrank_prod] at hnull
    push_cast at hnull
    have hn₁ : ∀ i, μH[(Module.finrank ℝ E₁ : ℝ) + Module.finrank ℝ E₂ - 1]
        {y : E₁ × E₂ | y.1 ∈ K₁ i ∩ closure B₁ ∧ y.2 ∈ closure B₂ ∧ ∀ j, y ∈ F j} = 0 := by
      intro i
      refine measure_mono_null (fun y hy => ?_) (hnull (2 * i))
      rw [if_pos (even_two_mul i), Nat.mul_div_cancel_left _ two_pos, closure_prod_eq]
      exact ⟨⟨⟨hy.1.1, trivial⟩, hy.1.2, hy.2.1⟩, hy.2.2⟩
    have hiso : Isometry (Prod.swap : E₁ × E₂ → E₂ × E₁) :=
      Isometry.of_dist_eq fun x y => by simp [Prod.dist_eq, max_comm]
    have hn₂ : ∀ i, μH[(Module.finrank ℝ E₂ : ℝ) + Module.finrank ℝ E₁ - 1]
        {y : E₂ × E₁ | y.1 ∈ K₂ i ∩ closure B₂ ∧ y.2 ∈ closure B₁ ∧ ∀ j, y ∈ Prod.swap ⁻¹' F j}
          = 0 := by
      intro i
      have h1 := hnull (2 * i + 1)
      rw [if_neg (by simp), show (2 * i + 1) / 2 = i by omega, closure_prod_eq,
        ← hiso.hausdorffMeasure_image (Or.inr Prod.swap_surjective)] at h1
      rw [add_comm (Module.finrank ℝ E₂ : ℝ)]
      refine measure_mono_null (fun y hy => ?_) h1
      exact ⟨y.swap, ⟨⟨⟨trivial, hy.1.1⟩, hy.2.1, hy.1.2⟩, hy.2.2⟩, Prod.swap_swap y⟩
    obtain ⟨j₁, hj₁⟩ := snpr_half μ₁ μ₂ hB₁b hB₂ hB₂b h₁ hF hanti hn₁ (half_pos hδ)
    obtain ⟨j₂, hj₂⟩ := snpr_half μ₂ μ₁ hB₂b hB₁ hB₁b h₂
      (fun j => (hF j).preimage continuous_swap) (fun i j hij y hy => hanti hij hy) hn₂ (half_pos hδ)
    refine ⟨max j₁ j₂, ?_⟩
    filter_upwards [hj₁, hj₂, self_mem_nhdsWithin] with ε h1 h2 hε
    have hε0 : (0 : ℝ) < ε := hε
    have hswap : (μ₁.prod μ₂) (B₁ ×ˢ B₂ ∩ F j₂ ∩ {y | y.2 ∈ Bad₂ ε}) =
        (μ₂.prod μ₁) (B₂ ×ˢ B₁ ∩ Prod.swap ⁻¹' F j₂ ∩ {y | y.1 ∈ Bad₂ ε}) := by
      have h3 : MeasurePreserving (MeasurableEquiv.prodComm : E₁ × E₂ ≃ᵐ E₂ × E₁) (μ₁.prod μ₂)
          (μ₂.prod μ₁) := Measure.measurePreserving_swap
      rw [← h3.measure_preimage_equiv]
      congr 1
      ext ⟨x, y⟩
      simp only [mem_inter_iff, mem_prod, mem_preimage, mem_ofPred_eq, MeasurableEquiv.prodComm,
        MeasurableEquiv.coe_mk, Equiv.prodComm_apply, Prod.swap_prod_mk]
      tauto
    have hsub : B₁ ×ˢ B₂ ∩ F (max j₁ j₂) ∩ {y : E₁ × E₂ | y.1 ∈ Bad₁ ε ∨ y.2 ∈ Bad₂ ε} ⊆
        (B₁ ×ˢ B₂ ∩ F j₁ ∩ {y | y.1 ∈ Bad₁ ε}) ∪ (B₁ ×ˢ B₂ ∩ F j₂ ∩ {y | y.2 ∈ Bad₂ ε}) := by
      rintro y ⟨⟨hy, hyF⟩, h | h⟩
      · exact Or.inl ⟨⟨hy, hanti (le_max_left _ _) hyF⟩, h⟩
      · exact Or.inr ⟨⟨hy, hanti (le_max_right _ _) hyF⟩, h⟩
    calc _ ≤ _ := (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (δ / 2 * ε) + ENNReal.ofReal (δ / 2 * ε) := by
          rw [hswap]; exact add_le_add h1 h2
      _ = ENNReal.ofReal (δ * ε) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring

end HardBallsBox
