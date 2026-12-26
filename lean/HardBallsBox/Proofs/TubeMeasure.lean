-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Defs
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Three facts of measure theory

* `measure_le_of_visit`: counting visits between returns, with visits from the start on.
* `tube_small`: the tube around a part of a set that lies in finitely many Lipschitz graphs.
* `hausdorff_null_of_submersions`: common zeros of submersions are null in the dimensions above the
  codimension.
-/

public section

namespace HardBallsBox

namespace Cntm

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

/-! ### Counting visits -/

section Visits

variable {X : Type*}

/-- The points whose orbit is in `V` at time `i` and has avoided `U` at the times `0, …, i`. -/
private def tubeAvoid (f : X → X) (U V : Set X) : ℕ → Set X
  | 0 => V \ U
  | i + 1 => (f ⁻¹' tubeAvoid f U V i) \ U

private theorem mem_tubeAvoid (f : X → X) (U V : Set X) (i : ℕ) (x : X) :
    x ∈ tubeAvoid f U V i ↔ f^[i] x ∈ V ∧ ∀ k ≤ i, f^[k] x ∉ U := by
  induction i generalizing x with
  | zero => simp [tubeAvoid]
  | succ i ih =>
    simp only [tubeAvoid, Set.mem_sdiff, mem_preimage, ih, ← Function.iterate_succ_apply]
    constructor
    · rintro ⟨⟨hV, hk⟩, hx⟩
      refine ⟨hV, fun k hki => ?_⟩
      cases k with
      | zero => simpa using hx
      | succ k => exact hk k (by omega)
    · rintro ⟨hV, hk⟩
      exact ⟨⟨hV, fun k hki => hk (k + 1) (by omega)⟩, by simpa using hk 0 (by omega)⟩

private theorem measurableSet_tubeAvoid [MeasurableSpace X] {f : X → X} (hf : Measurable f)
    {U V : Set X} (hU : MeasurableSet U) (hV : MeasurableSet V) (i : ℕ) :
    MeasurableSet (tubeAvoid f U V i) := by
  induction i with
  | zero => exact hV.diff hU
  | succ i ih => exact (hf ih).diff hU

private theorem sum_tubeAvoid_add [MeasurableSpace X] {μ : Measure X} {f : X → X}
    (hf : MeasurePreserving f μ μ) {U V : Set X} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (n : ℕ) :
    ∑ i ∈ Finset.range n, μ ((f ⁻¹' tubeAvoid f U V i) ∩ U) + μ (tubeAvoid f U V n) =
      μ (V \ U) := by
  induction n with
  | zero => simp [tubeAvoid]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc, ← ih]
    congr 1
    rw [← hf.measure_preimage (measurableSet_tubeAvoid hf.measurable hU hV n).nullMeasurableSet]
    exact measure_inter_add_sdiff _ hU

end Visits

/-- Counting returns, with visits from the start on: if almost every point of `U` visits `V` before it
comes back to `U`, then `V` is at least as large as `U`. -/
theorem measure_le_of_visit {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → X} (hf : MeasurePreserving f μ μ) {U V : Set X} (hU : MeasurableSet U)
    (hV : MeasurableSet V)
    (h : ∀ᵐ x ∂μ, x ∈ U → ∀ j > 0, f^[j] x ∈ U → (∀ i, 0 < i → i < j → f^[i] x ∉ U) →
      ∃ i < j, f^[i] x ∈ V) : μ U ≤ μ V := by
  classical
  have hcover : U ≤ᵐ[μ] (V ∩ U) ∪ ⋃ i, (f ⁻¹' tubeAvoid f U V i) ∩ U := by
    filter_upwards [h, hf.conservative.ae_mem_imp_frequently_image_mem hU.nullMeasurableSet]
      with x hx hrec hxU
    have hex : ∃ j, 0 < j ∧ f^[j] x ∈ U := by
      obtain ⟨j, hj, hjU⟩ := (frequently_atTop.1 (hrec hxU)) 1
      exact ⟨j, hj, hjU⟩
    have hmin : ∀ i, 0 < i → i < Nat.find hex → f^[i] x ∉ U := fun i hi hij hiU =>
      Nat.find_min hex hij ⟨hi, hiU⟩
    obtain ⟨i, hij, hiV⟩ := hx hxU _ (Nat.find_spec hex).1 (Nat.find_spec hex).2 hmin
    cases i with
    | zero => exact Or.inl ⟨by simpa using hiV, hxU⟩
    | succ i =>
      refine Or.inr (mem_iUnion.2 ⟨i, ?_, hxU⟩)
      rw [mem_preimage, mem_tubeAvoid]
      simp only [← Function.iterate_succ_apply]
      exact ⟨hiV, fun k hk => hmin (k + 1) (by omega) (by omega)⟩
  calc μ U ≤ μ ((V ∩ U) ∪ ⋃ i, (f ⁻¹' tubeAvoid f U V i) ∩ U) := measure_mono_ae hcover
    _ ≤ μ (V ∩ U) + μ (⋃ i, (f ⁻¹' tubeAvoid f U V i) ∩ U) := measure_union_le _ _
    _ ≤ μ (V ∩ U) + μ (V \ U) := by
        refine add_le_add le_rfl ?_
        refine (measure_iUnion_le _).trans (ENNReal.tsum_le_of_sum_range_le fun n => ?_)
        rw [← sum_tubeAvoid_add hf hU hV n]
        exact le_self_add
    _ = μ V := measure_inter_add_sdiff V hU

/-! ### Tubes around graphs -/

/-- The volume of a layer around a graph over a closed set. -/
theorem volume_graph_layer {k : ℕ} {P : Set (Fin k → ℝ)} (hP : IsClosed P) {g : (Fin k → ℝ) → ℝ}
    (hg : Continuous g) (t : ℝ) :
    (volume : Measure ((Fin k → ℝ) × ℝ)) {p | p.1 ∈ P ∧ |p.2 - g p.1| ≤ t} =
      ENNReal.ofReal (2 * t) * volume P := by
  have hclosed : IsClosed {p : (Fin k → ℝ) × ℝ | p.1 ∈ P ∧ |p.2 - g p.1| ≤ t} :=
    (hP.preimage continuous_fst).inter
      (isClosed_le (continuous_snd.sub (hg.comp continuous_fst)).abs continuous_const)
  rw [Measure.volume_eq_prod, Measure.prod_apply hclosed.measurableSet]
  have hslice : ∀ y : Fin k → ℝ,
      volume (Prod.mk y ⁻¹' {p : (Fin k → ℝ) × ℝ | p.1 ∈ P ∧ |p.2 - g p.1| ≤ t}) =
        P.indicator (fun _ => ENNReal.ofReal (2 * t)) y := by
    intro y
    by_cases hy : y ∈ P
    · have : Prod.mk y ⁻¹' {p : (Fin k → ℝ) × ℝ | p.1 ∈ P ∧ |p.2 - g p.1| ≤ t} =
          Icc (g y - t) (g y + t) := by
        ext z
        simp only [mem_preimage, mem_ofPred_eq, hy, true_and, mem_Icc, abs_le]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [this, Real.volume_Icc, indicator_of_mem hy]
      congr 1
      ring
    · have : Prod.mk y ⁻¹' {p : (Fin k → ℝ) × ℝ | p.1 ∈ P ∧ |p.2 - g p.1| ≤ t} = ∅ := by
        ext z
        simp [hy]
      rw [this, measure_empty, indicator_of_notMem hy]
  simp_rw [hslice]
  rw [lintegral_indicator_const hP.measurableSet]

/-- Points of a bounded set that are close to a second set are close to the common part of the two
closures. -/
theorem exists_near_closure_inter {E : Type*} [PseudoMetricSpace E] [ProperSpace E] {S F : Set E}
    (hS : Bornology.IsBounded S) {r : ℝ} (hr : 0 < r) :
    ∃ δ > (0 : ℝ), ∀ s ∈ S, ∀ f ∈ F, dist s f ≤ δ → ∃ z ∈ closure S ∩ closure F, dist s z < r := by
  set K := closure S ∩ closure F with hK
  have hcomp : IsCompact (closure S \ Metric.thickening r K) :=
    IsCompact.diff hS.isCompact_closure Metric.isOpen_thickening
  have hdisj : Disjoint (closure S \ Metric.thickening r K) (closure F) := by
    rw [Set.disjoint_left]
    rintro x ⟨hxS, hxK⟩ hxF
    exact hxK (Metric.self_subset_thickening hr K ⟨hxS, hxF⟩)
  obtain ⟨δ, hδ, hd⟩ := hdisj.exists_thickenings hcomp isClosed_closure
  refine ⟨δ / 2, half_pos hδ, fun s hs f hf hsf => ?_⟩
  by_contra hcon
  have hsK : s ∉ Metric.thickening r K := fun hmem => by
    obtain ⟨z, hz, hzr⟩ := Metric.mem_thickening_iff.1 hmem
    exact hcon ⟨z, hz, hzr⟩
  refine Set.disjoint_left.1 hd (Metric.self_subset_thickening hδ _ ⟨subset_closure hs, hsK⟩) ?_
  exact Metric.mem_thickening_iff.2 ⟨f, subset_closure hf, by linarith⟩

/-- The tube around the part of a set that lies in one Lipschitz graph. -/
theorem tube_small_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {k : ℕ} {S F : Set E}
    (hS : Bornology.IsBounded S) {L : ℝ≥0} (e : E ≃L[ℝ] (Fin k → ℝ) × ℝ)
    (g : (Fin k → ℝ) → ℝ) (hg : LipschitzWith L g) (h0 : μH[(k : ℝ)] (closure S ∩ closure F) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₀ > (0 : ℝ), ∀ ρ ∈ Ioo 0 ρ₀,
      μ {x | (∃ s ∈ S, (e s).2 = g (e s).1 ∧ dist x s ≤ ρ) ∧ ∃ f ∈ F, dist x f ≤ ρ} ≤
        ENNReal.ofReal (ε * ρ) := by
  -- a Lipschitz constant of the coordinates
  obtain ⟨C, hCpos, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ x y, dist (e x) (e y) ≤ C * dist x y := by
    refine ⟨‖(e : E →L[ℝ] (Fin k → ℝ) × ℝ)‖ + 1, by positivity, fun x y => ?_⟩
    have h1 := (e : E →L[ℝ] (Fin k → ℝ) × ℝ).lipschitzWith.dist_le_mul x y
    have h2 : (0 : ℝ) ≤ dist x y := dist_nonneg
    simp only [coe_nnNorm, ContinuousLinearEquiv.coe_coe] at h1
    linarith
  have hC1 : ∀ x y, dist (e x).1 (e y).1 ≤ C * dist x y := fun x y =>
    (le_max_left _ _).trans (hC x y)
  have hC2 : ∀ x y, |(e x).2 - (e y).2| ≤ C * dist x y := fun x y =>
    (le_max_right _ _).trans (hC x y)
  -- the measure in the coordinates
  have : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  have : (volume : Measure ((Fin k → ℝ) × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, μ.map e = c • (volume : Measure ((Fin k → ℝ) × ℝ)) :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul (μ.map e) volume⟩
  -- the projection of the common part is a compact null set
  set K := closure S ∩ closure F with hKdef
  have hK : IsCompact K := hS.isCompact_closure.inter_right isClosed_closure
  set P : Set (Fin k → ℝ) := (fun x => (e x).1) '' K with hPdef
  have hP : IsCompact P := hK.image (continuous_fst.comp e.continuous)
  have hP0 : volume P = 0 := by
    have hlip : LipschitzWith (Real.toNNReal C) (fun x => (e x).1) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [Real.coe_toNNReal _ hCpos.le]
        exact hC1 x y
    have h1 := hlip.hausdorffMeasure_image_le (Nat.cast_nonneg k) K
    rw [h0, mul_zero] at h1
    have h2 : (μH[(k : ℝ)] : Measure (Fin k → ℝ)) = volume := by
      simpa using hausdorffMeasure_pi_real (ι := Fin k)
    rw [← h2]
    exact nonpos_iff_eq_zero.1 h1
  -- the choice of the radius of the base
  set D : ℝ := 2 * (C * (1 + L)) with hD
  have hDpos : 0 < D := by positivity
  obtain ⟨η, hη, hηε⟩ : ∃ η > (0 : ℝ),
      (c : ℝ≥0∞) * (ENNReal.ofReal D * volume (Metric.cthickening η P)) ≤ ENNReal.ofReal ε := by
    have ht := tendsto_measure_cthickening_of_isCompact (μ := (volume : Measure (Fin k → ℝ))) hP
    rw [hP0] at ht
    have ht2 : Tendsto (fun r => (c : ℝ≥0∞) * (ENNReal.ofReal D *
        volume (Metric.cthickening r P))) (𝓝 0) (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a := (c : ℝ≥0∞))
        (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal D) ht (Or.inr ENNReal.ofReal_ne_top))
        (Or.inr ENNReal.coe_ne_top)
      simpa using this
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), (c : ℝ≥0∞) * (ENNReal.ofReal D *
        volume (Metric.cthickening r P)) ≤ ENNReal.ofReal ε :=
      (ht2.eventually (Iic_mem_nhds (ENNReal.ofReal_pos.2 hε))).filter_mono nhdsWithin_le_nhds
    obtain ⟨r, hr1, hr2⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨r, hr2, hr1⟩
  obtain ⟨δ, hδ, hnear⟩ := exists_near_closure_inter (F := F) hS
    (show (0 : ℝ) < η / (2 * C) by positivity)
  refine ⟨min (δ / 2) (η / (2 * C)), by positivity, fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := hρ.1
  have hρδ : ρ < δ / 2 := hρ.2.trans_le (min_le_left _ _)
  have hρη : ρ < η / (2 * C) := hρ.2.trans_le (min_le_right _ _)
  set t : ℝ := C * (1 + L) * ρ with ht
  set Z : Set ((Fin k → ℝ) × ℝ) := {p | p.1 ∈ Metric.cthickening η P ∧ |p.2 - g p.1| ≤ t} with hZ
  have hZclosed : IsClosed Z :=
    (Metric.isClosed_cthickening.preimage continuous_fst).inter
      (isClosed_le (continuous_snd.sub (hg.continuous.comp continuous_fst)).abs continuous_const)
  have hsub : {x | (∃ s ∈ S, (e s).2 = g (e s).1 ∧ dist x s ≤ ρ) ∧ ∃ f ∈ F, dist x f ≤ ρ} ⊆
      e ⁻¹' Z := by
    rintro x ⟨⟨s, hs, hsg, hxs⟩, f, hf, hxf⟩
    have hsf : dist s f ≤ δ := by
      have := dist_triangle_left s f x
      linarith
    obtain ⟨z, hz, hsz⟩ := hnear s hs f hf hsf
    refine ⟨?_, ?_⟩
    · refine Metric.mem_cthickening_of_dist_le _ (e z).1 _ _ ⟨z, hz, rfl⟩ ?_
      have h1 := hC1 x z
      have h2 := dist_triangle x s z
      have h3 : C * dist x z ≤ C * (η / (2 * C) + η / (2 * C)) :=
        mul_le_mul_of_nonneg_left (by linarith) hCpos.le
      have h4 : C * (η / (2 * C) + η / (2 * C)) = η := by
        field_simp
        ring
      linarith
    · have h1 := hC2 x s
      have h2 : |g (e s).1 - g (e x).1| ≤ L * (C * dist x s) := by
        have h3 := hg.dist_le_mul (e s).1 (e x).1
        rw [Real.dist_eq] at h3
        refine h3.trans (mul_le_mul_of_nonneg_left ?_ L.2)
        rw [dist_comm]
        exact hC1 x s
      have h5 : |(e x).2 - g (e x).1| ≤ |(e x).2 - (e s).2| + |g (e s).1 - g (e x).1| := by
        rw [hsg]
        exact abs_sub_le _ _ _
      have h6 : C * dist x s ≤ C * ρ := mul_le_mul_of_nonneg_left hxs hCpos.le
      have h7 : L * (C * dist x s) ≤ L * (C * ρ) := mul_le_mul_of_nonneg_left h6 L.2
      calc |(e x).2 - g (e x).1| ≤ C * ρ + L * (C * ρ) := by linarith
        _ = t := by rw [ht]; ring
  calc μ {x | (∃ s ∈ S, (e s).2 = g (e s).1 ∧ dist x s ≤ ρ) ∧ ∃ f ∈ F, dist x f ≤ ρ}
      ≤ μ (e ⁻¹' Z) := measure_mono hsub
    _ = μ.map e Z := (Measure.map_apply e.continuous.measurable hZclosed.measurableSet).symm
    _ = (c : ℝ≥0∞) * (ENNReal.ofReal (2 * t) * volume (Metric.cthickening η P)) := by
        rw [hc, smul_apply, hZ,
          volume_graph_layer Metric.isClosed_cthickening hg.continuous t]
        rfl
    _ = (c : ℝ≥0∞) * (ENNReal.ofReal D * volume (Metric.cthickening η P)) * ENNReal.ofReal ρ := by
        have : 2 * t = D * ρ := by rw [ht, hD]; ring
        rw [this, ENNReal.ofReal_mul hDpos.le]
        ring
    _ ≤ ENNReal.ofReal ε * ENNReal.ofReal ρ := by gcongr
    _ = ENNReal.ofReal (ε * ρ) := (ENNReal.ofReal_mul hε.le).symm

/-- The tube around a part of a set that lies in finitely many Lipschitz graphs: when `S` and `F` have
closures that meet in a null set of the dimension of the graphs, the points near `S` and near `F`
have a volume that is small compared with the distance. -/
theorem tube_small {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {k : ℕ} {S F : Set E}
    (hS : Bornology.IsBounded S) {m : ℕ} {L : ℝ≥0} (e : Fin m → E ≃L[ℝ] (Fin k → ℝ) × ℝ)
    (g : Fin m → (Fin k → ℝ) → ℝ) (hg : ∀ i, LipschitzWith L (g i))
    (hSg : ∀ x ∈ S, ∃ i, (e i x).2 = g i (e i x).1) (h0 : μH[(k : ℝ)] (closure S ∩ closure F) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₀ > (0 : ℝ), ∀ ρ ∈ Ioo 0 ρ₀,
      μ {x | (∃ s ∈ S, dist x s ≤ ρ) ∧ ∃ f ∈ F, dist x f ≤ ρ} ≤ ENNReal.ofReal (ε * ρ) := by
  have hε' : 0 < ε / (m + 1) := by positivity
  choose r hr hrμ using fun i => tube_small_one μ hS (e i) (g i) (hg i) h0 hε'
  obtain ⟨ρ₀, hρ₀, hle⟩ : ∃ ρ₀ > (0 : ℝ), ∀ i, ρ₀ ≤ r i := by
    have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, ρ ≤ r i :=
      eventually_all.2 fun i => (eventually_le_nhds (hr i)).filter_mono nhdsWithin_le_nhds
    obtain ⟨ρ, h1, h2⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨ρ, h2, h1⟩
  refine ⟨ρ₀, hρ₀, fun ρ hρ => ?_⟩
  have hsub : {x | (∃ s ∈ S, dist x s ≤ ρ) ∧ ∃ f ∈ F, dist x f ≤ ρ} ⊆
      ⋃ i, {x | (∃ s ∈ S, (e i s).2 = g i (e i s).1 ∧ dist x s ≤ ρ) ∧ ∃ f ∈ F, dist x f ≤ ρ} := by
    rintro x ⟨⟨s, hs, hxs⟩, hf⟩
    obtain ⟨i, hi⟩ := hSg s hs
    exact mem_iUnion.2 ⟨i, ⟨s, hs, hi, hxs⟩, hf⟩
  have hρ0 : 0 < ρ := hρ.1
  calc μ {x | (∃ s ∈ S, dist x s ≤ ρ) ∧ ∃ f ∈ F, dist x f ≤ ρ}
      ≤ ∑ i, μ {x | (∃ s ∈ S, (e i s).2 = g i (e i s).1 ∧ dist x s ≤ ρ) ∧
          ∃ f ∈ F, dist x f ≤ ρ} := (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _i : Fin m, ENNReal.ofReal (ε / (m + 1) * ρ) :=
        Finset.sum_le_sum fun i _ => hrμ i ρ ⟨hρ0, hρ.2.trans_le (hle i)⟩
    _ = ENNReal.ofReal (m * (ε / (m + 1) * ρ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (ε * ρ) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hm : (m : ℝ) / (m + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        calc (m : ℝ) * (ε / (m + 1) * ρ) = (m : ℝ) / (m + 1) * (ε * ρ) := by ring
          _ ≤ 1 * (ε * ρ) := by gcongr
          _ = ε * ρ := one_mul _

/-! ### Zeros of submersions -/

/-- Near a point where the strict derivative is onto, the level set is null in every dimension above
the dimension of the kernel. -/
theorem hausdorff_null_near_submersion {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : E → F} {f' : E →L[ℝ] F} {a : E}
    (hf : HasStrictFDerivAt f f' a) (hf' : Function.Surjective f') {d : ℝ}
    (hd : (Module.finrank ℝ E : ℝ) - Module.finrank ℝ F < d) (hd0 : 0 ≤ d) :
    ∃ U ∈ 𝓝 a, μH[d] (U ∩ {x | f x = f a}) = 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hrange : f'.range = ⊤ := LinearMap.range_eq_top.2 hf'
  set φ := hf.implicitToOpenPartialHomeomorph f f' hrange with hφ
  set G : f'.ker → E := hf.implicitFunction f f' hrange (f a) with hG
  obtain ⟨C, s, hs, hlip⟩ := (hf.to_implicitFunction hrange).exists_lipschitzOnWith
  have hcont : ContinuousAt (fun x => (φ x).2) a :=
    continuousAt_snd.comp (φ.continuousAt (hf.mem_implicitToOpenPartialHomeomorph_source hrange))
  have hφa : (φ a).2 = 0 := by
    rw [hφ, hf.implicitToOpenPartialHomeomorph_self hrange]
  have hmem : ∀ᶠ x in 𝓝 a, (φ x).2 ∈ s := hcont.eventually_mem (by rw [hφa]; exact hs)
  refine ⟨_, (hf.eq_implicitFunction hrange).and hmem, ?_⟩
  have hsub : {x | hf.implicitFunction f f' hrange (f x) (φ x).2 = x ∧ (φ x).2 ∈ s} ∩
      {x | f x = f a} ⊆ G '' s := by
    rintro x ⟨⟨hx, hxs⟩, hfx⟩
    rw [mem_ofPred_eq] at hfx
    rw [hfx] at hx
    exact ⟨_, hxs, hx⟩
  have hdim : (Module.finrank ℝ f'.ker : ℝ) < d := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (f' : E →ₗ[ℝ] F)
    have h2 : Module.finrank ℝ (LinearMap.range (f' : E →ₗ[ℝ] F)) = Module.finrank ℝ F := by
      rw [LinearMap.range_eq_top.2 hf', finrank_top]
    rw [h2] at h1
    have h3 : (Module.finrank ℝ F : ℝ) + Module.finrank ℝ f'.ker = Module.finrank ℝ E := by
      exact_mod_cast h1
    linarith
  have hnull : (μH[d] : Measure f'.ker) = 0 := Real.hausdorffMeasure_of_finrank_lt hdim
  refine measure_mono_null hsub (nonpos_iff_eq_zero.1 ?_)
  calc μH[d] (G '' s) ≤ (C : ℝ≥0∞) ^ d * μH[d] s := hlip.hausdorffMeasure_image_le hd0
    _ = 0 := by rw [hnull]; simp

/-- A subset of the common zeros of functions from a countable list, at each point of which some
function of the list has a surjective derivative onto a space of dimension `k`, is null in every
dimension above `dim E - k`. -/
theorem hausdorff_null_of_submersions {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J : Type*} [Countable J] {f : J → E → F}
    (hf : ∀ j, ContDiff ℝ 1 (f j)) {A : Set E}
    (hA : ∀ x ∈ A, ∃ j, f j x = 0 ∧ Function.Surjective (fderiv ℝ (f j) x)) {d : ℝ}
    (hd : (Module.finrank ℝ E : ℝ) - Module.finrank ℝ F < d) (hd0 : 0 ≤ d) : μH[d] A = 0 := by
  have hsub : A ⊆ ⋃ j, {x | f j x = 0 ∧ Function.Surjective (fderiv ℝ (f j) x)} := fun x hx =>
    mem_iUnion.2 (hA x hx)
  refine measure_mono_null hsub (measure_iUnion_null fun j => ?_)
  refine measure_null_of_locally_null _ fun x hx => ?_
  obtain ⟨U, hU, hnull⟩ := hausdorff_null_near_submersion
    ((hf j).contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero) hx.2 hd hd0
  refine ⟨_, inter_mem (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin,
    measure_mono_null ?_ hnull⟩
  rintro y ⟨hyU, hy⟩
  exact ⟨hyU, by rw [mem_ofPred_eq, hy.1, hx.1]⟩

end Cntm

alias measure_le_of_visit := Cntm.measure_le_of_visit
alias tube_small := Cntm.tube_small
alias hausdorff_null_of_submersions := Cntm.hausdorff_null_of_submersions

end HardBallsBox
