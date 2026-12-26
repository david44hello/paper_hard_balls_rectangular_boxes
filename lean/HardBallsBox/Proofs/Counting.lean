-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Defs
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Three measure-theoretic lemmas

* `measure_le_of_visit_before_return`: counting visits between returns.
* `speeds_null`: a set of times of positive frequency is met infinitely often by `σ t_i`, for
  almost every speed `σ`.
* `drifts_null`: the points `x_i + t_i b` of a torus visit a given ball infinitely often, for almost
  every drift `b`.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

section Returns

variable {X : Type*}

/-- The points whose orbit is in `V` at time `i` and has avoided `U` at the times `0, …, i`. -/
private def avoid (f : X → X) (U V : Set X) : ℕ → Set X
  | 0 => V \ U
  | i + 1 => (f ⁻¹' avoid f U V i) \ U

private theorem mem_avoid (f : X → X) (U V : Set X) (i : ℕ) (x : X) :
    x ∈ avoid f U V i ↔ f^[i] x ∈ V ∧ ∀ k ≤ i, f^[k] x ∉ U := by
  induction i generalizing x with
  | zero => simp [avoid]
  | succ i ih =>
    simp only [avoid, Set.mem_sdiff, mem_preimage, ih, ← Function.iterate_succ_apply]
    constructor
    · rintro ⟨⟨hV, hk⟩, hx⟩
      refine ⟨hV, fun k hki => ?_⟩
      cases k with
      | zero => simpa using hx
      | succ k => exact hk k (by omega)
    · rintro ⟨hV, hk⟩
      exact ⟨⟨hV, fun k hki => hk (k + 1) (by omega)⟩, by simpa using hk 0 (by omega)⟩

private theorem measurableSet_avoid [MeasurableSpace X] {f : X → X} (hf : Measurable f)
    {U V : Set X} (hU : MeasurableSet U) (hV : MeasurableSet V) (i : ℕ) :
    MeasurableSet (avoid f U V i) := by
  induction i with
  | zero => exact hV.diff hU
  | succ i ih => exact (hf ih).diff hU

/-- The visits to `V` at time `i + 1` before the first return to `U` have total mass at most that
of `V`. -/
private theorem sum_visits_add [MeasurableSpace X] {μ : Measure X} {f : X → X}
    (hf : MeasurePreserving f μ μ) {U V : Set X} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (n : ℕ) :
    ∑ i ∈ Finset.range n, μ ((f ⁻¹' avoid f U V i) ∩ U) + μ (avoid f U V n) = μ (V \ U) := by
  induction n with
  | zero => simp [avoid]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc, ← ih]
    congr 1
    rw [← hf.measure_preimage (measurableSet_avoid hf.measurable hU hV n).nullMeasurableSet]
    exact measure_inter_add_sdiff _ hU

end Returns

/-- Counting returns (Step 5 of Theorem 7.3): if almost every point of `U` visits `V` strictly
between two successive visits to `U`, then `V` is at least as large as `U`. -/
theorem measure_le_of_visit_before_return {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → X} (hf : MeasurePreserving f μ μ) {U V : Set X}
    (hU : MeasurableSet U) (hV : MeasurableSet V)
    (h : ∀ᵐ x ∂μ, x ∈ U → ∀ j > 0, f^[j] x ∈ U → (∀ i, 0 < i → i < j → f^[i] x ∉ U) →
      ∃ i, 0 < i ∧ i < j ∧ f^[i] x ∈ V) : μ U ≤ μ V := by
  classical
  have hcover : U ≤ᵐ[μ] ⋃ i, (f ⁻¹' avoid f U V i) ∩ U := by
    filter_upwards [h, hf.conservative.ae_mem_imp_frequently_image_mem hU.nullMeasurableSet]
      with x hx hrec hxU
    have hex : ∃ j, 0 < j ∧ f^[j] x ∈ U := by
      obtain ⟨j, hj, hjU⟩ := (frequently_atTop.1 (hrec hxU)) 1
      exact ⟨j, hj, hjU⟩
    have hmin : ∀ i, 0 < i → i < Nat.find hex → f^[i] x ∉ U := fun i hi hij hiU =>
      Nat.find_min hex hij ⟨hi, hiU⟩
    obtain ⟨i, hi, hij, hiV⟩ := hx hxU _ (Nat.find_spec hex).1 (Nat.find_spec hex).2 hmin
    obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    refine mem_iUnion.2 ⟨i, ?_, hxU⟩
    rw [mem_preimage, mem_avoid]
    simp only [← Function.iterate_succ_apply]
    exact ⟨hiV, fun k hk => hmin (k + 1) (by omega) (by omega)⟩
  calc μ U ≤ μ (⋃ i, (f ⁻¹' avoid f U V i) ∩ U) := measure_mono_ae hcover
    _ ≤ ∑' i, μ ((f ⁻¹' avoid f U V i) ∩ U) := measure_iUnion_le _
    _ ≤ μ (V \ U) := ENNReal.tsum_le_of_sum_range_le fun n => by
        rw [← sum_visits_add hf hU hV n]
        exact le_self_add
    _ ≤ μ V := measure_mono sdiff_subset

section Speeds

/-- If the points of `S` avoid `A` after multiplication by `t > 0`, then `S` and the rescaled part
of `A` share the interval `[a, b]`. -/
private theorem avoid_interval {A S : Set ℝ} (hA : MeasurableSet A) {a b t : ℝ} (ht : 0 < t)
    (hab : a ≤ b) (hS : ∀ σ ∈ S, σ * t ∉ A) :
    volume.real (S ∩ Icc a b) + (t⁻¹ * volume.real (A ∩ Icc 0 (b * t)) -
      t⁻¹ * volume.real (A ∩ Icc 0 (a * t))) ≤ b - a := by
  have hfin : ∀ (B : Set ℝ) (c d : ℝ), volume (B ∩ Icc c d) ≠ ∞ := fun B c d =>
    measure_ne_top_of_subset inter_subset_right (by simp)
  have hpre : (fun σ : ℝ => σ * t) ⁻¹' (A ∩ Icc (a * t) (b * t)) =
      (fun σ : ℝ => σ * t) ⁻¹' A ∩ Icc a b := by
    ext σ
    simp [mul_le_mul_iff_left₀ ht]
  have hvol : volume.real ((fun σ : ℝ => σ * t) ⁻¹' A ∩ Icc a b) =
      t⁻¹ * volume.real (A ∩ Icc (a * t) (b * t)) := by
    rw [← hpre, measureReal_def, Real.volume_preimage_mul_right ht.ne', ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.2 ht), measureReal_def]
  have hsplit : volume.real (A ∩ Icc 0 (b * t)) ≤
      volume.real (A ∩ Icc 0 (a * t)) + volume.real (A ∩ Icc (a * t) (b * t)) := by
    refine (measureReal_mono ?_ ?_).trans (measureReal_union_le _ _)
    · rintro y ⟨hyA, hy0, hyb⟩
      rcases le_total y (a * t) with hy | hy
      · exact Or.inl ⟨hyA, hy0, hy⟩
      · exact Or.inr ⟨hyA, hy, hyb⟩
    · exact measure_union_ne_top (hfin _ _ _) (hfin _ _ _)
  have hdisj : Disjoint (S ∩ Icc a b) ((fun σ : ℝ => σ * t) ⁻¹' A ∩ Icc a b) := by
    rw [Set.disjoint_left]
    rintro σ ⟨hσS, -⟩ ⟨hσA, -⟩
    exact hS σ hσS hσA
  have hmeas : MeasurableSet ((fun σ : ℝ => σ * t) ⁻¹' A ∩ Icc a b) :=
    ((measurable_id.mul_const t) hA).inter measurableSet_Icc
  have hsum : volume.real (S ∩ Icc a b) + volume.real ((fun σ : ℝ => σ * t) ⁻¹' A ∩ Icc a b) ≤
      b - a := by
    rw [← measureReal_union hdisj hmeas (hfin _ _ _) (hfin _ _ _)]
    refine (measureReal_mono (union_subset inter_subset_right inter_subset_right)
      (by simp)).trans ?_
    rw [Real.volume_real_Icc_of_le hab]
  have hmul := mul_le_mul_of_nonneg_left hsplit (inv_pos.2 ht).le
  rw [hvol] at hsum
  linarith

/-- A set of speeds that avoids `A` at all the times `t_i`, `i ≥ m`, fills at most the fraction
`1 - ρ` of every interval of positive speeds. -/
private theorem avoid_fraction {A S : Set ℝ} (hA : MeasurableSet A) {ρ : ℝ}
    (hfreq : Tendsto (fun T : ℝ => T⁻¹ * (volume (A ∩ Icc 0 T)).toReal) atTop (𝓝 ρ))
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {m : ℕ} (hS : ∀ σ ∈ S, ∀ i ≥ m, σ * t i ∉ A)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    volume.real (S ∩ Icc a b) ≤ (1 - ρ) * (b - a) := by
  have hlim : ∀ c : ℝ, 0 < c →
      Tendsto (fun i => (t i)⁻¹ * volume.real (A ∩ Icc 0 (c * t i))) atTop (𝓝 (c * ρ)) := by
    intro c hc
    refine ((hfreq.comp (ht.const_mul_atTop hc)).const_mul c).congr fun i => ?_
    simp only [Function.comp_apply, measureReal_def, mul_inv]
    field_simp
  have hle := le_of_tendsto
    (((hlim b (ha.trans_le hab)).sub (hlim a ha)).const_add (volume.real (S ∩ Icc a b)))
    (by
      filter_upwards [ht.eventually_gt_atTop 0, eventually_ge_atTop m] with i hi him
      exact avoid_interval hA hi hab fun σ hσ => hS σ hσ i him)
  linarith

end Speeds

/-- The speed argument of Lemma 6.12: a set of times of positive frequency is met by `σ t_i` for
infinitely many `i`, for almost every speed `σ`. -/
theorem speeds_null {A : Set ℝ} (hA : MeasurableSet A) {ρ : ℝ} (hρ : 0 < ρ)
    (hfreq : Tendsto (fun T : ℝ => T⁻¹ * (volume (A ∩ Icc 0 T)).toReal) atTop (𝓝 ρ))
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    volume {σ : ℝ | 0 < σ ∧ ∀ᶠ i in atTop, σ * t i ∉ A} = 0 := by
  have hsub : {σ : ℝ | 0 < σ ∧ ∀ᶠ i in atTop, σ * t i ∉ A} ⊆
      ⋃ m : ℕ, {σ : ℝ | 0 < σ ∧ ∀ i ≥ m, σ * t i ∉ A} := by
    rintro σ ⟨hσ, hev⟩
    obtain ⟨m, hm⟩ := eventually_atTop.1 hev
    exact mem_iUnion.2 ⟨m, hσ, hm⟩
  refine measure_mono_null hsub (measure_iUnion_null fun m => ?_)
  set S : Set ℝ := {σ : ℝ | 0 < σ ∧ ∀ i ≥ m, σ * t i ∉ A} with hSdef
  have hSmeas : MeasurableSet S := by
    have hSeq : S = Ioi 0 ∩ ⋂ i, ⋂ (_ : i ≥ m), (fun σ : ℝ => σ * t i) ⁻¹' Aᶜ := by
      ext σ
      simp [hSdef]
    rw [hSeq]
    exact measurableSet_Ioi.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      (measurable_id.mul_const (t i)) hA.compl)
  have hdens := IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (volume : Measure ℝ) S 1
  rw [← Measure.restrict_eq_zero, ← ae_eq_bot, ← eventually_false_iff_eq_bot]
  filter_upwards [hdens, ae_restrict_mem hSmeas] with σ hσ hσS
  have hlim := hσ (l := 𝓝[>] (0 : ℝ)) (fun _ => σ) (fun r => r) tendsto_id (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    simpa using (mem_Ioi.1 hr).le)
  have hbound : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      volume (S ∩ Metric.closedBall σ r) / volume (Metric.closedBall σ r) ≤
        ENNReal.ofReal (1 - ρ) := by
    filter_upwards [Ioo_mem_nhdsGT hσS.1] with r hr
    have hr0 : 0 < r := hr.1
    refine ENNReal.div_le_of_le_mul ?_
    have hle := avoid_fraction hA hfreq ht (S := S) (m := m) (fun τ hτ => hτ.2)
      (a := σ - r) (b := σ + r) (by linarith [hr.2]) (by linarith)
    rw [Real.closedBall_eq_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul' (by linarith),
      ← ENNReal.ofReal_toReal (a := volume (S ∩ Icc (σ - r) (σ + r)))
        (measure_ne_top_of_subset inter_subset_right (by simp))]
    exact ENNReal.ofReal_le_ofReal hle
  have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 - ρ) := le_of_tendsto hlim hbound
  exact absurd hone (not_le.2 (ENNReal.ofReal_lt_one.2 (by linarith)))

/-- Every point is within a fixed distance of the lattice with the periods `P`. -/
private theorem exists_near_lattice {ν : ℕ} {P : Fin ν → ℝ} (hP : ∀ s, 0 < P s)
    (y : EuclideanSpace ℝ (Fin ν)) :
    ∃ n : Fin ν → ℤ, ‖y - WithLp.toLp 2 (fun s => n s * P s)‖ ≤
      ‖(WithLp.toLp 2 P : EuclideanSpace ℝ (Fin ν))‖ := by
  refine ⟨fun s => round (y s / P s), ?_⟩
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun s _ => ?_)
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have hround := abs_sub_round (y s / P s)
  have hfac : y s - round (y s / P s) * P s = (y s / P s - round (y s / P s)) * P s := by
    rw [sub_mul, div_mul_cancel₀ _ (hP s).ne']
  simp only [PiLp.sub_apply, Real.norm_eq_abs]
  rw [hfac, abs_mul]
  nlinarith [abs_pos.2 (hP s).ne']

/-- The drift argument of Lemma 6.15: for almost every drift `b`, the points `x_i + t_i b` of a torus
visit a given ball for infinitely many `i`, for arbitrary offsets `x_i`. -/
theorem drifts_null {ν : ℕ} {P : Fin ν → ℝ} (hP : ∀ s, 0 < P s) {ρ : ℝ} (hρ : 0 < ρ)
    (x₀ : EuclideanSpace ℝ (Fin ν)) (x : ℕ → EuclideanSpace ℝ (Fin ν)) {t : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) :
    volume {b : EuclideanSpace ℝ (Fin ν) | ∀ᶠ i in atTop, ∀ n : Fin ν → ℤ,
      ρ ≤ ‖x i + t i • b - x₀ - WithLp.toLp 2 (fun s => n s * P s)‖} = 0 := by
  have hsub : {b : EuclideanSpace ℝ (Fin ν) | ∀ᶠ i in atTop, ∀ n : Fin ν → ℤ,
      ρ ≤ ‖x i + t i • b - x₀ - WithLp.toLp 2 (fun s => n s * P s)‖} ⊆
      ⋃ m : ℕ, {b : EuclideanSpace ℝ (Fin ν) | ∀ i ≥ m, ∀ n : Fin ν → ℤ,
        ρ ≤ ‖x i + t i • b - x₀ - WithLp.toLp 2 (fun s => n s * P s)‖} := by
    intro b hb
    obtain ⟨m, hm⟩ := eventually_atTop.1 hb
    exact mem_iUnion.2 ⟨m, hm⟩
  refine measure_mono_null hsub (measure_iUnion_null fun m => ?_)
  set S : Set (EuclideanSpace ℝ (Fin ν)) := {b | ∀ i ≥ m, ∀ n : Fin ν → ℤ,
    ρ ≤ ‖x i + t i • b - x₀ - WithLp.toLp 2 (fun s => n s * P s)‖} with hSdef
  set D : ℝ := ‖(WithLp.toLp 2 P : EuclideanSpace ℝ (Fin ν))‖
  have hdens := IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div
    (volume : Measure (EuclideanSpace ℝ (Fin ν))) S (2 * D / ρ)
  rw [← Measure.restrict_eq_zero, ← ae_eq_bot, ← eventually_false_iff_eq_bot]
  filter_upwards [hdens] with b hb
  -- the nearest lattice points give balls near `b`, of comparable size, that miss `S`
  choose n hn using fun i => exists_near_lattice hP (x i + t i • b - x₀)
  set z : ℕ → EuclideanSpace ℝ (Fin ν) := fun i =>
    x i + t i • b - x₀ - WithLp.toLp 2 (fun s => n i s * P s) with hz
  have hδ : Tendsto (fun i => ρ / 2 * (t i)⁻¹) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (tendsto_inv_atTop_zero.comp ht).const_mul (ρ / 2)
    · filter_upwards [ht.eventually_gt_atTop 0] with i hi
      exact mem_Ioi.2 (by positivity)
  have hlim := hb (l := atTop) (fun i => b - (t i)⁻¹ • z i) (fun i => ρ / 2 * (t i)⁻¹) hδ (by
    filter_upwards [ht.eventually_gt_atTop 0] with i hi
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hi)]
    calc (t i)⁻¹ * ‖z i‖ ≤ (t i)⁻¹ * D := by gcongr; exact hn i
      _ = 2 * D / ρ * (ρ / 2 * (t i)⁻¹) := by field_simp)
  have hzero : ∀ᶠ i in atTop, volume (S ∩ Metric.closedBall (b - (t i)⁻¹ • z i)
      (ρ / 2 * (t i)⁻¹)) / volume (Metric.closedBall (b - (t i)⁻¹ • z i) (ρ / 2 * (t i)⁻¹)) =
        0 := by
    filter_upwards [ht.eventually_gt_atTop 0, eventually_ge_atTop m] with i hi him
    have hempty : S ∩ Metric.closedBall (b - (t i)⁻¹ • z i) (ρ / 2 * (t i)⁻¹) = ∅ := by
      refine eq_empty_iff_forall_notMem.2 ?_
      rintro c ⟨hcS, hcb⟩
      have hc := hcS i him (n i)
      have hcz : x i + t i • c - x₀ - WithLp.toLp 2 (fun s => n i s * P s) =
          t i • (c - (b - (t i)⁻¹ • z i)) := by
        rw [smul_sub, smul_sub, smul_inv_smul₀ hi.ne']
        simp only [hz]
        module
      rw [Metric.mem_closedBall, dist_eq_norm] at hcb
      rw [hcz, norm_smul, Real.norm_eq_abs, abs_of_pos hi] at hc
      have hmul := mul_le_mul_of_nonneg_left hcb hi.le
      have hval : t i * (ρ / 2 * (t i)⁻¹) = ρ / 2 := by field_simp
      linarith
    rw [hempty, measure_empty, ENNReal.zero_div]
  exact zero_ne_one (tendsto_nhds_unique (tendsto_const_nhds.congr' (hzero.mono fun _ h => h.symm))
    hlim)

end HardBallsBox
