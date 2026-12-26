-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.DistBase
public import HardBallsBox.Proofs.TubeMeasure

/-!
# Tubes of variable width and sums over epochs

* `tube_limsup`: the volume of a tube of variable width around a set that lies in finitely many
  Lipschitz graphs.
* `lintegral_epoch_le`: the sum of a function over the times between two consecutive visits.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Tubl

/-! ### The upper semicontinuous envelope -/

/-- The upper semicontinuous envelope of a function. -/
private noncomputable def uscHull {E : Type*} [TopologicalSpace E] (h : E → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  limsup h (𝓝 x)

private theorem le_uscHull {E : Type*} [TopologicalSpace E] (h : E → ℝ≥0∞) (x : E) :
    h x ≤ uscHull h x := by
  refine le_limsup_of_frequently_le' ?_
  rw [Filter.Frequently]
  intro hc
  exact hc.self_of_nhds le_rfl

private theorem isOpen_uscHull_lt {E : Type*} [TopologicalSpace E] (h : E → ℝ≥0∞) (a : ℝ≥0∞) :
    IsOpen {x | uscHull h x < a} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨b, hb1, hb2⟩ := exists_between (show uscHull h x < a from hx)
  have h1 : ∀ᶠ z in 𝓝 x, h z < b := eventually_lt_of_limsup_lt hb1
  filter_upwards [eventually_eventually_nhds.2 h1] with y hy
  exact lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault) (hy.mono fun z hz => hz.le)) hb2

private theorem uscHull_eq {E : Type*} [TopologicalSpace E] {h : E → ℝ≥0∞} {x : E}
    (hx : UpperSemicontinuousAt h x) : uscHull h x = h x := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_) (le_uscHull h x)
  exact limsup_le_of_le (by isBoundedDefault) ((hx a ha).mono fun z hz => hz.le)

private theorem uscHull_le_one {E : Type*} [TopologicalSpace E] {h : E → ℝ≥0∞} (h1 : ∀ x, h x ≤ 1)
    (x : E) : uscHull h x ≤ 1 := limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall h1)

/-! ### Tubes of variable width -/

/-- The volume of the points over a closed set whose height over a graph lies between two bounds. -/
private theorem volume_annulus_le {k : ℕ} {P : Set (Fin k → ℝ)} (hP : IsClosed P)
    {g : (Fin k → ℝ) → ℝ} (hg : Continuous g) (a b : ℝ) :
    (volume : Measure ((Fin k → ℝ) × ℝ)) {p | p.1 ∈ P ∧ a ≤ |p.2 - g p.1| ∧ |p.2 - g p.1| ≤ b} ≤
      ENNReal.ofReal (2 * (b - a)) * volume P := by
  have hab : Continuous fun p : (Fin k → ℝ) × ℝ => |p.2 - g p.1| :=
    (continuous_snd.sub (hg.comp continuous_fst)).abs
  have hclosed : IsClosed {p : (Fin k → ℝ) × ℝ | p.1 ∈ P ∧ a ≤ |p.2 - g p.1| ∧ |p.2 - g p.1| ≤ b} :=
    (hP.preimage continuous_fst).inter
      ((isClosed_le continuous_const hab).inter (isClosed_le hab continuous_const))
  rw [Measure.volume_eq_prod, Measure.prod_apply hclosed.measurableSet]
  have hslice : ∀ y : Fin k → ℝ,
      volume (Prod.mk y ⁻¹' {p : (Fin k → ℝ) × ℝ | p.1 ∈ P ∧ a ≤ |p.2 - g p.1| ∧
        |p.2 - g p.1| ≤ b}) ≤ P.indicator (fun _ => ENNReal.ofReal (2 * (b - a))) y := by
    intro y
    by_cases hy : y ∈ P
    · have hsub : Prod.mk y ⁻¹' {p : (Fin k → ℝ) × ℝ | p.1 ∈ P ∧ a ≤ |p.2 - g p.1| ∧
          |p.2 - g p.1| ≤ b} ⊆ Icc (g y - b) (g y - a) ∪ Icc (g y + a) (g y + b) := by
        rintro z ⟨-, h1, h2⟩
        simp only at h1 h2
        rcases le_total 0 (z - g y) with h | h
        · rw [abs_of_nonneg h] at h1 h2
          exact Or.inr ⟨by linarith, by linarith⟩
        · rw [abs_of_nonpos h] at h1 h2
          exact Or.inl ⟨by linarith, by linarith⟩
      rw [indicator_of_mem hy]
      by_cases hba : a ≤ b
      · refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
        rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · refine (measure_mono hsub).trans ?_
        rw [Icc_eq_empty (by linarith), Icc_eq_empty (by linarith)]
        simp
    · have : Prod.mk y ⁻¹' {p : (Fin k → ℝ) × ℝ | p.1 ∈ P ∧ a ≤ |p.2 - g p.1| ∧
          |p.2 - g p.1| ≤ b} = ∅ := by
        ext z
        simp [hy]
      rw [this, measure_empty]
      exact zero_le
  refine (lintegral_mono hslice).trans ?_
  rw [lintegral_indicator_const hP.measurableSet]

/-- A number between zero and one lies in one of `N` steps. -/
private theorem exists_step {N : ℕ} (hN : 0 < N) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ j < N, (j : ℝ) / N ≤ t ∧ t ≤ (j + 1 : ℝ) / N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rcases h1.lt_or_eq with h | rfl
  · refine ⟨⌊N * t⌋₊, ?_, ?_, ?_⟩
    · rw [Nat.floor_lt (by positivity)]
      nlinarith
    · rw [div_le_iff₀ hN', mul_comm t]
      exact Nat.floor_le (by positivity)
    · rw [le_div_iff₀ hN', mul_comm t]
      exact (Nat.lt_floor_add_one _).le
  · refine ⟨N - 1, by omega, ?_, ?_⟩
    · rw [div_le_iff₀ hN', one_mul]
      exact_mod_cast Nat.sub_le N 1
    · rw [le_div_iff₀ hN', one_mul]
      have : N = N - 1 + 1 := by omega
      exact_mod_cast this.le

/-- The sum over the steps of the measures of the superlevel sets is at most the integral and an
error. -/
private theorem sum_superlevel_le {X : Type*} [MeasurableSpace X] (m : Measure X) {K : Set X}
    (hK : MeasurableSet K) {H : X → ℝ≥0∞} (hH : ∀ a, MeasurableSet {x | a ≤ H x}) {N : ℕ}
    (hN : 0 < N) :
    ∑ j ∈ Finset.range N, (N : ℝ≥0∞)⁻¹ * m (K ∩ {x | ((j : ℝ≥0∞) / N) ≤ H x}) ≤
      ∫⁻ x in K, H x ∂m + (N : ℝ≥0∞)⁻¹ * m K := by
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
  have hNt : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  have hmeas : ∀ j : ℕ, MeasurableSet {x | ((j : ℝ≥0∞) / N) ≤ H x} := fun j => hH _
  have h1 : ∀ j ∈ Finset.range N, (N : ℝ≥0∞)⁻¹ * m (K ∩ {x | ((j : ℝ≥0∞) / N) ≤ H x}) =
      ∫⁻ x in K, {x | ((j : ℝ≥0∞) / N) ≤ H x}.indicator (fun _ => (N : ℝ≥0∞)⁻¹) x ∂m := by
    intro j _
    rw [lintegral_indicator_const (hmeas j), Measure.restrict_apply (hmeas j), inter_comm]
  have hHm : Measurable H := measurable_of_Ici hH
  rw [Finset.sum_congr rfl h1, ← lintegral_finsetSum _ fun j _ =>
    measurable_const.indicator (hmeas j)]
  have h2 : ∫⁻ x in K, H x ∂m + (N : ℝ≥0∞)⁻¹ * m K = ∫⁻ x in K, (H x + (N : ℝ≥0∞)⁻¹) ∂m := by
    rw [lintegral_add_left hHm, setLIntegral_const]
  rw [h2]
  refine lintegral_mono fun x => ?_
  -- at most `N H x + 1` of the numbers `j` have `j / N ≤ H x`
  have h3 : ∑ j ∈ Finset.range N,
      {x | ((j : ℝ≥0∞) / N) ≤ H x}.indicator (fun _ => (N : ℝ≥0∞)⁻¹) x =
      ((Finset.range N).filter fun j : ℕ => ((j : ℝ≥0∞) / N) ≤ H x).card * (N : ℝ≥0∞)⁻¹ := by
    simp only [indicator_apply, mem_ofPred_eq]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [h3]
  set F := (Finset.range N).filter fun j : ℕ => ((j : ℝ≥0∞) / N) ≤ H x with hF
  rcases F.eq_empty_or_nonempty with h | h
  · simp [h]
  · set j := F.max' h with hj
    have hjF : j ∈ F := F.max'_mem h
    have hcard : F.card ≤ j + 1 := by
      have : F ⊆ Finset.range (j + 1) := fun i hi =>
        Finset.mem_range.2 (Nat.lt_succ_of_le (F.le_max' i hi))
      simpa using Finset.card_le_card this
    have hle : ((j : ℝ≥0∞) / N) ≤ H x := (Finset.mem_filter.1 hjF).2
    calc (F.card : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ ≤ ((j + 1 : ℕ) : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by gcongr
      _ = (j : ℝ≥0∞) / N + (N : ℝ≥0∞)⁻¹ := by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, div_eq_mul_inv]
      _ ≤ H x + (N : ℝ≥0∞)⁻¹ := by gcongr

/-- A finite constant times small numbers is small. -/
private theorem eventually_mul_le {c : ℝ≥0∞} (hc : c ≠ ⊤) {δ : ℝ≥0∞} (hδ : δ ≠ 0) {α : Type*}
    {F : Filter α} {u : α → ℝ≥0∞} (hu : Tendsto u F (𝓝 0)) : ∀ᶠ a in F, c * u a ≤ δ := by
  have h := ENNReal.Tendsto.const_mul (a := c) hu (Or.inr hc)
  rw [mul_zero] at h
  exact h.eventually (Iic_mem_nhds (pos_iff_ne_zero.2 hδ))

/-- The tube around the part of a set that lies in one Lipschitz graph. -/
private theorem tube_limsup_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {k : ℕ} {S : Set E} (hS : Bornology.IsBounded S) (hfin : μH[(k : ℝ)] (closure S) ≠ ⊤) {L : ℝ≥0}
    (e : E ≃L[ℝ] (Fin k → ℝ) × ℝ) (g : (Fin k → ℝ) → ℝ) (hg : LipschitzWith L g) :
    ∃ Q : ℝ≥0, ∀ H : E → ℝ≥0∞, (∀ x, H x ≤ 1) → (∀ a, IsOpen {x | H x < a}) → ∀ δ > (0 : ℝ),
      ∀ᶠ ε : ℝ in 𝓝[>] 0, μ {z | ∃ s ∈ S, (e s).2 = g (e s).1 ∧
        ENNReal.ofReal (dist z s) ≤ ENNReal.ofReal ε * H z} ≤
          ENNReal.ofReal ε * (Q * ∫⁻ x in closure S, H x ∂μH[(k : ℝ)] + ENNReal.ofReal δ) := by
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
  set K := closure S with hKdef
  have hK : IsCompact K := hS.isCompact_closure
  -- the measure of projections
  set C' : ℝ≥0 := Real.toNNReal C with hC'
  have hproj : ∀ A : Set E, volume ((fun x => (e x).1) '' A) ≤ (C' : ℝ≥0∞) ^ k * μH[(k : ℝ)] A := by
    intro A
    have hlip : LipschitzWith C' (fun x => (e x).1) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [hC', Real.coe_toNNReal _ hCpos.le]
        exact hC1 x y
    have h1 := hlip.hausdorffMeasure_image_le (Nat.cast_nonneg k) A
    have h2 : (μH[(k : ℝ)] : Measure (Fin k → ℝ)) = volume := by
      simpa using hausdorffMeasure_pi_real (ι := Fin k)
    rw [h2, ENNReal.rpow_natCast] at h1
    exact h1
  set D : ℝ := C * (1 + L) with hD
  have hDpos : 0 < D := by positivity
  refine ⟨c * Real.toNNReal (2 * D) * C' ^ k, fun H hH1 hHo δ hδ => ?_⟩
  set q : ℝ≥0∞ := c * ENNReal.ofReal (2 * D) with hq
  have hqt : q ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hδ2 : ENNReal.ofReal (δ / 2) ≠ 0 := by simpa using hδ
  -- the number of the steps
  obtain ⟨N, hN, hNδ⟩ : ∃ N : ℕ, 0 < N ∧
      (q * (C' : ℝ≥0∞) ^ k * μH[(k : ℝ)] K) * (N : ℝ≥0∞)⁻¹ ≤ ENNReal.ofReal (δ / 2) := by
    have h1 := eventually_mul_le (c := q * (C' : ℝ≥0∞) ^ k * μH[(k : ℝ)] K)
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hqt (by simp)) hfin) hδ2
      ENNReal.tendsto_inv_nat_nhds_zero
    obtain ⟨N, h2, h3⟩ := (h1.and (eventually_gt_atTop 0)).exists
    exact ⟨N, h3, h2⟩
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
  have hNt : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  -- the superlevel sets
  have hcl : ∀ a, IsClosed {x | a ≤ H x} := fun a => by
    have : {x | a ≤ H x} = {x | H x < a}ᶜ := by ext x; simp
    rw [this]
    exact (hHo a).isClosed_compl
  set A : ℕ → Set E := fun j => K ∩ {x | ((j : ℝ≥0∞) / N) ≤ H x} with hA
  have hAc : ∀ j, IsCompact (A j) := fun j => hK.inter_right (hcl _)
  set P : ℕ → Set (Fin k → ℝ) := fun j => (fun x => (e x).1) '' A j with hP
  have hPc : ∀ j, IsCompact (P j) := fun j => (hAc j).image (continuous_fst.comp e.continuous)
  -- the choice of the radius of the base
  obtain ⟨δ', hδ', hδq⟩ : ∃ δ' : ℝ, 0 < δ' ∧ q * ENNReal.ofReal δ' ≤ ENNReal.ofReal (δ / 2) := by
    have ht : Tendsto (fun r : ℝ => ENNReal.ofReal r) (𝓝[>] 0) (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0)
      rw [ENNReal.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨r, h1, h2⟩ := ((eventually_mul_le hqt hδ2 ht).and self_mem_nhdsWithin).exists
    exact ⟨r, h2, h1⟩
  have hη : ∀ j, ∃ η > (0 : ℝ), volume (Metric.cthickening η (P j)) ≤
      volume (P j) + ENNReal.ofReal δ' := by
    intro j
    have ht := tendsto_measure_cthickening_of_isCompact (μ := (volume : Measure (Fin k → ℝ))) (hPc j)
    have hlt : volume (P j) < volume (P j) + ENNReal.ofReal δ' :=
      ENNReal.lt_add_right (hPc j).measure_lt_top.ne (by simpa using hδ')
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), volume (Metric.cthickening r (P j)) ≤
        volume (P j) + ENNReal.ofReal δ' :=
      (ht.eventually (Iic_mem_nhds hlt)).filter_mono nhdsWithin_le_nhds
    obtain ⟨r, hr1, hr2⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨r, hr2, hr1⟩
  choose η hη0 hηP using hη
  -- points near `K` in a superlevel set are near the superlevel set of `K`
  have hnear : ∀ j : ℕ, ∃ ρ > (0 : ℝ), ρ ≤ 1 ∧ ∀ s ∈ K, ∀ z, dist z s ≤ ρ → ((j : ℝ≥0∞) / N) ≤ H z →
      ∃ x ∈ A j, dist z x < η j / C := by
    intro j
    have hbd : Bornology.IsBounded (Metric.cthickening 1 K ∩ {x | ((j : ℝ≥0∞) / N) ≤ H x}) :=
      hK.isBounded.cthickening.subset inter_subset_left
    obtain ⟨ρ, hρ, hn⟩ := Cntm.exists_near_closure_inter (F := K) hbd
      (show (0 : ℝ) < η j / C from div_pos (hη0 j) hCpos)
    refine ⟨min ρ 1, by positivity, min_le_right _ _, fun s hs z hz hHz => ?_⟩
    obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := hn z
      ⟨Metric.mem_cthickening_of_dist_le z s 1 K hs (hz.trans (min_le_right _ _)), hHz⟩ s hs
      (hz.trans (min_le_left _ _))
    rw [hK.isClosed.closure_eq] at hx2
    exact ⟨x, ⟨hx2, closure_minimal inter_subset_right (hcl _) hx1⟩, hx3⟩
  choose ρ hρ0 hρ1 hρ using hnear
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ j ∈ Finset.range N, ε ≤ ρ j :=
    (Finset.eventually_all _).2 fun j _ =>
      (eventually_le_nhds (hρ0 j)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hev, self_mem_nhdsWithin] with ε hερ hε
  have hε0 : (0 : ℝ) < ε := hε
  set Z : ℕ → Set ((Fin k → ℝ) × ℝ) := fun j => {p | p.1 ∈ Metric.cthickening (η j) (P j) ∧
    D * ε * (j / N) ≤ |p.2 - g p.1| ∧ |p.2 - g p.1| ≤ D * ε * ((j + 1) / N)} with hZ
  have hab : Continuous fun p : (Fin k → ℝ) × ℝ => |p.2 - g p.1| :=
    (continuous_snd.sub (hg.continuous.comp continuous_fst)).abs
  have hZc : ∀ j, IsClosed (Z j) := fun j =>
    (Metric.isClosed_cthickening.preimage continuous_fst).inter
      ((isClosed_le continuous_const hab).inter (isClosed_le hab continuous_const))
  have hsub : {z | ∃ s ∈ S, (e s).2 = g (e s).1 ∧
      ENNReal.ofReal (dist z s) ≤ ENNReal.ofReal ε * H z} ⊆ ⋃ j ∈ Finset.range N, e ⁻¹' Z j := by
    rintro z ⟨s, hs, hsg, hzs⟩
    have hHt : H z ≠ ⊤ := ((hH1 z).trans_lt ENNReal.one_lt_top).ne
    set b : ℝ := (H z).toReal with hb
    have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
    have hb1 : b ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hH1 z)
    have hHb : H z = ENNReal.ofReal b := (ENNReal.ofReal_toReal hHt).symm
    have hd : dist z s ≤ ε * b := by
      rw [hHb, ← ENNReal.ofReal_mul hε0.le] at hzs
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hzs
    have hv : |(e z).2 - g (e z).1| ≤ D * dist z s := by
      have h1 := hC2 z s
      have h2 : |g (e s).1 - g (e z).1| ≤ L * (C * dist z s) := by
        have h3 := hg.dist_le_mul (e s).1 (e z).1
        rw [Real.dist_eq] at h3
        refine h3.trans (mul_le_mul_of_nonneg_left ?_ L.2)
        rw [dist_comm]
        exact hC1 z s
      have h5 : |(e z).2 - g (e z).1| ≤ |(e z).2 - (e s).2| + |g (e s).1 - g (e z).1| := by
        rw [hsg]
        exact abs_sub_le _ _ _
      calc |(e z).2 - g (e z).1| ≤ C * dist z s + L * (C * dist z s) := by linarith
        _ = D * dist z s := by rw [hD]; ring
    set t : ℝ := |(e z).2 - g (e z).1| / (D * ε) with ht
    have hDε : 0 < D * ε := by positivity
    have htb : t ≤ b := by
      rw [ht, div_le_iff₀ hDε]
      calc |(e z).2 - g (e z).1| ≤ D * dist z s := hv
        _ ≤ D * (ε * b) := by gcongr
        _ = b * (D * ε) := by ring
    obtain ⟨j, hjN, hj1, hj2⟩ := exists_step hN (show 0 ≤ t by positivity) (htb.trans hb1)
    have htv : |(e z).2 - g (e z).1| = D * ε * t := by
      rw [ht]
      field_simp
    have hHj : ((j : ℝ≥0∞) / N) ≤ H z := by
      rw [hHb]
      have h1 : ((j : ℝ≥0∞) / N) = ENNReal.ofReal ((j : ℝ) / N) := by
        rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hN), ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast]
      rw [h1]
      exact ENNReal.ofReal_le_ofReal (hj1.trans htb)
    have hερj : ε ≤ ρ j := hερ j (Finset.mem_range.2 hjN)
    obtain ⟨x, hx, hxz⟩ := hρ j s (subset_closure hs) z (by nlinarith) hHj
    refine mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hjN, ?_, ?_, ?_⟩
    · refine Metric.mem_cthickening_of_dist_le _ (e x).1 _ _ ⟨x, hx, rfl⟩ ?_
      calc dist (e z).1 (e x).1 ≤ C * dist z x := hC1 z x
        _ ≤ C * (η j / C) := by gcongr
        _ = η j := by field_simp
    · rw [htv]
      gcongr
    · rw [htv]
      gcongr
  have hstep : ∀ j ∈ Finset.range N, μ (e ⁻¹' Z j) ≤
      ENNReal.ofReal ε * (q * (N : ℝ≥0∞)⁻¹ * ((C' : ℝ≥0∞) ^ k * μH[(k : ℝ)] (A j) +
        ENNReal.ofReal δ')) := by
    intro j _
    have h1 : 2 * (D * ε * ((j + 1) / N) - D * ε * (j / N)) = ε * (2 * D * (N : ℝ)⁻¹) := by
      field_simp
      ring
    have hNi : ENNReal.ofReal ((N : ℝ)⁻¹) = (N : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast hN), ENNReal.ofReal_natCast]
    calc μ (e ⁻¹' Z j) = μ.map e (Z j) :=
          (Measure.map_apply e.continuous.measurable (hZc j).measurableSet).symm
      _ = (c : ℝ≥0∞) * volume (Z j) := by
          rw [hc, smul_apply]
          rfl
      _ ≤ (c : ℝ≥0∞) * (ENNReal.ofReal (2 * (D * ε * ((j + 1) / N) - D * ε * (j / N))) *
            volume (Metric.cthickening (η j) (P j))) := by
          gcongr
          exact volume_annulus_le Metric.isClosed_cthickening hg.continuous _ _
      _ ≤ (c : ℝ≥0∞) * (ENNReal.ofReal (2 * (D * ε * ((j + 1) / N) - D * ε * (j / N))) *
            ((C' : ℝ≥0∞) ^ k * μH[(k : ℝ)] (A j) + ENNReal.ofReal δ')) := by
          gcongr
          exact (hηP j).trans (add_le_add (hproj _) le_rfl)
      _ = _ := by
          rw [h1, ENNReal.ofReal_mul hε0.le, ENNReal.ofReal_mul (by positivity), hNi, hq]
          ring
  have hsum := sum_superlevel_le (μH[(k : ℝ)] : Measure E) hK.isClosed.measurableSet
    (fun a => (hcl a).measurableSet) hN
  calc μ {z | ∃ s ∈ S, (e s).2 = g (e s).1 ∧ ENNReal.ofReal (dist z s) ≤ ENNReal.ofReal ε * H z}
      ≤ ∑ j ∈ Finset.range N, μ (e ⁻¹' Z j) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ j ∈ Finset.range N, ENNReal.ofReal ε * (q * (N : ℝ≥0∞)⁻¹ *
          ((C' : ℝ≥0∞) ^ k * μH[(k : ℝ)] (A j) + ENNReal.ofReal δ')) := Finset.sum_le_sum hstep
    _ = ENNReal.ofReal ε * (q * (C' : ℝ≥0∞) ^ k *
          ∑ j ∈ Finset.range N, (N : ℝ≥0∞)⁻¹ * μH[(k : ℝ)] (A j) + q * ENNReal.ofReal δ') := by
        rw [← Finset.mul_sum]
        congr 1
        have h1 : ∀ j, q * (N : ℝ≥0∞)⁻¹ * ((C' : ℝ≥0∞) ^ k * μH[(k : ℝ)] (A j) +
            ENNReal.ofReal δ') = q * (C' : ℝ≥0∞) ^ k * ((N : ℝ≥0∞)⁻¹ * μH[(k : ℝ)] (A j)) +
              (N : ℝ≥0∞)⁻¹ * (q * ENNReal.ofReal δ') := fun j => by ring
        simp_rw [h1]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, ← mul_assoc (N : ℝ≥0∞), ENNReal.mul_inv_cancel hN0 hNt, one_mul]
    _ ≤ ENNReal.ofReal ε * (q * (C' : ℝ≥0∞) ^ k * (∫⁻ x in K, H x ∂μH[(k : ℝ)] +
          (N : ℝ≥0∞)⁻¹ * μH[(k : ℝ)] K) + ENNReal.ofReal (δ / 2)) := by
        gcongr
    _ = ENNReal.ofReal ε * (q * (C' : ℝ≥0∞) ^ k * ∫⁻ x in K, H x ∂μH[(k : ℝ)] +
          ((q * (C' : ℝ≥0∞) ^ k * μH[(k : ℝ)] K) * (N : ℝ≥0∞)⁻¹ + ENNReal.ofReal (δ / 2))) := by
        ring
    _ ≤ ENNReal.ofReal ε * (q * (C' : ℝ≥0∞) ^ k * ∫⁻ x in K, H x ∂μH[(k : ℝ)] +
          (ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2))) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, hq]
        push_cast
        rfl

/-- The closure of a bounded set in finitely many Lipschitz graphs has a finite measure in the
dimension of the graphs. -/
private theorem closure_finite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {k : ℕ} {S : Set E}
    (hS : Bornology.IsBounded S) {m : ℕ} {L : ℝ≥0} (e : Fin m → E ≃L[ℝ] (Fin k → ℝ) × ℝ)
    (g : Fin m → (Fin k → ℝ) → ℝ) (hg : ∀ i, LipschitzWith L (g i))
    (hSg : ∀ x ∈ S, ∃ i, (e i x).2 = g i (e i x).1) : μH[(k : ℝ)] (closure S) ≠ ⊤ := by
  have hK : IsCompact (closure S) := hS.isCompact_closure
  have hcl : closure S ⊆ ⋃ i, {x | (e i x).2 = g i (e i x).1} := by
    refine closure_minimal (fun x hx => mem_iUnion.2 (hSg x hx)) (isClosed_iUnion_of_finite ?_)
    exact fun i => isClosed_eq (continuous_snd.comp (e i).continuous)
      ((hg i).continuous.comp (continuous_fst.comp (e i).continuous))
  have hsub : closure S ⊆ ⋃ i, (fun u : Fin k → ℝ => (e i).symm (u, g i u)) ''
      ((fun x => (e i x).1) '' closure S) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcl hx)
    refine mem_iUnion.2 ⟨i, (e i x).1, ⟨x, hx, rfl⟩, ?_⟩
    have hi' : (e i x).2 = g i (e i x).1 := hi
    simp only
    rw [← hi', Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply]
  refine ne_top_of_le_ne_top ?_ ((measure_mono hsub).trans (measure_iUnion_fintype_le _ _))
  refine (ENNReal.sum_lt_top.2 fun i _ => ?_).ne
  have hlip : LipschitzWith (‖((e i).symm : (Fin k → ℝ) × ℝ →L[ℝ] E)‖₊ * max 1 L)
      (fun u : Fin k → ℝ => (e i).symm (u, g i u)) :=
    ((e i).symm : (Fin k → ℝ) × ℝ →L[ℝ] E).lipschitzWith.comp (LipschitzWith.id.prodMk (hg i))
  refine (hlip.hausdorffMeasure_image_le (Nat.cast_nonneg k) _).trans_lt ?_
  have h2 : (μH[(k : ℝ)] : Measure (Fin k → ℝ)) = volume := by
    simpa using hausdorffMeasure_pi_real (ι := Fin k)
  rw [h2]
  exact ENNReal.mul_lt_top (by rw [ENNReal.rpow_natCast]; exact ENNReal.pow_lt_top ENNReal.coe_lt_top)
    (hK.image (continuous_fst.comp (e i).continuous)).measure_lt_top

theorem tube_limsup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {k : ℕ} {S : Set E}
    (hS : Bornology.IsBounded S) {m : ℕ} {L : ℝ≥0} (e : Fin m → E ≃L[ℝ] (Fin k → ℝ) × ℝ)
    (g : Fin m → (Fin k → ℝ) → ℝ) (hg : ∀ i, LipschitzWith L (g i))
    (hSg : ∀ x ∈ S, ∃ i, (e i x).2 = g i (e i x).1) :
    ∃ C : ℝ≥0, ∀ h : E → ℝ≥0∞, (∀ x, h x ≤ 1) →
      μH[(k : ℝ)] {x ∈ closure S | ¬ UpperSemicontinuousAt h x} = 0 → ∀ δ > (0 : ℝ),
        ∀ᶠ ε : ℝ in 𝓝[>] 0, μ {z | ∃ s ∈ S, ENNReal.ofReal (dist z s) ≤ ENNReal.ofReal ε * h z} ≤
          ENNReal.ofReal ε * (C * ∫⁻ x in closure S, h x ∂μH[(k : ℝ)] + ENNReal.ofReal δ) := by
  have hfin := closure_finite hS e g hg hSg
  choose Q hQ using fun i => tube_limsup_one μ hS hfin (e i) (g i) (hg i)
  refine ⟨∑ i, Q i, fun h h1 h0 δ hδ => ?_⟩
  have hint : ∫⁻ x in closure S, uscHull h x ∂μH[(k : ℝ)] = ∫⁻ x in closure S, h x ∂μH[(k : ℝ)] := by
    refine setLIntegral_congr_fun_ae isClosed_closure.measurableSet ?_
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) h0
    simp only [mem_ofPred_eq, Classical.not_imp] at hx
    exact ⟨hx.1, fun hu => hx.2 (uscHull_eq hu)⟩
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, μ {z | ∃ s ∈ S, (e i s).2 = g i (e i s).1 ∧
      ENNReal.ofReal (dist z s) ≤ ENNReal.ofReal ε * uscHull h z} ≤
        ENNReal.ofReal ε * (Q i * ∫⁻ x in closure S, uscHull h x ∂μH[(k : ℝ)] +
          ENNReal.ofReal (δ / (m + 1))) :=
    eventually_all.2 fun i => hQ i (uscHull h) (uscHull_le_one h1) (isOpen_uscHull_lt h) _
      (by positivity)
  filter_upwards [hev] with ε hε
  have hsub : {z | ∃ s ∈ S, ENNReal.ofReal (dist z s) ≤ ENNReal.ofReal ε * h z} ⊆
      ⋃ i, {z | ∃ s ∈ S, (e i s).2 = g i (e i s).1 ∧
        ENNReal.ofReal (dist z s) ≤ ENNReal.ofReal ε * uscHull h z} := by
    rintro z ⟨s, hs, hzs⟩
    obtain ⟨i, hi⟩ := hSg s hs
    exact mem_iUnion.2 ⟨i, s, hs, hi, hzs.trans (by gcongr; exact le_uscHull h z)⟩
  calc μ {z | ∃ s ∈ S, ENNReal.ofReal (dist z s) ≤ ENNReal.ofReal ε * h z}
      ≤ ∑ i, μ {z | ∃ s ∈ S, (e i s).2 = g i (e i s).1 ∧
          ENNReal.ofReal (dist z s) ≤ ENNReal.ofReal ε * uscHull h z} :=
        (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ i, ENNReal.ofReal ε * (Q i * ∫⁻ x in closure S, uscHull h x ∂μH[(k : ℝ)] +
          ENNReal.ofReal (δ / (m + 1))) := Finset.sum_le_sum fun i _ => hε i
    _ = ENNReal.ofReal ε * ((∑ i, (Q i : ℝ≥0∞)) * ∫⁻ x in closure S, h x ∂μH[(k : ℝ)] +
          m * ENNReal.ofReal (δ / (m + 1))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hint, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ _ := by
        rw [ENNReal.coe_finsetSum]
        gcongr
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

/-! ### Epochs -/

private theorem visitCount_shift {X : Type*} (f : X → X) (U : Set X) (n d : ℕ) (hd : 1 ≤ d) (y : X)
    (hy : f^[d] y ∈ U) : visitCount f U n (f^[d] y) + 1 ≤ visitCount f U (n + d) y := by
  classical
  have hfin : ∀ (m : ℕ) (z : X), {i : ℕ | 1 ≤ i ∧ i ≤ m ∧ f^[i] z ∈ U}.Finite := fun m z =>
    (finite_Icc 1 m).subset fun i hi => ⟨hi.1, hi.2.1⟩
  unfold visitCount
  have hinj : Function.Injective fun i : ℕ => i + d := add_left_injective d
  rw [← ncard_image_of_injective _ hinj, ← ncard_insert_of_notMem (a := d) _ ((hfin _ _).image _)]
  · refine ncard_le_ncard ?_ (hfin _ _)
    rintro i (rfl | ⟨j, ⟨h1, h2, h3⟩, rfl⟩)
    · exact ⟨hd, by omega, hy⟩
    · refine ⟨Nat.le_add_right_of_le h1, Nat.add_le_add_right h2 d, ?_⟩
      simp only
      rw [Function.iterate_add_apply]
      exact h3
  · rintro ⟨j, ⟨h1, -⟩, h2⟩
    simp only at h2
    omega

private theorem measurable_visitCount {X : Type*} [MeasurableSpace X] {f : X → X} (hf : Measurable f)
    {U : Set X} (hU : MeasurableSet U) (n : ℕ) : Measurable (visitCount f U n) := by
  classical
  have h : visitCount f U n = fun x => ∑ i ∈ Finset.Icc 1 n, if f^[i] x ∈ U then 1 else 0 := by
    funext x
    rw [Finset.sum_boole]
    unfold visitCount
    rw [← ncard_coe_finset]
    congr 1
    ext i
    simp [and_assoc]
  rw [h]
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite ((hf.iterate i) hU) measurable_const measurable_const

theorem lintegral_epoch_le {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → X} (hf : MeasurePreserving f μ μ) {U : Set X} (hU : MeasurableSet U) {g : X → ℝ≥0∞}
    (hg : Measurable g) (l : ℕ) :
    ∫⁻ x in U, ∑' n : ℕ, (if visitCount f U n x = l then g (f^[n] x) else 0) ∂μ ≤
      ∫⁻ x, g x ∂μ := by
  classical
  have hterm : ∀ n : ℕ, Measurable fun x => if visitCount f U n x = l then g (f^[n] x) else 0 :=
    fun n => Measurable.ite (measurable_visitCount hf.measurable hU n (measurableSet_singleton l))
      (hg.comp (hf.measurable.iterate n)) measurable_const
  rw [lintegral_tsum fun n => (hterm n).aemeasurable]
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  set F : ℕ → X → ℝ≥0∞ := fun n =>
    U.indicator fun x => if visitCount f U n x = l then g (f^[n] x) else 0 with hF
  have hFm : ∀ n, Measurable (F n) := fun n => (hterm n).indicator hU
  have h1 : ∀ n ∈ Finset.range N,
      ∫⁻ x in U, (if visitCount f U n x = l then g (f^[n] x) else 0) ∂μ =
        ∫⁻ x, F n (f^[N - n] x) ∂μ := by
    intro n _
    rw [(hf.iterate (N - n)).lintegral_comp (hFm n), lintegral_indicator hU]
  rw [Finset.sum_congr rfl h1, ← lintegral_finsetSum (f := fun n x => F n (f^[N - n] x)) _
    fun n _ => (hFm n).comp (hf.measurable.iterate _)]
  rw [← (hf.iterate N).lintegral_comp hg]
  refine lintegral_mono fun x => ?_
  -- at most one term does not vanish
  by_cases hex : ∃ n ∈ Finset.range N, f^[N - n] x ∈ U ∧ visitCount f U n (f^[N - n] x) = l
  · obtain ⟨n, hn, hnU, hnl⟩ := hex
    rw [Finset.sum_eq_single_of_mem n hn]
    · have hnN : n < N := Finset.mem_range.1 hn
      simp only [hF, indicator_of_mem hnU, hnl, if_true]
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hnN.le]
    · intro n' hn' hne
      have hnN : n < N := Finset.mem_range.1 hn
      have hnN' : n' < N := Finset.mem_range.1 hn'
      by_contra hcon
      have hU' : f^[N - n'] x ∈ U := by
        by_contra h
        exact hcon (by simp only [hF, indicator_of_notMem h])
      have hl' : visitCount f U n' (f^[N - n'] x) = l := by
        by_contra h
        exact hcon (by simp only [hF, indicator_of_mem hU', h, if_false])
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have h3 := visitCount_shift f U n' (n - n') (by omega) (f^[N - n] x)
        rw [← Function.iterate_add_apply, show n - n' + (N - n) = N - n' by omega,
          show n' + (n - n') = n by omega] at h3
        have := h3 hU'
        omega
      · have h3 := visitCount_shift f U n (n' - n) (by omega) (f^[N - n'] x)
        rw [← Function.iterate_add_apply, show n' - n + (N - n') = N - n by omega,
          show n + (n' - n) = n' by omega] at h3
        have := h3 hnU
        omega
  · rw [Finset.sum_eq_zero]
    · exact zero_le
    · intro n hn
      by_contra hcon
      refine hex ⟨n, hn, ?_, ?_⟩
      · by_contra h
        exact hcon (by simp only [hF, indicator_of_notMem h])
      · by_contra h
        refine hcon ?_
        simp only [hF, indicator_apply, h, if_false, ite_self]

end Tubl

alias tube_limsup := Tubl.tube_limsup
alias lintegral_epoch_le := Tubl.lintegral_epoch_le

end HardBallsBox
