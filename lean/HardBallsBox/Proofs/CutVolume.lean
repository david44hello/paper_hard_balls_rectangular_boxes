-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.TailBase
public import HardBallsBox.Proofs.DistBase
public import HardBallsBox.Proofs.SingularGraphs
public import HardBallsBox.Proofs.TubeLimsup
public import HardBallsBox.Proofs.BackwardCuts
public import HardBallsBox.Proofs.FlowMeasure
public import HardBallsBox.Proofs.PhaseCompare
public import HardBallsBox.Proofs.RankFamily
public import HardBallsBox.Proofs.WallTransport
public import HardBallsBox.Proofs.Persistence
public import HardBallsBox.Proofs.Trajectory
public import HardBallsBox.Proofs.Stable
public import HardBallsBox.Proofs.PhaseNull
public import HardBallsBox.Proofs.Components

/-!
# The volume of the states that come near a singularity from a thin layer

The states of a small ball in a thin layer around a hypersurface with a negative quadratic form are
carried along their orbits for a path length `k h`. This map is injective and preserves the volume.
After a translation of the lattice of the periods the states that come near a singularity lie in a
tube around finitely many Lipschitz graphs, whose width is contracted by a factor for each visit to an
open set `U`. The factor is an upper semicontinuous function at almost every state of the graphs. Its
sum over all `k` is bounded by a geometric series, because each earlier passage through the small ball
is a visit to `U`. When the layer shrinks to the hypersurface, the factors tend to zero almost
everywhere, so that the sum of their integrals over the graphs tends to zero, uniformly in the length
of the orbits.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal Pointwise

namespace Model

namespace Cuts

/-! ### Products of null sets of Hausdorff measures -/

section Hausdorff

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- The numerical data of a covering of a null set, with positive sizes. -/
theorem cut_exists_cover {N : Set X} {d : ℝ} (hd : 0 < d) (hN : μH[d] N = 0) {r ε : ℝ≥0∞}
    (hr : 0 < r) (hε : 0 < ε) :
    ∃ (t : ℕ → Set X) (δ : ℕ → ℝ), N ⊆ ⋃ i, t i ∧ (∀ i, 0 < δ i ∧ δ i ≤ 1 ∧
      ENNReal.ofReal (δ i) ≤ r ∧ Metric.ediam (t i) ≤ ENNReal.ofReal (δ i)) ∧
      ∑' i, ENNReal.ofReal (δ i) ^ d ≤ ε := by
  set r' := min r 1
  have hr' : 0 < r' := lt_min hr one_pos
  have hr'1 : r' ≤ 1 := min_le_right _ _
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨t, hNt, htr, hts⟩ : ∃ t : ℕ → Set X, N ⊆ ⋃ i, t i ∧ (∀ i, Metric.ediam (t i) ≤ r') ∧
      ∑' i, ⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ d < ε / 2 := by
    rw [Measure.hausdorffMeasure_apply] at hN
    have h1 := (ENNReal.iSup_eq_zero.1 (ENNReal.iSup_eq_zero.1 hN r') hr').trans_lt hε2
    simp only [iInf_lt_iff] at h1
    obtain ⟨t, h2, h3, h4⟩ := h1
    exact ⟨t, h2, h3, h4⟩
  obtain ⟨η, hη, hηs⟩ := ENNReal.exists_pos_sum_of_countable hε2.ne' ℕ
  set D : ℕ → ℝ≥0∞ := fun i => max (Metric.ediam (t i)) (min r' ((η i : ℝ≥0∞) ^ (1 / d)))
  have hD0 : ∀ i, 0 < D i := fun i =>
    lt_max_of_lt_right (lt_min hr' (ENNReal.rpow_pos (by exact_mod_cast hη i) ENNReal.coe_ne_top))
  have hDr : ∀ i, D i ≤ r' := fun i => max_le (htr i) (min_le_left _ _)
  have hDt : ∀ i, D i ≠ ⊤ := fun i => ne_top_of_le_ne_top ENNReal.one_ne_top ((hDr i).trans hr'1)
  have hof : ∀ i, ENNReal.ofReal (D i).toReal = D i := fun i => ENNReal.ofReal_toReal (hDt i)
  refine ⟨t, fun i => (D i).toReal, hNt, fun i => ⟨ENNReal.toReal_pos (hD0 i).ne' (hDt i), ?_, ?_,
    ?_⟩, ?_⟩
  · exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (hDr i).trans hr'1)
  · rw [hof]; exact (hDr i).trans (min_le_left _ _)
  · rw [hof]; exact le_max_left _ _
  · have h1 : ∀ i, ENNReal.ofReal (D i).toReal ^ d ≤
        (⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ d) + η i := by
      intro i
      rw [hof]
      have h2 : Metric.ediam (t i) ^ d ≤ ⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ d := by
        rcases (t i).eq_empty_or_nonempty with h | h
        · rw [h, Metric.ediam_empty, ENNReal.zero_rpow_of_pos hd]; exact bot_le
        · exact le_iSup (fun _ : (t i).Nonempty => Metric.ediam (t i) ^ d) h
      have h3 : (min r' ((η i : ℝ≥0∞) ^ (1 / d))) ^ d ≤ η i := by
        refine (ENNReal.rpow_le_rpow (min_le_right _ _) hd.le).trans ?_
        rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hd.ne', ENNReal.rpow_one]
      rcases max_cases (Metric.ediam (t i)) (min r' ((η i : ℝ≥0∞) ^ (1 / d))) with h | h
      · change (max _ _) ^ d ≤ _
        rw [h.1]; exact h2.trans le_self_add
      · change (max _ _) ^ d ≤ _
        rw [h.1]; exact h3.trans le_add_self
    calc _ ≤ ∑' i, ((⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ d) + (η i : ℝ≥0∞)) :=
          tsum_le_tsum h1
      _ = (∑' i, ⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ d) + ∑' i, (η i : ℝ≥0∞) :=
          tsum_add
      _ ≤ ε / 2 + ε / 2 := add_le_add hts.le hηs.le
      _ = ε := ENNReal.add_halves ε

theorem cut_ediam_prod {s : Set X} {J : Set ℝ} {D : ℝ≥0∞} (hs : Metric.ediam s ≤ D)
    (hJ : Metric.ediam J ≤ D) : Metric.ediam (s ×ˢ J) ≤ D := by
  refine Metric.ediam_le fun x hx y hy => ?_
  rw [Prod.edist_eq]
  exact max_le ((Metric.edist_le_ediam_of_mem hx.1 hy.1).trans hs)
    ((Metric.edist_le_ediam_of_mem hx.2 hy.2).trans hJ)

/-- A covering of the product of a null set with an interval of length one. -/
theorem cut_prod_cover {N : Set X} {d : ℝ} (hd : 0 < d) (hN : μH[d] N = 0) (a : ℝ) {r ε : ℝ≥0∞}
    (hr : 0 < r) (hε : 0 < ε) :
    ∃ (m : ℕ → ℕ) (t : (Σ i, Fin (m i)) → Set (X × ℝ)), (∀ i, Metric.ediam (t i) ≤ r) ∧
      N ×ˢ Icc a (a + 1) ⊆ ⋃ i, t i ∧ ∑' i, Metric.ediam (t i) ^ (d + 1) ≤ 3 * ε := by
  obtain ⟨t, δ, hNt, hδ, hsum⟩ := cut_exists_cover hd hN hr hε
  have hed : ∀ (i : ℕ) (j : ℝ), Metric.ediam (t i ×ˢ Icc (a + j * δ i) (a + (j + 1) * δ i)) ≤
      ENNReal.ofReal (δ i) := by
    intro i j
    refine cut_ediam_prod (hδ i).2.2.2 ?_
    rw [Real.ediam_Icc]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨fun i => ⌈1 / δ i⌉₊ + 1,
    fun k => t k.1 ×ˢ Icc (a + (k.2 : ℕ) * δ k.1) (a + ((k.2 : ℕ) + 1) * δ k.1),
    fun k => (hed k.1 _).trans (hδ k.1).2.2.1, ?_, ?_⟩
  · rintro ⟨x, u⟩ ⟨hx, hu⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hNt hx)
    have h0 := (hδ i).1
    have hq : 0 ≤ (u - a) / δ i := div_nonneg (by linarith [hu.1]) h0.le
    have h1 : ⌊(u - a) / δ i⌋₊ < ⌈1 / δ i⌉₊ + 1 := by
      refine Nat.lt_succ_of_le ((Nat.floor_le_floor ?_).trans (Nat.floor_le_ceil _))
      exact div_le_div_of_nonneg_right (by linarith [hu.2]) h0.le
    refine mem_iUnion.2 ⟨⟨i, ⟨_, h1⟩⟩, hi, ?_, ?_⟩
    · have := (le_div_iff₀ h0).1 (Nat.floor_le hq)
      change a + (⌊(u - a) / δ i⌋₊ : ℝ) * δ i ≤ u
      linarith
    · have := (div_lt_iff₀ h0).1 (Nat.lt_floor_add_one ((u - a) / δ i))
      change u ≤ a + ((⌊(u - a) / δ i⌋₊ : ℝ) + 1) * δ i
      linarith
  · have hterm : ∀ i, ((⌈1 / δ i⌉₊ + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (δ i) ^ (d + 1) ≤
        3 * ENNReal.ofReal (δ i) ^ d := by
      intro i
      obtain ⟨h0, h1, -, -⟩ := hδ i
      have h2 : ((⌈1 / δ i⌉₊ + 1 : ℕ) : ℝ) * δ i ≤ 3 := by
        have h3 := (Nat.ceil_lt_add_one (one_div_pos.2 h0).le).le
        have h4 : 1 / δ i * δ i = 1 := one_div_mul_cancel h0.ne'
        push_cast
        nlinarith
      have h5 : ((⌈1 / δ i⌉₊ + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (δ i) ≤ 3 := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_of_le_toReal (by simpa using h2)
      rw [ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 h0).ne' ENNReal.ofReal_ne_top,
        ENNReal.rpow_one, mul_comm (ENNReal.ofReal (δ i) ^ d), ← mul_assoc]
      gcongr
    calc _ ≤ ∑' k : Σ i, Fin (⌈1 / δ i⌉₊ + 1), ENNReal.ofReal (δ k.1) ^ (d + 1) :=
          tsum_le_tsum fun k => ENNReal.rpow_le_rpow (hed k.1 _) (by linarith)
      _ = ∑' i, ((⌈1 / δ i⌉₊ + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (δ i) ^ (d + 1) := by
          rw [tsum_sigma']
          refine tsum_congr fun i => ?_
          change ∑' _ : Fin (⌈1 / δ i⌉₊ + 1), ENNReal.ofReal (δ i) ^ (d + 1) = _
          rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑' i, 3 * ENNReal.ofReal (δ i) ^ d := tsum_le_tsum hterm
      _ = 3 * ∑' i, ENNReal.ofReal (δ i) ^ d := ENNReal.tsum_mul_left
      _ ≤ 3 * ε := by gcongr

/-- The product of a null set and the real line is null in the dimension that is larger by one. -/
theorem cut_prod_null {N : Set X} {d : ℝ} (hd : 0 < d) (hN : μH[d] N = 0) :
    μH[d + 1] (N ×ˢ (univ : Set ℝ)) = 0 := by
  have hcov : N ×ˢ (univ : Set ℝ) ⊆ ⋃ k : ℤ, N ×ˢ Icc (k : ℝ) (k + 1) := by
    rintro ⟨x, u⟩ ⟨hx, -⟩
    exact mem_iUnion.2 ⟨⌊u⌋, hx, Int.floor_le u, (Int.lt_floor_add_one u).le⟩
  refine measure_mono_null hcov (measure_iUnion_null fun k => ?_)
  have hpos : ∀ n : ℕ, 0 < (n : ℝ≥0∞)⁻¹ := fun n => ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
  choose m t h1 h2 h3 using fun n : ℕ => cut_prod_cover hd hN (k : ℝ) (hpos n) (hpos n)
  refine nonpos_iff_eq_zero.1 ((Measure.hausdorffMeasure_le_liminf_tsum (d + 1) _
    (fun n : ℕ => (n : ℝ≥0∞)⁻¹) ENNReal.tendsto_inv_nat_nhds_zero t (Eventually.of_forall h1)
    (Eventually.of_forall h2)).trans ?_)
  have h4 : Tendsto (fun n : ℕ => 3 * (n : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inr ENNReal.ofNat_ne_top)
  exact (liminf_le_liminf (Eventually.of_forall h3)).trans h4.liminf_eq.le

/-- The product of a null set and `ℝ^m` is null in the dimension that is larger by `m`. -/
theorem cut_prod_pi_null {N : Set X} {d : ℝ} (hd : 0 < d) (hN : μH[d] N = 0) : ∀ m : ℕ,
    μH[d + m] (N ×ˢ (univ : Set (Fin m → ℝ))) = 0 := by
  intro m
  induction m with
  | zero =>
    have hL : LipschitzWith 1 (fun x : X => (x, (0 : Fin 0 → ℝ))) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Prod.dist_eq]; simp
    have h1 : N ×ˢ (univ : Set (Fin 0 → ℝ)) ⊆ (fun x : X => (x, (0 : Fin 0 → ℝ))) '' N := by
      rintro ⟨x, u⟩ ⟨hx, -⟩
      exact ⟨x, hx, Prod.ext rfl (Subsingleton.elim _ _)⟩
    refine measure_mono_null h1 (nonpos_iff_eq_zero.1 ?_)
    refine (hL.hausdorffMeasure_image_le (by simpa using hd.le) N).trans ?_
    simp [hN]
  | succ m ih =>
    have h0 := cut_prod_null (by positivity) ih
    have hL : LipschitzWith 1
        (fun p : (X × (Fin m → ℝ)) × ℝ => (p.1.1, (Fin.cons p.2 p.1.2 : Fin (m + 1) → ℝ))) := by
      refine LipschitzWith.of_dist_le_mul fun p q => ?_
      rw [NNReal.coe_one, one_mul, Prod.dist_eq, Prod.dist_eq (x := p), Prod.dist_eq (x := p.1)]
      refine max_le ((le_max_left _ _).trans (le_max_left _ _)) ?_
      refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]; exact le_max_right _ _
      · simp only [Fin.cons_succ]
        exact (dist_le_pi_dist _ _ j).trans ((le_max_right _ _).trans (le_max_left _ _))
    have h1 : N ×ˢ (univ : Set (Fin (m + 1) → ℝ)) ⊆
        (fun p : (X × (Fin m → ℝ)) × ℝ => (p.1.1, (Fin.cons p.2 p.1.2 : Fin (m + 1) → ℝ))) ''
          ((N ×ˢ univ) ×ˢ univ) := by
      rintro ⟨x, u⟩ ⟨hx, -⟩
      exact ⟨((x, Fin.tail u), u 0), ⟨⟨hx, mem_univ _⟩, mem_univ _⟩,
        Prod.ext rfl (Fin.cons_self_tail u)⟩
    refine measure_mono_null h1 (nonpos_iff_eq_zero.1 ?_)
    refine (hL.hausdorffMeasure_image_le (by positivity) _).trans ?_
    have h2 : d + ((m + 1 : ℕ) : ℝ) = d + m + 1 := by push_cast; ring
    rw [h2, h0, mul_zero]

end Hausdorff

/-- The closure of a bounded set in finitely many Lipschitz graphs has a finite measure in the
dimension of the graphs. -/
theorem cut_closure_finite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

/-! ### Maps that preserve the volume, piece by piece -/

section Volume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- An injective map with a derivative of determinant one on an open set does not decrease the outer
measure. -/
theorem cut_measure_le_image {D : Set E} (hD : IsOpen D) {F : E → E} (hinj : InjOn F D)
    (hF : ∀ y ∈ D, ∃ L : E →L[ℝ] E, HasFDerivAt F L y ∧ |L.det| = 1) {A : Set E} (hA : A ⊆ D) :
    μ A ≤ μ (F '' A) := by
  classical
  choose! L hL hdet using hF
  have hc : ContinuousOn F D := fun y hy => (hL y hy).continuousAt.continuousWithinAt
  set G := toMeasurable μ (F '' A) with hG
  have hm : MeasurableSet (D ∩ F ⁻¹' G) := by
    have h1 : MeasurableSet ((D.domRestrict F) ⁻¹' G) :=
      hc.domRestrict.measurable (measurableSet_toMeasurable _ _)
    have h2 := hD.measurableSet.subtype_image h1
    convert h2 using 1
    ext x
    exact ⟨fun h => ⟨⟨x, h.1⟩, h.2, rfl⟩, fun ⟨z, hz, hx⟩ => hx ▸ ⟨z.2, hz⟩⟩
  calc μ A ≤ μ (D ∩ F ⁻¹' G) :=
        measure_mono fun x hx => ⟨hA hx, subset_toMeasurable _ _ (mem_image_of_mem F hx)⟩
    _ = ∫⁻ x in D ∩ F ⁻¹' G, ENNReal.ofReal |(L x).det| ∂μ := by
        rw [setLIntegral_congr_fun hm (g := fun _ => 1) fun x hx => by
          simp only [hdet x hx.1, ENNReal.ofReal_one]]
        simp
    _ = μ (F '' (D ∩ F ⁻¹' G)) := lintegral_abs_det_fderiv_eq_addHaar_image μ hm
        (fun x hx => (hL x hx.1).hasFDerivWithinAt) (hinj.mono inter_subset_left)
    _ ≤ μ G := measure_mono (by rintro _ ⟨x, hx, rfl⟩; exact hx.2)
    _ = μ (F '' A) := measure_toMeasurable _

/-- The same for a map that is changed by a translation on each of countably many pieces, when the
images of the pieces are disjoint. -/
theorem cut_measure_le_pieces {J : Type*} [Countable J] {D : Set E} (hD : IsOpen D) {F : E → E}
    (hinj : InjOn F D) (hF : ∀ y ∈ D, ∃ L : E →L[ℝ] E, HasFDerivAt F L y ∧ |L.det| = 1)
    (τ : J → E) {B : J → Set E} (hB : ∀ j, MeasurableSet (B j))
    (hdisj : ∀ j j', ∀ y ∈ D, ∀ y' ∈ D, F y ∈ B j → F y' ∈ B j' → F y + τ j = F y' + τ j' → j = j')
    {A : Set E} (hA : A ⊆ D) (hcov : ∀ y ∈ A, ∃ j, F y ∈ B j) {T : Set E}
    (hT : ∀ y ∈ A, ∀ j, F y ∈ B j → F y + τ j ∈ T) : μ A ≤ μ T := by
  classical
  have hF' : ∀ j, ∀ y ∈ D, ∃ L : E →L[ℝ] E, HasFDerivAt (fun y => F y + τ j) L y ∧
      |L.det| = 1 := fun j y hy => by
    obtain ⟨L, h1, h2⟩ := hF y hy
    exact ⟨L, h1.add_const _, h2⟩
  have hinj' : ∀ j, InjOn (fun y => F y + τ j) D := fun j y hy y' hy' h =>
    hinj hy hy' (add_right_cancel h)
  have hc : ContinuousOn F D := fun y hy => by
    obtain ⟨L, h1, -⟩ := hF y hy
    exact h1.continuousAt.continuousWithinAt
  have hm : ∀ j, MeasurableSet (D ∩ F ⁻¹' B j) := fun j => by
    have h1 : MeasurableSet ((D.domRestrict F) ⁻¹' B j) := hc.domRestrict.measurable (hB j)
    have h2 := hD.measurableSet.subtype_image h1
    convert h2 using 1
    ext x
    exact ⟨fun h => ⟨⟨x, h.1⟩, h.2, rfl⟩, fun ⟨z, hz, hx⟩ => hx ▸ ⟨z.2, hz⟩⟩
  set X : J → Set E := fun j => (fun y => F y + τ j) '' (D ∩ F ⁻¹' B j) with hX
  have hXm : ∀ j, MeasurableSet (X j) := by
    intro j
    choose! L hL hdet using hF' j
    exact measurable_image_of_fderivWithin (hm j)
      (fun x hx => (hL x hx.1).hasFDerivWithinAt) ((hinj' j).mono inter_subset_left)
  have hXd : Pairwise (Function.onFun Disjoint X) := by
    intro j j' hne
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', h⟩
    exact hne (hdisj j j' y hy.1 y' hy'.1 hy.2 hy'.2 h.symm)
  calc μ A ≤ μ (⋃ j, A ∩ F ⁻¹' B j) := measure_mono fun y hy => by
        obtain ⟨j, hj⟩ := hcov y hy
        exact mem_iUnion.2 ⟨j, hy, hj⟩
    _ ≤ ∑' j, μ (A ∩ F ⁻¹' B j) := measure_iUnion_le _
    _ ≤ ∑' j, μ.restrict T (X j) := by
        refine tsum_le_tsum fun j => ?_
        rw [Measure.restrict_apply (hXm j)]
        refine (cut_measure_le_image μ hD (hinj' j) (hF' j) (inter_subset_left.trans hA)).trans
          (measure_mono ?_)
        rintro _ ⟨y, ⟨hy, hyB⟩, rfl⟩
        exact ⟨⟨y, ⟨hA hy, hyB⟩, rfl⟩, hT y hy j hyB⟩
    _ = μ.restrict T (⋃ j, X j) := (measure_iUnion hXd hXm).symm
    _ ≤ μ.restrict T univ := measure_mono (subset_univ _)
    _ = μ T := by rw [Measure.restrict_apply_univ]

end Volume

/-! ### Sums over the visits -/

/-- When the exponent at a time of a set `Z` is at least the number of the earlier times of `Z`, the sum
is bounded by the geometric series. -/
theorem cut_sum_le {q : ℝ≥0∞} (hq : q ≤ 1) {Z : Set ℕ} {c : ℕ → ℕ}
    (hc : ∀ k ∈ Z, {i ∈ Z | i < k}.ncard ≤ c k) {a : ℕ → ℝ≥0∞} (ha : ∀ k ∈ Z, a k ≤ q ^ c k)
    (h0 : ∀ k ∉ Z, a k = 0) : ∑' k, a k ≤ (1 - q)⁻¹ := by
  have hfin : ∀ k, {i ∈ Z | i < k}.Finite := fun k =>
    (Set.finite_Iio k).subset fun i hi => hi.2
  have hmono : ∀ k ∈ Z, ∀ k' ∈ Z, k < k' → {i ∈ Z | i < k}.ncard < {i ∈ Z | i < k'}.ncard := by
    intro k hk k' _ hkk
    refine Set.ncard_lt_ncard ⟨fun i hi => ⟨hi.1, hi.2.trans hkk⟩, fun h => ?_⟩ (hfin k')
    exact lt_irrefl k (h ⟨hk, hkk⟩).2
  have hinj : Function.Injective fun k : Z => {i ∈ Z | i < (k : ℕ)}.ncard := by
    intro k k' h
    rcases lt_trichotomy (k : ℕ) k' with h1 | h1 | h1
    · exact absurd h (hmono _ k.2 _ k'.2 h1).ne
    · exact Subtype.ext h1
    · exact absurd h (hmono _ k'.2 _ k.2 h1).ne'
  calc ∑' k, a k = ∑' k : Z, a k := by
        refine (tsum_subtype_eq_of_support_subset fun k hk => ?_).symm
        by_contra h
        exact hk (h0 k h)
    _ ≤ ∑' k : Z, q ^ {i ∈ Z | i < (k : ℕ)}.ncard := tsum_le_tsum fun k =>
        (ha k k.2).trans (pow_le_pow_right_of_le_one hq (hc k k.2))
    _ ≤ ∑' j : ℕ, q ^ j := tsum_comp_le_tsum_of_injective hinj fun j => q ^ j
    _ = (1 - q)⁻¹ := ENNReal.tsum_geometric q

/-! ### Upper semicontinuity and integrals -/

/-- A function that is upper semicontinuous at almost every point is measurable up to a null set. -/
theorem cut_aemeasurable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {m : Measure X} {h : X → ℝ≥0∞} (hh : m {x | ¬ UpperSemicontinuousAt h x} = 0) :
    AEMeasurable h m := by
  set g : X → ℝ≥0∞ := fun x => ⨅ U ∈ {U : Set X | IsOpen U ∧ x ∈ U}, ⨆ y ∈ U, h y with hg
  have hlt : ∀ a : ℝ≥0∞, IsOpen {x | g x < a} := by
    intro a
    refine isOpen_iff_forall_mem_open.2 fun x hx => ?_
    simp only [hg, mem_ofPred_eq, iInf_lt_iff] at hx
    obtain ⟨U, hU, hlt⟩ := hx
    refine ⟨U, fun y hy => ?_, hU.1, hU.2⟩
    exact lt_of_le_of_lt (iInf₂_le (f := fun (U : Set X)
      (_ : U ∈ {U : Set X | IsOpen U ∧ y ∈ U}) => ⨆ y ∈ U, h y) U ⟨hU.1, hy⟩) hlt
  refine ⟨g, measurable_of_Iio fun a => (hlt a).measurableSet, ?_⟩
  have h1 : ∀ᵐ x ∂m, UpperSemicontinuousAt h x := ae_iff.2 hh
  filter_upwards [h1] with x hx
  refine le_antisymm (le_iInf₂ fun U hU => le_iSup₂ (f := fun y _ => h y) x hU.2) ?_
  refine le_of_forall_gt fun a ha => ?_
  obtain ⟨b, hb1, hb2⟩ := exists_between ha
  obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.1 (hx b hb1)
  exact ((iInf₂_le U ⟨hUo, hxU⟩).trans (iSup₂_le fun y hy => (hU hy).le)).trans_lt hb2

/-- Dominated convergence for a decreasing sequence of series of functions. -/
theorem cut_sum_tendsto {X : Type*} [MeasurableSpace X] {m : Measure X} [IsFiniteMeasure m]
    {h : ℕ → ℕ → X → ℝ≥0∞} (hm : ∀ j k, AEMeasurable (h j k) m)
    (hanti : ∀ k x, Antitone fun j => h j k x) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (hsum : ∀ x, ∑' k, h 0 k x ≤ K)
    (hlim : ∀ k, ∀ᵐ x ∂m, Tendsto (fun j => h j k x) atTop (𝓝 0)) :
    Tendsto (fun j => ∑' k, ∫⁻ x, h j k x ∂m) atTop (𝓝 0) := by
  have h1 : ∀ᵐ x ∂m, Tendsto (fun j => ∑' k, h j k x) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.2 hlim] with x hx
    have h2 := lintegral_tendsto_of_tendsto_of_antitone (μ := (Measure.count : Measure ℕ))
      (f := fun j k => h j k x) (F := fun _ => 0) (fun j => (measurable_of_countable _).aemeasurable)
      (Eventually.of_forall fun k => hanti k x)
      (by rw [lintegral_count]; exact ne_top_of_le_ne_top hK (hsum x)) (Eventually.of_forall hx)
    simpa only [lintegral_count, tsum_zero] using h2
  have h3 := lintegral_tendsto_of_tendsto_of_antitone (μ := m)
    (f := fun j x => ∑' k, h j k x) (F := fun _ => 0)
    (fun j => by
      have h2 : (fun x => ∑' k, h j k x) = fun x => ⨆ n, ∑ k ∈ Finset.range n, h j k x :=
        funext fun x => ENNReal.tsum_eq_iSup_nat
      rw [h2]
      exact AEMeasurable.iSup fun n => Finset.aemeasurable_fun_sum _ fun k _ => hm j k)
    (Eventually.of_forall fun x j j' hj => tsum_le_tsum fun k => hanti k x hj)
    (by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hK (measure_ne_top m univ))
        ((lintegral_mono hsum).trans ?_)
      rw [lintegral_const]) h1
  rw [lintegral_zero] at h3
  refine h3.congr fun j => ?_
  exact lintegral_tsum fun k => hm j k

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {ν : ℕ} {M : Model ι ν}

/-! ### The velocity without the common drift -/

theorem cut_internalFun_apply (V : Conf ι ν) (i : ι) (s : Fin ν) : M.internalFun V i s =
    V i s - if s ∈ M.box then 0 else (∑ j, M.mass j * V j s) / ∑ j, M.mass j := rfl

theorem cut_internalFun_add (V W : Conf ι ν) :
    M.internalFun (V + W) = M.internalFun V + M.internalFun W := by
  ext i s
  change (V + W) i s - (if s ∈ M.box then 0 else (∑ j, M.mass j * (V + W) j s) / ∑ j, M.mass j) =
    (V i s - if s ∈ M.box then 0 else (∑ j, M.mass j * V j s) / ∑ j, M.mass j) +
      (W i s - if s ∈ M.box then 0 else (∑ j, M.mass j * W j s) / ∑ j, M.mass j)
  by_cases hs : s ∈ M.box
  · simp [hs]
  · simp [hs, mul_add, Finset.sum_add_distrib, add_div]; ring

theorem cut_internalFun_smul (a : ℝ) (V : Conf ι ν) :
    M.internalFun (a • V) = a • M.internalFun V := by
  ext i s
  change (a • V) i s - (if s ∈ M.box then 0 else (∑ j, M.mass j * (a • V) j s) / ∑ j, M.mass j) =
    a * (V i s - if s ∈ M.box then 0 else (∑ j, M.mass j * V j s) / ∑ j, M.mass j)
  by_cases hs : s ∈ M.box
  · simp [hs]
  · have h : ∑ j, M.mass j * (a * V j s) = a * ∑ j, M.mass j * V j s := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    simp [hs, h]; ring

theorem cut_internalFun_of_mem {V : Conf ι ν} (hV : V ∈ M.velSpace) : M.internalFun V = V := by
  ext i s
  rw [cut_internalFun_apply]
  by_cases hs : s ∈ M.box
  · simp [hs]
  · simp [hs, hV s hs]

theorem cut_relVel_internalFun (e : M.Symbol) (V : Conf ι ν) :
    e.relVel (M.internalFun V) = e.relVel V := by
  ext s
  rw [relVel_apply, relVel_apply, cut_internalFun_apply, cut_internalFun_apply]
  by_cases hs : s ∈ M.box
  · simp [hs]
  · simp [hs, e.parity s hs]

/-- The reflections commute with the removal of the common drift. -/
theorem cut_internalFun_out (c : M.Contact) (q V : Conf ι ν) :
    M.internalFun (c.out q V) = c.out q (M.internalFun V) := by
  have h1 : c.e.lift (c.rel q) ∈ M.velSpace := normalSpace_le _ (lift_mem _ _)
  rw [c.out_eq, c.out_eq, cut_relVel_internalFun, sub_eq_add_neg, ← neg_smul, cut_internalFun_add,
    cut_internalFun_smul, cut_internalFun_of_mem h1, neg_smul, ← sub_eq_add_neg]

/-- The map to the states without a common drift is linear and continuous. -/
theorem cut_exists_rest (M : Model ι ν) :
    ∃ R : (Conf ι ν × Conf ι ν) →L[ℝ] M.LState, ∀ x, R x = M.restState x := by
  let K : Conf ι ν →ₗ[ℝ] M.velSpace :=
    { toFun := fun V => M.internal V
      map_add' := fun V W => Subtype.ext (cut_internalFun_add V W)
      map_smul' := fun a V => Subtype.ext (cut_internalFun_smul a V) }
  exact ⟨(ContinuousLinearMap.id ℝ (Conf ι ν)).prodMap (LinearMap.toContinuousLinearMap K),
    fun x => rfl⟩

theorem cut_continuous_restState : Continuous M.restState := by
  obtain ⟨R, hR⟩ := cut_exists_rest M
  have h : M.restState = R := funext fun x => (hR x).symm
  rw [h]
  exact R.continuous

theorem cut_speed_eq (x : Conf ι ν × Conf ι ν) :
    M.speed x = M.massNorm (M.restState x).2.1 := rfl

theorem cut_speed_nonneg (x : Conf ι ν × Conf ι ν) : 0 ≤ M.speed x := Real.sqrt_nonneg _

theorem cut_continuous_speed : Continuous M.speed := by
  have h : M.speed = fun x => M.massNorm (M.restState x).2.1 := rfl
  rw [h]
  exact Continuous.comp (g := fun x : M.LState => M.massNorm x.2.1) Comp.comp_continuous_massNorm
    cut_continuous_restState

theorem cut_speed_endState (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → M.massNorm (M.internalFun (endState q V s l).2) =
      M.massNorm (M.internalFun V) := by
  induction l with
  | nil => intro q V s _; rfl
  | cons a l ih =>
    intro q V s hF
    refine (ih _ _ _ hF.2.2.2.2).trans ?_
    rw [cut_internalFun_out, massNorm, massNorm, mInner_out a.1 _ _ _ hF.2.2.1.1]

theorem cut_interior_of_speed {x : Conf ι ν × Conf ι ν} (h1 : M.UStrict x.1) (h2 : 0 < M.speed x) :
    M.restState x ∈ M.interiorStates := by
  refine ⟨h1, fun h => ?_⟩
  rw [cut_speed_eq, h] at h2
  simp [massNorm, massInner] at h2

/-! ### The state after a given path length -/

theorem cut_speed_after {r : ℝ} {y z : Conf ι ν × Conf ι ν} (h : M.AfterPath r y z) :
    M.speed z = M.speed y := by
  obtain ⟨s, l, h1, -, h3⟩ := h
  have h4 := cut_speed_endState l _ _ _ h1
  rw [h3] at h4
  exact h4

theorem cut_speed_pos {r : ℝ} (hr : 0 < r) {y z : Conf ι ν × Conf ι ν} (h : M.AfterPath r y z) :
    0 < M.speed y := by
  obtain ⟨s, l, h1, h2, -⟩ := h
  refine lt_of_le_of_ne (cut_speed_nonneg y) fun h0 => ?_
  rw [← h0, mul_zero] at h2
  exact hr.ne h2

theorem cut_ap_strict {r : ℝ} {y z : Conf ι ν × Conf ι ν} (h : M.AfterPath r y z) :
    M.UStrict z.1 := by
  obtain ⟨s, l, h1, -, h3⟩ := h
  have h4 := Follows.stab_strict_end l _ _ _ h1
  rwa [h3] at h4

theorem cut_ap_unique {r : ℝ} (hr : 0 < r) {y z z' : Conf ι ν × Conf ι ν} (h : M.AfterPath r y z)
    (h' : M.AfterPath r y z') : z = z' := by
  have hp := cut_speed_pos hr h
  obtain ⟨s, l, h1, h2, h3⟩ := h
  obtain ⟨s', l', h1', h2', h3'⟩ := h'
  have ht : totalTime s l = totalTime s' l' := mul_right_cancel₀ hp.ne' (h2.trans h2'.symm)
  obtain ⟨rfl, rfl⟩ := h1.stab_unique l _ _ _ _ _ h1' ht
  exact h3.symm.trans h3'

/-- Time reversal. -/
@[expose] def cutRev (x : Conf ι ν × Conf ι ν) : Conf ι ν × Conf ι ν := (x.1, -x.2)

theorem cutRev_cutRev (x : Conf ι ν × Conf ι ν) : cutRev (cutRev x) = x := Prod.ext rfl (neg_neg _)

theorem cut_continuous_rev : Continuous (cutRev : Conf ι ν × Conf ι ν → _) :=
  continuous_fst.prodMk continuous_snd.neg

theorem cut_speed_rev (x : Conf ι ν × Conf ι ν) : M.speed (cutRev x) = M.speed x := by
  have h : M.internalFun (-x.2) = -M.internalFun x.2 := by
    rw [← neg_one_smul ℝ x.2, cut_internalFun_smul, neg_one_smul]
  change M.massNorm (M.internalFun (-x.2)) = _
  rw [h, Tran.massNorm_neg]
  rfl

theorem cut_ap_rev {r : ℝ} {y z : Conf ι ν × Conf ι ν} (hy : M.UStrict y.1)
    (h : M.AfterPath r y z) : M.AfterPath r (cutRev z) (cutRev y) := by
  have hs := cut_speed_after h
  obtain ⟨s, l, h1, h2, h3⟩ := h
  obtain ⟨s', l', g1, g2, g3, -⟩ := Rfam.follows_reverse l _ _ _ hy h1
  rw [h3] at g1 g3
  refine ⟨s', l', g1, ?_, g3⟩
  rw [g2, cut_speed_rev, hs, h2]

theorem cut_ap_injective {r : ℝ} (hr : 0 < r) {y y' z : Conf ι ν × Conf ι ν} (hy : M.UStrict y.1)
    (hy' : M.UStrict y'.1) (h : M.AfterPath r y z) (h' : M.AfterPath r y' z) : y = y' := by
  have h1 := cut_ap_unique hr (cut_ap_rev hy h) (cut_ap_rev hy' h')
  rw [← cutRev_cutRev y, h1, cutRev_cutRev]

/-- The rest of a longer segment. -/
theorem cut_ap_rest {r r' : ℝ} (hr : 0 < r) (hrr : r < r') {y z z' : Conf ι ν × Conf ι ν}
    (hy : M.UStrict y.1) (h : M.AfterPath r y z) (h' : M.AfterPath r' y z') :
    M.AfterPath (r' - r) z z' := by
  have hp := cut_speed_pos hr h
  have hsp := cut_speed_after h
  have hz := cut_ap_strict h
  have hz' := cut_ap_strict h'
  obtain ⟨s, l, h1, h2, h3⟩ := h
  obtain ⟨s', l', h1', h2', h3'⟩ := h'
  have ht : totalTime s l < totalTime s' l' := by
    refine lt_of_mul_lt_mul_right ?_ hp.le
    rwa [h2, h2']
  obtain ⟨q, v, hreg, hq0, hv0, hend⟩ := exists_trajectory_of_follows hy h1'
  have h5 : endState (q 0) (v 0) s l = (q (totalTime s l), v (totalTime s l)) :=
    Follows.stab_endState_eq (fun τ hτ => hreg τ ⟨hτ.1, hτ.2.trans ht.le⟩) (by rwa [hq0])
      (by rwa [hq0, hv0])
  rw [hq0, hv0, h3] at h5
  rw [h3'] at hend
  set t := totalTime s l
  set t' := totalTime s' l'
  have ht0 : 0 < t := h1.totalTime_pos
  have hreg' : M.IsURegularTrajectoryOn (Icc 0 (t' - t)) (fun u => q (u + t)) (fun u => v (u + t)) := by
    rw [regularOn_iff] at hreg ⊢
    intro τ hτ
    have h6 := Tran.regularAt_affine (q := q) (v := v) (x := 1) (a := t) (t := τ) one_pos
      (hreg _ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
    simpa only [one_mul, one_smul] using h6
  have e1 : q (0 + t) = z.1 := by rw [zero_add, h5]
  have e2 : v (0 + t) = z.2 := by rw [zero_add, h5]
  have e3 : q (t' - t + t) = z'.1 := by rw [sub_add_cancel, ← hend]
  have e4 : v (t' - t + t) = z'.2 := by rw [sub_add_cancel, ← hend]
  obtain ⟨σ, m, -, g1, g2, g3, -⟩ := exists_follows_of_regular (sub_pos.2 ht) hreg'
    (by simp only [e1]; exact ((ustrict_iff _).1 hz).2)
    (by simp only [e3]; exact ((ustrict_iff _).1 hz').2)
  simp only [e1, e2, e3, e4] at g1 g3
  refine ⟨σ, m, g1, ?_, g3⟩
  rw [g2, hsp, sub_mul, h2, h2']

/-! ### Translations -/

theorem cut_follows_translate {h : Conf ι ν} (hh : h ∈ M.utranslations) :
    ∃ f : M.Contact × ℝ → M.Contact × ℝ, (∀ l q V s, Follows q V s l →
      Follows (q + h) V s (l.map f) ∧ totalTime s (l.map f) = totalTime s l ∧
        endState (q + h) V s (l.map f) = ((endState q V s l).1 + h, (endState q V s l).2)) ∧
      ∀ l q V s, EndsSingular q V s l → EndsSingular (q + h) V s (l.map f) ∧
        totalTime s (l.map f) = totalTime s l := by
  obtain ⟨f, hf⟩ := Tran.exists_contact_perm (M := M) hh
  have hr : ∀ c q, (f.symm c).rel (q + h) = c.rel q := fun c q => by
    rw [(hf _ _).2, Equiv.apply_symm_apply]
  have he : ∀ c, (f.symm c).e = c.e := fun c => by
    have := (hf (f.symm c) 0).1
    rwa [Equiv.apply_symm_apply, eq_comm] at this
  have ho : ∀ c q V, (f.symm c).out (q + h) V = c.out q V := fun c q V => by
    rw [Contact.out, hr, he]; rfl
  have honly : ∀ (c : M.Contact) (q : Conf ι ν), c.Only q → (f.symm c).Only (q + h) := by
    refine fun c q hc => ⟨by rw [hr]; exact hc.1, fun c' hc' => ?_⟩
    rw [(hf c' _).2]
    exact hc.2 _ fun h0 => hc' (by rw [← h0, Equiv.symm_apply_apply])
  have hmove : ∀ (q V : Conf ι ν) (u : ℝ), q + h + u • V = q + u • V + h := fun q V u => by abel
  have hstrict : ∀ q : Conf ι ν, M.UStrict q → M.UStrict (q + h) := fun q hq =>
    Tran.ustrict_translation hh hq
  have hin : ∀ (c : M.Contact) (q V : Conf ι ν),
      inner ℝ ((f.symm c).rel (q + h)) ((f.symm c).e.relVel V) =
        inner ℝ (c.rel q) (c.e.relVel V) := fun c q V => by rw [hr, he]
  have htime : ∀ (l : List (M.Contact × ℝ)) (s : ℝ),
      totalTime s (l.map fun a => (f.symm a.1, a.2)) = totalTime s l := by
    intro l s
    simp [totalTime, Function.comp_def]
  refine ⟨fun a => (f.symm a.1, a.2), ?_, ?_⟩
  · intro l
    induction l with
    | nil =>
      rintro q V s ⟨hs, h1⟩
      refine ⟨⟨hs, fun u hu => ?_⟩, rfl, ?_⟩
      · rw [hmove]; exact hstrict _ (h1 u hu)
      · change (q + h + s • V, V) = (q + s • V + h, V)
        rw [hmove]
    | cons a l ih =>
      rintro q V s ⟨hs, h1, h2, h3, h4⟩
      obtain ⟨g1, -, g3⟩ := ih _ _ _ h4
      refine ⟨⟨hs, fun u hu => ?_, ?_, ?_, ?_⟩, htime _ _, ?_⟩
      · rw [hmove]; exact hstrict _ (h1 u hu)
      · change (f.symm a.1).Only (q + h + s • V)
        rw [hmove]; exact honly _ _ h2
      · change inner ℝ ((f.symm a.1).rel (q + h + s • V)) ((f.symm a.1).e.relVel V) < 0
        rw [hmove, hin]; exact h3
      · change Follows (q + h + s • V) ((f.symm a.1).out (q + h + s • V) V) a.2 _
        rw [hmove, ho]; exact g1
      · change endState (q + h + s • V) ((f.symm a.1).out (q + h + s • V) V) a.2 _ = _
        rw [hmove, ho]; exact g3
  · have hsing : ∀ q V : Conf ι ν, M.SingularHit q V → M.SingularHit (q + h) V := by
      rintro q V ⟨⟨c, hc⟩, h2⟩
      refine ⟨⟨f.symm c, by rw [hr]; exact hc⟩, ?_⟩
      rintro ⟨c', h3, h4⟩
      refine h2 ⟨f c', ⟨by rw [← (hf c' q).2]; exact h3.1, fun c'' hc'' => ?_⟩, ?_⟩
      · rw [← hr]
        exact h3.2 _ fun h0 => hc'' (by rw [← h0, Equiv.apply_symm_apply])
      · rw [← (hf c' q).2, (hf c' q).1]; exact h4
    intro l
    induction l with
    | nil =>
      rintro q V s ⟨hs, h1, h2⟩
      refine ⟨⟨hs, fun u hu => ?_, ?_⟩, rfl⟩
      · rw [hmove]; exact hstrict _ (h1 u hu)
      · rw [hmove]; exact hsing _ _ h2
    | cons a l ih =>
      rintro q V s ⟨hs, h1, h2, h3, h4⟩
      obtain ⟨g1, -⟩ := ih _ _ _ h4
      refine ⟨⟨hs, fun u hu => ?_, ?_, ?_, ?_⟩, htime _ _⟩
      · rw [hmove]; exact hstrict _ (h1 u hu)
      · change (f.symm a.1).Only (q + h + s • V)
        rw [hmove]; exact honly _ _ h2
      · change inner ℝ ((f.symm a.1).rel (q + h + s • V)) ((f.symm a.1).e.relVel V) < 0
        rw [hmove, hin]; exact h3
      · change EndsSingular (q + h + s • V) ((f.symm a.1).out (q + h + s • V) V) a.2 _
        rw [hmove, ho]; exact g1

theorem cut_ap_translate {h : Conf ι ν} (hh : h ∈ M.utranslations) {r : ℝ}
    {y z : Conf ι ν × Conf ι ν} (H : M.AfterPath r y z) :
    M.AfterPath r (y + (h, 0)) (z + (h, 0)) := by
  obtain ⟨f, hf, -⟩ := cut_follows_translate hh
  obtain ⟨s, l, h1, h2, h3⟩ := H
  obtain ⟨g1, g2, g3⟩ := hf l _ _ _ h1
  have e : (y + (h, 0)).2 = y.2 := add_zero _
  refine ⟨s, l.map f, ?_, ?_, ?_⟩
  · rw [e]; exact g1
  · rw [g2, ← h2, speed, e]; rfl
  · rw [e]
    refine g3.trans ?_
    rw [h3]
    exact Prod.ext rfl (add_zero _).symm

theorem cut_restState_translate (h : Conf ι ν) (x : Conf ι ν × Conf ι ν) :
    M.restState (x + (h, 0)) = ((M.restState x).1 + h, (M.restState x).2) := by
  have e : (x + (h, 0)).2 = x.2 := add_zero _
  rw [restState, e]; rfl

theorem cut_toPhase_translate {h : Conf ι ν} (hh : h ∈ M.utranslations)
    (x : Conf ι ν × Conf ι ν) :
    M.toPhase (M.restState (x + (h, 0))) = M.toPhase (M.restState x) := by
  rw [cut_restState_translate]
  exact Prod.ext (Comp.comp_uproj_add hh) rfl

theorem cut_singularSoon_translate {h : Conf ι ν} (hh : h ∈ M.utranslations) {N : ℕ} {ℓ₀ ℓ₁ : ℝ}
    {b : Conf ι ν × Conf ι ν} (hb : M.restState b ∈ M.singularSoon N ℓ₀ ℓ₁) :
    M.restState (b + (h, 0)) ∈ M.singularSoon N ℓ₀ ℓ₁ := by
  obtain ⟨f, -, hf⟩ := cut_follows_translate hh
  obtain ⟨⟨h1, h2⟩, s, l, h3, h4, h5, h6⟩ := hb
  obtain ⟨g1, g2⟩ := hf l _ _ _ h3
  rw [cut_restState_translate]
  refine ⟨⟨Tran.ustrict_translation hh h1, h2⟩, s, l.map f, g1, by simpa using h4, h5, ?_⟩
  rw [g2]; exact h6

theorem cut_visits_translate {h : Conf ι ν} (hh : h ∈ M.utranslations) (U : Set M.UPhase) (a : ℝ)
    (k : ℕ) (x : Conf ι ν × Conf ι ν) :
    M.pathVisits U a k (x + (h, 0)) = M.pathVisits U a k x := by
  unfold pathVisits
  congr 1
  ext i
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨y, h1, h2⟩
    refine ⟨y + (-h, 0), ?_, by rwa [cut_toPhase_translate (neg_mem hh)]⟩
    have h3 := cut_ap_translate (neg_mem hh) h1
    have e : x + (h, 0) + (-h, 0) = x :=
      Prod.ext (add_neg_cancel_right _ _) ((add_zero _).trans (add_zero _))
    rwa [e] at h3
  · rintro ⟨y, h1, h2⟩
    exact ⟨y + (h, 0), cut_ap_translate hh h1, by rwa [cut_toPhase_translate hh]⟩

/-! ### The map to the state after a given path length -/

section Det

variable {E E₁ E₂ : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E₁] [Module ℝ E₁]
  [AddCommGroup E₂] [Module ℝ E₂]

theorem cut_det_invol {f : E →ₗ[ℝ] E} (h : ∀ x, f (f x) = x) : |LinearMap.det f| = 1 := by
  have h1 : f ∘ₗ f = LinearMap.id := LinearMap.ext h
  have h2 : LinearMap.det f * LinearMap.det f = 1 := by
    rw [← LinearMap.det_comp, h1, LinearMap.det_id]
  have h3 : |LinearMap.det f| * |LinearMap.det f| = 1 := by rw [← abs_mul, h2, abs_one]
  exact (mul_self_eq_one_iff.1 h3).resolve_right (by linarith [abs_nonneg (LinearMap.det f)])

theorem cut_det_comp {f g : E →ₗ[ℝ] E} (hf : |LinearMap.det f| = 1) (hg : |LinearMap.det g| = 1) :
    |LinearMap.det (f ∘ₗ g)| = 1 := by
  rw [LinearMap.det_comp, abs_mul, hf, hg, one_mul]

/-- A shear is a product of two involutions. -/
theorem cut_det_shear {f : E₁ × E₂ →ₗ[ℝ] E₁ × E₂} (A : E₂ →ₗ[ℝ] E₁)
    (h : ∀ x, f x = (x.1 + A x.2, x.2)) : |LinearMap.det f| = 1 := by
  set g₁ : E₁ × E₂ →ₗ[ℝ] E₁ × E₂ :=
    (LinearMap.fst ℝ E₁ E₂ - A ∘ₗ LinearMap.snd ℝ E₁ E₂).prod (-LinearMap.snd ℝ E₁ E₂) with hg₁
  set g₂ : E₁ × E₂ →ₗ[ℝ] E₁ × E₂ :=
    (LinearMap.fst ℝ E₁ E₂).prod (-LinearMap.snd ℝ E₁ E₂) with hg₂
  have h1 : f = g₁ ∘ₗ g₂ := by
    refine LinearMap.ext fun x => ?_
    rw [h]
    simp [hg₁, hg₂]
  rw [h1]
  exact cut_det_comp (cut_det_invol fun x => by simp [hg₁]) (cut_det_invol fun x => by simp [hg₂])

theorem cut_det_shear' {f : E₁ × E₂ →ₗ[ℝ] E₁ × E₂} (A : E₁ →ₗ[ℝ] E₂)
    (h : ∀ x, f x = (x.1, x.2 + A x.1)) : |LinearMap.det f| = 1 := by
  set g₁ : E₁ × E₂ →ₗ[ℝ] E₁ × E₂ :=
    (-LinearMap.fst ℝ E₁ E₂).prod (LinearMap.snd ℝ E₁ E₂ - A ∘ₗ LinearMap.fst ℝ E₁ E₂) with hg₁
  set g₂ : E₁ × E₂ →ₗ[ℝ] E₁ × E₂ :=
    (-LinearMap.fst ℝ E₁ E₂).prod (LinearMap.snd ℝ E₁ E₂) with hg₂
  have h1 : f = g₁ ∘ₗ g₂ := by
    refine LinearMap.ext fun x => ?_
    rw [h]
    simp [hg₁, hg₂]
  rw [h1]
  exact cut_det_comp (cut_det_invol fun x => by simp [hg₁]) (cut_det_invol fun x => by simp [hg₂])

end Det

/-- The tangent maps preserve the volume. -/
theorem cut_det_tangentMap (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → |LinearMap.det (tangentMap q V s l)| = 1 := by
  have hfree : ∀ s : ℝ, |LinearMap.det (freeMap ι ν s)| = 1 := fun s =>
    cut_det_shear (s • LinearMap.id) fun x => rfl
  induction l with
  | nil => intro q V s _; exact hfree s
  | cons a l ih =>
    intro q V s hF
    refine cut_det_comp (ih _ _ _ hF.2.2.2.2) (cut_det_comp ?_ (hfree s))
    set R : Conf ι ν →ₗ[ℝ] Conf ι ν := a.1.e.refl ((2 * M.radius)⁻¹ • a.1.rel (q + s • V)) with hR
    have hRR : ∀ w, R (R w) = w := fun w => out_out a.1 _ w hF.2.2.1.1
    have h1 : a.1.tangent (q + s • V) V = (R.prodMap R) ∘ₗ
        ((LinearMap.fst ℝ (Conf ι ν) (Conf ι ν)).prod (LinearMap.snd ℝ (Conf ι ν) (Conf ι ν) +
          (R ∘ₗ a.1.kick (q + s • V) V) ∘ₗ LinearMap.fst ℝ (Conf ι ν) (Conf ι ν))) := by
      refine LinearMap.ext fun x => Prod.ext rfl ?_
      change R x.2 + a.1.kick (q + s • V) V x.1 = R (x.2 + R (a.1.kick (q + s • V) V x.1))
      rw [map_add, hRR]
    rw [h1]
    exact cut_det_comp (cut_det_invol fun x => Prod.ext (hRR x.1) (hRR x.2))
      (cut_det_shear' (R ∘ₗ a.1.kick (q + s • V) V) fun x => rfl)

variable (M) in
/-- The interior states that reach an interior state after the path length `r`. -/
@[expose] def cutDom (r : ℝ) : Set (Conf ι ν × Conf ι ν) :=
  {y | M.UStrict y.1 ∧ ∃ z, M.AfterPath r y z}

open Classical in
variable (M) in
/-- The state after the path length `r`. -/
noncomputable def cutMap (r : ℝ) (y : Conf ι ν × Conf ι ν) : Conf ι ν × Conf ι ν :=
  if h : ∃ z, M.AfterPath r y z then h.choose else y

theorem cutMap_eq {r : ℝ} (hr : 0 < r) {y z : Conf ι ν × Conf ι ν} (h : M.AfterPath r y z) :
    cutMap M r y = z := by
  have h1 : ∃ z, M.AfterPath r y z := ⟨z, h⟩
  rw [cutMap, dite_eq_left h1]
  exact cut_ap_unique hr h1.choose_spec h

theorem cut_after_cutMap {r : ℝ} (hr : 0 < r) {y : Conf ι ν × Conf ι ν} (h : y ∈ cutDom M r) :
    M.AfterPath r y (cutMap M r y) := by
  obtain ⟨z, hz⟩ := h.2
  rwa [cutMap_eq hr hz]

theorem cut_injOn {r : ℝ} (hr : 0 < r) : InjOn (cutMap M r) (cutDom M r) := by
  intro y hy y' hy' h
  have h1 := cut_after_cutMap hr hy
  rw [h] at h1
  exact cut_ap_injective hr hy.1 hy'.1 h1 (cut_after_cutMap hr hy')

theorem cut_hasFDerivAt {r : ℝ} (hr : 0 < r) {y : Conf ι ν × Conf ι ν} (hy : y ∈ cutDom M r) :
    (∀ᶠ z in 𝓝 y, z ∈ cutDom M r) ∧
      ∃ D : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν),
        HasFDerivAt (cutMap M r) D y ∧ |D.det| = 1 := by
  obtain ⟨hy1, z₀, hz₀⟩ := hy
  have hpos := cut_speed_pos hr hz₀
  obtain ⟨s, l, hF, hT, hE⟩ := hz₀
  obtain ⟨G, L, hG, -, hL, hev⟩ := follows_persist l ∅ y.1 y.2 s Set.finite_empty hF
    (fun c _ => hy1 c) (by simp)
  have hd : DifferentiableAt ℝ (fun w : Conf ι ν => r / M.massNorm (M.internalFun w)) y.2 := by
    obtain ⟨R, hR⟩ := cut_exists_rest M
    have h0 : ∀ w : Conf ι ν, M.internalFun w = (R (0, w)).2.1 := fun w => by rw [hR]; rfl
    have h1 : DifferentiableAt ℝ (fun w : Conf ι ν =>
        M.massInner (M.internalFun w) (M.internalFun w)) y.2 := by
      have h2 : ∀ i, DifferentiableAt ℝ (fun w : Conf ι ν => M.internalFun w i) y.2 := by
        intro i
        simp only [h0]
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => EuclideanSpace ℝ (Fin ν)) i).comp
          (M.velSpace.subtypeL.comp ((ContinuousLinearMap.snd ℝ _ _).comp
            (R.comp (ContinuousLinearMap.inr ℝ _ _))))).differentiableAt
      unfold massInner
      exact DifferentiableAt.fun_sum fun i _ => ((h2 i).inner ℝ (h2 i)).const_mul _
    have h3 : DifferentiableAt ℝ (fun w : Conf ι ν => M.massNorm (M.internalFun w)) y.2 :=
      h1.sqrt (Real.sqrt_pos.1 hpos).ne'
    have h4 : DifferentiableAt ℝ (fun w : Conf ι ν => (M.massNorm (M.internalFun w))⁻¹) y.2 :=
      h3.inv hpos.ne'
    have h4 := h4.const_mul r
    simpa only [div_eq_mul_inv] using h4
  obtain ⟨ℓ, hℓ⟩ := hd
  set κ : Conf ι ν × Conf ι ν → (Conf ι ν × Conf ι ν) × ℝ := fun z => (z, r / M.speed z) with hκ
  have hκd : HasFDerivAt κ ((ContinuousLinearMap.id ℝ _).prod
      (ℓ.comp (ContinuousLinearMap.snd ℝ _ _))) y :=
    (hasFDerivAt_id y).prodMk (hℓ.comp y hasFDerivAt_snd)
  have hκy : κ y = ((y.1, y.2), totalTime s l) := by
    refine Prod.ext rfl ?_
    change r / M.speed y = totalTime s l
    rw [← hT, mul_div_cancel_right₀ _ hpos.ne']
  have hsp : ∀ᶠ z in 𝓝 y, 0 < M.speed z := cut_continuous_speed.continuousAt.eventually_const_lt hpos
  have hnear : ∀ᶠ z in 𝓝 y, M.AfterPath r z (G (κ z)) := by
    have h1 := hκd.continuousAt.eventually (by rw [hκy]; exact hev)
    filter_upwards [h1, hsp] with z hz hz'
    obtain ⟨s', l', -, h3, h4, h5⟩ := hz (by simp)
    refine ⟨s', l', h3, ?_, h5⟩
    rw [h4]
    exact div_mul_cancel₀ _ hz'.ne'
  refine ⟨?_, ?_⟩
  · have ho : IsOpen {z : Conf ι ν × Conf ι ν | M.UStrict z.1} :=
      Comp.comp_isOpen_strict.preimage continuous_fst
    filter_upwards [hnear, ho.mem_nhds hy1] with z h1 h2
    exact ⟨h2, _, h1⟩
  rw [← hκy] at hG
  have hD : HasFDerivAt (cutMap M r) _ y :=
    (hG.comp y hκd).congr_of_eventuallyEq (hnear.mono fun z hz => cutMap_eq hr hz)
  refine ⟨_, hD, ?_⟩
  set A : Conf ι ν →ₗ[ℝ] Conf ι ν := ℓ.toLinearMap.smulRight y.2 with hA
  set Sh : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν) :=
    (LinearMap.fst ℝ (Conf ι ν) (Conf ι ν) + A ∘ₗ LinearMap.snd ℝ (Conf ι ν) (Conf ι ν)).prod
      (LinearMap.snd ℝ (Conf ι ν) (Conf ι ν)) with hSh
  have h1 : |LinearMap.det (tangentMap y.1 y.2 s l ∘ₗ Sh)| = 1 :=
    cut_det_comp (cut_det_tangentMap l _ _ _ hF) (cut_det_shear A fun x => rfl)
  rw [ContinuousLinearMap.det, ← h1]
  congr 2
  refine LinearMap.ext fun x => ?_
  change L (x, ℓ x.2) = tangentMap y.1 y.2 s l (x.1 + ℓ x.2 • y.2, x.2)
  have h2 : ((x.1 + ℓ x.2 • y.2, x.2) : Conf ι ν × Conf ι ν) = x + ℓ x.2 • (y.2, 0) := by
    refine Prod.ext rfl ?_
    simp
  rw [hL, h2, map_add, map_smul, tangentMap_flow l _ _ _ hF]

theorem cut_isOpen_dom {r : ℝ} (hr : 0 < r) : IsOpen (cutDom M r) :=
  isOpen_iff_mem_nhds.2 fun _ hy => (cut_hasFDerivAt hr hy).1

theorem cut_continuousAt {r : ℝ} (hr : 0 < r) {y : Conf ι ν × Conf ι ν} (hy : y ∈ cutDom M r) :
    ContinuousAt (cutMap M r) y := by
  obtain ⟨-, D, hD, -⟩ := cut_hasFDerivAt hr hy
  exact hD.continuousAt

/-- Near a state with a past the past depends continuously on the state. -/
theorem cut_past {r : ℝ} (hr : 0 < r) {w b : Conf ι ν × Conf ι ν} (hw : M.UStrict w.1)
    (h : M.AfterPath r w b) : ∃ P : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν, P b = w ∧
      ContinuousAt P b ∧ ∀ᶠ z in 𝓝 b, M.UStrict (P z).1 ∧ M.AfterPath r (P z) z := by
  have h1 := cut_ap_rev hw h
  have h2 : cutRev b ∈ cutDom M r := ⟨show M.UStrict b.1 from cut_ap_strict h, _, h1⟩
  refine ⟨fun z => cutRev (cutMap M r (cutRev z)), ?_, ?_, ?_⟩
  · simp only [cutMap_eq hr h1, cutRev_cutRev]
  · exact cut_continuous_rev.continuousAt.comp (ContinuousAt.comp (f := cutRev)
      (cut_continuousAt hr h2) cut_continuous_rev.continuousAt)
  · filter_upwards [cut_continuous_rev.continuousAt.eventually ((cut_hasFDerivAt hr h2).1)] with z hz
    have h3 := cut_after_cutMap hr hz
    refine ⟨show M.UStrict (cutMap M r (cutRev z)).1 from cut_ap_strict h3, ?_⟩
    have h4 := cut_ap_rev hz.1 h3
    rwa [cutRev_cutRev] at h4

theorem cut_continuousAt_toPhase {x : M.LState} (hx : x.2 ≠ 0) : ContinuousAt M.toPhase x := by
  have h1 : 0 < M.massNorm x.2.1 := Comp.comp_massNorm_pos fun h => hx (Subtype.ext h)
  refine ContinuousAt.prodMk ?_ ?_
  · exact (QuotientAddGroup.continuous_mk (N := M.utranslations)).continuousAt.comp continuousAt_fst
  · exact (Comp.comp_continuous_massNorm.continuousAt.inv₀ h1.ne').smul continuousAt_snd

/-- The number of visits to an open set does not decrease in the limit. -/
theorem cut_visits_lsc {U : Set M.UPhase} (hU : IsOpen U) {a : ℝ} (ha : 0 < a) (k : ℕ)
    {w : Conf ι ν × Conf ι ν} (hw : M.UStrict w.1) :
    ∀ᶠ x in 𝓝 w, M.pathVisits U a k w ≤ M.pathVisits U a k x := by
  have hfin : ∀ x, {i : ℕ | 1 ≤ i ∧ i ≤ k ∧ ∃ y, M.AfterPath (i * a) x y ∧
      M.toPhase (M.restState y) ∈ U}.Finite := fun x =>
    (Set.finite_Icc 1 k).subset fun i hi => ⟨hi.1, hi.2.1⟩
  have h1 : ∀ᶠ x in 𝓝 w, ∀ i ∈ {i : ℕ | 1 ≤ i ∧ i ≤ k ∧ ∃ y, M.AfterPath (i * a) w y ∧
      M.toPhase (M.restState y) ∈ U}, ∃ y, M.AfterPath (i * a) x y ∧
      M.toPhase (M.restState y) ∈ U := by
    refine (Filter.eventually_all_finite (hfin w)).2 ?_
    rintro i ⟨hi1, -, y, hy, hyU⟩
    have hr : 0 < (i : ℝ) * a := mul_pos (by exact_mod_cast hi1) ha
    have hd : w ∈ cutDom M (i * a) := ⟨hw, y, hy⟩
    have hs : 0 < M.speed y := by rw [cut_speed_after hy]; exact cut_speed_pos hr hy
    have hc : ContinuousAt (fun x => M.toPhase (M.restState (cutMap M (i * a) x))) w := by
      refine ContinuousAt.comp (g := M.toPhase) (cut_continuousAt_toPhase ?_)
        (cut_continuous_restState.continuousAt.comp (cut_continuousAt hr hd))
      rw [cutMap_eq hr hy]
      exact (cut_interior_of_speed (cut_ap_strict hy) hs).2
    have h2 := hc.eventually (hU.mem_nhds (by
      change M.toPhase (M.restState (cutMap M (i * a) w)) ∈ U
      rw [cutMap_eq hr hy]; exact hyU))
    filter_upwards [h2, (cut_hasFDerivAt hr hd).1] with x hx hx'
    exact ⟨_, cut_after_cutMap hr hx', hx⟩
  filter_upwards [h1] with x hx
  exact Set.ncard_le_ncard (fun i hi => ⟨hi.1, hi.2.1, hx i hi⟩) (hfin x)

/-! ### The lattice of the periods -/

variable (M) in
/-- The basis of the lattice of the periods. -/
noncomputable def cutBasis : Module.Basis (Σ _ : ι, Fin ν) ℝ (Conf ι ν) :=
  (Pi.basis fun _ : ι => (EuclideanSpace.basisFun (Fin ν) ℝ).toBasis).isUnitSMul
    (w := fun p => M.period p.2) fun p => (Brid.period_pos M p.2).ne'.isUnit

theorem cutBasis_mem (p : Σ _ : ι, Fin ν) : cutBasis M p ∈ M.utranslations := by
  obtain ⟨i, s⟩ := p
  have h : cutBasis M ⟨i, s⟩ = M.period s • Pi.single i (EuclideanSpace.single s (1 : ℝ)) := by
    rw [cutBasis, Module.Basis.isUnitSMul_apply, Pi.basis_apply]
    simp
  have h1 : ∀ j t, cutBasis M ⟨i, s⟩ j t = (if j = i ∧ t = s then 1 else 0 : ℤ) * M.period t := by
    intro j t
    rw [h]
    by_cases hj : j = i
    · subst hj
      by_cases ht : t = s
      · subst ht; simp
      · simp [ht]
    · simp [hj]
  refine ⟨fun t ht j => ⟨if j = i ∧ t = s then 1 else 0, (h1 j t).trans ?_⟩,
    fun t ht => ⟨0, fun j => ⟨if j = i ∧ t = s then 1 else 0, (h1 j t).trans ?_⟩⟩⟩
  · simp [period, ht]
  · simp [period, ht]

/-- A discrete group of translations with a bounded measurable set of representatives. -/
theorem cut_exists_lattice (M : Model ι ν) :
    ∃ (Λ : AddSubgroup (Conf ι ν)) (B : Set (Conf ι ν)), Countable Λ ∧
      IsClosed (Λ : Set (Conf ι ν)) ∧ (∀ g ∈ Λ, g ∈ M.utranslations) ∧
      (∃ ε > (0 : ℝ), ∀ g ∈ Λ, ‖g‖ < ε → g = 0) ∧ MeasurableSet B ∧ Bornology.IsBounded B ∧
      ∀ q, ∃ g ∈ Λ, q + g ∈ B := by
  set b := cutBasis M
  set L : Submodule ℤ (Conf ι ν) := Submodule.span ℤ (range b) with hL
  have hd : DiscreteTopology L.toAddSubgroup := inferInstance
  have hc : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
  refine ⟨L.toAddSubgroup, ZSpan.fundamentalDomain b, hc, AddSubgroup.isClosed_of_discreteTopology,
    fun g hg => ?_, ?_, ZSpan.fundamentalDomain_measurableSet b,
    ZSpan.fundamentalDomain_isBounded b, fun q => ⟨-(ZSpan.floor b q : Conf ι ν), ?_, ?_⟩⟩
  · have h : L ≤ AddSubgroup.toIntSubmodule M.utranslations := by
      rw [hL, Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      exact cutBasis_mem p
    exact h hg
  · obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 (isOpen_discrete {(0 : L.toAddSubgroup)}) 0 rfl
    refine ⟨ε, hε, fun g hg hgε => ?_⟩
    have h1 : (⟨g, hg⟩ : L.toAddSubgroup) ∈ Metric.ball 0 ε := by
      rw [mem_ball_zero_iff]; exact hgε
    exact congrArg Subtype.val (h h1)
  · exact neg_mem (ZSpan.floor b q).2
  · rw [← sub_eq_add_neg]
    exact ZSpan.fract_mem_fundamentalDomain b q

/-! ### The states before a singularity, with an arbitrary total momentum -/

/-- The states of a bounded region, with an arbitrary total momentum, that run into a singularity soon
lie in finitely many Lipschitz graphs, up to the frontier, which is null. -/
theorem cut_graphs (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hin : SemialgebraicGraphs)
    {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (N : ℕ) {ℓ₀ ℓ₁ : ℝ} (hℓ : 0 < ℓ₀)
    (B : ℝ) :
    ∃ (S : Set (Conf ι ν × Conf ι ν)) (k : ℕ), Module.finrank ℝ (Conf ι ν × Conf ι ν) = k + 1 ∧
      (∀ b ∈ Metric.closedBall 0 B, M.restState b ∈ M.singularSoon N ℓ₀ ℓ₁ → b ∈ S) ∧
      (∀ b ∈ S, M.restState b ∈ M.singularSoon N ℓ₀ ℓ₁) ∧
      Bornology.IsBounded S ∧ μH[(k : ℝ)] (closure S \ S) = 0 ∧
      ∃ (m : ℕ) (L : ℝ≥0) (e : Fin m → (Conf ι ν × Conf ι ν) ≃L[ℝ] (Fin k → ℝ) × ℝ)
        (g : Fin m → (Fin k → ℝ) → ℝ), (∀ i, LipschitzWith L (g i)) ∧
          ∀ x ∈ S, ∃ i, (e i x).2 = g i (e i x).1 := by
  obtain ⟨R, hR⟩ := cut_exists_rest M
  let J : M.LState →L[ℝ] Conf ι ν × Conf ι ν :=
    (ContinuousLinearMap.id ℝ (Conf ι ν)).prodMap M.velSpace.subtypeL
  have hJ : Function.RightInverse J R := fun x => by
    rw [hR]
    exact Prod.ext rfl (Subtype.ext (cut_internalFun_of_mem x.2.2))
  set d := Module.finrank ℝ R.ker with hd
  let c : R.ker ≃L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_fin_fun])
  let Φ : (Conf ι ν × Conf ι ν) ≃L[ℝ] M.LState × (Fin d → ℝ) :=
    (ContinuousLinearEquiv.equivOfRightInverse R J hJ).trans
      ((ContinuousLinearEquiv.refl ℝ M.LState).prodCongr c)
  have hΦ : ∀ x, (Φ x).1 = M.restState x := fun x => hR x
  set B₁ := ‖(Φ : (Conf ι ν × Conf ι ν) →L[ℝ] M.LState × (Fin d → ℝ))‖ * B with hB₁
  obtain ⟨S₀, k₀, hk₀, h1, h2, h3, h4, m, L, e, g, hg, h5⟩ :=
    singularSoon_graphs hν hN hin hT N (ℓ₁ := ℓ₁) hℓ B₁
  have hpos : (0 : ℝ) < k₀ := by
    have h6 : Module.finrank ℝ (Conf ι ν) = Fintype.card ι * ν := by
      rw [Module.finrank_pi_fintype]; simp
    have h7 : 2 * 2 ≤ Fintype.card ι * ν := Nat.mul_le_mul hN hν
    rw [Module.finrank_prod, h6] at hk₀
    have : 0 < k₀ := by omega
    exact_mod_cast this
  let A : ((Fin k₀ → ℝ) × (Fin d → ℝ)) ≃L[ℝ] (Fin (k₀ + d) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
        Module.finrank_fin_fun])
  let Q : (((Fin k₀ → ℝ) × ℝ) × (Fin d → ℝ)) ≃L[ℝ] ((Fin k₀ → ℝ) × (Fin d → ℝ)) × ℝ :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p => ((p.1.1, p.2), p.1.2)
        invFun := fun p => ((p.1.1, p.2), p.1.2)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  set S : Set (Conf ι ν × Conf ι ν) := Φ ⁻¹' (S₀ ×ˢ Metric.closedBall 0 B₁) with hS
  have hnorm : ∀ b ∈ Metric.closedBall (0 : Conf ι ν × Conf ι ν) B, ‖Φ b‖ ≤ B₁ := fun b hb =>
    ((Φ : (Conf ι ν × Conf ι ν) →L[ℝ] M.LState × (Fin d → ℝ)).le_opNorm b).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hb) (norm_nonneg _))
  refine ⟨S, k₀ + d, ?_, fun b hb hs => ⟨h1 ⟨?_, ?_⟩, ?_⟩, fun b hb => ?_, ?_, ?_, m,
    L * ‖(ContinuousLinearMap.fst ℝ (Fin k₀ → ℝ) (Fin d → ℝ)).comp
      (A.symm : (Fin (k₀ + d) → ℝ) →L[ℝ] (Fin k₀ → ℝ) × (Fin d → ℝ))‖₊,
    fun i => Φ.trans (((e i).prodCongr (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ))).trans
      (Q.trans (A.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)))),
    fun i w => g i (A.symm w).1, fun i => ?_, fun x hx => ?_⟩
  · rw [Φ.toLinearEquiv.finrank_eq, Module.finrank_prod, hk₀, Module.finrank_fin_fun]
    omega
  · rw [hΦ]; exact hs
  · rw [mem_closedBall_zero_iff]
    exact (_root_.norm_fst_le _).trans (hnorm b hb)
  · rw [mem_closedBall_zero_iff]
    exact (_root_.norm_snd_le _).trans (hnorm b hb)
  · rw [← hΦ]; exact h2 hb.1
  · have h6 : S = Φ.symm '' (S₀ ×ˢ Metric.closedBall 0 B₁) := (Φ.toEquiv.image_symm_eq_preimage _).symm
    rw [h6]
    exact (Φ.symm : M.LState × (Fin d → ℝ) →L[ℝ] Conf ι ν × Conf ι ν).lipschitzWith.isBounded_image
      (h3.prod Metric.isBounded_closedBall)
  · have h6 : closure S \ S ⊆ Φ.symm '' ((closure S₀ \ S₀) ×ˢ (univ : Set (Fin d → ℝ))) := by
      rintro x ⟨hx, hxS⟩
      have h7 : Φ x ∈ closure (S₀ ×ˢ Metric.closedBall (0 : Fin d → ℝ) B₁) :=
        map_mem_closure Φ.continuous hx fun y hy => hy
      rw [closure_prod_eq, Metric.isClosed_closedBall.closure_eq] at h7
      exact ⟨Φ x, ⟨⟨h7.1, fun h8 => hxS ⟨h8, h7.2⟩⟩, mem_univ _⟩, Φ.symm_apply_apply x⟩
    refine measure_mono_null h6 (nonpos_iff_eq_zero.1 ?_)
    refine ((Φ.symm : M.LState × (Fin d → ℝ) →L[ℝ] Conf ι ν × Conf ι ν).lipschitzWith.hausdorffMeasure_image_le
      (Nat.cast_nonneg _) _).trans ?_
    rw [Nat.cast_add, cut_prod_pi_null hpos h4 d, mul_zero]
  · exact (hg i).comp ((ContinuousLinearMap.fst ℝ (Fin k₀ → ℝ) (Fin d → ℝ)).comp
      (A.symm : (Fin (k₀ + d) → ℝ) →L[ℝ] (Fin k₀ → ℝ) × (Fin d → ℝ))).lipschitzWith
  · obtain ⟨i, hi⟩ := h5 _ hx.1
    refine ⟨i, ?_⟩
    change (e i (Φ x).1).2 = g i (A.symm (A ((e i (Φ x).1).1, (Φ x).2))).1
    rw [A.symm_apply_apply]
    exact hi

/-! ### The states that are carried from a small set -/

/-- The states that a translation of the lattice carries into a set. -/
@[expose] def cutHull (Λ : AddSubgroup (Conf ι ν)) (K : Set (Conf ι ν × Conf ι ν)) :
    Set (Conf ι ν × Conf ι ν) := {w | ∃ g ∈ Λ, w + (g, 0) ∈ K}

theorem cut_add_sub (w : Conf ι ν × Conf ι ν) (g : Conf ι ν) : w + (g, 0) + (-g, 0) = w :=
  Prod.ext (add_neg_cancel_right _ _) ((add_zero _).trans (add_zero _))

theorem cut_isClosed_hull {Λ : AddSubgroup (Conf ι ν)} (hΛ : IsClosed (Λ : Set (Conf ι ν)))
    {K : Set (Conf ι ν × Conf ι ν)} (hK : IsCompact K) : IsClosed (cutHull Λ K) := by
  have h1 : IsClosed {e : Conf ι ν × Conf ι ν | e.1 ∈ (Λ : Set (Conf ι ν)) ∧ e.2 = 0} :=
    (hΛ.preimage continuous_fst).inter (isClosed_eq continuous_snd continuous_const)
  have h2 : cutHull Λ K = {e : Conf ι ν × Conf ι ν | e.1 ∈ (Λ : Set (Conf ι ν)) ∧ e.2 = 0} + K := by
    ext w
    constructor
    · rintro ⟨g, hg, hw⟩
      refine Set.mem_add.2 ⟨(-g, 0), ⟨neg_mem hg, rfl⟩, _, hw, ?_⟩
      rw [add_comm]; exact cut_add_sub w g
    · rintro hw
      obtain ⟨⟨g, z⟩, ⟨hg, hz⟩, y, hy, rfl⟩ := Set.mem_add.1 hw
      simp only at hz
      subst hz
      refine ⟨-g, neg_mem hg, ?_⟩
      rw [add_comm (g, (0 : Conf ι ν)) y, cut_add_sub]
      exact hy
  rw [h2]
  exact h1.add_right_of_isCompact hK

theorem cut_rev_strict {x : Conf ι ν × Conf ι ν} (h : M.UStrict x.1) :
    M.UStrict (cutRev x).1 := h

/-- The contraction factor at a state: the state has a past in the set `K` after `k` steps, and each
visit to `U` on the way contributes a factor. -/
noncomputable def cutWeight (M : Model ι ν) (U : Set M.UPhase) (h : ℝ) (q : ℝ≥0∞)
    (K : Set (Conf ι ν × Conf ι ν)) (k : ℕ) (z : Conf ι ν × Conf ι ν) : ℝ≥0∞ :=
  ⨆ (w : Conf ι ν × Conf ι ν) (_ : 1 ≤ k ∧ w ∈ K ∧ M.AfterPath (k * h) w z),
    q ^ M.pathVisits U h k w

section Weight

variable {U : Set M.UPhase} {h : ℝ} {q : ℝ≥0∞} {K : Set (Conf ι ν × Conf ι ν)}

theorem cut_weight_le_one (hq : q ≤ 1) (k : ℕ) (z : Conf ι ν × Conf ι ν) :
    cutWeight M U h q K k z ≤ 1 := iSup₂_le fun _ _ => pow_le_one₀ bot_le hq

theorem cut_weight_mono {K' : Set (Conf ι ν × Conf ι ν)} (hK : K ⊆ K') (k : ℕ)
    (z : Conf ι ν × Conf ι ν) : cutWeight M U h q K k z ≤ cutWeight M U h q K' k z :=
  iSup₂_le fun w hw => le_iSup₂ (f := fun (w : Conf ι ν × Conf ι ν)
    (_ : 1 ≤ k ∧ w ∈ K' ∧ M.AfterPath (k * h) w z) => q ^ M.pathVisits U h k w) w
      ⟨hw.1, hK hw.2.1, hw.2.2⟩

theorem cut_le_weight {k : ℕ} (hk : 1 ≤ k) {w z : Conf ι ν × Conf ι ν} (hw : w ∈ K)
    (H : M.AfterPath (k * h) w z) : q ^ M.pathVisits U h k w ≤ cutWeight M U h q K k z :=
  le_iSup₂ (f := fun (w : Conf ι ν × Conf ι ν)
    (_ : 1 ≤ k ∧ w ∈ K ∧ M.AfterPath (k * h) w z) => q ^ M.pathVisits U h k w) w ⟨hk, hw, H⟩

theorem cut_weight_eq_zero {k : ℕ} {z : Conf ι ν × Conf ι ν}
    (H : 1 ≤ k → ∀ w ∈ K, ¬ M.AfterPath (k * h) w z) : cutWeight M U h q K k z = 0 :=
  nonpos_iff_eq_zero.1 (iSup₂_le fun w hw => absurd hw.2.2 (H hw.1 w hw.2.1))

theorem cut_weight_eq (hh : 0 < h) (hKs : ∀ w ∈ K, M.UStrict w.1) {k : ℕ} (hk : 1 ≤ k)
    {w z : Conf ι ν × Conf ι ν} (hw : w ∈ K) (H : M.AfterPath (k * h) w z) :
    cutWeight M U h q K k z = q ^ M.pathVisits U h k w := by
  have hr : 0 < (k : ℝ) * h := mul_pos (by exact_mod_cast hk) hh
  refine le_antisymm (iSup₂_le fun w' hw' => ?_) (cut_le_weight hk hw H)
  rw [cut_ap_injective hr (hKs _ hw'.2.1) (hKs _ hw) hw'.2.2 H]

/-- The sum of the factors over all numbers of steps is bounded, because each earlier passage through `K`
is a visit to `U`. -/
theorem cut_weight_sum (hh : 0 < h) (hq : q ≤ 1) (hKs : ∀ w ∈ K, M.UStrict w.1)
    (hKU : ∀ w ∈ K, M.toPhase (M.restState w) ∈ U) (z : Conf ι ν × Conf ι ν) :
    ∑' k, cutWeight M U h q K k z ≤ (1 - q)⁻¹ := by
  classical
  set Z : Set ℕ := {k | 1 ≤ k ∧ ∃ w ∈ K, M.AfterPath (k * h) w z} with hZ
  have hex : ∀ k ∈ Z, ∃ w ∈ K, M.AfterPath (k * h) w z := fun k hk => hk.2
  choose! w hw hwz using hex
  have hpos : ∀ k ∈ Z, 0 < (k : ℝ) * h := fun k hk => mul_pos (by exact_mod_cast hk.1) hh
  refine cut_sum_le hq (Z := Z) (c := fun k => M.pathVisits U h k (w k)) (fun k hk => ?_)
    (fun k hk => (cut_weight_eq hh hKs hk.1 (hw k hk) (hwz k hk)).le)
    (fun k hk => cut_weight_eq_zero fun h1 w' hw' H => hk ⟨h1, w', hw', H⟩)
  refine Set.ncard_le_ncard_of_injOn (fun i => k - i) ?_ ?_
    ((Set.finite_Icc 1 k).subset fun i hi => ⟨hi.1, hi.2.1⟩)
  · rintro i ⟨hi, hik⟩
    refine ⟨by omega, by omega, w i, ?_, hKU _ (hw i hi)⟩
    have h1 := cut_ap_rev (hKs _ (hw i hi)) (hwz i hi)
    have h2 := cut_ap_rev (hKs _ (hw k hk)) (hwz k hk)
    have hlt : (i : ℝ) * h < k * h := mul_lt_mul_of_pos_right (by exact_mod_cast hik) hh
    have h3 := cut_ap_rest (hpos i hi) hlt
      (cut_rev_strict (cut_ap_strict (hwz i hi))) h1 h2
    have h4 := cut_ap_rev (cut_rev_strict (hKs _ (hw i hi))) h3
    rw [cutRev_cutRev, cutRev_cutRev] at h4
    have h5 : ((k - i : ℕ) : ℝ) * h = k * h - i * h := by
      rw [Nat.cast_sub hik.le, sub_mul]
    rw [h5]
    exact h4
  · rintro i ⟨-, hi⟩ j ⟨-, hj⟩ hij
    simp only at hij
    omega

/-- The factor is upper semicontinuous at the states with a regular past. -/
theorem cut_weight_usc (hU : IsOpen U) (hh : 0 < h) (hq : q ≤ 1) (hKs : ∀ w ∈ K, M.UStrict w.1)
    (hK : IsClosed K) {k : ℕ} {b : Conf ι ν × Conf ι ν}
    (hb : 1 ≤ k → ∃ w, M.UStrict w.1 ∧ M.AfterPath (k * h) w b) :
    UpperSemicontinuousAt (cutWeight M U h q K k) b := by
  intro c hc
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine Eventually.of_forall fun z => ?_
    change cutWeight M U h q K 0 z < c
    rw [cut_weight_eq_zero (k := 0) fun h1 => absurd h1 (by norm_num)]
    exact bot_le.trans_lt hc
  have hr : 0 < (k : ℝ) * h := mul_pos (by exact_mod_cast hk) hh
  obtain ⟨w, hws, hw⟩ := hb hk
  obtain ⟨P, hPb, hPc, hP⟩ := cut_past hr hws hw
  by_cases hwK : w ∈ K
  · rw [cut_weight_eq hh hKs hk hwK hw] at hc
    have h1 := hPc.eventually (by rw [hPb]; exact cut_visits_lsc hU hh k hws)
    filter_upwards [h1, hP] with z hz1 hz2
    refine lt_of_le_of_lt (iSup₂_le fun w' hw' => ?_) hc
    rw [cut_ap_injective hr (hKs _ hw'.2.1) hz2.1 hw'.2.2 hz2.2]
    exact pow_le_pow_right_of_le_one hq hz1
  · have h1 := hPc.eventually (by rw [hPb]; exact hK.isOpen_compl.mem_nhds hwK)
    filter_upwards [h1, hP] with z hz1 hz2
    rw [cut_weight_eq_zero fun _ w' hw' H => hz1 (by
      rw [← cut_ap_injective hr (hKs _ hw') hz2.1 H hz2.2]; exact hw')]
    exact bot_le.trans_lt hc

end Weight

/-! ### The choice of the ball -/

/-- A small ball around a state on which the assumptions hold, with only trivial returns under the
lattice. -/
theorem cut_exists_ball {x₀ : Conf ι ν × Conf ι ν} (hx : M.UStrict x₀.1) (hE : M.speed x₀ = 1)
    {W : Set (Conf ι ν × Conf ι ν)} (hW : IsOpen W) (hxW : x₀ ∈ W) {U : Set M.UPhase}
    (hU : IsOpen U) (hxU : M.toPhase (M.restState x₀) ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > (0 : ℝ), 2 * ρ < ε ∧ ∀ y ∈ Metric.closedBall x₀ ρ, y ∈ W ∧ M.UStrict y.1 ∧
      M.toPhase (M.restState y) ∈ U := by
  have h1 : ContinuousAt (fun y => M.toPhase (M.restState y)) x₀ :=
    ContinuousAt.comp (g := M.toPhase)
      (cut_continuousAt_toPhase (cut_interior_of_speed hx (by rw [hE]; exact one_pos)).2)
      cut_continuous_restState.continuousAt
  have h2 : ∀ᶠ y in 𝓝 x₀, y ∈ W ∧ M.UStrict y.1 ∧ M.toPhase (M.restState y) ∈ U :=
    (hW.eventually_mem hxW).and (((Comp.comp_isOpen_strict.preimage continuous_fst).eventually_mem hx).and
      (h1.eventually (hU.eventually_mem hxU)))
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  refine ⟨min (r / 2) (ε / 4), by positivity, ?_, fun y hy => h3 y ?_⟩
  · linarith [min_le_right (r / 2) (ε / 4)]
  · have := Metric.mem_closedBall.1 hy
    exact Metric.mem_ball.2 (by linarith [min_le_left (r / 2) (ε / 4)])

/-- The velocities along the orbits that start in a bounded set are bounded. -/
theorem cut_velocity_bound (x₀ : Conf ι ν × Conf ι ν) (ρ : ℝ) : ∃ R : ℝ,
    ∀ y ∈ Metric.closedBall x₀ ρ, ∀ r z, M.AfterPath r y z → ‖z.2‖ ≤ R := by
  obtain ⟨C, hC, h1⟩ := stab_norm_sq_le M (ι := ι) (ν := ν)
  have hc : Continuous fun y : Conf ι ν × Conf ι ν => M.massInner y.2 y.2 := by
    unfold massInner
    fun_prop
  obtain ⟨R, hR⟩ := (isCompact_closedBall x₀ ρ).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨√(C * R), fun y hy r z hz => Real.le_sqrt_of_sq_le ((h1 _).trans ?_)⟩
  obtain ⟨s, l, h2, -, h3⟩ := hz
  have h4 := Tran.endState_massInner l _ _ _ h2
  rw [h3] at h4
  rw [h4]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hR y hy)) hC.le

/-! ### The volume of the states with a given number of steps -/

theorem cut_strict_translate {g : Conf ι ν} (hg : g ∈ M.utranslations) {y : Conf ι ν × Conf ι ν}
    (hy : M.UStrict y.1) : M.UStrict (y + (g, 0)).1 :=
  Tran.ustrict_translation (h := g) hg (q := y.1) hy

theorem cut_translate_injective {r : ℝ} (hr : 0 < r) {g g' : Conf ι ν} (hg : g ∈ M.utranslations)
    (hg' : g' ∈ M.utranslations) {y y' z z' : Conf ι ν × Conf ι ν} (hy : M.UStrict y.1)
    (hy' : M.UStrict y'.1) (hz : M.AfterPath r y z) (hz' : M.AfterPath r y' z')
    (heq : z + (g, 0) = z' + (g', 0)) : y + (g, 0) = y' + (g', 0) := by
  have h1 := cut_ap_translate hg hz
  have h2 := cut_ap_translate hg' hz'
  rw [heq] at h1
  exact cut_ap_injective hr (cut_strict_translate hg hy) (cut_strict_translate hg' hy') h1 h2

/-- The states of a small ball whose orbit comes after `k` steps near a state of `S`, up to a translation:
the volume is at most the volume of a tube of variable width around `S`. -/
theorem cut_tube_le {Λ : AddSubgroup (Conf ι ν)} {B : Set (Conf ι ν)} (hΛc : Countable Λ)
    (hΛt : ∀ g ∈ Λ, g ∈ M.utranslations) {ε₁ : ℝ} (hΛd : ∀ g ∈ Λ, ‖g‖ < ε₁ → g = 0)
    (hBm : MeasurableSet B) {R₁ : ℝ} (hBb : ∀ q ∈ B, ‖q‖ ≤ R₁) (hBc : ∀ q, ∃ g ∈ Λ, q + g ∈ B)
    {x₀ : Conf ι ν × Conf ι ν} {ρ : ℝ} (hρ : 2 * ρ < ε₁)
    (hball : ∀ y ∈ Metric.closedBall x₀ ρ, M.UStrict y.1) {R₂ : ℝ}
    (hvel : ∀ y ∈ Metric.closedBall x₀ ρ, ∀ r z, M.AfterPath r y z → ‖z.2‖ ≤ R₂) {N : ℕ}
    {ℓ₀ ℓ₁ : ℝ} {S : Set (Conf ι ν × Conf ι ν)}
    (hS : ∀ b ∈ Metric.closedBall 0 (max R₁ R₂ + 1), M.restState b ∈ M.singularSoon N ℓ₀ ℓ₁ →
      b ∈ S) (U : Set M.UPhase) {h : ℝ} (hh : 0 < h) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    {K : Set (Conf ι ν × Conf ι ν)} {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) {y ∈ Metric.ball x₀ ρ | y ∈ K ∧
      ∃ z, M.AfterPath (k * h) y z ∧ ∃ b, M.restState b ∈ M.singularSoon N ℓ₀ ℓ₁ ∧
        dist z b ≤ ε * θ ^ M.pathVisits U h k y} ≤
    (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) {z | ∃ s ∈ S, ENNReal.ofReal (dist z s) ≤
      ENNReal.ofReal ε * cutWeight M U h (ENNReal.ofReal θ) (cutHull Λ K) k z} := by
  have hr : 0 < (k : ℝ) * h := mul_pos (by exact_mod_cast hk) hh
  have hD : IsOpen (cutDom M (k * h) ∩ Metric.ball x₀ ρ) :=
    (cut_isOpen_dom hr).inter Metric.isOpen_ball
  have hinj : InjOn (cutMap M (k * h)) (cutDom M (k * h) ∩ Metric.ball x₀ ρ) :=
    (cut_injOn hr).mono inter_subset_left
  have hder : ∀ y ∈ cutDom M (k * h) ∩ Metric.ball x₀ ρ,
      ∃ L : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν),
        HasFDerivAt (cutMap M (k * h)) L y ∧ |L.det| = 1 := fun y hy => (cut_hasFDerivAt hr hy.1).2
  have hm : ∀ g : Λ, MeasurableSet {z : Conf ι ν × Conf ι ν | z.1 + (g : Conf ι ν) ∈ B} := by
    intro g
    have h1 : Continuous fun z : Conf ι ν × Conf ι ν => z.1 + (g : Conf ι ν) :=
      continuous_fst.add continuous_const
    exact h1.measurable hBm
  refine cut_measure_le_pieces Measure.addHaar hD hinj hder
    (fun g : Λ => (((g : Conf ι ν), 0) : Conf ι ν × Conf ι ν)) hm ?_ ?_ ?_ ?_
  · intro g g' y hy y' hy' _ _ heq
    have h3 := cut_translate_injective hr (hΛt _ g.2) (hΛt _ g'.2) hy.1.1 hy'.1.1
      (cut_after_cutMap hr hy.1) (cut_after_cutMap hr hy'.1) heq
    have h4 : y.1 + (g : Conf ι ν) = y'.1 + (g' : Conf ι ν) := congrArg Prod.fst h3
    have h5 : (g : Conf ι ν) - g' = y'.1 - y.1 := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm, h4]
    have h6 : ‖(g : Conf ι ν) - g'‖ < ε₁ := by
      rw [h5, ← dist_eq_norm]
      have h7 : dist y'.1 y.1 ≤ dist y' y := le_max_left _ _
      have h8 := dist_triangle_right y' y x₀
      have h9 := Metric.mem_ball.1 hy.2
      have h10 := Metric.mem_ball.1 hy'.2
      linarith
    exact Subtype.ext (sub_eq_zero.1 (hΛd _ (sub_mem g.2 g'.2) h6))
  · rintro y ⟨hy, -, z, hz, -⟩
    exact ⟨⟨hball y (Metric.ball_subset_closedBall hy), z, hz⟩, hy⟩
  · intro y _
    obtain ⟨g, hg, h1⟩ := hBc (cutMap M (k * h) y).1
    exact ⟨⟨g, hg⟩, h1⟩
  · rintro y ⟨hy, hyK, z, hz, b, hb, hzb⟩ g hg
    rw [cutMap_eq hr hz] at hg ⊢
    have hq1 : θ ^ M.pathVisits U h k y ≤ 1 := pow_le_one₀ hθ.1.le hθ.2.le
    have hd : dist (z + ((g : Conf ι ν), 0)) (b + ((g : Conf ι ν), 0)) = dist z b :=
      dist_add_right _ _ _
    refine ⟨b + ((g : Conf ι ν), 0), hS _ ?_ (cut_singularSoon_translate (hΛt _ g.2) hb), ?_⟩
    · have h1 : ‖z + ((g : Conf ι ν), 0)‖ ≤ max R₁ R₂ := by
        refine max_le_max (hBb _ hg) ?_
        change ‖z.2 + 0‖ ≤ R₂
        rw [add_zero]
        exact hvel y (Metric.ball_subset_closedBall hy) _ _ hz
      have h2 : dist z b ≤ 1 := hzb.trans (by
        have := mul_le_mul_of_nonneg_left hq1 hε.1.le
        linarith [hε.2])
      rw [Metric.mem_closedBall, dist_zero_right]
      have h3 := dist_triangle_left (b + ((g : Conf ι ν), 0)) 0 (z + ((g : Conf ι ν), 0))
      rw [hd, dist_zero_right, dist_zero_right] at h3
      linarith
    · have h1 : y + ((g : Conf ι ν), 0) ∈ cutHull Λ K :=
        ⟨-g, neg_mem g.2, by rw [cut_add_sub]; exact hyK⟩
      have h2 := cut_le_weight (U := U) (q := ENNReal.ofReal θ) hk h1
        (cut_ap_translate (hΛt _ g.2) hz)
      rw [cut_visits_translate (hΛt _ g.2)] at h2
      rw [hd]
      calc ENNReal.ofReal (dist z b) ≤ ENNReal.ofReal (ε * θ ^ M.pathVisits U h k y) :=
            ENNReal.ofReal_le_ofReal hzb
        _ = ENNReal.ofReal ε * ENNReal.ofReal θ ^ M.pathVisits U h k y := by
            rw [ENNReal.ofReal_mul hε.1.le, ENNReal.ofReal_pow hθ.1.le]
        _ ≤ _ := by gcongr

/-- The part of the ball on which the function is small. -/
@[expose] def cutLayer (φ : Conf ι ν × Conf ι ν → ℝ) (x₀ : Conf ι ν × Conf ι ν) (ρ η : ℝ) :
    Set (Conf ι ν × Conf ι ν) := {y ∈ Metric.closedBall x₀ ρ | |φ y| ≤ η}

theorem cut_isCompact_layer {φ : Conf ι ν × Conf ι ν → ℝ} {x₀ : Conf ι ν × Conf ι ν} {ρ : ℝ}
    (hφ : ContinuousOn φ (Metric.closedBall x₀ ρ)) (η : ℝ) : IsCompact (cutLayer φ x₀ ρ η) := by
  have h1 : IsClosed (Metric.closedBall x₀ ρ ∩ (fun y => |φ y|) ⁻¹' Iic η) :=
    hφ.abs.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_Iic
  exact (isCompact_closedBall x₀ ρ).of_isClosed_subset h1 fun y hy => hy.1

/-- As the layer shrinks to the hypersurface, the factor tends to zero at almost every state that runs
into a singularity soon. -/
theorem cut_weight_tendsto (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate)
    (N : ℕ) {ℓ₀ ℓ₁ : ℝ} (hℓ : 0 < ℓ₀) {W : Set (Conf ι ν × Conf ι ν)} (hW : IsOpen W)
    {φ : Conf ι ν × Conf ι ν → ℝ} (hφ : ContDiffOn ℝ 1 φ W)
    (hd : ∀ x ∈ W, φ x = 0 → ∃ z w : Conf ι ν, M.massInner z w < 0 ∧
      ∀ ξ, fderiv ℝ φ x ξ = M.massInner z ξ.1 + M.massInner w ξ.2)
    {Λ : AddSubgroup (Conf ι ν)} (hΛc : Countable Λ) (hΛt : ∀ g ∈ Λ, g ∈ M.utranslations) {ε₁ : ℝ}
    (hΛd : ∀ g ∈ Λ, ‖g‖ < ε₁ → g = 0) {x₀ : Conf ι ν × Conf ι ν} {ρ : ℝ} (hρ : 2 * ρ < ε₁)
    (hball : ∀ y ∈ Metric.closedBall x₀ ρ, y ∈ W ∧ M.UStrict y.1) (U : Set M.UPhase) {h : ℝ}
    (hh : 0 < h) (q : ℝ≥0∞) {n : ℕ}
    (hn : (Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1 = n) (k : ℕ) :
    μH[(n : ℝ)] {b : Conf ι ν × Conf ι ν | M.restState b ∈ M.singularSoon N ℓ₀ ℓ₁ ∧
      ¬ Tendsto (fun j : ℕ => cutWeight M U h q (cutHull Λ (cutLayer φ x₀ ρ (1 / ((j : ℝ) + 1)))) k b)
        atTop (𝓝 0)} = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine measure_mono_null (t := ∅) ?_ measure_empty
    rintro b ⟨-, hb⟩
    refine hb (tendsto_const_nhds.congr fun j => ?_)
    exact (cut_weight_eq_zero (k := 0) fun h1 => absurd h1 (by norm_num)).symm
  have hr : 0 < (k : ℝ) * h := mul_pos (by exact_mod_cast hk) hh
  set W' : Set (Conf ι ν × Conf ι ν) := W ∩ {y | M.UStrict y.1} with hW'
  have hWo : IsOpen W' := hW.inter (Comp.comp_isOpen_strict.preimage continuous_fst)
  have h0 := backward_transversal_null hν hN hM N (ℓ₁ := ℓ₁) hℓ hWo (fun x hx => hx.2)
    (hφ.mono inter_subset_left) (fun x hx => hd x hx.1) hr
  rw [hn] at h0
  set A := {b : Conf ι ν × Conf ι ν | M.restState b ∈ M.singularSoon N ℓ₀ ℓ₁ ∧
    ∃ y ∈ W', φ y = 0 ∧ M.AfterPath (k * h) y b} with hA
  have h1 : ∀ g : Λ, μH[(n : ℝ)] ((fun b => b + (((g : Conf ι ν), 0) : Conf ι ν × Conf ι ν)) ⁻¹' A)
      = 0 := fun g => by
    rw [measure_preimage_add_right]; exact h0
  refine measure_mono_null ?_ (measure_iUnion_null h1)
  rintro b ⟨hb, hlim⟩
  by_contra hbA
  refine hlim ?_
  by_cases hp : ∃ w ∈ cutHull Λ (Metric.closedBall x₀ ρ), M.AfterPath (k * h) w b
  · obtain ⟨w, ⟨g, hg, hwg⟩, hw⟩ := hp
    have hne : φ (w + (g, 0)) ≠ 0 := fun h2 => hbA (mem_iUnion.2 ⟨⟨g, hg⟩,
      cut_singularSoon_translate (hΛt _ hg) hb, _, hball _ hwg, h2, cut_ap_translate (hΛt _ hg) hw⟩)
    have hsw : ∀ {w' : Conf ι ν × Conf ι ν} {g' : Conf ι ν}, g' ∈ Λ →
        w' + (g', 0) ∈ Metric.closedBall x₀ ρ → M.UStrict w'.1 := fun {w' g'} hg' h2 => by
      have h3 := Tran.ustrict_translation (neg_mem (hΛt _ hg')) (hball _ h2).2
      have h4 : (w' + (g', 0)).1 + -g' = w'.1 := add_neg_cancel_right _ _
      rwa [h4] at h3
    obtain ⟨j₀, hj₀⟩ := exists_nat_one_div_lt (abs_pos.2 hne)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop j₀] with j hj
    refine (cut_weight_eq_zero fun _ w' hw' H => ?_).symm
    obtain ⟨g', hg', hwg'⟩ := hw'
    have hww : w' = w := cut_ap_injective hr (hsw hg' hwg'.1) (hsw hg hwg) H hw
    subst hww
    have hgg : g' = g := by
      refine sub_eq_zero.1 (hΛd _ (sub_mem hg' hg) ?_)
      have h2 : ‖g' - g‖ ≤ dist (w' + (g', 0)) (w' + (g, 0)) := by
        refine le_trans ?_ (le_max_left _ _)
        change ‖g' - g‖ ≤ dist (w'.1 + g') (w'.1 + g)
        rw [dist_add_left, dist_eq_norm]
      have h3 := dist_triangle_right (w' + (g', 0)) (w' + (g, 0)) x₀
      have h4 := Metric.mem_closedBall.1 hwg'.1
      have h5 := Metric.mem_closedBall.1 hwg
      linarith
    subst hgg
    have h6 : 1 / ((j : ℝ) + 1) ≤ 1 / ((j₀ : ℝ) + 1) := Nat.one_div_le_one_div hj
    exact absurd (hwg'.2.trans h6) (not_le.2 hj₀)
  · refine tendsto_const_nhds.congr fun j => ?_
    refine (cut_weight_eq_zero fun _ w hw H => hp ⟨w, ?_, H⟩).symm
    obtain ⟨g, hg, hwg⟩ := hw
    exact ⟨g, hg, hwg.1⟩

/-- The states near a hypersurface whose conormals have a negative quadratic form, whose orbit comes
within a distance `ε`, contracted by a factor for each visit to `U`, to a state that runs into a
singularity soon: their volume is small compared with `ε`, uniformly in the length of the orbit. -/
theorem singular_cut_small (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate)
    (hin : SemialgebraicGraphs) {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀)
    {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) {x₀ : Conf ι ν × Conf ι ν}
    (hx : M.UStrict x₀.1) (hE : M.speed x₀ = 1) {W : Set (Conf ι ν × Conf ι ν)} (hW : IsOpen W)
    (hxW : x₀ ∈ W) {φ : Conf ι ν × Conf ι ν → ℝ} (hφ : ContDiffOn ℝ 1 φ W)
    (hd : ∀ x ∈ W, φ x = 0 → ∃ z w : Conf ι ν, M.massInner z w < 0 ∧
      ∀ ξ, fderiv ℝ φ x ξ = M.massInner z ξ.1 + M.massInner w ξ.2)
    {U : Set M.UPhase} (hU : IsOpen U) (hxU : M.toPhase (M.restState x₀) ∈ U) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) {h : ℝ} (hh : 0 < h) (N : ℕ) {ℓ₀ ℓ₁ : ℝ} (hℓ : 0 < ℓ₀) {C : ℝ}
    (hC : 0 < C) :
    ∃ ρ > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ η₀ > (0 : ℝ), ∀ n : ℕ, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) {y ∈ Metric.ball x₀ ρ | |φ y| ≤ η₀ ∧
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ ∃ z, M.AfterPath (k * h) y z ∧
          ∃ b, M.restState b ∈ M.singularSoon N ℓ₀ ℓ₁ ∧
            dist z b ≤ C * ε * θ ^ M.pathVisits U h k y} ≤ ENNReal.ofReal (δ * ε) := by
  obtain ⟨Λ, B, hΛc, hΛcl, hΛt, ⟨ε₁, hε₁, hΛd⟩, hBm, hBb, hBc⟩ := cut_exists_lattice M
  obtain ⟨ρ, hρ0, hρ, hball⟩ := cut_exists_ball hx hE hW hxW hU hxU hε₁
  obtain ⟨R₁, hR₁⟩ := hBb.exists_norm_le
  obtain ⟨R₂, hR₂⟩ := cut_velocity_bound (M := M) x₀ ρ
  obtain ⟨S, n₁, hn₁, hS1, hS2, hSb, hS0, m, L, e, g, hg, hSg⟩ :=
    cut_graphs hν hN hin hT N (ℓ₁ := ℓ₁) hℓ (max R₁ R₂ + 1)
  have hn : (Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1 = n₁ := by rw [hn₁]; push_cast; ring
  obtain ⟨C₁, hC₁⟩ := tube_limsup (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) hSb e g hg hSg
  set q : ℝ≥0∞ := ENNReal.ofReal θ with hq
  have hq1 : q < 1 := by rw [hq]; exact ENNReal.ofReal_lt_one.2 hθ.2
  set K : ℕ → Set (Conf ι ν × Conf ι ν) := fun j =>
    cutHull Λ (cutLayer φ x₀ ρ (1 / ((j : ℝ) + 1))) with hK
  have hcont : ContinuousOn φ (Metric.closedBall x₀ ρ) :=
    hφ.continuousOn.mono fun y hy => (hball y hy).1
  have hKcl : ∀ j, IsClosed (K j) := fun j => cut_isClosed_hull hΛcl (cut_isCompact_layer hcont _)
  have hKs : ∀ j, ∀ w ∈ K j, M.UStrict w.1 := by
    rintro j w ⟨a, ha, hw⟩
    have h3 := Tran.ustrict_translation (neg_mem (hΛt _ ha)) (hball _ hw.1).2.1
    have h4 : (w + (a, 0)).1 + -a = w.1 := add_neg_cancel_right _ _
    rwa [h4] at h3
  have hKU : ∀ j, ∀ w ∈ K j, M.toPhase (M.restState w) ∈ U := by
    rintro j w ⟨a, ha, hw⟩
    have h3 := (hball _ hw.1).2.2
    rwa [cut_toPhase_translate (hΛt _ ha)] at h3
  have hKm : ∀ j j', j ≤ j' → K j' ⊆ K j := by
    rintro j j' hj w ⟨a, ha, hw⟩
    exact ⟨a, ha, hw.1, hw.2.trans (Nat.one_div_le_one_div hj)⟩
  set H : ℕ → ℕ → Conf ι ν × Conf ι ν → ℝ≥0∞ := fun j k => cutWeight M U h q (K j) k with hH
  -- semicontinuity almost everywhere
  have husc : ∀ j k, μH[(n₁ : ℝ)] {x ∈ closure S | ¬ UpperSemicontinuousAt (H j k) x} = 0 := by
    intro j k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine measure_mono_null (t := ∅) ?_ measure_empty
      rintro x ⟨-, h1⟩
      exact h1 (cut_weight_usc hU hh hq1.le (hKs j) (hKcl j) fun h2 => absurd h2 (by norm_num))
    have hr : 0 < (k : ℝ) * h := mul_pos (by exact_mod_cast hk) hh
    have h0 := backward_regular_null hν hN hM hε₀ hcoll N (ℓ₁ := ℓ₁) hℓ hr
    rw [hn] at h0
    refine measure_mono_null ?_ (measure_union_null hS0 h0)
    rintro x ⟨h1, h2⟩
    by_cases hxS : x ∈ S
    · refine Or.inr ⟨hS2 x hxS, fun h3 => h2 ?_⟩
      exact cut_weight_usc hU hh hq1.le (hKs j) (hKcl j) fun _ => h3
    · exact Or.inl ⟨h1, hxS⟩
  -- the integrals over the closure
  set κ : Measure (Conf ι ν × Conf ι ν) := μH[(n₁ : ℝ)].restrict (closure S) with hκ
  have hκfin : IsFiniteMeasure κ :=
    ⟨by rw [hκ, Measure.restrict_apply_univ]; exact (cut_closure_finite hSb e g hg hSg).lt_top⟩
  have hae : ∀ {P : Conf ι ν × Conf ι ν → Prop}, μH[(n₁ : ℝ)] {x ∈ closure S | ¬ P x} = 0 →
      ∀ᵐ x ∂κ, P x := by
    intro P hP
    rw [ae_iff, hκ, Measure.restrict_apply' isClosed_closure.measurableSet]
    refine measure_mono_null ?_ hP
    rintro x ⟨h1, h2⟩
    exact ⟨h2, h1⟩
  have hlim : Tendsto (fun j => ∑' k, ∫⁻ x, H j k x ∂κ) atTop (𝓝 0) := by
    refine cut_sum_tendsto (K := (1 - q)⁻¹) (fun j k => cut_aemeasurable (ae_iff.1 (hae (husc j k))))
      (fun k x j j' hj => cut_weight_mono (hKm j j' hj) k x)
      (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hq1).ne') (cut_weight_sum hh hq1.le (hKs 0) (hKU 0))
      fun k => hae ?_
    refine measure_mono_null ?_ (measure_union_null hS0 (cut_weight_tendsto hν hN hM N (ℓ₁ := ℓ₁) hℓ
      hW hφ hd hΛc hΛt hΛd hρ (fun y hy => ⟨(hball y hy).1, (hball y hy).2.1⟩) U hh q hn k))
    rintro x ⟨h1, h2⟩
    by_cases hxS : x ∈ S
    · exact Or.inr ⟨hS2 x hxS, h2⟩
    · exact Or.inl ⟨h1, hxS⟩
  refine ⟨ρ, hρ0, fun δ hδ => ?_⟩
  set a : ℝ := δ / (2 * C) with ha
  have ha0 : 0 < a := by positivity
  obtain ⟨j, hj⟩ : ∃ j, C₁ * ∑' k, ∫⁻ x, H j k x ∂κ ≤ ENNReal.ofReal a := by
    have h1 : Tendsto (fun j => (C₁ : ℝ≥0∞) * ∑' k, ∫⁻ x, H j k x ∂κ) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.coe_ne_top)
    exact (h1.eventually_le_const (ENNReal.ofReal_pos.2 ha0)).exists
  refine ⟨1 / ((j : ℝ) + 1), by positivity, fun n => ?_⟩
  set δ' : ℝ := a / ((n : ℝ) + 1) with hδ'
  have hδ'0 : 0 < δ' := by positivity
  have hCε : Tendsto (fun ε : ℝ => C * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Tendsto (fun ε : ℝ => C * ε) (𝓝 0) (𝓝 (C * 0)) := tendsto_id.const_mul C
      rw [mul_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos hC hε
  have htube : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ k ∈ Finset.Icc 1 n,
      (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) {z | ∃ s ∈ S, ENNReal.ofReal (dist z s) ≤
        ENNReal.ofReal (C * ε) * H j k z} ≤
      ENNReal.ofReal (C * ε) * (C₁ * ∫⁻ x, H j k x ∂κ + ENNReal.ofReal δ') :=
    (Finset.eventually_all _).2 fun k _ => hCε.eventually
      (hC₁ (H j k) (cut_weight_le_one hq1.le k) (husc j k) δ' hδ'0)
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, C * ε ∈ Ioo (0 : ℝ) 1 :=
    hCε.eventually (Ioo_mem_nhdsGT one_pos)
  filter_upwards [htube, hsmall, self_mem_nhdsWithin] with ε h1 h2 hε
  have hε' : 0 < ε := hε
  calc _ ≤ (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) (⋃ k ∈ Finset.Icc 1 n,
          {y ∈ Metric.ball x₀ ρ | y ∈ cutLayer φ x₀ ρ (1 / ((j : ℝ) + 1)) ∧
            ∃ z, M.AfterPath (k * h) y z ∧ ∃ b, M.restState b ∈ M.singularSoon N ℓ₀ ℓ₁ ∧
              dist z b ≤ C * ε * θ ^ M.pathVisits U h k y}) := by
        refine measure_mono ?_
        rintro y ⟨hy, hyη, k, hk1, hkn, hz⟩
        exact mem_iUnion₂.2 ⟨k, Finset.mem_Icc.2 ⟨hk1, hkn⟩, hy,
          ⟨Metric.ball_subset_closedBall hy, hyη⟩, hz⟩
    _ ≤ ∑ k ∈ Finset.Icc 1 n, ENNReal.ofReal (C * ε) *
          (C₁ * ∫⁻ x, H j k x ∂κ + ENNReal.ofReal δ') := by
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
        exact (cut_tube_le hΛc hΛt hΛd hBm hR₁ hBc hρ (fun y hy => (hball y hy).2.1) hR₂ hS1 U hh hθ
          (Finset.mem_Icc.1 hk).1 h2).trans (h1 k hk)
    _ = ENNReal.ofReal (C * ε) * (C₁ * ∑ k ∈ Finset.Icc 1 n, ∫⁻ x, H j k x ∂κ +
          n * ENNReal.ofReal δ') := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (C * ε) * (ENNReal.ofReal a + ENNReal.ofReal a) := by
        gcongr
        · exact (mul_le_mul_right (sum_le_tsum _) _).trans hj
        · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hδ', mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
    _ = ENNReal.ofReal (δ * ε) := by
        rw [← ENNReal.ofReal_add ha0.le ha0.le, ← ENNReal.ofReal_mul h2.1.le]
        congr 1
        rw [ha]
        field_simp
        ring

end Cuts

alias singular_cut_small := Cuts.singular_cut_small

end Model

end HardBallsBox
