-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.LeavesSmall
public import HardBallsBox.Proofs.SmallNearPi
public import HardBallsBox.Proofs.ModeSplitting
public import HardBallsBox.Proofs.ViolatesClosure
public import HardBallsBox.Proofs.ViolatesAe
public import HardBallsBox.Proofs.FutureCover
public import HardBallsBox.Proofs.ModeBase
public import HardBallsBox.Proofs.RankFamily
public import HardBallsBox.Proofs.Components

/-!
# The products of the leaves of the smaller systems

A state splits into its parts in the smaller systems of a type of tails: one part for each cluster, two
halves for each antipodal pair. The mass inner product is the sum of those of the parts. For a common
horizon `T` the leaves of the parts, on which the final position is fixed, give a leaf of the whole
space: its slope is `1 / T` on all flat spaces at the same time. All states of this leaf have the final
position of the given state. If two balls overlap there, no state of the leaf is a limit of states with
tails of the type.

The exceptional states of a part are carried to the whole space in two steps. The states of a part are
the image of a state of the whole space and a common translation and drift under a surjective linear
map, and preimages under such maps keep the property of being small near hypersurfaces. Then the common
translations and drifts are removed: a hypersurface whose slice in these directions is not null
contains an open piece of them, and there its conormal belongs to the whole space and has the same
quadratic form. The other parts of the hypersurfaces are covered by an open set with small slices, and
this set is taken away from the closed sets before the smallness in the product is used.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

namespace Mdlv

/-! ### Null sets of Hausdorff measures -/

section Hausdorff

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- The numerical data of a covering of a null set, with positive sizes. -/
theorem mdlv_exists_cover {N : Set X} {d : ℝ} (hd : 0 < d) (hN : μH[d] N = 0) {r ε : ℝ≥0∞}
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

theorem mdlv_ediam_prod {s : Set X} {J : Set ℝ} {D : ℝ≥0∞} (hs : Metric.ediam s ≤ D)
    (hJ : Metric.ediam J ≤ D) : Metric.ediam (s ×ˢ J) ≤ D := by
  refine Metric.ediam_le fun x hx y hy => ?_
  rw [Prod.edist_eq]
  exact max_le ((Metric.edist_le_ediam_of_mem hx.1 hy.1).trans hs)
    ((Metric.edist_le_ediam_of_mem hx.2 hy.2).trans hJ)

/-- A covering of the product of a null set with an interval of length one. -/
theorem mdlv_prod_cover {N : Set X} {d : ℝ} (hd : 0 < d) (hN : μH[d] N = 0) (a : ℝ) {r ε : ℝ≥0∞}
    (hr : 0 < r) (hε : 0 < ε) :
    ∃ (m : ℕ → ℕ) (t : (Σ i, Fin (m i)) → Set (X × ℝ)), (∀ i, Metric.ediam (t i) ≤ r) ∧
      N ×ˢ Icc a (a + 1) ⊆ ⋃ i, t i ∧ ∑' i, Metric.ediam (t i) ^ (d + 1) ≤ 3 * ε := by
  obtain ⟨t, δ, hNt, hδ, hsum⟩ := mdlv_exists_cover hd hN hr hε
  have hed : ∀ (i : ℕ) (j : ℝ), Metric.ediam (t i ×ˢ Icc (a + j * δ i) (a + (j + 1) * δ i)) ≤
      ENNReal.ofReal (δ i) := by
    intro i j
    refine mdlv_ediam_prod (hδ i).2.2.2 ?_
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
theorem mdlv_prod_null {N : Set X} {d : ℝ} (hd : 0 < d) (hN : μH[d] N = 0) :
    μH[d + 1] (N ×ˢ (univ : Set ℝ)) = 0 := by
  have hcov : N ×ˢ (univ : Set ℝ) ⊆ ⋃ k : ℤ, N ×ˢ Icc (k : ℝ) (k + 1) := by
    rintro ⟨x, u⟩ ⟨hx, -⟩
    exact mem_iUnion.2 ⟨⌊u⌋, hx, Int.floor_le u, (Int.lt_floor_add_one u).le⟩
  refine measure_mono_null hcov (measure_iUnion_null fun k => ?_)
  have hpos : ∀ n : ℕ, 0 < (n : ℝ≥0∞)⁻¹ := fun n => ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
  choose m t h1 h2 h3 using fun n : ℕ => mdlv_prod_cover hd hN (k : ℝ) (hpos n) (hpos n)
  refine nonpos_iff_eq_zero.1 ((Measure.hausdorffMeasure_le_liminf_tsum (d + 1) _
    (fun n : ℕ => (n : ℝ≥0∞)⁻¹) ENNReal.tendsto_inv_nat_nhds_zero t (Eventually.of_forall h1)
    (Eventually.of_forall h2)).trans ?_)
  have h4 : Tendsto (fun n : ℕ => 3 * (n : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inr ENNReal.ofNat_ne_top)
  exact (liminf_le_liminf (Eventually.of_forall h3)).trans h4.liminf_eq.le

/-- The product of a null set and `ℝ^m` is null in the dimension that is larger by `m`. -/
theorem mdlv_prod_pi_null {N : Set X} {d : ℝ} (hd : 0 < d) (hN : μH[d] N = 0) : ∀ m : ℕ,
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
    have h0 := mdlv_prod_null (by positivity) ih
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

/-- The product of a null set and a space of finite dimension. -/
theorem mdlv_prod_null_space {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] [MeasurableSpace T] [BorelSpace T] {N : Set X} {d : ℝ} (hd : 0 < d)
    (hN : μH[d] N = 0) : μH[d + Module.finrank ℝ T] (N ×ˢ (univ : Set T)) = 0 := by
  have : ProperSpace T := FiniteDimensional.proper_real T
  have : SecondCountableTopology T := secondCountable_of_proper
  let e : (Fin (Module.finrank ℝ T) → ℝ) ≃L[ℝ] T :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have h1 := mdlv_prod_pi_null hd hN (Module.finrank ℝ T)
  have h2 : N ×ˢ (univ : Set T) ⊆ Prod.map id e '' (N ×ˢ univ) := by
    rintro ⟨x, u⟩ ⟨hx, -⟩
    exact ⟨(x, e.symm u), ⟨hx, mem_univ _⟩, by simp⟩
  refine measure_mono_null h2 (nonpos_iff_eq_zero.1 ?_)
  have h3 : LipschitzWith (max 1 ‖(e : (Fin (Module.finrank ℝ T) → ℝ) →L[ℝ] T)‖₊)
      (Prod.map (id : X → X) e) := by
    have h4 := (LipschitzWith.id (α := X)).comp
      (LipschitzWith.prod_fst (α := X) (β := Fin (Module.finrank ℝ T) → ℝ))
    have h5 := (e : (Fin (Module.finrank ℝ T) → ℝ) →L[ℝ] T).lipschitzWith.comp
      (LipschitzWith.prod_snd (α := X) (β := Fin (Module.finrank ℝ T) → ℝ))
    rw [mul_one] at h4 h5
    exact h4.prodMk h5
  refine (h3.hausdorffMeasure_image_le (by positivity) _).trans ?_
  rw [h1, mul_zero]

end Hausdorff

/-! ### Sets of small volume near hypersurfaces -/

section Small

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Smaller sets, null sets and larger families of hypersurfaces do not matter. -/
theorem mdlv_small_mono {μ : Measure E} {B B' : Set E} {Bad Bad' : ℝ → Set E} {K K' : ℕ → Set E}
    (h : SmallNear μ B Bad K) (hB : B' ⊆ B) (hK : ∀ i, K i ⊆ ⋃ k, K' k)
    (hbad : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ N, μ N = 0 ∧ B' ∩ Bad' ε ⊆ Bad ε ∪ N) :
    SmallNear μ B' Bad' K' := by
  obtain ⟨⟨K₀, h1⟩, h2⟩ := h
  refine ⟨⟨K₀, ?_⟩, fun F hF hFa hn δ hδ => ?_⟩
  · filter_upwards [h1, hbad] with ε h3 ⟨N, hN, h4⟩
    calc μ (B' ∩ Bad' ε) ≤ μ (B ∩ Bad ε ∪ N) :=
          measure_mono fun x hx => (h4 hx).imp (fun h => ⟨hB hx.1, h⟩) id
      _ ≤ μ (B ∩ Bad ε) + μ N := measure_union_le _ _
      _ ≤ _ := by rw [hN, add_zero]; exact h3
  · have hnull : ∀ i, μH[(Module.finrank ℝ E : ℝ) - 1]
        {y ∈ K i ∩ closure B | ∀ j, y ∈ F j ∩ closure B'} = 0 := by
      intro i
      refine measure_mono_null (t := ⋃ k, {y ∈ K' k ∩ closure B' | ∀ j, y ∈ F j}) ?_
        (measure_iUnion_null hn)
      rintro y ⟨⟨hy, -⟩, hy'⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hK i hy)
      exact mem_iUnion.2 ⟨k, ⟨hk, (hy' 0).2⟩, fun j => (hy' j).1⟩
    obtain ⟨j, hj⟩ := h2 (fun j => F j ∩ closure B') (fun j => (hF j).inter isClosed_closure)
      (fun i j hij => inter_subset_inter_left _ (hFa hij)) hnull δ hδ
    refine ⟨j, ?_⟩
    filter_upwards [hj, hbad] with ε h3 ⟨N, hN, h4⟩
    calc μ (B' ∩ F j ∩ Bad' ε) ≤ μ (B ∩ (F j ∩ closure B') ∩ Bad ε ∪ N) :=
          measure_mono fun x hx => (h4 ⟨hx.1.1, hx.2⟩).imp
            (fun h => ⟨⟨hB hx.1.1, hx.1.2, subset_closure hx.1.1⟩, h⟩) id
      _ ≤ μ (B ∩ (F j ∩ closure B') ∩ Bad ε) + μ N := measure_union_le _ _
      _ ≤ _ := by rw [hN, add_zero]; exact h3

/-- Finite unions of the exceptional sets. -/
theorem mdlv_small_union {μ : Measure E} {B : Set E} {Q : Type*} [Fintype Q]
    {Bad : Q → ℝ → Set E} {K : Q → ℕ → Set E} {K' : ℕ → Set E} (hK : ∀ a i, K a i ⊆ ⋃ k, K' k)
    (h : ∀ a, SmallNear μ B (Bad a) (K a)) : SmallNear μ B (fun ε => ⋃ a, Bad a ε) K' := by
  have h' : ∀ a, SmallNear μ B (Bad a) K' := fun a =>
    mdlv_small_mono (h a) subset_rfl (hK a)
      (Eventually.of_forall fun ε => ⟨∅, measure_empty, fun x hx => Or.inl hx.2⟩)
  constructor
  · choose K₀ h1 using fun a => (h' a).1
    refine ⟨∑ a, |K₀ a|, ?_⟩
    filter_upwards [eventually_all.2 h1, self_mem_nhdsWithin] with ε h2 hε
    have hε' : (0 : ℝ) < ε := hε
    calc μ (B ∩ ⋃ a, Bad a ε) = μ (⋃ a, B ∩ Bad a ε) := by rw [inter_iUnion]
      _ ≤ ∑ a, μ (B ∩ Bad a ε) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ a, ENNReal.ofReal (|K₀ a| * ε) := Finset.sum_le_sum fun a _ =>
          (h2 a).trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_abs_self _) hε'.le))
      _ = ENNReal.ofReal ((∑ a, |K₀ a|) * ε) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => by positivity, Finset.sum_mul]
  · intro F hF hFa hn δ hδ
    have hc : (0 : ℝ) < Fintype.card Q + 1 := by positivity
    choose j hj using fun a => (h' a).2 F hF hFa hn (δ / (Fintype.card Q + 1)) (by positivity)
    refine ⟨Finset.univ.sup j, ?_⟩
    filter_upwards [eventually_all.2 hj, self_mem_nhdsWithin] with ε h2 hε
    have hε' : (0 : ℝ) < ε := hε
    calc μ (B ∩ F (Finset.univ.sup j) ∩ ⋃ a, Bad a ε)
        ≤ μ (⋃ a, B ∩ F (j a) ∩ Bad a ε) := by
          refine measure_mono ?_
          rintro x ⟨⟨h3, h4⟩, h5⟩
          obtain ⟨a, ha⟩ := mem_iUnion.1 h5
          exact mem_iUnion.2 ⟨a, ⟨h3, hFa (Finset.le_sup (Finset.mem_univ a)) h4⟩, ha⟩
      _ ≤ ∑ a, μ (B ∩ F (j a) ∩ Bad a ε) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _a : Q, ENNReal.ofReal (δ / (Fintype.card Q + 1) * ε) :=
          Finset.sum_le_sum fun a _ => h2 a
      _ = ENNReal.ofReal (∑ _a : Q, δ / (Fintype.card Q + 1) * ε) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun a _ => by positivity]
      _ ≤ ENNReal.ofReal (δ * ε) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have h3 : (Fintype.card Q : ℝ) * (δ / (Fintype.card Q + 1) * ε) =
              (Fintype.card Q : ℝ) / (Fintype.card Q + 1) * (δ * ε) := by ring
          rw [h3]
          exact mul_le_of_le_one_left (by positivity) ((div_le_one hc).2 (by linarith))

end Small

/-! ### Preimages under surjective linear maps -/

section Pull

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']

theorem mdlv_small_equiv (Φ : E ≃L[ℝ] E') (μ : Measure E) [μ.IsAddHaarMeasure] (μ' : Measure E')
    [μ'.IsAddHaarMeasure] (hd : 1 ≤ Module.finrank ℝ E) {B : Set E'} {Bad : ℝ → Set E'}
    {K : ℕ → Set E'} (h : SmallNear μ' B Bad K) :
    SmallNear μ (Φ ⁻¹' B) (fun ε => Φ ⁻¹' Bad ε) (fun i => Φ ⁻¹' K i) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : ProperSpace E' := FiniteDimensional.proper_real E'
  have : SecondCountableTopology E := secondCountable_of_proper
  have : SecondCountableTopology E' := secondCountable_of_proper
  have : (μ.map Φ).IsAddHaarMeasure := Φ.isAddHaarMeasure_map μ
  set k : ℝ≥0 := Measure.addHaarScalarFactor (μ.map Φ) μ' with hk
  have hmap : ∀ S : Set E', μ (Φ ⁻¹' S) = k * μ' S := by
    intro S
    have h1 : μ.map Φ = k • μ' := Measure.isAddLeftInvariant_eq_smul _ _
    have h2 : (μ.map Φ) S = μ (Φ ⁻¹' S) := Φ.toHomeomorph.toMeasurableEquiv.map_apply S
    rw [← h2, h1]
    rfl
  have hof : ∀ a ε : ℝ, (k : ℝ≥0∞) * ENNReal.ofReal (a * ε) = ENNReal.ofReal (k * a * ε) := by
    intro a ε
    have h1 : ENNReal.ofReal ((k : ℝ) * (a * ε)) = ENNReal.ofReal k * ENNReal.ofReal (a * ε) :=
      ENNReal.ofReal_mul k.2
    rw [mul_assoc, h1, ENNReal.ofReal_coe_nnreal]
  obtain ⟨⟨K₀, h1⟩, h2⟩ := h
  constructor
  · refine ⟨k * K₀, ?_⟩
    filter_upwards [h1] with ε h3
    rw [← preimage_inter, hmap, ← hof]
    gcongr
  · intro F hF hFa hn δ hδ
    have hnull : ∀ i, μH[(Module.finrank ℝ E' : ℝ) - 1]
        {y ∈ K i ∩ closure B | ∀ j, y ∈ Φ.symm ⁻¹' F j} = 0 := by
      intro i
      have hfr : Module.finrank ℝ E = Module.finrank ℝ E' := Φ.toLinearEquiv.finrank_eq
      have h3 : {y ∈ K i ∩ closure B | ∀ j, y ∈ Φ.symm ⁻¹' F j} ⊆
          Φ '' {x ∈ Φ ⁻¹' K i ∩ closure (Φ ⁻¹' B) | ∀ j, x ∈ F j} := by
        rintro y ⟨⟨h4, h5⟩, h6⟩
        refine ⟨Φ.symm y, ⟨⟨by simpa using h4, ?_⟩, h6⟩, by simp⟩
        have h7 : Φ ⁻¹' closure B = closure (Φ ⁻¹' B) := Φ.toHomeomorph.preimage_closure B
        rw [← h7]
        simpa using h5
      refine measure_mono_null h3 (nonpos_iff_eq_zero.1 ?_)
      have hd0 : (0 : ℝ) ≤ (Module.finrank ℝ E' : ℝ) - 1 := by
        rw [← hfr]
        have : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
        linarith
      refine ((Φ : E →L[ℝ] E').lipschitzWith.hausdorffMeasure_image_le hd0 _).trans ?_
      have h8 := hn i
      rw [hfr] at h8
      rw [h8, mul_zero]
    obtain ⟨j, hj⟩ := h2 (fun j => Φ.symm ⁻¹' F j) (fun j => (hF j).preimage Φ.symm.continuous)
      (fun i j hij => preimage_mono (hFa hij)) hnull (δ / (k + 1)) (by positivity)
    refine ⟨j, ?_⟩
    filter_upwards [hj, self_mem_nhdsWithin] with ε h3 hε
    have hε' : (0 : ℝ) < ε := hε
    have h4 : Φ ⁻¹' B ∩ F j ∩ Φ ⁻¹' Bad ε = Φ ⁻¹' (B ∩ Φ.symm ⁻¹' F j ∩ Bad ε) := by
      ext x; simp
    rw [h4, hmap]
    calc (k : ℝ≥0∞) * μ' (B ∩ Φ.symm ⁻¹' F j ∩ Bad ε)
        ≤ k * ENNReal.ofReal (δ / (k + 1) * ε) := by gcongr
      _ = ENNReal.ofReal (k * (δ / (k + 1)) * ε) := hof _ _
      _ ≤ ENNReal.ofReal (δ * ε) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hε'.le)
          have h5 : (k : ℝ) * (δ / (k + 1)) = k / (k + 1) * δ := by ring
          rw [h5]
          exact mul_le_of_le_one_left hδ.le ((div_le_one (by positivity)).2 (by linarith))

/-- The property of being small near given hypersurfaces passes to preimages under surjective linear
maps. -/
theorem mdlv_small_pull (L : E →ₗ[ℝ] E') (hL : Function.Surjective L) (μ : Measure E)
    [μ.IsAddHaarMeasure] (μ' : Measure E') [μ'.IsAddHaarMeasure] (hd : 1 ≤ Module.finrank ℝ E)
    {B : Set E} (hB : Bornology.IsBounded B) {B' : Set E'} (hBo : IsOpen B')
    (hBb : Bornology.IsBounded B') (hm : MapsTo L B B') {Bad : ℝ → Set E'} {K : ℕ → Set E'}
    (h : SmallNear μ' B' Bad K) :
    SmallNear μ B (fun ε => L ⁻¹' Bad ε) (fun i => L ⁻¹' K i) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : SecondCountableTopology E := secondCountable_of_proper
  obtain ⟨g, hg⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hL)
  have hg' : ∀ x, L (g x) = x := fun x => LinearMap.congr_fun hg x
  let Φ₀ : E ≃ₗ[ℝ] E' × LinearMap.ker L := LinearEquiv.ofLinearMap
    (L.prod ((LinearMap.id - g ∘ₗ L).codRestrict (LinearMap.ker L) fun x => by
      simp [hg']))
    (g.coprod (LinearMap.ker L).subtype)
    (by
      ext x
      · simp [hg']
      · simp [hg']
      · simp [LinearMap.mem_ker.1 x.2]
      · simp [LinearMap.mem_ker.1 x.2])
    (by ext x; simp)
  let Φ : E ≃L[ℝ] E' × LinearMap.ker L := Φ₀.toContinuousLinearEquiv
  have hΦ : ∀ x, (Φ x).1 = L x := fun x => rfl
  obtain ⟨R, hR⟩ :=
    ((Φ : E →L[ℝ] E' × LinearMap.ker L).lipschitzWith.isBounded_image hB).subset_ball 0
  have hvac : SmallNear (Measure.addHaar : Measure (LinearMap.ker L)) (Metric.ball 0 R)
      (fun _ => ∅) (fun _ => ∅) :=
    ⟨⟨0, by simp⟩, fun F _ _ _ δ _ => ⟨0, by simp⟩⟩
  have h1 := mdlv_small_equiv Φ μ (μ'.prod Measure.addHaar) hd
    (smallNear_prod μ' Measure.addHaar hBo hBb Metric.isOpen_ball Metric.isBounded_ball h hvac)
  refine mdlv_small_mono h1 (fun x hx => ⟨hm hx, ?_⟩) (fun i x hx => ?_)
    (Eventually.of_forall fun ε => ⟨∅, measure_empty, fun x hx => Or.inl (Or.inl hx.2)⟩)
  · have h2 := hR (mem_image_of_mem Φ hx)
    rw [mem_ball_zero_iff] at h2 ⊢
    exact (norm_snd_le _).trans_lt h2
  · by_cases hi : Even i
    · simp only [hi, ite_true] at hx
      exact mem_iUnion.2 ⟨i / 2, hx.1⟩
    · simp only [hi, ite_false] at hx
      exact absurd hx.2 (notMem_empty _)

end Pull

/-! ### Slices -/

section Slice

variable {R T : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
  [MeasurableSpace R] [BorelSpace R] [NormedAddCommGroup T] [NormedSpace ℝ T]
  [FiniteDimensional ℝ T] [MeasurableSpace T] [BorelSpace T]

/-- A compact set of a product is covered, outside its large slices, by an open set with small slices. -/
theorem mdlv_thin_open (τ : Measure T) [τ.OuterRegular] {C : Set (R × T)} (hC : IsCompact C)
    (δ : ℝ≥0∞) : ∃ U : Set (R × T), IsOpen U ∧ (∀ g, τ {t | (g, t) ∈ U} ≤ δ) ∧
      ∀ p ∈ C, τ {t | (p.1, t) ∈ C} < δ → p ∈ U := by
  classical
  set S : ℕ → Set (R × T) := fun n => Metric.thickening (1 / ((n : ℝ) + 1)) C with hS
  have hSmono : ∀ {m n : ℕ}, m ≤ n → S n ⊆ S m := fun hmn =>
    Metric.thickening_mono (Nat.one_div_le_one_div hmn) _
  set G : ℕ → Set R := fun n => interior {g | τ {t | (g, t) ∈ S n} ≤ δ} with hG
  refine ⟨⋃ n, G n ×ˢ univ ∩ S n, isOpen_iUnion fun n =>
    (isOpen_interior.prod isOpen_univ).inter Metric.isOpen_thickening, fun g => ?_, ?_⟩
  · by_cases h : ∃ n, g ∈ G n
    · have h1 : g ∈ {g | τ {t | (g, t) ∈ S (Nat.find h)} ≤ δ} := interior_subset (Nat.find_spec h)
      refine (measure_mono fun t ht => ?_).trans h1
      obtain ⟨n, h2, h3⟩ := mem_iUnion.1 ht
      exact hSmono (Nat.find_min' h h2.1) h3
    · have h1 : {t | (g, t) ∈ ⋃ n, G n ×ˢ univ ∩ S n} = ∅ := by
        refine eq_empty_of_forall_notMem fun t ht => h ?_
        obtain ⟨n, h2, -⟩ := mem_iUnion.1 ht
        exact ⟨n, h2.1⟩
      rw [h1, measure_empty]
      exact bot_le
  · rintro ⟨g₀, t₀⟩ hp hlt
    obtain ⟨A, hA, hAo, hAδ⟩ := Set.exists_isOpen_lt_of_lt _ _ hlt
    have hC' : IsCompact (Prod.fst '' (C ∩ Prod.snd ⁻¹' Aᶜ)) :=
      (hC.inter_right (hAo.isClosed_compl.preimage continuous_snd)).image continuous_fst
    have hg₀ : g₀ ∈ (Prod.fst '' (C ∩ Prod.snd ⁻¹' Aᶜ))ᶜ := by
      rintro ⟨⟨g, t⟩, ⟨h1, h2⟩, rfl⟩
      exact h2 (hA h1)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hC'.isClosed.isOpen_compl g₀ hg₀
    have hU : IsOpen ({p : R × T | r / 2 < dist p.1 g₀} ∪ Prod.snd ⁻¹' A) :=
      (isOpen_lt continuous_const (continuous_fst.dist continuous_const)).union
        (hAo.preimage continuous_snd)
    have hCU : C ⊆ {p : R × T | r / 2 < dist p.1 g₀} ∪ Prod.snd ⁻¹' A := by
      intro p h1
      by_cases h2 : p.2 ∈ A
      · exact Or.inr h2
      · refine Or.inl ?_
        have h3 : p.1 ∉ Metric.ball g₀ r := fun h4 => hball h4 ⟨p, ⟨h1, h2⟩, rfl⟩
        rw [Metric.mem_ball, not_lt] at h3
        change r / 2 < dist p.1 g₀
        linarith
    obtain ⟨η, hη, hthick⟩ := hC.exists_thickening_subset_open hU hCU
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
    refine mem_iUnion.2 ⟨n, ⟨?_, mem_univ _⟩, Metric.self_subset_thickening (by positivity) _ hp⟩
    refine mem_interior.2 ⟨Metric.ball g₀ (r / 2), fun g hg => ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by linarith)⟩
    refine (measure_mono fun t ht => ?_).trans hAδ.le
    rcases hthick (Metric.thickening_mono hn.le _ ht) with h1 | h1
    · have h2 : dist g g₀ < r / 2 := hg
      have h3 : r / 2 < dist g g₀ := h1
      exact absurd h2 (not_lt.2 h3.le)
    · exact h1

/-- A set over whose points the slices are large has a small measure. -/
theorem mdlv_fubini_le (μ : Measure R) [SFinite μ] (τ : Measure T) [SFinite τ] {A : Set R}
    {S : Set (R × T)} {θ : ℝ≥0∞} (h : ∀ g ∈ A, θ ≤ τ {t | (g, t) ∈ S}) :
    θ * μ A ≤ (μ.prod τ) S := by
  have : ProperSpace R := FiniteDimensional.proper_real R
  have : ProperSpace T := FiniteDimensional.proper_real T
  have : SecondCountableTopology R := secondCountable_of_proper
  have : SecondCountableTopology T := secondCountable_of_proper
  have hm : MeasurableSet (toMeasurable (μ.prod τ) S) := measurableSet_toMeasurable _ _
  calc θ * μ A
      ≤ θ * μ {g | θ ≤ τ (Prod.mk g ⁻¹' toMeasurable (μ.prod τ) S)} := by
        gcongr
        exact fun g hg => (h g hg).trans (measure_mono fun t ht => subset_toMeasurable _ _ ht)
    _ ≤ ∫⁻ g, τ (Prod.mk g ⁻¹' toMeasurable (μ.prod τ) S) ∂μ :=
        mul_meas_ge_le_lintegral (measurable_measure_prodMk_left hm) _
    _ = (μ.prod τ) (toMeasurable (μ.prod τ) S) := (Measure.prod_apply hm).symm
    _ = (μ.prod τ) S := measure_toMeasurable _

/-- The zero set of a continuous function on an open set is a countable union of compact sets. -/
theorem mdlv_sigmaCompact {W : Set R} (hW : IsOpen W) {f : R → ℝ} (hf : ContinuousOn f W) :
    IsSigmaCompact {x ∈ W | f x = 0} := by
  have : ProperSpace R := FiniteDimensional.proper_real R
  have : SecondCountableTopology R := secondCountable_of_proper
  have : LocallyCompactSpace W := hW.locallyCompactSpace
  have h1 : IsClosed {x : W | f x = 0} :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.1 hf) continuous_const
  have h2 : IsSigmaCompact {x : W | f x = 0} :=
    isSigmaCompact_univ.of_isClosed_subset h1 (subset_univ _)
  have h3 := h2.image continuous_subtypeVal
  convert h3 using 1
  ext x
  constructor
  · rintro ⟨h4, h5⟩
    exact ⟨⟨x, h4⟩, h5, rfl⟩
  · rintro ⟨z, h4, rfl⟩
    exact ⟨z.2, h4⟩

/-- The exceptional sets of a factor of a product. The hypersurfaces `H` of the product are replaced by
sets `K` of the factor such that over the points outside all `K` the slices of `H` are null. -/
theorem mdlv_small_slice (μ : Measure R) [μ.IsAddHaarMeasure] (τ : Measure T) [τ.IsAddHaarMeasure]
    (hd : 2 ≤ Module.finrank ℝ R) {B : Set R} {J : Set T}
    (hJo : IsOpen J) (hJb : Bornology.IsBounded J) (hJn : J.Nonempty) {Bad : ℝ → Set R}
    {H : ℕ → Set (R × T)} (hH : ∀ i, IsSigmaCompact (H i)) {K : ℕ → Set R}
    (h : SmallNear (μ.prod τ) (B ×ˢ J) (fun ε => Bad ε ×ˢ univ) H)
    (hK : ∀ g ∈ closure B, (∀ k, g ∉ K k) → ∀ i, τ {t | t ∈ closure J ∧ (g, t) ∈ H i} = 0) :
    SmallNear μ B Bad K := by
  have : ProperSpace R := FiniteDimensional.proper_real R
  have : ProperSpace T := FiniteDimensional.proper_real T
  have : SecondCountableTopology R := secondCountable_of_proper
  have : SecondCountableTopology T := secondCountable_of_proper
  have hJ0 : τ J ≠ 0 := (hJo.measure_pos τ hJn).ne'
  have hJt : τ J ≠ ⊤ := hJb.measure_lt_top.ne
  have hJr : 0 < (τ J).toReal := ENNReal.toReal_pos hJ0 hJt
  constructor
  · obtain ⟨K₀, h1⟩ := h.1
    refine ⟨K₀ / (τ J).toReal, ?_⟩
    filter_upwards [h1] with ε h2
    have h3 : (B ×ˢ J) ∩ (Bad ε ×ˢ (univ : Set T)) = (B ∩ Bad ε) ×ˢ J := by
      rw [prod_inter_prod, inter_univ]
    rw [h3, Measure.prod_prod, mul_comm] at h2
    have h4 : ENNReal.ofReal (K₀ * ε) = τ J * ENNReal.ofReal (K₀ / (τ J).toReal * ε) := by
      conv_rhs => rw [← ENNReal.ofReal_toReal hJt]
      rw [← ENNReal.ofReal_mul hJr.le, ENNReal.toReal_ofReal hJr.le]
      congr 1
      field_simp
    rw [h4] at h2
    exact (ENNReal.mul_le_mul_iff_right hJ0 hJt).1 h2
  · intro F hF hFa hn δ hδ
    choose C hCc hCu using hH
    have hD : ∀ p : ℕ × ℕ, IsCompact (C p.1 p.2 ∩ closure B ×ˢ closure J) := fun p =>
      (hCc p.1 p.2).inter_right (isClosed_closure.prod isClosed_closure)
    have hθ : τ J / 2 ≠ 0 := (ENNReal.half_pos hJ0).ne'
    have hθt : τ J / 2 ≠ ⊤ := ENNReal.div_ne_top hJt two_ne_zero
    obtain ⟨δ', hδ', hsum⟩ := ENNReal.exists_pos_sum_of_countable' hθ (ℕ × ℕ)
    choose U hUo hUf hUc using fun p => mdlv_thin_open τ (hD p) (δ' p)
    have hnull : ∀ i, μH[(Module.finrank ℝ (R × T) : ℝ) - 1] {y ∈ H i ∩ closure (B ×ˢ J) |
        ∀ j, y ∈ (F j ×ˢ univ) \ ⋃ p, U p} = 0 := by
      intro i
      have hd2 : (2 : ℝ) ≤ Module.finrank ℝ R := by exact_mod_cast hd
      have h5 := mdlv_prod_null_space (T := T) (d := (Module.finrank ℝ R : ℝ) - 1) (by linarith)
        (measure_iUnion_null hn)
      have h6 : (Module.finrank ℝ (R × T) : ℝ) - 1 =
          (Module.finrank ℝ R : ℝ) - 1 + Module.finrank ℝ T := by
        rw [Module.finrank_prod]; push_cast; ring
      rw [h6]
      refine measure_mono_null ?_ h5
      rintro ⟨g, t⟩ ⟨⟨h7, h8⟩, h9⟩
      rw [closure_prod_eq] at h8
      refine ⟨?_, mem_univ _⟩
      rw [← hCu i] at h7
      obtain ⟨n, h10⟩ := mem_iUnion.1 h7
      have h11 : ¬ τ {t' | (g, t') ∈ C i n ∩ closure B ×ˢ closure J} < δ' (i, n) := fun h12 =>
        (h9 0).2 (mem_iUnion.2 ⟨(i, n), hUc (i, n) (g, t) ⟨h10, h8⟩ h12⟩)
      by_contra h12
      have h13 := hK g h8.1
        (fun k hk => h12 (mem_iUnion.2 ⟨k, ⟨hk, h8.1⟩, fun j => (h9 j).1.1⟩)) i
      have h14 : {t' | (g, t') ∈ C i n ∩ closure B ×ˢ closure J} ⊆
          {t' | t' ∈ closure J ∧ (g, t') ∈ H i} := by
        intro t' ht'
        refine ⟨ht'.2.2, ?_⟩
        rw [← hCu i]
        exact mem_iUnion.2 ⟨n, ht'.1⟩
      refine h11 ?_
      rw [measure_mono_null h14 h13]
      exact hδ' (i, n)
    obtain ⟨j, hj⟩ := h.2 (fun j => (F j ×ˢ univ) \ ⋃ p, U p)
      (fun j => ((hF j).prod isClosed_univ).sdiff (isOpen_iUnion hUo))
      (fun i j hij => sdiff_subset_sdiff_left (prod_mono_left (hFa hij))) hnull
      (δ * (τ J).toReal / 2) (by positivity)
    · refine ⟨j, ?_⟩
      filter_upwards [hj] with ε h5
      have h6 : τ J / 2 * μ (B ∩ F j ∩ Bad ε) ≤ (μ.prod τ)
          (B ×ˢ J ∩ ((F j ×ˢ univ) \ ⋃ p, U p) ∩ Bad ε ×ˢ univ) := by
        refine mdlv_fubini_le μ τ fun g hg => ?_
        have h7 : J \ (⋃ p, {t | (g, t) ∈ U p}) ⊆
            {t | (g, t) ∈ B ×ˢ J ∩ ((F j ×ˢ univ) \ ⋃ p, U p) ∩ Bad ε ×ˢ univ} := by
          rintro t ⟨h8, h9⟩
          refine ⟨⟨⟨hg.1.1, h8⟩, ⟨hg.1.2, mem_univ _⟩, fun h10 => h9 ?_⟩, hg.2, mem_univ _⟩
          obtain ⟨p, hp⟩ := mem_iUnion.1 h10
          exact mem_iUnion.2 ⟨p, hp⟩
        have h8 : τ (⋃ p, {t | (g, t) ∈ U p}) ≤ τ J / 2 :=
          (measure_iUnion_le _).trans ((tsum_le_tsum fun p => hUf p g).trans hsum.le)
        calc τ J / 2 = τ J - τ J / 2 := (ENNReal.sub_half hJt).symm
          _ ≤ τ J - τ (⋃ p, {t | (g, t) ∈ U p}) := tsub_le_tsub_left h8 _
          _ ≤ τ (J \ ⋃ p, {t | (g, t) ∈ U p}) := le_measure_sdiff
          _ ≤ _ := measure_mono h7
      have h7 : ENNReal.ofReal (δ * (τ J).toReal / 2 * ε) =
          τ J / 2 * ENNReal.ofReal (δ * ε) := by
        have h8 : τ J / 2 = ENNReal.ofReal ((τ J).toReal / 2) := by
          rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_toReal hJt, ENNReal.ofReal_ofNat]
        rw [h8, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      rw [h7] at h5
      exact (ENNReal.mul_le_mul_iff_right hθ hθt).1 (h6.trans h5)

end Slice

/-! ### Common translations and drifts -/

section Common

open Rfam

variable {κ : Type*} [Fintype κ] [LinearOrder κ] {ν : ℕ} {N : Model κ ν}

theorem mdlv_relVel_common {b : Conf κ ν} (hb : b ∈ N.commonSpace) (e : N.Symbol) :
    e.relVel b = 0 := by
  ext s
  rw [relVel_apply]
  by_cases hs : s ∈ N.box
  · rw [hb.1 s hs, hb.1 s hs]; simp
  · rw [e.parity s hs, hb.2 s hs e.i e.j]; simp

theorem mdlv_sameRel_common {b : Conf κ ν} (hb : b ∈ N.commonSpace) (q : Conf κ ν) :
    SameRel N q (q + b) := fun e => by rw [map_add, mdlv_relVel_common hb, add_zero]

theorem mdlv_out_common {a b : Conf κ ν} (ha : a ∈ N.commonSpace) (hb : b ∈ N.commonSpace)
    (c : N.Contact) (q V : Conf κ ν) : c.out (q + a) (V + b) = c.out q V + b := by
  rw [Contact.out_eq, Contact.out_eq, ← (mdlv_sameRel_common ha q).rel c, map_add,
    mdlv_relVel_common hb, add_zero]
  abel

theorem mdlv_endState_common (l : List (N.Contact × ℝ)) : ∀ (q V a b : Conf κ ν) (s : ℝ),
    a ∈ N.commonSpace → b ∈ N.commonSpace → endState (q + a) (V + b) s l =
      ((endState q V s l).1 + a + totalTime s l • b, (endState q V s l).2 + b) := by
  induction l with
  | nil =>
    intro q V a b s _ _
    refine Prod.ext ?_ rfl
    simp only [endState, totalTime, List.map_nil, List.sum_nil, add_zero]
    module
  | cons x l ih =>
    intro q V a b s ha hb
    have h1 : q + a + s • (V + b) = q + s • V + (a + s • b) := by module
    have hab : a + s • b ∈ N.commonSpace := add_mem ha (Submodule.smul_mem _ _ hb)
    rw [endState, endState, h1, mdlv_out_common hab hb, ih _ _ _ _ _ hab hb, totalTime_cons]
    refine Prod.ext ?_ rfl
    simp only
    module

theorem mdlv_momentum {d : Conf κ ν} (hd : d ∈ N.commonSpace) (l : List (N.Contact × ℝ)) :
    ∀ (q V : Conf κ ν) (s : ℝ), N.massInner d (endState q V s l).1 =
      N.massInner d q + totalTime s l * N.massInner d V := by
  induction l with
  | nil =>
    intro q V s
    simp only [endState, totalTime, List.map_nil, List.sum_nil, add_zero, mInner_add_right,
      mInner_smul_right]
  | cons x l ih =>
    intro q V s
    have h1 : N.massInner d (x.1.out (q + s • V) V) = N.massInner d V := by
      rw [Contact.out_eq, mInner_sub_right, mInner_smul_right, mInner_lift,
        mdlv_relVel_common hd, inner_zero_left, mul_zero, mul_zero, sub_zero]
    rw [endState, ih, h1, totalTime_cons, mInner_add_right, mInner_smul_right]
    ring

theorem mdlv_twoPoint_eq {x : Conf κ ν × Conf κ ν} {s : ℝ} {l : List (N.Contact × ℝ)}
    (hF : Follows x.1 x.2 s l) :
    twoPoint N (totalTime s l) x = (x.1, (endState x.1 x.2 s l).1 - x.1) := by
  have hex : ∃ (s' : ℝ) (l' : List (N.Contact × ℝ)), Follows x.1 x.2 s' l' ∧
    totalTime s' l' = totalTime s l := ⟨s, l, hF, rfl⟩
  unfold twoPoint
  rw [dite_eq_left hex]
  have key : ∀ (s' : ℝ) (l' : List (N.Contact × ℝ)), Follows x.1 x.2 s' l' ∧
      totalTime s' l' = totalTime s l → s' = s ∧ l' = l := fun s' l' h =>
    h.1.stab_unique _ _ _ _ _ _ hF h.2
  have hval : ∀ (s' : ℝ) (h : ∃ l' : List (N.Contact × ℝ), Follows x.1 x.2 s' l' ∧
      totalTime s' l' = totalTime s l), (x.1, (endState x.1 x.2 s' h.choose).1 - x.1) =
        (x.1, (endState x.1 x.2 s l).1 - x.1) := by
    intro s' h
    obtain ⟨h1, h2⟩ := key _ _ h.choose_spec
    rw [h2, h1]
  exact hval _ hex.choose_spec

theorem mdlv_regularTo_common {T : ℝ} {x : Conf κ ν × Conf κ ν} {a b : Conf κ ν}
    (ha : a ∈ N.commonSpace) (hb : b ∈ N.commonSpace) (hx : x ∈ N.regularTo T) :
    (x.1 + a, x.2 + b) ∈ N.regularTo T ∧
      (twoPoint N T (x.1 + a, x.2 + b)).2 = (twoPoint N T x).2 + T • b := by
  obtain ⟨h0, s, l, hF, rfl⟩ := hx
  have h1 := (follows_congr l x.1 x.2 (x.1 + a) (x.2 + b) s (mdlv_sameRel_common ha _)
    (mdlv_sameRel_common hb _) hF).1
  refine ⟨⟨(mdlv_sameRel_common ha _).ustrict h0, s, l, h1, rfl⟩, ?_⟩
  rw [mdlv_twoPoint_eq (x := (x.1 + a, x.2 + b)) h1, mdlv_twoPoint_eq hF]
  simp only
  rw [mdlv_endState_common l _ _ _ _ _ ha hb]
  simp only
  module

/-- On the axes without walls the centre of mass moves with a constant velocity. -/
theorem mdlv_twoPoint_momentum {T : ℝ} {x : Conf κ ν × Conf κ ν} {d : Conf κ ν}
    (hd : d ∈ N.commonSpace) (hx : x ∈ N.regularTo T) :
    N.massInner d (twoPoint N T x).2 = T * N.massInner d x.2 := by
  obtain ⟨-, s, l, hF, rfl⟩ := hx
  rw [mdlv_twoPoint_eq hF]
  simp only
  rw [mInner_sub_right, mdlv_momentum hd]
  ring

theorem mdlv_flatSpace_common {b : Conf κ ν} (hb : b ∈ N.commonSpace) (v : Conf κ ν) :
    N.flatSpace (v + b) = N.flatSpace v := by
  have key : ∀ (v b : Conf κ ν), b ∈ N.commonSpace → N.flatSpace (v + b) ≤ N.flatSpace v := by
    intro v b hb
    refine sup_le ?_ le_sup_right
    rw [Submodule.span_le, singleton_subset_iff]
    exact add_mem (Submodule.mem_sup_left (Submodule.mem_span_singleton_self v))
      (Submodule.mem_sup_right hb)
  refine le_antisymm (key v b hb) ?_
  have h1 := key (v + b) (-b) (neg_mem hb)
  rwa [add_neg_cancel_right] at h1

/-! ### Leaves with a general field of flat spaces -/

/-- Leaves with a fixed final position, with a field `F` of flat spaces. -/
@[expose] def PartLeaf (N : Model κ ν) (F : Conf κ ν → Submodule ℝ (Conf κ ν)) (c C₀ T₀ : ℝ)
    (y : Conf κ ν × Conf κ ν) (r : ℝ) : Prop :=
  ∀ T ≥ T₀, y ∈ N.regularTo T → ∃ V : Conf κ ν → Conf κ ν, ContDiffOn ℝ 2 V (Metric.ball y.1 r) ∧
    V y.1 = y.2 ∧ ∀ u ∈ Metric.ball y.1 r, (u, V u) ∈ N.regularTo T ∧
      twoPoint N T (u, V u) = (u, y.1 + (twoPoint N T y).2 - u) ∧
      ∃ A : Conf κ ν →ₗ[ℝ] Conf κ ν, (∀ w, fderiv ℝ V u w = -A w) ∧
        N.SlopeLike (F (V u)) A T⁻¹ c C₀

theorem mdlv_partLeaf_common {F : Conf κ ν → Submodule ℝ (Conf κ ν)}
    (hF : ∀ v, ∀ b ∈ N.commonSpace, F (v + b) = F v) {c C₀ T₀ r : ℝ} {y : Conf κ ν × Conf κ ν}
    {a b : Conf κ ν} (ha : a ∈ N.commonSpace) (hb : b ∈ N.commonSpace)
    (h : PartLeaf N F c C₀ T₀ y r) : PartLeaf N F c C₀ T₀ (y.1 + a, y.2 + b) r := by
  intro T hT hy
  have hy0 : y ∈ N.regularTo T := by
    have h1 := (mdlv_regularTo_common (neg_mem ha) (neg_mem hb) hy).1
    simpa only [add_neg_cancel_right] using h1
  obtain ⟨V, hV, hV0, hV1⟩ := h T hT hy0
  have hmem : ∀ u ∈ Metric.ball (y.1 + a) r, u - a ∈ Metric.ball y.1 r := by
    intro u hu
    rw [Metric.mem_ball, dist_eq_norm] at hu ⊢
    rwa [sub_sub, add_comm a]
  refine ⟨fun u => V (u - a) + b, ?_, ?_, fun u hu => ?_⟩
  · exact (hV.comp ((contDiff_id.sub contDiff_const).contDiffOn) hmem).add contDiffOn_const
  · simp only [add_sub_cancel_right, hV0]
  · obtain ⟨h1, h2, A, hA, hS⟩ := hV1 _ (hmem u hu)
    have h3 := mdlv_regularTo_common ha hb h1
    simp only [sub_add_cancel] at h3
    refine ⟨h3.1, Prod.ext rfl ?_, A, fun w => ?_, ?_⟩
    · change (twoPoint N T (u, V (u - a) + b)).2 =
        y.1 + a + (twoPoint N T (y.1 + a, y.2 + b)).2 - u
      rw [h3.2, (mdlv_regularTo_common ha hb hy0).2, congrArg Prod.snd h2]
      simp only
      module
    · rw [fderiv_add_const, fderiv_comp_sub]
      exact hA w
    · change N.SlopeLike (F (V (u - a) + b)) A _ _ _
      rw [hF _ b hb]
      exact hS

/-- A single ball has no collisions. The states with a fixed final position form a flat leaf. -/
theorem mdlv_single_leaf (hκ : Fintype.card κ ≤ 1) (c C₀ : ℝ) (y : Conf κ ν × Conf κ ν) (r : ℝ) :
    PartLeaf N (fun _ => ⊤) c C₀ 1 y r := by
  intro T hT _
  have hT0 : (0 : ℝ) < T := by linarith
  have hstr : ∀ q : Conf κ ν, N.UStrict q := fun q c =>
    absurd (Fintype.card_le_one_iff.1 hκ c.e.i c.e.j) c.e.ne
  have hF : ∀ x : Conf κ ν × Conf κ ν, Follows (M := N) x.1 x.2 T [] := fun x =>
    ⟨hT0, fun _ _ => hstr _⟩
  have htot : totalTime T ([] : List (N.Contact × ℝ)) = T := by simp [totalTime]
  have hreg : ∀ x : Conf κ ν × Conf κ ν, x ∈ N.regularTo T := fun x =>
    ⟨hstr _, T, [], hF x, htot⟩
  have htwo : ∀ x : Conf κ ν × Conf κ ν, twoPoint N T x = (x.1, T • x.2) := by
    intro x
    have h1 := mdlv_twoPoint_eq (hF x)
    rw [htot] at h1
    rw [h1]
    simp [endState]
  have hd : ∀ u, HasFDerivAt (fun u : Conf κ ν => y.2 - T⁻¹ • (u - y.1))
      (-(T⁻¹ • ContinuousLinearMap.id ℝ (Conf κ ν))) u := fun u => by
    have h1 : HasFDerivAt (fun u : Conf κ ν => u - y.1) (ContinuousLinearMap.id ℝ (Conf κ ν)) u :=
      (hasFDerivAt_id (𝕜 := ℝ) u).sub_const y.1
    exact (h1.const_smul T⁻¹).const_sub y.2
  refine ⟨fun u => y.2 - T⁻¹ • (u - y.1), ?_, by simp, fun u _ => ⟨hreg _, ?_, ?_⟩⟩
  · exact (contDiff_const.sub ((contDiff_id.sub contDiff_const).const_smul _)).contDiffOn
  · rw [htwo, htwo]
    refine Prod.ext rfl ?_
    simp only [smul_sub, smul_smul, mul_inv_cancel₀ hT0.ne', one_smul]
    abel
  · refine ⟨T⁻¹ • LinearMap.id, fun w => ?_, fun u w => ?_, fun u _ => rfl, fun u hu => ?_⟩
    · rw [(hd u).fderiv]
      rfl
    · simp only [LinearMap.smul_apply, LinearMap.id_apply, mInner_smul_left, mInner_smul_right]
    · have h1 : u = 0 := mInner_self_eq_zero.1 (hu u trivial)
      subst h1
      simp [massInner]

end Common

/-! ### The parts of a vector in the smaller systems -/

section Parts

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

theorem mdlv_unit_sq (e : ℤˣ) : ((e : ℤ) : ℝ) * ((e : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or e with h | h <;> simp [h]

theorem mdlv_unit_abs (e : ℤˣ) : ‖((e : ℤ) : ℝ)‖ = 1 := by
  rcases Int.units_eq_one_or e with h | h <;> simp [h]

theorem mdlv_period_sub (V : Finset ι) (S : Finset (Fin ν)) (hS : S ⊆ M.box) (s : Fin ν) :
    (M.sub V S hS).period s = M.period s := by
  by_cases h1 : s ∈ S
  · have h2 := hS h1
    simp [period, width, sub, h1, h2]
  · by_cases h2 : s ∈ M.box <;> simp [period, width, sub, h1, h2]

theorem mdlv_rel_apply {κ : Type*} [Fintype κ] [LinearOrder κ] {N : Model κ ν} (c : N.Contact)
    (q : Conf κ ν) (s : Fin ν) :
    c.rel q s = q c.e.i s - ((c.e.ε s : ℤ) : ℝ) * q c.e.j s - c.n s * N.period s := rfl

theorem mdlv_norm_congr {x y : EuclideanSpace ℝ (Fin ν)} (h : ∀ s, ‖x s‖ = ‖y s‖) : ‖x‖ = ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp only [h]

theorem mdlv_proj_apply (m : TailMode M) (V : Finset ι) (q : Conf ι ν) (i : V) (s : Fin ν) :
    m.proj V q i s = if s ∈ m.bal V then ((m.sign s i : ℤ) : ℝ) * q i s else q i s := rfl

theorem mdlv_half_apply (m : TailMode M) (V : Finset ι) (hV : V.Nonempty) (b : ℤˣ) (q : Conf ι ν)
    (l : V) (s : Fin ν) : m.half V hV b q l s = (if (l : ι) = V.min' hV then (1 : ℝ) else -1) *
      ((q (V.min' hV) s - (((b • m.par V) s : ℤ) : ℝ) * q (V.max' hV) s) / 2) := rfl

theorem mdlv_strict_proj (m : TailMode M) (V : Finset ι) {q : Conf ι ν} (h : M.UStrict q) :
    (m.small V).UStrict (m.proj V q) := by
  intro c
  have hpar : ∀ s ∉ M.box, c.e.ε s = 1 := fun s hs =>
    c.e.parity s fun h1 => hs (Finset.mem_sdiff.1 h1).1
  let c' : M.Contact :=
    { e := { i := c.e.i
             j := c.e.j
             ε := fun s => if s ∈ m.bal V then m.sign s c.e.i * c.e.ε s * m.sign s c.e.j
               else c.e.ε s
             ne := fun h1 => c.e.ne (Subtype.ext h1)
             parity := fun s hs => by
               have h1 : s ∉ m.bal V := fun h2 => hs (m.bal_sub V h2)
               simp only [h1, ite_false]
               exact hpar s hs }
      n := fun s => if s ∈ m.bal V then (m.sign s c.e.i : ℤ) * c.n s else c.n s
      lt := c.lt }
  have h1 : ‖c.rel (m.proj V q)‖ = ‖c'.rel q‖ := by
    refine mdlv_norm_congr fun s => ?_
    have h2 : c'.rel q s = q c.e.i s - (((if s ∈ m.bal V then m.sign s c.e.i * c.e.ε s *
        m.sign s c.e.j else c.e.ε s : ℤˣ) : ℤ) : ℝ) * q c.e.j s -
        ((if s ∈ m.bal V then (m.sign s c.e.i : ℤ) * c.n s else c.n s : ℤ) : ℝ) * M.period s := rfl
    have hp : (m.small V).period s = M.period s := mdlv_period_sub _ _ _ _
    rw [h2, mdlv_rel_apply, mdlv_proj_apply, mdlv_proj_apply, hp]
    by_cases hs : s ∈ m.bal V
    · simp only [hs, ite_true]
      have h3 : ((m.sign s c.e.i : ℤ) : ℝ) * q c.e.i s - ((c.e.ε s : ℤ) : ℝ) *
          (((m.sign s c.e.j : ℤ) : ℝ) * q c.e.j s) - c.n s * M.period s =
          ((m.sign s c.e.i : ℤ) : ℝ) * (q c.e.i s - (((m.sign s c.e.i * c.e.ε s *
            m.sign s c.e.j : ℤˣ) : ℤ) : ℝ) * q c.e.j s -
              (((m.sign s c.e.i : ℤ) * c.n s : ℤ) : ℝ) * M.period s) := by
        push_cast
        linear_combination (((c.e.ε s : ℤ) : ℝ) * ((m.sign s c.e.j : ℤ) : ℝ) * q c.e.j s +
          c.n s * M.period s) * mdlv_unit_sq (m.sign s c.e.i)
      rw [h3, norm_mul, mdlv_unit_abs, one_mul]
    · simp only [hs, ite_false]
  rw [h1]
  exact h c'

theorem mdlv_pair {V : Finset ι} (hV : V.Nonempty) (h2 : V.card = 2) :
    V.min' hV < V.max' hV ∧ ∀ l ∈ V, l = V.min' hV ∨ l = V.max' hV := by
  have h1 : V.min' hV < V.max' hV := V.min'_lt_max'_of_card (by omega)
  have h3 : ({V.min' hV, V.max' hV} : Finset ι) = V := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact V.min'_mem hV
      · rw [Finset.mem_singleton.1 hx]; exact V.max'_mem hV
    · rw [h2, Finset.card_pair h1.ne]
  refine ⟨h1, fun l hl => ?_⟩
  have h4 : l ∈ ({V.min' hV, V.max' hV} : Finset ι) := h3.symm ▸ hl
  simpa using h4

theorem mdlv_strict_half (m : TailMode M) {V : Finset ι} (ha : V ∈ m.anti) (hV : V.Nonempty)
    (b : ℤˣ) {q : Conf ι ν} (h : M.UStrict q) : (m.torus V).UStrict (m.half V hV b q) := by
  obtain ⟨h2, hbox, -, -⟩ := m.anti_pair V ha
  obtain ⟨hlt, hpair⟩ := mdlv_pair hV h2
  intro c
  have hc : (c.e.i : ι) < c.e.j := c.lt
  have hmem : ∀ l : V, (l : ι) = V.min' hV ∨ (l : ι) = V.max' hV := fun l =>
    hpair l l.2
  have hi : (c.e.i : ι) = V.min' hV := (hmem c.e.i).resolve_right fun h3 =>
    absurd (h3 ▸ hc) (not_lt.2 (V.le_max' _ c.e.j.2))
  have hj : (c.e.j : ι) = V.max' hV := (hmem c.e.j).resolve_left fun h3 =>
    absurd (h3 ▸ hc) (not_lt.2 (V.min'_le _ c.e.i.2))
  let c' : M.Contact :=
    { e := { i := V.min' hV
             j := V.max' hV
             ε := b • m.par V
             ne := hlt.ne
             parity := fun s hs => absurd (hbox ▸ Finset.mem_univ s) hs }
      n := c.n
      lt := hlt }
  have h1 : c.rel (m.half V hV b q) = c'.rel q := by
    ext s
    have h3 : c'.rel q s = q (V.min' hV) s - (((b • m.par V) s : ℤ) : ℝ) * q (V.max' hV) s -
      c.n s * M.period s := rfl
    have h4 : c.e.ε s = 1 := c.e.parity s fun h5 =>
      (Finset.mem_sdiff.1 h5).2 (Finset.mem_sdiff.1 h5).1
    have hp : (m.torus V).period s = M.period s := mdlv_period_sub _ _ _ _
    rw [h3, mdlv_rel_apply, mdlv_half_apply, mdlv_half_apply, hp, h4, ite_eq_left hi,
      ite_eq_right (hj.trans_ne hlt.ne')]
    push_cast
    ring
  rw [h1]
  exact h c'

theorem mdlv_norm_proj (m : TailMode M) (V : Finset ι) (u : Conf ι ν) : ‖m.proj V u‖ ≤ ‖u‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  have h1 : ‖m.proj V u i‖ = ‖u i‖ := by
    refine mdlv_norm_congr fun s => ?_
    rw [mdlv_proj_apply]
    split_ifs
    · rw [norm_mul, mdlv_unit_abs, one_mul]
    · rfl
  rw [h1]
  exact norm_le_pi_norm u (i : ι)

theorem mdlv_norm_half (m : TailMode M) (V : Finset ι) (hV : V.Nonempty) (b : ℤˣ) (u : Conf ι ν) :
    ‖m.half V hV b u‖ ≤ ‖u‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => ?_
  set w : EuclideanSpace ℝ (Fin ν) :=
    WithLp.toLp 2 fun s => (((b • m.par V) s : ℤ) : ℝ) * u (V.max' hV) s with hw
  have h1 : ‖w‖ = ‖u (V.max' hV)‖ := mdlv_norm_congr fun s => by
    change ‖(((b • m.par V) s : ℤ) : ℝ) * u (V.max' hV) s‖ = _
    rw [norm_mul, mdlv_unit_abs, one_mul]
  have h2 : m.half V hV b u l =
      ((if (l : ι) = V.min' hV then (1 : ℝ) else -1) * (1 / 2)) • (u (V.min' hV) - w) := by
    ext s
    rw [mdlv_half_apply]
    change _ = ((if (l : ι) = V.min' hV then (1 : ℝ) else -1) * (1 / 2)) *
      (u (V.min' hV) s - (((b • m.par V) s : ℤ) : ℝ) * u (V.max' hV) s)
    ring
  have h3 : ‖(if (l : ι) = V.min' hV then (1 : ℝ) else -1) * (1 / 2)‖ = 1 / 2 := by
    split_ifs <;> norm_num
  rw [h2, norm_smul, h3]
  have h4 := norm_sub_le (u (V.min' hV)) w
  have h5 := norm_le_pi_norm u (V.min' hV)
  have h6 := norm_le_pi_norm u (V.max' hV)
  rw [h1] at h4
  linarith

/-- The vectors that are orthogonal to the halves for an antipodal pair are common translations. -/
theorem mdlv_perp_half (m : TailMode M) {V : Finset ι} (ha : V ∈ m.anti) (hV : V.Nonempty)
    (b : ℤˣ) {d : Conf V ν} (h : ∀ u, (m.torus V).massInner d (m.half V hV b u) = 0) :
    d ∈ (m.torus V).commonSpace := by
  obtain ⟨h2, hbox, -, hmass⟩ := m.anti_pair V ha
  obtain ⟨hlt, hpair⟩ := mdlv_pair hV h2
  set i₀ : V := ⟨V.min' hV, V.min'_mem hV⟩ with hi₀
  set j₀ : V := ⟨V.max' hV, V.max'_mem hV⟩ with hj₀
  have hne : i₀ ≠ j₀ := fun h1 => hlt.ne (congrArg Subtype.val h1)
  have hmem : ∀ l : V, l = i₀ ∨ l = j₀ := fun l => by
    rcases hpair l l.2 with h4 | h4
    · exact Or.inl (Subtype.ext h4)
    · exact Or.inr (Subtype.ext h4)
  have huniv : (Finset.univ : Finset V) = {i₀, j₀} := by
    ext l
    simpa using hmem l
  have hmm : (m.torus V).mass i₀ = (m.torus V).mass j₀ := hmass _ i₀.2 _ j₀.2
  have hd : d i₀ = d j₀ := by
    let u : Conf ι ν := fun i => if i = V.min' hV then d i₀ - d j₀ else 0
    have hu1 : u (V.min' hV) = d i₀ - d j₀ := ite_eq_left rfl
    have hu2 : u (V.max' hV) = 0 := ite_eq_right hlt.ne'
    have h3 : m.half V hV b u i₀ = (1 / 2 : ℝ) • (d i₀ - d j₀) := by
      ext s
      rw [mdlv_half_apply, hu1, hu2, ite_eq_left rfl]
      simp only [PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have h4 : m.half V hV b u j₀ = (-(1 / 2) : ℝ) • (d i₀ - d j₀) := by
      ext s
      rw [mdlv_half_apply, hu1, hu2, ite_eq_right hlt.ne']
      simp only [PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have h5 := h u
    unfold massInner at h5
    rw [huniv, Finset.sum_pair hne, h3, h4, ← hmm, real_inner_smul_right, real_inner_smul_right] at h5
    have h6 : (m.torus V).mass i₀ * (1 / 2 * inner ℝ (d i₀ - d j₀) (d i₀ - d j₀)) = 0 := by
      rw [inner_sub_left]
      linear_combination h5
    have h7 := (m.torus V).mass_pos i₀
    have h8 : inner ℝ (d i₀ - d j₀) (d i₀ - d j₀) = (0 : ℝ) := by
      rcases mul_eq_zero.1 h6 with h9 | h9
      · exact absurd h9 h7.ne'
      · linarith
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h8)
  refine ⟨fun s hs => absurd (Finset.mem_sdiff.1 hs).1 (Finset.mem_sdiff.1 hs).2, fun s _ i j => ?_⟩
  rcases hmem i with h3 | h3 <;> rcases hmem j with h4 | h4 <;> rw [h3, h4] <;> simp only [hd]

/-! ### The smaller systems are settled -/

theorem mdlv_settled_small (hs : M.SmallerSettled) {m : TailMode M} (hm : m.Proper) {V : Finset ι}
    (hV : V ∈ m.parts) (h2 : 2 ≤ V.card) (ha : V ∉ m.anti) : (m.small V).Settled := by
  refine hs V (m.bal V) (m.bal_sub V) h2 ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨hu, hb⟩ := hcon
  have hall : ∀ V' ∈ m.parts, V' = V := by
    intro V' hV'
    by_contra hne
    have h3 := m.disjoint V' hV' V hV hne
    obtain ⟨i, hi⟩ := m.nonempty V' hV'
    exact Finset.disjoint_left.1 h3 hi (hu ▸ Finset.mem_univ i)
  rcases hm.2 with h3 | ⟨V', hV', -, h4⟩ | ⟨V', hV'⟩
  · have h4 : m.parts ⊆ {V} := fun V' hV' => Finset.mem_singleton.2 (hall V' hV')
    have h5 := Finset.card_le_card h4
    rw [Finset.card_singleton] at h5
    omega
  · rw [hall V' hV', hb] at h4
    exact Finset.not_nonempty_empty h4
  · exact ha (hall V' (m.anti_sub hV') ▸ hV')

theorem mdlv_settled_torus (hν : 2 ≤ ν) (hs : M.SmallerSettled) {m : TailMode M} {V : Finset ι}
    (ha : V ∈ m.anti) : (m.torus V).Settled := by
  obtain ⟨h2, hbox, -, -⟩ := m.anti_pair V ha
  refine hs V M.box subset_rfl h2.ge (Or.inr ?_)
  rw [hbox]
  exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

end Parts

/-! ### Linear forms with a positive quadratic form -/

section Forms

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- The mass inner product with a unit coordinate vector. -/
theorem mdlv_massInner_single (z : Conf ι ν) (i : ι) (s : Fin ν) :
    M.massInner z (Pi.single i (EuclideanSpace.single s (1 : ℝ))) = M.mass i * z i s := by
  unfold massInner
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, EuclideanSpace.inner_single_right]
    simp
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, inner_zero_right, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- A configuration is the sum of its coordinates times the unit coordinate vectors. -/
theorem mdlv_sum_single (p : Conf ι ν) :
    p = ∑ i, ∑ s, p i s • (Pi.single i (EuclideanSpace.single s (1 : ℝ)) : Conf ι ν) := by
  ext l t
  rw [Finset.sum_apply, Finset.sum_eq_single l]
  · rw [Finset.sum_apply]
    simp [Finset.sum_apply, Pi.single_apply]
  · intro b _ hb
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [Pi.smul_apply, Pi.single_eq_of_ne hb.symm, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ l) h

variable (M) in
/-- The vector that represents a linear form on the configurations in the mass inner product. -/
@[expose] noncomputable def mdlvVec (L : Conf ι ν →L[ℝ] ℝ) : Conf ι ν := fun i =>
  WithLp.toLp 2 fun s => (M.mass i)⁻¹ * L (Pi.single i (EuclideanSpace.single s (1 : ℝ)))

theorem mdlv_massInner_mdlvVec (L : Conf ι ν →L[ℝ] ℝ) (p : Conf ι ν) :
    M.massInner (mdlvVec M L) p = L p := by
  conv_rhs => rw [mdlv_sum_single p]
  rw [map_sum]
  unfold massInner
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hm := (M.mass_pos i).ne'
  rw [map_smul]
  simp only [mdlvVec, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  field_simp

theorem mdlv_mdlvVec_unique {L : Conf ι ν →L[ℝ] ℝ} {z : Conf ι ν}
    (h : ∀ p, L p = M.massInner z p) : mdlvVec M L = z := by
  ext i s
  have hm := (M.mass_pos i).ne'
  change (M.mass i)⁻¹ * L (Pi.single i (EuclideanSpace.single s (1 : ℝ))) = z i s
  rw [h, mdlv_massInner_single]
  field_simp

theorem mdlv_continuous_mdlvVec : Continuous (mdlvVec M (ι := ι) (ν := ν)) := by
  refine continuous_pi fun i => ?_
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun s => ?_)
  exact continuous_const.mul (ContinuousLinearMap.apply ℝ ℝ _).continuous

variable (M) in
/-- A linear form on the states whose pair of representing vectors has a positive inner product. -/
@[expose] def MdlvPos (L : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ) : Prop :=
  ∃ z w : Conf ι ν, 0 < M.massInner z w ∧
    ∀ ξ : Conf ι ν × Conf ι ν, L ξ = M.massInner z ξ.1 + M.massInner w ξ.2

theorem mdlv_posForm_iff (L : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ) :
    MdlvPos M L ↔ 0 < M.massInner (mdlvVec M (L.comp (ContinuousLinearMap.inl ℝ _ _)))
      (mdlvVec M (L.comp (ContinuousLinearMap.inr ℝ _ _))) := by
  constructor
  · rintro ⟨z, w, h, hL⟩
    have h1 : mdlvVec M (L.comp (ContinuousLinearMap.inl ℝ _ _)) = z :=
      mdlv_mdlvVec_unique fun p => by
        have := hL (p, 0)
        simpa [massInner] using this
    have h2 : mdlvVec M (L.comp (ContinuousLinearMap.inr ℝ _ _)) = w :=
      mdlv_mdlvVec_unique fun p => by
        have := hL (0, p)
        simpa [massInner] using this
    rwa [h1, h2]
  · intro h
    refine ⟨_, _, h, fun ξ => ?_⟩
    rw [mdlv_massInner_mdlvVec, mdlv_massInner_mdlvVec, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ← map_add]
    simp

/-- The linear forms with a positive quadratic form form an open set. -/
theorem mdlv_isOpen_posForm :
    IsOpen {L : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ | MdlvPos M L} := by
  simp only [mdlv_posForm_iff]
  refine isOpen_lt continuous_const ?_
  have h1 : Continuous fun L : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ =>
      mdlvVec M (L.comp (ContinuousLinearMap.inl ℝ (Conf ι ν) (Conf ι ν))) :=
    mdlv_continuous_mdlvVec.comp (continuous_id.clm_comp continuous_const)
  have h2 : Continuous fun L : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ =>
      mdlvVec M (L.comp (ContinuousLinearMap.inr ℝ (Conf ι ν) (Conf ι ν))) :=
    mdlv_continuous_mdlvVec.comp (continuous_id.clm_comp continuous_const)
  unfold massInner
  exact continuous_finsetSum _ fun i _ => continuous_const.mul
    (((continuous_apply i).comp h1).inner ((continuous_apply i).comp h2))

end Forms

/-! ### From a part to the whole space -/

section Pull

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [LinearOrder κ] {ν : ℕ}
  {M : Model ι ν} {N : Model κ ν}

variable (N) in
/-- The vectors that are orthogonal to the range of `P`. -/
@[expose] def mdlvPerp (P : Conf ι ν →ₗ[ℝ] Conf κ ν) : Submodule ℝ (Conf κ ν) where
  carrier := {d | ∀ u, N.massInner d (P u) = 0}
  zero_mem' := fun u => by simp [massInner]
  add_mem' := fun {a b} ha hb u => by
    have h1 : N.massInner a (P u) = 0 := ha u
    have h2 : N.massInner b (P u) = 0 := hb u
    change N.massInner (a + b) (P u) = 0
    rw [mInner_add_left, h1, h2, add_zero]
  smul_mem' := fun r a ha u => by
    have h1 : N.massInner a (P u) = 0 := ha u
    change N.massInner (r • a) (P u) = 0
    rw [mInner_smul_left, h1, mul_zero]

theorem mdlv_perp_decomp (P : Conf ι ν →ₗ[ℝ] Conf κ ν) (z : Conf κ ν) :
    ∃ u, z - P u ∈ mdlvPerp N P := by
  obtain ⟨b, ⟨u, rfl⟩, h⟩ := N.exists_decomp (LinearMap.range P) z
  exact ⟨u, fun w => h _ ⟨w, rfl⟩⟩

theorem mdlv_mem_range (P : Conf ι ν →ₗ[ℝ] Conf κ ν) {z : Conf κ ν}
    (h : ∀ d ∈ mdlvPerp N P, N.massInner z d = 0) : z ∈ LinearMap.range P := by
  obtain ⟨u, hu⟩ := mdlv_perp_decomp (N := N) P z
  have h1 : N.massInner (z - P u) (z - P u) = 0 := by
    rw [mInner_sub_left, h _ hu, mInner_comm, hu u, sub_zero]
  exact ⟨u, (sub_eq_zero.1 (mInner_self_eq_zero.1 h1)).symm⟩

variable (N) in
/-- A state of the given system and a common translation and drift give a state of the smaller system. -/
@[expose] noncomputable def mdlvL (P : Conf ι ν →ₗ[ℝ] Conf κ ν) :
    ((Conf ι ν × Conf ι ν) × (mdlvPerp N P × mdlvPerp N P)) →ₗ[ℝ] (Conf κ ν × Conf κ ν) where
  toFun x := (P x.1.1 + x.2.1, P x.1.2 + x.2.2)
  map_add' a b := by
    refine Prod.ext ?_ ?_ <;> simp <;> abel
  map_smul' r a := by
    refine Prod.ext ?_ ?_ <;> simp

theorem mdlvL_apply (P : Conf ι ν →ₗ[ℝ] Conf κ ν) (x : Conf ι ν × Conf ι ν)
    (s : mdlvPerp N P × mdlvPerp N P) :
    mdlvL N P (x, s) = (P x.1 + s.1, P x.2 + s.2) := rfl

theorem mdlvL_surjective (P : Conf ι ν →ₗ[ℝ] Conf κ ν) : Function.Surjective (mdlvL N P) := by
  rintro ⟨z, w⟩
  obtain ⟨u, hu⟩ := mdlv_perp_decomp (N := N) P z
  obtain ⟨u', hu'⟩ := mdlv_perp_decomp (N := N) P w
  refine ⟨((u, u'), (⟨_, hu⟩, ⟨_, hu'⟩)), ?_⟩
  rw [mdlvL_apply]
  simp

/-- The slice of a hypersurface with a positive quadratic form in the smaller system. -/
@[expose] def mdlvSlice (M : Model ι ν) (N : Model κ ν) (P : Conf ι ν →ₗ[ℝ] Conf κ ν)
    (W : Set (Conf κ ν × Conf κ ν)) (φ : Conf κ ν × Conf κ ν → ℝ)
    (s : mdlvPerp N P × mdlvPerp N P) : Set (Conf ι ν × Conf ι ν) :=
  {x | M.UStrict x.1 ∧ mdlvL N P (x, s) ∈ W ∧
    MdlvPos M (fderiv ℝ (fun x => φ (mdlvL N P (x, s))) x)}

theorem mdlv_slice_pos (P : Conf ι ν →ₗ[ℝ] Conf κ ν) {W : Set (Conf κ ν × Conf κ ν)}
    (hW : IsOpen W) {φ : Conf κ ν × Conf κ ν → ℝ} (hφ : AnalyticOnNhd ℝ φ W)
    (s : mdlvPerp N P × mdlvPerp N P) :
    M.IsPosHypersurface {x ∈ mdlvSlice M N P W φ s | φ (mdlvL N P (x, s)) = 0} := by
  have hL : ∀ x, AnalyticAt ℝ (fun x : Conf ι ν × Conf ι ν => mdlvL N P (x, s)) x := by
    intro x
    have h1 : AnalyticAt ℝ (mdlvL N P) (x, s) :=
      (LinearMap.toContinuousLinearMap (mdlvL N P)).analyticAt _
    exact h1.comp (f := fun x : Conf ι ν × Conf ι ν => (x, s)) (analyticAt_id.prod analyticAt_const)
  have hLc : Continuous fun x : Conf ι ν × Conf ι ν => mdlvL N P (x, s) :=
    continuous_iff_continuousAt.2 fun x => (hL x).continuousAt
  set O : Set (Conf ι ν × Conf ι ν) := {x | M.UStrict x.1 ∧ mdlvL N P (x, s) ∈ W} with hO
  have hOo : IsOpen O := (Comp.comp_isOpen_strict.preimage continuous_fst).inter (hW.preimage hLc)
  have hg : AnalyticOnNhd ℝ (fun x => φ (mdlvL N P (x, s))) O := fun x hx =>
    AnalyticAt.comp (g := φ) (f := fun x => mdlvL N P (x, s)) (hφ _ hx.2) (hL x)
  have hslice : mdlvSlice M N P W φ s =
      O ∩ (fderiv ℝ fun x => φ (mdlvL N P (x, s))) ⁻¹' {L | MdlvPos M L} := by
    ext x
    exact and_assoc.symm
  have hopen : IsOpen (mdlvSlice M N P W φ s) := by
    rw [hslice]
    exact hg.fderiv.continuousOn.isOpen_inter_preimage hOo mdlv_isOpen_posForm
  exact ⟨_, _, hopen, fun x hx => hx.1, fun x hx => hg x ⟨hx.1, hx.2.1⟩, fun x hx _ => hx.2.2, rfl⟩

/-- When a hypersurface of the smaller system contains, over a state, all common translations and drifts
near a given one, its conormal there belongs to the states of the given system. -/
theorem mdlv_slice_mem (P : Conf ι ν →ₗ[ℝ] Conf κ ν)
    (hlift : ∀ z ∈ LinearMap.range P, ∃ z', P z' = z ∧ ∀ ξ, M.massInner z' ξ = N.massInner z (P ξ))
    {φ : Conf κ ν × Conf κ ν → ℝ} {x : Conf ι ν × Conf ι ν} {s : mdlvPerp N P × mdlvPerp N P}
    (hφ : DifferentiableAt ℝ φ (mdlvL N P (x, s)))
    (hpos : ∃ z w : Conf κ ν, 0 < N.massInner z w ∧ ∀ ξ : Conf κ ν × Conf κ ν,
      fderiv ℝ φ (mdlvL N P (x, s)) ξ = N.massInner z ξ.1 + N.massInner w ξ.2)
    (hloc : ∀ᶠ t in 𝓝 s, φ (mdlvL N P (x, t)) = 0) :
    MdlvPos M (fderiv ℝ (fun x => φ (mdlvL N P (x, s))) x) := by
  obtain ⟨z, w, hzw, hd⟩ := hpos
  have hΛ : HasFDerivAt (mdlvL N P) (LinearMap.toContinuousLinearMap (mdlvL N P)) (x, s) :=
    (LinearMap.toContinuousLinearMap (mdlvL N P)).hasFDerivAt
  have hcomp := hφ.hasFDerivAt.comp (x, s) hΛ
  -- the derivative in the directions of the common translations and drifts
  have h1 : ∀ t, fderiv ℝ φ (mdlvL N P (x, s)) (mdlvL N P (0, t)) = 0 := by
    intro t
    have h2 := hcomp.comp s (hasFDerivAt_prodMk_right x s)
    have h3 : HasFDerivAt (fun t => φ (mdlvL N P (x, t)))
        (0 : (mdlvPerp N P × mdlvPerp N P) →L[ℝ] ℝ) s :=
      (hasFDerivAt_const (0 : ℝ) s).congr_of_eventuallyEq hloc
    exact congrArg (fun L => L t) (h2.unique h3)
  have hz : z ∈ LinearMap.range P := mdlv_mem_range P fun d hd' => by
    have h2 := h1 (⟨d, hd'⟩, 0)
    rw [hd, mdlvL_apply] at h2
    simpa [massInner] using h2
  have hw : w ∈ LinearMap.range P := mdlv_mem_range P fun d hd' => by
    have h2 := h1 (0, ⟨d, hd'⟩)
    rw [hd, mdlvL_apply] at h2
    simpa [massInner] using h2
  obtain ⟨z', -, hz'⟩ := hlift z hz
  obtain ⟨w', hw1, hw'⟩ := hlift w hw
  refine ⟨z', w', by rw [hz', hw1]; exact hzw, fun ξ => ?_⟩
  have h2 : HasFDerivAt (fun x => φ (mdlvL N P (x, s))) _ x :=
    HasFDerivAt.comp (g := φ ∘ mdlvL N P) x hcomp (hasFDerivAt_prodMk_left x s)
  rw [h2.fderiv]
  change fderiv ℝ φ (mdlvL N P (x, s)) (mdlvL N P (ξ, 0)) = _
  rw [hd, mdlvL_apply, hz', hw']
  simp

/-- Near a state the bad sets of a smaller system give small sets of states of the given system, near
hypersurfaces with a positive quadratic form. -/
theorem mdlv_pull_part (hcard : 1 ≤ Fintype.card ι) (hν : 1 ≤ ν) (P : Conf ι ν →ₗ[ℝ] Conf κ ν)
    (hnorm : ∀ u, ‖P u‖ ≤ ‖u‖)
    (hlift : ∀ z ∈ LinearMap.range P, ∃ z', P z' = z ∧ ∀ ξ, M.massInner z' ξ = N.massInner z (P ξ))
    {H : ℕ → Set (Conf κ ν × Conf κ ν)} (hH : ∀ i, N.IsPosHypersurface (H i)) :
    ∃ K : ℕ → Set (Conf ι ν × Conf ι ν), (∀ i, M.IsPosHypersurface (K i)) ∧
      ∀ (x₀ : Conf ι ν × Conf ι ν) (ρ : ℝ), 0 < ρ → (∀ x ∈ Metric.closedBall x₀ ρ, M.UStrict x.1) →
        ∀ Bad : ℝ → Set (Conf κ ν × Conf κ ν),
          (∀ ε y, ∀ a ∈ mdlvPerp N P, ∀ b ∈ mdlvPerp N P, (y.1 + a, y.2 + b) ∈ Bad ε ↔ y ∈ Bad ε) →
          SmallNear (Measure.addHaar : Measure (Conf κ ν × Conf κ ν))
            (Metric.ball (P x₀.1, P x₀.2) (2 * ρ)) Bad H →
          SmallNear (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) (Metric.ball x₀ ρ)
            (fun ε => {y | (P y.1, P y.2) ∈ Bad ε}) K := by
  choose W φ hWo hWs hφ hpos hHeq using hH
  let D : Type _ := mdlvPerp N P × mdlvPerp N P
  let sq : ℕ → D := TopologicalSpace.denseSeq D
  refine ⟨fun n => {x ∈ mdlvSlice M N P (W n.unpair.1) (φ n.unpair.1) (sq n.unpair.2) |
    φ n.unpair.1 (mdlvL N P (x, sq n.unpair.2)) = 0}, fun n => mdlv_slice_pos P (hWo _) (hφ _) _,
    fun x₀ ρ hρ hstr Bad hinv hsmall => ?_⟩
  have hfin : 2 ≤ Module.finrank ℝ (Conf ι ν × Conf ι ν) := by
    have h1 : Module.finrank ℝ (Conf ι ν) = Fintype.card ι * ν := by
      rw [Module.finrank_pi_fintype]
      simp
    rw [Module.finrank_prod, h1]
    have h2 := Nat.mul_le_mul hcard hν
    omega
  have hLc : Continuous (mdlvL N P) := (mdlvL N P).continuous_of_finiteDimensional
  have : SecondCountableTopology (mdlvPerp N P) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : BorelSpace (mdlvPerp N P) := Subtype.borelSpace _
  have : BorelSpace (mdlvPerp N P × mdlvPerp N P) := Prod.borelSpace
  have : BorelSpace ((Conf ι ν × Conf ι ν) × (mdlvPerp N P × mdlvPerp N P)) := Prod.borelSpace
  have : ProperSpace (mdlvPerp N P × mdlvPerp N P) := FiniteDimensional.proper_real _
  have : SecondCountableTopology (mdlvPerp N P × mdlvPerp N P) := secondCountable_of_proper
  have : SFinite (Measure.addHaar : Measure (mdlvPerp N P × mdlvPerp N P)) := inferInstance
  have : MeasurableAdd (mdlvPerp N P × mdlvPerp N P) := inferInstance
  have : ((Measure.addHaar : Measure (Conf ι ν × Conf ι ν)).prod
      (Measure.addHaar : Measure (mdlvPerp N P × mdlvPerp N P))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  -- the preimage in the product with the common translations and drifts
  have hpull := mdlv_small_pull (mdlvL N P) (mdlvL_surjective P)
    ((Measure.addHaar : Measure (Conf ι ν × Conf ι ν)).prod (Measure.addHaar : Measure D))
    Measure.addHaar (by rw [Module.finrank_prod]; omega)
    (B := Metric.ball x₀ ρ ×ˢ Metric.ball (0 : D) ρ)
    (Metric.isBounded_ball.prod Metric.isBounded_ball) Metric.isOpen_ball Metric.isBounded_ball
    (by
      rintro ⟨x, s⟩ ⟨hx, hs⟩
      rw [mem_ball_iff_norm] at hx ⊢
      rw [mem_ball_zero_iff] at hs
      have h1 : mdlvL N P (x, s) - (P x₀.1, P x₀.2) =
          (P (x - x₀).1, P (x - x₀).2) + ((s.1 : Conf κ ν), (s.2 : Conf κ ν)) := by
        rw [mdlvL_apply]
        refine Prod.ext ?_ ?_ <;> simp <;> abel
      have h2 : ‖(P (x - x₀).1, P (x - x₀).2)‖ ≤ ‖x - x₀‖ :=
        max_le ((hnorm _).trans (_root_.norm_fst_le _)) ((hnorm _).trans (_root_.norm_snd_le _))
      have h3 : ‖((s.1 : Conf κ ν), (s.2 : Conf κ ν))‖ ≤ ‖s‖ :=
        max_le (_root_.norm_fst_le s) (_root_.norm_snd_le s)
      rw [h1]
      refine (norm_add_le _ _).trans_lt ?_
      linarith) hsmall
  have hbad : (fun ε => mdlvL N P ⁻¹' Bad ε) =
      fun ε => {y : Conf ι ν × Conf ι ν | (P y.1, P y.2) ∈ Bad ε} ×ˢ (univ : Set D) := by
    funext ε
    ext ⟨x, s⟩
    have h1 := hinv ε (P x.1, P x.2) s.1 s.1.2 s.2 s.2.2
    exact ⟨fun h => ⟨h1.1 h, mem_univ _⟩, fun h => h1.2 h.1⟩
  rw [hbad] at hpull
  have hpre : ∀ i, mdlvL N P ⁻¹' H i =
      {p ∈ mdlvL N P ⁻¹' W i | φ i (mdlvL N P p) = 0} := fun i => by rw [hHeq i]; rfl
  refine mdlv_small_slice Measure.addHaar Measure.addHaar hfin
    Metric.isOpen_ball Metric.isBounded_ball ⟨0, Metric.mem_ball_self hρ⟩ (fun i => ?_) hpull
    fun g hg hgK i => ?_
  · rw [hpre]
    exact mdlv_sigmaCompact ((hWo i).preimage hLc)
      ((hφ i).continuousOn.comp hLc.continuousOn fun p hp => hp)
  · have hgs : M.UStrict g.1 := hstr g (Metric.closure_ball_subset_closedBall hg)
    have hsec : Continuous fun t : D => mdlvL N P (g, t) := hLc.comp (Continuous.prodMk_right g)
    have hUo : IsOpen {t : D | mdlvL N P (g, t) ∈ W i} := (hWo i).preimage hsec
    have hfan : AnalyticOnNhd ℝ (fun t : D => φ i (mdlvL N P (g, t)))
        {t : D | mdlvL N P (g, t) ∈ W i} := by
      intro t ht
      have h1 : AnalyticAt ℝ (mdlvL N P) (g, t) :=
        (LinearMap.toContinuousLinearMap (mdlvL N P)).analyticAt _
      have h2 : AnalyticAt ℝ (fun t : D => mdlvL N P (g, t)) t :=
        h1.comp (f := fun t : D => (g, t)) (analyticAt_const.prod analyticAt_id)
      exact AnalyticAt.comp (g := φ i) (f := fun t : D => mdlvL N P (g, t)) (hφ i _ ht) h2
    refine measure_mono_null (fun t ht => ?_)
      (analytic_zero_null (Measure.addHaar : Measure D) hUo hfan fun t ht => ?_)
    · have h1 := ht.2
      rw [hpre] at h1
      exact h1
    · intro hcon
      have h1 : ∀ᶠ t' in 𝓝 t, φ i (mdlvL N P (g, t')) = 0 := hcon.mono fun t' h2 => not_not.1 h2
      have h2 : {t' : D | (∀ᶠ t'' in 𝓝 t', φ i (mdlvL N P (g, t'')) = 0) ∧
          mdlvL N P (g, t') ∈ W i} ∈ 𝓝 t := h1.eventually_nhds.and (hUo.mem_nhds ht)
      obtain ⟨_, ⟨n, rfl⟩, h3, h4⟩ := (TopologicalSpace.denseRange_denseSeq D).inter_nhds_nonempty h2
      have h5 : φ i (mdlvL N P (g, sq n)) = 0 := h3.self_of_nhds
      refine hgK (Nat.pair i n) ?_
      simp only [Nat.unpair_pair]
      exact ⟨⟨hgs, h4, mdlv_slice_mem P hlift (hφ i _ h4).differentiableAt (hpos i _ h4 h5) h3⟩, h5⟩

end Pull

/-! ### The product of the leaves of the parts -/

section Assemble

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- Leaves in all parts give a leaf in the whole space. -/
theorem mdlv_assemble {Q : Type*} [Fintype Q] {κ : Q → Type*} [∀ a, Fintype (κ a)]
    [∀ a, LinearOrder (κ a)] (N : ∀ a, Model (κ a) ν) (P : ∀ a, Conf ι ν →ₗ[ℝ] Conf (κ a) ν)
    (F : ∀ a, Conf (κ a) ν → Submodule ℝ (Conf (κ a) ν))
    (h1 : ∀ u w, M.massInner u w = ∑ a, (N a).massInner (P a u) (P a w))
    (h2 : ∀ z : ∀ a, Conf (κ a) ν, (∀ a, z a ∈ LinearMap.range (P a)) → ∃ u, ∀ a, P a u = z a)
    (h3 : ∀ a, mdlvPerp (N a) (P a) ≤ (N a).commonSpace) (h4 : ∀ a u, ‖P a u‖ ≤ ‖u‖)
    (hF : ∀ a v, (N a).commonSpace ≤ F a v) {c C₀ : ℝ} {ca Ca Ta : Q → ℝ} (hc : ∀ a, c ≤ ca a)
    (hC : ∀ a, Ca a ≤ C₀) {T : ℝ} (hT0 : 0 < T) (hT : ∀ a, Ta a ≤ T) {y : Conf ι ν × Conf ι ν}
    {r : ℝ} (hreg : ∀ a, (P a y.1, P a y.2) ∈ (N a).regularTo T)
    (hleaf : ∀ a, PartLeaf (N a) (F a) (ca a) (Ca a) (Ta a) (P a y.1, P a y.2) r) :
    ∃ V : Conf ι ν → Conf ι ν, ContDiffOn ℝ 2 V (Metric.ball y.1 r) ∧ V y.1 = y.2 ∧
      ∀ u ∈ Metric.ball y.1 r, (∀ a, (P a u, P a (V u)) ∈ (N a).regularTo T ∧
        P a u + (twoPoint (N a) T (P a u, P a (V u))).2 =
          P a y.1 + (twoPoint (N a) T (P a y.1, P a y.2)).2) ∧
        ∃ A : Conf ι ν →ₗ[ℝ] Conf ι ν, (∀ w, fderiv ℝ V u w = -A w) ∧
          ∀ L : Submodule ℝ (Conf ι ν), (∀ w, w ∈ L ↔ ∀ a, P a w ∈ F a (P a (V u))) →
            M.SlopeLike L A T⁻¹ c C₀ := by
  classical
  -- the parts determine a vector
  have hinj : ∀ u, (∀ a, P a u = 0) → u = 0 := fun u hu => by
    refine (mInner_self_eq_zero (M := M)).1 ?_
    rw [h1]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [hu a]
    simp [massInner]
  have hext : ∀ u w, (∀ a, P a u = P a w) → u = w := fun u w h =>
    sub_eq_zero.1 (hinj _ fun a => by rw [map_sub, h a, sub_self])
  obtain ⟨R, hR⟩ := (LinearMap.pi P).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun u hu => hinj u fun a => congrFun hu a)
  have hR' : ∀ u, R (fun a => P a u) = u := fun u => LinearMap.congr_fun hR u
  have hRP : ∀ z : ∀ a, Conf (κ a) ν, (∀ a, z a ∈ LinearMap.range (P a)) → ∀ a, P a (R z) = z a := by
    intro z hz a
    obtain ⟨u, hu⟩ := h2 z hz
    have h5 : z = fun a => P a u := funext fun a => (hu a).symm
    rw [h5, hR']
  choose V hV hV0 hV1 using fun a => hleaf a T (hT a) (hreg a)
  have hmem : ∀ a, ∀ u ∈ Metric.ball y.1 r, P a u ∈ Metric.ball (P a y.1) r := by
    intro a u hu
    rw [mem_ball_iff_norm] at hu ⊢
    rw [← map_sub]
    exact (h4 a _).trans_lt hu
  -- the values of the parts of the leaf belong to the ranges
  have hrange : ∀ u ∈ Metric.ball y.1 r, ∀ a, V a (P a u) ∈ LinearMap.range (P a) := by
    intro u hu a
    refine mdlv_mem_range (N := N a) (P a) fun d hd => ?_
    obtain ⟨h5, h6, -⟩ := hV1 a _ (hmem a u hu)
    have hdu : ∀ w, (N a).massInner d (P a w) = 0 := hd
    have h7 := mdlv_twoPoint_momentum (h3 a hd) h5
    have h8 := mdlv_twoPoint_momentum (h3 a hd) (hreg a)
    simp only [hdu, mul_zero] at h8
    rw [h6] at h7
    simp only [mInner_sub_right, mInner_add_right, hdu, h8, add_zero, sub_zero] at h7
    rw [mInner_comm]
    rcases mul_eq_zero.1 h7.symm with h9 | h9
    · exact absurd h9 hT0.ne'
    · exact h9
  set Vt : Conf ι ν → Conf ι ν := fun u => R fun a => V a (P a u) with hVt
  have hPV : ∀ u ∈ Metric.ball y.1 r, ∀ a, P a (Vt u) = V a (P a u) := fun u hu =>
    hRP _ (hrange u hu)
  have hPc : ∀ a, ContDiff ℝ 2 (P a) := fun a =>
    (LinearMap.toContinuousLinearMap (P a)).contDiff
  have hcd : ContDiffOn ℝ 2 Vt (Metric.ball y.1 r) :=
    (LinearMap.toContinuousLinearMap R).contDiff.comp_contDiffOn
      (contDiffOn_pi.2 fun a => (hV a).comp (hPc a).contDiffOn (hmem a))
  refine ⟨Vt, hcd, ?_, fun u hu => ⟨fun a => ?_, ?_⟩⟩
  · rw [hVt]
    simp only [hV0]
    exact hR' _
  · obtain ⟨h5, h6, -⟩ := hV1 a _ (hmem a u hu)
    rw [hPV u hu a]
    refine ⟨h5, ?_⟩
    rw [h6]
    simp only
    abel
  -- the slope of the leaf
  choose A hA hS using fun a => (hV1 a _ (hmem a u hu)).2.2
  have hnhds : Metric.ball y.1 r ∈ 𝓝 u := Metric.isOpen_ball.mem_nhds hu
  have hdiff : HasFDerivAt Vt (fderiv ℝ Vt u) u :=
    ((hcd.contDiffAt hnhds).differentiableAt (by norm_num)).hasFDerivAt
  let B : Conf ι ν →ₗ[ℝ] Conf ι ν := -(fderiv ℝ Vt u : Conf ι ν →ₗ[ℝ] Conf ι ν)
  have hB : ∀ w, fderiv ℝ Vt u w = -B w := fun w => by simp [B]
  have hPB : ∀ a w, P a (B w) = A a (P a w) := by
    intro a w
    have h5 : HasFDerivAt (P a) (LinearMap.toContinuousLinearMap (P a)) (Vt u) :=
      (LinearMap.toContinuousLinearMap (P a)).hasFDerivAt
    have h6 : HasFDerivAt (P a) (LinearMap.toContinuousLinearMap (P a)) u :=
      (LinearMap.toContinuousLinearMap (P a)).hasFDerivAt
    have h7 := h5.comp u hdiff
    have h8 : HasFDerivAt (V a) (fderiv ℝ (V a) (P a u)) (P a u) :=
      (((hV a).contDiffAt (Metric.isOpen_ball.mem_nhds (hmem a u hu))).differentiableAt
        (by norm_num)).hasFDerivAt
    have h9 := h8.comp u h6
    have h10 : (P a ∘ Vt) =ᶠ[𝓝 u] (V a ∘ P a) := by
      filter_upwards [hnhds] with u' hu'
      exact hPV u' hu' a
    have h11 := congrArg (fun L => L w) (h7.unique (h9.congr_of_eventuallyEq h10))
    have h12 : P a (fderiv ℝ Vt u w) = fderiv ℝ (V a) (P a u) (P a w) := h11
    rw [hB, map_neg, hA a, neg_inj] at h12
    exact h12
  refine ⟨B, hB, fun L hL => ⟨fun p w => ?_, fun p hp => ?_, fun p hp => ?_⟩⟩
  · rw [h1, h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hPB, hPB]
    exact (hS a).1 _ _
  · refine hext _ _ fun a => ?_
    rw [hPB, map_smul]
    refine (hS a).2.1 _ ?_
    rw [← hPV u hu a]
    exact (hL p).1 hp a
  · -- the parts of a vector orthogonal to the flat space are orthogonal to the flat spaces
    have horth : ∀ a, ∀ m' ∈ F a (P a (Vt u)), (N a).massInner (P a p) m' = 0 := by
      intro a m' hm'
      obtain ⟨w', hw'⟩ := mdlv_perp_decomp (N := N a) (P a) m'
      have h5 : P a w' ∈ F a (P a (Vt u)) := by
        have h6 := sub_mem hm' (hF a (P a (Vt u)) (h3 a hw'))
        rwa [sub_sub_cancel] at h6
      obtain ⟨w, hw⟩ := h2 (fun b => if h : b = a then h ▸ P a w' else 0) fun b => by
        by_cases h : b = a
        · subst h; simp
        · simp [h]
      have hwa : P a w = P a w' := by rw [hw a]; simp
      have hwb : ∀ b, b ≠ a → P b w = 0 := fun b hb => by rw [hw b]; simp [hb]
      have h7 : w ∈ L := (hL w).2 fun b => by
        by_cases h : b = a
        · subst h; rw [hwa]; exact h5
        · rw [hwb b h]; exact zero_mem _
      have h8 := hp w h7
      rw [h1, Finset.sum_eq_single a (fun b _ hb => by rw [hwb b hb]; simp [massInner])
        (fun h => absurd (Finset.mem_univ a) h), hwa] at h8
      have h9 : (N a).massInner (P a p) (m' - P a w') = 0 := by
        rw [mInner_comm]; exact hw' p
      rw [mInner_sub_right, h8, sub_zero] at h9
      exact h9
    have h5 : ∀ a, ca a * (N a).massInner (P a p) (P a p) ≤
        (N a).massInner (A a (P a p)) (P a p) ∧ (N a).massInner (A a (P a p)) (P a p) ≤
          Ca a * (N a).massInner (P a p) (P a p) := fun a =>
      (hS a).2.2 _ fun m' hm' => horth a m' (by rw [hPV u hu a]; exact hm')
    rw [h1 p p, h1 (B p) p, Finset.mul_sum, Finset.mul_sum]
    refine ⟨Finset.sum_le_sum fun a _ => ?_, Finset.sum_le_sum fun a _ => ?_⟩
    · rw [hPB]
      exact (mul_le_mul_of_nonneg_right (hc a) (mInner_self_nonneg _)).trans (h5 a).1
    · rw [hPB]
      exact (h5 a).2.trans (mul_le_mul_of_nonneg_right (hC a) (mInner_self_nonneg _))

end Assemble

/-! ### The family of the smaller systems of a type -/

section Family

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- The parts: the clusters that are not antipodal pairs, and two halves for each antipodal pair. -/
abbrev MdlvIdx (m : TailMode M) : Type _ := ↥(m.parts \ m.anti) ⊕ (↥m.anti × ℤˣ)

/-- The balls of a part. -/
@[expose] def mdlvSet (m : TailMode M) : MdlvIdx m → Finset ι
  | .inl V => V.1
  | .inr p => p.1.1

/-- The system of a part. -/
@[expose] def mdlvSys (m : TailMode M) : (a : MdlvIdx m) → Model (mdlvSet m a) ν
  | .inl V => m.small V.1
  | .inr p => m.torus p.1.1

/-- The part of a vector. -/
@[expose] noncomputable def mdlvMap (m : TailMode M) :
    (a : MdlvIdx m) → Conf ι ν →ₗ[ℝ] Conf (mdlvSet m a) ν
  | .inl V => m.proj V.1
  | .inr p => m.half p.1.1 (m.nonempty _ (m.anti_sub p.1.2)) p.2

/-- The flat vectors of a part. -/
@[expose] noncomputable def mdlvFlat (m : TailMode M) :
    (a : MdlvIdx m) → Conf (mdlvSet m a) ν → Submodule ℝ (Conf (mdlvSet m a) ν)
  | .inl V => fun v => if 2 ≤ V.1.card then (m.small V.1).flatSpace v else ⊤
  | .inr p => fun v => (m.torus p.1.1).flatSpace v

theorem mdlv_family_sum (m : TailMode M) (u w : Conf ι ν) :
    M.massInner u w = ∑ a, (mdlvSys m a).massInner (mdlvMap m a u) (mdlvMap m a w) := by
  rw [(mode_splitting m fun V hV => m.nonempty V (m.anti_sub hV)).1 u w, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  congr 1
  exact (Finset.sum_coe_sort (m.parts \ m.anti)
    fun V => (m.small V).massInner (m.proj V u) (m.proj V w)).symm

theorem mdlv_family_range (m : TailMode M) (z : ∀ a : MdlvIdx m, Conf (mdlvSet m a) ν)
    (hz : ∀ a, z a ∈ LinearMap.range (mdlvMap m a)) : ∃ u, ∀ a, mdlvMap m a u = z a := by
  classical
  let z₁ : ∀ V : Finset ι, V ∈ m.parts \ m.anti → Conf V ν := fun V h => z (.inl ⟨V, h⟩)
  let z₂ : ∀ V : Finset ι, V ∈ m.anti → ℤˣ → Conf V ν := fun V h b => z (.inr (⟨V, h⟩, b))
  obtain ⟨u, h1, h2⟩ := (mode_splitting m fun V hV => m.nonempty V (m.anti_sub hV)).2
    (fun V => if h : V ∈ m.parts \ m.anti then z₁ V h else 0)
    (fun V b => if h : V ∈ m.anti then z₂ V h b else 0) (fun V hV hne b => by
      have h3 : z₂ V hV b ∈ LinearMap.range (m.half V hne b) := hz (.inr (⟨V, hV⟩, b))
      rwa [dite_eq_left hV])
  refine ⟨u, ?_⟩
  rintro (⟨V, hV⟩ | ⟨⟨V, hV⟩, b⟩)
  · exact (h1 V (Finset.mem_sdiff.1 hV).1 (Finset.mem_sdiff.1 hV).2).trans (dite_eq_left hV)
  · exact (h2 V hV (m.nonempty _ (m.anti_sub hV)) b).trans (dite_eq_left hV)

/-- A vector of one part is the part of a vector that vanishes in all other parts. -/
theorem mdlv_family_lift (m : TailMode M) (a : MdlvIdx m) :
    ∀ z ∈ LinearMap.range (mdlvMap m a), ∃ z', mdlvMap m a z' = z ∧
      ∀ ξ, M.massInner z' ξ = (mdlvSys m a).massInner z (mdlvMap m a ξ) := by
  classical
  intro z hz
  obtain ⟨u, hu⟩ := mdlv_family_range m (fun b => if h : b = a then h ▸ z else 0) fun b => by
    by_cases h : b = a
    · subst h; simpa using hz
    · simp [h]
  have h1 : mdlvMap m a u = z := by rw [hu a]; simp
  refine ⟨u, h1, fun ξ => ?_⟩
  rw [mdlv_family_sum, Finset.sum_eq_single a (fun b _ hb => ?_)
    (fun h => absurd (Finset.mem_univ a) h), h1]
  have h2 : mdlvMap m b u = 0 := by rw [hu b]; simp [hb]
  rw [h2]
  simp [massInner]

theorem mdlv_family_perp (m : TailMode M) (a : MdlvIdx m) :
    mdlvPerp (mdlvSys m a) (mdlvMap m a) ≤ (mdlvSys m a).commonSpace := by
  classical
  have hsurj : ∀ V ∈ m.parts, V ∉ m.anti → ∀ d : Conf V ν, ∃ u, m.proj V u = d := by
    intro V hV hV' d
    obtain ⟨u, hu, -⟩ := (mode_splitting m fun V hV => m.nonempty V (m.anti_sub hV)).2
      (fun V' => if h : V' = V then h ▸ d else 0) (fun _ _ => 0) (fun _ _ _ _ => zero_mem _)
    exact ⟨u, by rw [hu V hV hV']; simp⟩
  have hzero : ∀ V ∈ m.parts, V ∉ m.anti → ∀ d : Conf V ν,
      (∀ u, (m.small V).massInner d (m.proj V u) = 0) → d ∈ (m.small V).commonSpace := by
    intro V hV hV' d hd
    obtain ⟨u, hu⟩ := hsurj V hV hV' d
    have h3 := hd u
    rw [hu] at h3
    rw [mInner_self_eq_zero.1 h3]
    exact zero_mem _
  intro d hd
  rcases a with ⟨V, hV⟩ | ⟨⟨V, hV⟩, b⟩
  · exact hzero V (Finset.mem_sdiff.1 hV).1 (Finset.mem_sdiff.1 hV).2 d hd
  · exact mdlv_perp_half m hV _ b hd

theorem mdlv_family_norm (m : TailMode M) (a : MdlvIdx m) (u : Conf ι ν) :
    ‖mdlvMap m a u‖ ≤ ‖u‖ := by
  rcases a with V | p
  · exact mdlv_norm_proj m V.1 u
  · exact mdlv_norm_half m p.1.1 _ p.2 u

theorem mdlv_family_common (m : TailMode M) (a : MdlvIdx m) (v : Conf (mdlvSet m a) ν) :
    (mdlvSys m a).commonSpace ≤ mdlvFlat m a v := by
  rcases a with V | p
  · change _ ≤ if 2 ≤ V.1.card then (m.small V.1).flatSpace v else ⊤
    split_ifs
    · exact le_sup_right
    · exact le_top
  · exact le_sup_right

theorem mdlv_family_shift (m : TailMode M) (a : MdlvIdx m) (v : Conf (mdlvSet m a) ν) :
    ∀ b ∈ (mdlvSys m a).commonSpace, mdlvFlat m a (v + b) = mdlvFlat m a v := by
  intro b hb
  rcases a with V | p
  · have h1 : ∀ v b : Conf V.1 ν, b ∈ (m.small V.1).commonSpace →
        (if 2 ≤ V.1.card then (m.small V.1).flatSpace (v + b) else ⊤) =
          if 2 ≤ V.1.card then (m.small V.1).flatSpace v else ⊤ := fun v b hb => by
      rw [mdlv_flatSpace_common hb]
    exact h1 v b hb
  · exact mdlv_flatSpace_common hb v

theorem mdlv_mem_flat (m : TailMode M) (v w : Conf ι ν) :
    w ∈ m.flat v ↔ ∀ a, mdlvMap m a w ∈ mdlvFlat m a (mdlvMap m a v) := by
  simp only [TailMode.flat, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap]
  constructor
  · rintro ⟨h1, h2⟩ (⟨V, hV⟩ | ⟨⟨V, hV⟩, b⟩)
    · change m.proj V w ∈ if 2 ≤ V.card then (m.small V).flatSpace (m.proj V v) else ⊤
      split_ifs with h
      · exact h1 V (Finset.mem_sdiff.1 hV).1 ⟨h, (Finset.mem_sdiff.1 hV).2⟩
      · exact Submodule.mem_top
    · exact h2 V hV _ b
  · intro h
    refine ⟨fun V hV h1 => ?_, fun V hV _ b => h (.inr (⟨V, hV⟩, b))⟩
    have h2 : m.proj V w ∈ if 2 ≤ V.card then (m.small V).flatSpace (m.proj V v) else ⊤ :=
      h (.inl ⟨V, Finset.mem_sdiff.2 ⟨hV, h1.2⟩⟩)
    rwa [ite_eq_left h1.1] at h2

theorem mdlv_empty_pos {κ : Type*} [Fintype κ] [LinearOrder κ] (N : Model κ ν) :
    N.IsPosHypersurface ∅ :=
  ⟨∅, fun _ => 0, isOpen_empty, fun _ h => absurd h (notMem_empty _),
    fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _), by simp⟩

/-- The leaves in all parts. -/
theorem mdlv_family_leaves (hν : 2 ≤ ν) (hin : SemialgebraicGraphs) (hs : M.SmallerSettled)
    {m : TailMode M} (hm : m.Proper) {x₀ : Conf ι ν × Conf ι ν} (hx : M.UStrict x₀.1)
    (hw : m.HasWindows x₀) (a : MdlvIdx m) :
    ∃ c > (0 : ℝ), ∃ C₀ T₀ : ℝ, ∃ H : ℕ → Set (Conf (mdlvSet m a) ν × Conf (mdlvSet m a) ν),
      (∀ i, (mdlvSys m a).IsPosHypersurface (H i)) ∧ ∃ ρ₀ > (0 : ℝ), ∀ ρ ∈ Ioc 0 ρ₀, ∀ K > (0 : ℝ),
        SmallNear (Measure.addHaar : Measure (Conf (mdlvSet m a) ν × Conf (mdlvSet m a) ν))
          (Metric.ball (mdlvMap m a x₀.1, mdlvMap m a x₀.2) ρ)
          (fun ε => {y | ¬ PartLeaf (mdlvSys m a) (mdlvFlat m a) c C₀ T₀ y (K * ε)}) H := by
  rcases a with ⟨V, hV⟩ | ⟨⟨V, hV⟩, b⟩
  · obtain ⟨hV1, hV2⟩ := Finset.mem_sdiff.1 hV
    by_cases h : 2 ≤ V.card
    · obtain ⟨c, hc, C₀, T₀, -, H, hH, ρ₀, hρ₀, hsmall⟩ := leaves_small (M := m.small V) hν
        (by rw [Fintype.card_coe]; exact h) hin (mdlv_settled_small hs hm hV1 h hV2)
        (x₀ := (m.proj V x₀.1, m.proj V x₀.2)) (mdlv_strict_proj m V hx) (hw.1 V hV1 h hV2)
      have hflat : mdlvFlat m (.inl ⟨V, hV⟩) = (m.small V).flatSpace := by
        funext v
        exact ite_eq_left h
      refine ⟨c, hc, C₀, T₀, H, hH, ρ₀, hρ₀, ?_⟩
      rw [hflat]
      exact hsmall
    · have hflat : mdlvFlat m (.inl ⟨V, hV⟩) = fun _ => ⊤ := by
        funext v
        exact ite_eq_right h
      refine ⟨1, one_pos, 1, 1, fun _ => ∅, fun _ => mdlv_empty_pos _, 1, one_pos,
        fun ρ _ K _ => ?_⟩
      have hempty : ∀ ε : ℝ, {y | ¬ PartLeaf (mdlvSys m (.inl ⟨V, hV⟩))
          (mdlvFlat m (.inl ⟨V, hV⟩)) 1 1 1 y (K * ε)} = ∅ := by
        intro ε
        refine eq_empty_of_forall_notMem fun y hy => hy ?_
        rw [hflat]
        refine mdlv_single_leaf ?_ _ _ _ _
        change Fintype.card V ≤ 1
        rw [Fintype.card_coe]
        omega
      simp only [hempty]
      exact ⟨⟨0, by simp⟩, fun F _ _ _ δ _ => ⟨0, by simp⟩⟩
  · obtain ⟨c, hc, C₀, T₀, -, H, hH, ρ₀, hρ₀, hsmall⟩ := leaves_small (M := m.torus V) hν
      (by rw [Fintype.card_coe]; exact (m.anti_pair V hV).1.ge) hin (mdlv_settled_torus hν hs hV)
      (x₀ := (m.half V (m.nonempty _ (m.anti_sub hV)) b x₀.1,
        m.half V (m.nonempty _ (m.anti_sub hV)) b x₀.2))
      (mdlv_strict_half m hV _ b hx) (hw.2 V hV _ b)
    exact ⟨c, hc, C₀, T₀, H, hH, ρ₀, hρ₀, hsmall⟩

end Family

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- Near a state with windows the products of the leaves of the smaller systems are leaves that avoid the
closed set of the tails of the type, outside sets of small volume. -/
theorem mode_leaves (hν : 2 ≤ ν) (hin : SemialgebraicGraphs) (hs : M.SmallerSettled)
    {m : TailMode M} (hm : m.Proper) {x₀ : Conf ι ν × Conf ι ν} (hx : M.UStrict x₀.1)
    (hw : m.HasWindows x₀) :
    ∃ c > (0 : ℝ), ∃ C₀ : ℝ, ∃ H : ℕ → Set (Conf ι ν × Conf ι ν),
      (∀ i, M.IsPosHypersurface (H i)) ∧ ∃ ρ₀ > (0 : ℝ), ∀ ρ ∈ Ioc 0 ρ₀, ∀ K > (0 : ℝ),
        SmallNear (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) (Metric.ball x₀ ρ)
          (fun ε => {y | ¬ M.LeafAt (M.tailClosure m.symbols) (fun x => m.flat x.2) c C₀ y (K * ε)})
          H := by
  classical
  have hcard : 1 ≤ Fintype.card ι := by
    obtain ⟨V, -, h1⟩ := hm.1
    exact (one_le_two.trans h1).trans (Finset.card_le_univ V)
  choose ca hca Ca Ta H hH ρa hρa hsmall using mdlv_family_leaves hν hin hs hm hx hw
  choose Ka hKa hpull using fun a => mdlv_pull_part (M := M) (N := mdlvSys m a) hcard (by omega)
    (mdlvMap m a) (mdlv_family_norm m a) (mdlv_family_lift m a) (hH a)
  -- uniform constants
  obtain ⟨c, hc0, hc⟩ : ∃ c > (0 : ℝ), ∀ a, c ≤ ca a := by
    have h1 : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ a, c ≤ ca a := eventually_all.2 fun a => by
      filter_upwards [Ioc_mem_nhdsGT (hca a)] with c h2 using h2.2
    obtain ⟨c, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨c, h3, h2⟩
  obtain ⟨C₀, hC⟩ : ∃ C₀ : ℝ, ∀ a, Ca a ≤ C₀ :=
    (eventually_all.2 fun a => eventually_ge_atTop (Ca a)).exists
  obtain ⟨T₀, hT1, hTa⟩ : ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ a, Ta a ≤ T₀ :=
    ((eventually_ge_atTop 1).and (eventually_all.2 fun a => eventually_ge_atTop (Ta a))).exists
  obtain ⟨r, hr, hstrict⟩ : ∃ r > (0 : ℝ), ∀ x ∈ Metric.closedBall x₀ r, M.UStrict x.1 := by
    have h1 : {x : Conf ι ν × Conf ι ν | M.UStrict x.1} ∈ 𝓝 x₀ :=
      (Comp.comp_isOpen_strict.preimage continuous_fst).mem_nhds hx
    exact Metric.nhds_basis_closedBall.mem_iff.1 h1
  obtain ⟨ρ₀, hρ₀, hρr, hρ'⟩ : ∃ ρ₀ > (0 : ℝ), 2 * ρ₀ ≤ r ∧ ∀ a, 2 * ρ₀ ≤ ρa a := by
    have h1 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ a, 2 * ρ ≤ ρa a := eventually_all.2 fun a => by
      filter_upwards [Ioc_mem_nhdsGT (half_pos (hρa a))] with c h2
      linarith [h2.2]
    have h2 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 2 * ρ ≤ r := by
      filter_upwards [Ioc_mem_nhdsGT (half_pos hr)] with c h2
      linarith [h2.2]
    obtain ⟨ρ, h3, h4, h5⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
    exact ⟨ρ, h5, h4, h3⟩
  -- one sequence of hypersurfaces
  obtain ⟨g, hg⟩ := exists_surjective_nat (Option (MdlvIdx m × ℕ))
  let Hs : ℕ → Set (Conf ι ν × Conf ι ν) := fun n => (g n).elim ∅ fun p => Ka p.1 p.2
  have hHs : ∀ n, M.IsPosHypersurface (Hs n) := by
    intro n
    change M.IsPosHypersurface ((g n).elim ∅ fun p => Ka p.1 p.2)
    rcases g n with _ | p
    · exact mdlv_empty_pos M
    · exact hKa p.1 p.2
  have hcov : ∀ a i, Ka a i ⊆ ⋃ n, Hs n := by
    intro a i x hx'
    obtain ⟨n, hn⟩ := hg (some (a, i))
    refine mem_iUnion.2 ⟨n, ?_⟩
    change x ∈ (g n).elim ∅ fun p => Ka p.1 p.2
    rw [hn]
    exact hx'
  refine ⟨c, hc0, C₀, Hs, hHs, ρ₀, hρ₀, fun ρ hρ K hK => ?_⟩
  have hρ2 : 2 * ρ ≤ r := by linarith [hρ.2]
  have hunion := mdlv_small_union hcov fun a => hpull a x₀ ρ hρ.1
    (fun x hx' => hstrict x (Metric.closedBall_subset_closedBall (by linarith [hρ.1]) hx'))
    (fun ε => {y | ¬ PartLeaf (mdlvSys m a) (mdlvFlat m a) (ca a) (Ca a) (Ta a) y (K * ε)})
    (fun ε y d hd e he => by
      have hd' := mdlv_family_perp m a hd
      have he' := mdlv_family_perp m a he
      refine not_congr ⟨fun h => ?_, fun h =>
        mdlv_partLeaf_common (mdlv_family_shift m a) hd' he' h⟩
      have h1 := mdlv_partLeaf_common (mdlv_family_shift m a) (neg_mem hd') (neg_mem he') h
      simpa only [add_neg_cancel_right] using h1)
    (hsmall a (2 * ρ) ⟨by linarith [hρ.1], by linarith [hρ.2, hρ' a]⟩ K hK)
  refine mdlv_small_mono hunion subset_rfl (fun i => subset_iUnion Hs i) ?_
  filter_upwards [Ioc_mem_nhdsGT (div_pos hρ.1 hK)] with ε hε
  have hKε : K * ε ≤ ρ := by
    have h1 := (le_div_iff₀ hK).1 hε.2
    linarith
  refine ⟨{y | M.UStrict y.1 ∧ ¬ m.Violates T₀ y}, ?_, ?_⟩
  · have h1 := violates_ae hν hs hm T₀
    rw [ae_iff] at h1
    simpa only [Classical.not_imp] using h1
  · rintro y ⟨hy, hbad⟩
    by_contra hcon
    rw [mem_union, not_or] at hcon
    obtain ⟨hcon1, hcon2⟩ := hcon
    have hleaf : ∀ a, PartLeaf (mdlvSys m a) (mdlvFlat m a) (ca a) (Ca a) (Ta a)
        (mdlvMap m a y.1, mdlvMap m a y.2) (K * ε) := fun a => by
      by_contra h1
      exact hcon1 (mem_iUnion.2 ⟨a, h1⟩)
    have hy' : dist y x₀ < ρ := hy
    have hviol : m.Violates T₀ y := by
      by_contra h1
      refine hcon2 ⟨hstrict y ?_, h1⟩
      rw [Metric.mem_closedBall]
      linarith [hρ.1]
    obtain ⟨T, hT, hreg, Q, hQ, cc, hcc⟩ := hviol
    have hT0 : 0 < T := by linarith
    have hregs : ∀ a, (mdlvMap m a y.1, mdlvMap m a y.2) ∈ (mdlvSys m a).regularTo T := by
      rintro (⟨V, hV⟩ | ⟨⟨V, hV⟩, b⟩)
      · exact hreg.1 V (Finset.mem_sdiff.1 hV).1 (Finset.mem_sdiff.1 hV).2
      · exact hreg.2 V hV _ b
    obtain ⟨V, hV1, hV2, hV3⟩ := mdlv_assemble (mdlvSys m) (mdlvMap m) (mdlvFlat m)
      (mdlv_family_sum m) (mdlv_family_range m) (mdlv_family_perp m) (mdlv_family_norm m)
      (mdlv_family_common m) hc hC hT0 (fun a => (hTa a).trans hT) hregs hleaf
    refine hbad ⟨V, hV1, hV2, fun u hu => ?_⟩
    obtain ⟨h5, A, hA, hS⟩ := hV3 u hu
    have hu' : M.UStrict u := by
      refine hstrict (u, y.2) ?_
      rw [Metric.mem_closedBall, Prod.dist_eq]
      have h6 : dist u y.1 < K * ε := hu
      have h7 : dist y.1 x₀.1 ≤ dist y x₀ := le_max_left _ _
      have h8 : dist y.2 x₀.2 ≤ dist y x₀ := le_max_right _ _
      have h9 := dist_triangle u y.1 x₀.1
      exact max_le (by simp only; linarith) (by simp only; linarith [hρ.1])
    refine ⟨violates_notMem (m := m) (T₀ := T₀) (by linarith) (x := (u, V u)) hu'
      ⟨T, hT, ⟨fun W hW ha => ?_, fun W hW hne b => ?_⟩, Q, ⟨fun W hW ha => ?_, fun W hW hne b => ?_⟩,
        cc, hcc⟩, A, T⁻¹, inv_pos.2 hT0, inv_le_one_of_one_le₀ (hT1.trans hT), hA,
      hS _ (mdlv_mem_flat m (V u))⟩
    · exact (h5 (.inl ⟨W, Finset.mem_sdiff.2 ⟨hW, ha⟩⟩)).1
    · exact (h5 (.inr (⟨W, hW⟩, b))).1
    · exact (hQ.1 W hW ha).trans (h5 (.inl ⟨W, Finset.mem_sdiff.2 ⟨hW, ha⟩⟩)).2.symm
    · exact (hQ.2 W hW hne b).trans (h5 (.inr (⟨W, hW⟩, b))).2.symm

end Mdlv

alias mode_leaves := Mdlv.mode_leaves

end Model

end HardBallsBox
