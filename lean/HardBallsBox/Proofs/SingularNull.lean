-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.WallBase
public import HardBallsBox.Proofs.GoodSingular
public import HardBallsBox.Proofs.BadIncoming
public import HardBallsBox.Proofs.PhaseNull
public import HardBallsBox.Proofs.Components
public import HardBallsBox.Proofs.PhysicalChart
public import HardBallsBox.Proofs.Conormal
public import HardBallsBox.Proofs.Trajectory

/-!
# Almost every state that runs into a singularity is locally ergodic

A state `x` that runs into a singularity after the hits of a given list of contacts is a function of
its incoming singular state, normalized to energy `1/2`, of the speed and of the length of the first
free flight: one goes back from the singularity, reflecting in the contacts of the list in the
opposite order. This function is differentiable at all parameters that occur, since the hits are
transverse. The state `x` is locally ergodic when the normalized incoming singular state is good. The
bad ones form a null set in the dimension `dim Conf + dim 𝒵 - 3`; two real parameters raise the
dimension by two, differentiable maps preserve null sets, and there are countably many lists.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal ContDiff

namespace Model

namespace Ssnu

/-! ### Null sets of Hausdorff measures -/

section Hausdorff

/-- The image of a null set under a map that is differentiable at each of its points is null for the
Hausdorff measure of the same dimension. -/
theorem ssnu_image_null {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] {f : E → F} {A : Set E}
    (hf : ∀ x ∈ A, DifferentiableAt ℝ f x) {d : ℝ} (hd : 0 ≤ d) (hA : μH[d] A = 0) :
    μH[d] (f '' A) = 0 := by
  -- on the part with the constant `n` the map is locally Lipschitz
  let P : ℕ → Set E := fun n =>
    {x ∈ A | ∀ y, dist y x < 1 / ((n : ℝ) + 1) → dist (f y) (f x) ≤ n * dist y x}
  have hcov : f '' A ⊆ ⋃ n : ℕ, ⋃ k : ℕ,
      f '' (P n ∩ Metric.ball (TopologicalSpace.denseSeq E k) (1 / (2 * ((n : ℝ) + 1)))) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨C, hC⟩ := (hf x hx).isBigO_sub.bound
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hC
    obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hρ
    obtain ⟨n₂, hn₂⟩ := exists_nat_ge C
    set n := max n₁ n₂
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((n₁ : ℝ) + 1) := by
      have : (n₁ : ℝ) ≤ n := by exact_mod_cast le_max_left _ _
      gcongr
    have h2 : C ≤ n := hn₂.trans (by exact_mod_cast le_max_right _ _)
    have hP : x ∈ P n := by
      refine ⟨hx, fun y hy => ?_⟩
      have h3 := hball (hy.trans (h1.trans_lt hn₁))
      rw [dist_eq_norm, dist_eq_norm]
      exact h3.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq E).exists_dist_lt x
      (show 0 < 1 / (2 * ((n : ℝ) + 1)) by positivity)
    exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨k, ⟨x, ⟨hP, hk⟩, rfl⟩⟩⟩
  refine measure_mono_null hcov (measure_iUnion_null fun n => measure_iUnion_null fun k => ?_)
  have hL : LipschitzOnWith (n : ℝ≥0) f
      (P n ∩ Metric.ball (TopologicalSpace.denseSeq E k) (1 / (2 * ((n : ℝ) + 1)))) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have h1 := Metric.mem_ball.1 hx.2
    have h2 := Metric.mem_ball.1 hy.2
    have h3 : 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) := by
      field_simp; norm_num
    have h4 : dist x y < 1 / ((n : ℝ) + 1) := by
      have := dist_triangle_right x y (TopologicalSpace.denseSeq E k)
      linarith
    simpa using hy.1.2 x h4
  have h0 : μH[d] (P n ∩ Metric.ball (TopologicalSpace.denseSeq E k) (1 / (2 * ((n : ℝ) + 1)))) = 0 :=
    measure_mono_null (inter_subset_left.trans (sep_subset _ _)) hA
  refine nonpos_iff_eq_zero.1 ((hL.hausdorffMeasure_image_le hd).trans ?_)
  rw [h0, mul_zero]

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- The numerical data of a covering of a null set, with positive sizes. -/
theorem ssnu_exists_cover {N : Set X} {d : ℝ} (hd : 0 < d) (hN : μH[d] N = 0) {r ε : ℝ≥0∞}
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

theorem ssnu_ediam_prod {s : Set X} {J : Set ℝ} {D : ℝ≥0∞} (hs : Metric.ediam s ≤ D)
    (hJ : Metric.ediam J ≤ D) : Metric.ediam (s ×ˢ J) ≤ D := by
  refine Metric.ediam_le fun x hx y hy => ?_
  rw [Prod.edist_eq]
  exact max_le ((Metric.edist_le_ediam_of_mem hx.1 hy.1).trans hs)
    ((Metric.edist_le_ediam_of_mem hx.2 hy.2).trans hJ)

/-- A covering of the product of a null set with an interval of length one. -/
theorem ssnu_prod_cover {N : Set X} {d : ℝ} (hd : 0 < d) (hN : μH[d] N = 0) (a : ℝ) {r ε : ℝ≥0∞}
    (hr : 0 < r) (hε : 0 < ε) :
    ∃ (m : ℕ → ℕ) (t : (Σ i, Fin (m i)) → Set (X × ℝ)), (∀ i, Metric.ediam (t i) ≤ r) ∧
      N ×ˢ Icc a (a + 1) ⊆ ⋃ i, t i ∧ ∑' i, Metric.ediam (t i) ^ (d + 1) ≤ 3 * ε := by
  obtain ⟨t, δ, hNt, hδ, hsum⟩ := ssnu_exists_cover hd hN hr hε
  have hed : ∀ (i : ℕ) (j : ℝ), Metric.ediam (t i ×ˢ Icc (a + j * δ i) (a + (j + 1) * δ i)) ≤
      ENNReal.ofReal (δ i) := by
    intro i j
    refine ssnu_ediam_prod (hδ i).2.2.2 ?_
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
theorem ssnu_prod_null {N : Set X} {d : ℝ} (hd : 0 < d) (hN : μH[d] N = 0) :
    μH[d + 1] (N ×ˢ (univ : Set ℝ)) = 0 := by
  have hcov : N ×ˢ (univ : Set ℝ) ⊆ ⋃ k : ℤ, N ×ˢ Icc (k : ℝ) (k + 1) := by
    rintro ⟨x, u⟩ ⟨hx, -⟩
    exact mem_iUnion.2 ⟨⌊u⌋, hx, Int.floor_le u, (Int.lt_floor_add_one u).le⟩
  refine measure_mono_null hcov (measure_iUnion_null fun k => ?_)
  have hpos : ∀ n : ℕ, 0 < (n : ℝ≥0∞)⁻¹ := fun n => ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
  choose m t h1 h2 h3 using fun n : ℕ => ssnu_prod_cover hd hN (k : ℝ) (hpos n) (hpos n)
  refine nonpos_iff_eq_zero.1 ((Measure.hausdorffMeasure_le_liminf_tsum (d + 1) _
    (fun n : ℕ => (n : ℝ≥0∞)⁻¹) ENNReal.tendsto_inv_nat_nhds_zero t (Eventually.of_forall h1)
    (Eventually.of_forall h2)).trans ?_)
  have h4 : Tendsto (fun n : ℕ => 3 * (n : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inr ENNReal.ofNat_ne_top)
  exact (liminf_le_liminf (Eventually.of_forall h3)).trans h4.liminf_eq.le

end Hausdorff

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### The way back from the singularity -/

/-- The state just before the last hit of the contact `c`, for a state after this hit. -/
@[expose] noncomputable def ssnuStep (c : M.Contact) (z : Conf ι ν × Conf ι ν) :
    Conf ι ν × Conf ι ν :=
  ((c.hitState (z.1, -z.2)).1, -(c.hitState (z.1, -z.2)).2)

/-- The state at the first hit of the list, before the reflection, as a function of the state at the
end. -/
@[expose] noncomputable def ssnuBack : List M.Contact → Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν
  | [], z => z
  | c :: cs, z => ssnuStep c (ssnuBack cs z)

theorem ssnu_step_eq {c : M.Contact} {p V : Conf ι ν} (h : ‖c.rel p‖ = 2 * M.radius)
    (h' : inner ℝ (c.rel p) (c.e.relVel V) < 0) (t : ℝ) :
    ssnuStep c (p + t • c.out p V, c.out p V) = (p, V) ∧
      DifferentiableAt ℝ (ssnuStep c) (p + t • c.out p V, c.out p V) := by
  set W := c.out p V with hW
  have hp : p + t • W + t • -W = p := by module
  have h1 : ‖c.rel (p + t • W + t • -W)‖ = 2 * M.radius := by rw [hp, h]
  have h2 : inner ℝ (c.rel (p + t • W + t • -W)) (c.e.relVel (-W)) < 0 := by
    rw [hp, map_neg, inner_neg_right, hW, c.inner_rel_out _ _ h, neg_neg]
    exact h'
  have h3 := Phys.hitState_eq h1 h2
  have h4 : c.out p (-W) = -V := by
    rw [Contact.out, map_neg, ← Contact.out, hW, out_out c p V h]
  constructor
  · rw [ssnuStep, h3, hp, h4, neg_neg]
  · have h5 : DifferentiableAt ℝ c.hitState (p + t • W, -W) := by
      refine (Phys.contDiffAt_hitState c ?_ ?_).differentiableAt (by simp)
      · rw [c.hitTime_eq h1 h2]; exact h1
      · rw [c.hitTime_eq h1 h2]; exact h2
    have h6 : DifferentiableAt ℝ (fun z : Conf ι ν × Conf ι ν => c.hitState (z.1, -z.2))
        (p + t • W, W) :=
      DifferentiableAt.comp (g := c.hitState)
        (f := fun z : Conf ι ν × Conf ι ν => (z.1, -z.2)) (p + t • W, W) h5
        (differentiableAt_fst.prodMk differentiableAt_snd.neg)
    exact h6.fst.prodMk h6.snd.neg

theorem ssnu_back_eq (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    EndsSingular q V s l → ssnuBack (l.map Prod.fst) (endState q V s l) = (q + s • V, V) ∧
      DifferentiableAt ℝ (ssnuBack (l.map Prod.fst)) (endState q V s l) := by
  induction l with
  | nil => intro q V s _; exact ⟨rfl, differentiableAt_id⟩
  | cons a l ih =>
    intro q V s h
    obtain ⟨-, -, h3, h4, h5⟩ := h
    obtain ⟨h6, h7⟩ := ih _ _ _ h5
    obtain ⟨h8, h9⟩ := ssnu_step_eq h3.1 h4 a.2
    refine ⟨?_, ?_⟩
    · change ssnuStep a.1 (ssnuBack (l.map Prod.fst)
        (endState (q + s • V) (a.1.out (q + s • V) V) a.2 l)) = _
      rw [h6, h8]
    · change DifferentiableAt ℝ (fun z => ssnuStep a.1 (ssnuBack (l.map Prod.fst) z))
        (endState (q + s • V) (a.1.out (q + s • V) V) a.2 l)
      refine DifferentiableAt.comp (g := ssnuStep a.1) _ ?_ h7
      rw [h6]
      exact h9

/-- The state as a function of its normalized incoming singular state, its speed and the length of its
first free flight. -/
@[expose] noncomputable def ssnuMap (cs : List M.Contact)
    (p : ((Conf ι ν × Conf ι ν) × ℝ) × ℝ) : Conf ι ν × Conf ι ν :=
  ((ssnuBack cs (p.1.1.1, p.1.2 • p.1.1.2)).1 - p.2 • (ssnuBack cs (p.1.1.1, p.1.2 • p.1.1.2)).2,
    (ssnuBack cs (p.1.1.1, p.1.2 • p.1.1.2)).2)

theorem ssnu_map_eq {l : List (M.Contact × ℝ)} {q V : Conf ι ν} {s : ℝ} (h : EndsSingular q V s l)
    {z : Conf ι ν × Conf ι ν} {β : ℝ} (hz : (z.1, β • z.2) = endState q V s l) :
    ssnuMap (l.map Prod.fst) ((z, β), s) = (q, V) ∧
      DifferentiableAt ℝ (ssnuMap (l.map Prod.fst)) ((z, β), s) := by
  obtain ⟨h1, h2⟩ := ssnu_back_eq l q V s h
  constructor
  · simp only [ssnuMap, hz, h1, add_sub_cancel_right]
  · have h3 : DifferentiableAt ℝ
        (fun p : ((Conf ι ν × Conf ι ν) × ℝ) × ℝ => ((p.1.1.1, p.1.2 • p.1.1.2) : Conf ι ν × Conf ι ν))
        ((z, β), s) := by fun_prop
    have h4 : DifferentiableAt ℝ (fun p : ((Conf ι ν × Conf ι ν) × ℝ) × ℝ =>
        ssnuBack (l.map Prod.fst) (p.1.1.1, p.1.2 • p.1.1.2)) ((z, β), s) := by
      refine DifferentiableAt.comp (g := ssnuBack (l.map Prod.fst)) _ ?_ h3
      change DifferentiableAt ℝ _ (z.1, β • z.2)
      rw [hz]; exact h2
    exact (h4.fst.sub (differentiableAt_snd.smul h4.snd)).prodMk h4.snd

/-! ### The incoming singular state -/

/-- A contact that is touched at the end of a free flight is not left before, and the velocity is not
parallel to its axis. -/
theorem ssnu_touch {c : M.Contact} {q V : Conf ι ν} {s : ℝ} (hs : 0 < s)
    (h : ∀ u ∈ Ioo 0 s, M.UStrict (q + u • V)) (hc : ‖c.rel (q + s • V)‖ = 2 * M.radius) :
    inner ℝ (c.rel (q + s • V)) (c.e.relVel V) ≤ 0 ∧ c.e.relVel V ≠ 0 := by
  have hr := M.radius_pos
  have key : ∀ w ∈ Ioo 0 s, 2 * inner ℝ (c.rel (q + s • V)) (c.e.relVel V) <
      w * ‖c.e.relVel V‖ ^ 2 := by
    intro w hw
    have h1 := h (s - w) ⟨by linarith [hw.2], by linarith [hw.1]⟩ c
    have h2 : q + (s - w) • V = q + s • V + (-w) • V := by module
    rw [h2, c.rel_add_smul] at h1
    have h3 := norm_add_smul_sq (c.rel (q + s • V)) (c.e.relVel V) (-w)
    rw [hc] at h3
    have h4 : (2 * M.radius) ^ 2 < ‖c.rel (q + s • V) + -w • c.e.relVel V‖ ^ 2 := by gcongr
    rw [h3] at h4
    have h5 : 0 < w * (w * ‖c.e.relVel V‖ ^ 2 -
        2 * inner ℝ (c.rel (q + s • V)) (c.e.relVel V)) := by nlinarith
    linarith [pos_of_mul_pos_right h5 hw.1.le]
  constructor
  · by_contra hcon
    push Not at hcon
    set a := inner ℝ (c.rel (q + s • V)) (c.e.relVel V)
    have hb : 0 < ‖c.e.relVel V‖ ^ 2 + 1 := by positivity
    have h1 := key (min (s / 2) (a / (‖c.e.relVel V‖ ^ 2 + 1)))
      ⟨lt_min (by positivity) (by positivity), (min_le_left _ _).trans_lt (by linarith)⟩
    have h2 : min (s / 2) (a / (‖c.e.relVel V‖ ^ 2 + 1)) * ‖c.e.relVel V‖ ^ 2 ≤ a := by
      calc _ ≤ a / (‖c.e.relVel V‖ ^ 2 + 1) * (‖c.e.relVel V‖ ^ 2 + 1) := by
            gcongr
            · exact min_le_right _ _
            · linarith
        _ = a := div_mul_cancel₀ _ hb.ne'
    linarith
  · intro h0
    have h1 := key (s / 2) ⟨by linarith, by linarith⟩
    rw [h0] at h1
    simp at h1

theorem ssnu_admissible {q V : Conf ι ν} {s : ℝ} (hs : 0 < s)
    (h : ∀ u ∈ Ioo 0 s, M.UStrict (q + u • V)) : M.UAdmissible (q + s • V) := by
  rw [uadmissible_iff]
  intro c
  have h1 : Continuous fun u : ℝ => ‖c.rel (q + u • V)‖ :=
    (c.continuous_rel.comp (by fun_prop)).norm
  refine ge_of_tendsto (h1.continuousWithinAt (s := Iio s) (x := s)) ?_
  filter_upwards [Ioo_mem_nhdsLT hs] with u hu
  exact (h u hu c).le

theorem ssnu_endState_mem (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    EndsSingular q V s l → V ∈ M.velSpace → M.kinetic V = 1 / 2 →
      endState q V s l ∈ M.incomingSingular := by
  induction l with
  | nil =>
    intro q V s h hV hE
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨hV, hE, ssnu_admissible h1 h2, h3, fun c hc => ssnu_touch h1 h2 hc⟩
  | cons a l ih =>
    intro q V s h hV hE
    obtain ⟨-, -, h3, -, h5⟩ := h
    refine ih _ _ _ h5 (out_mem _ _ hV) ?_
    rw [kinetic, mInner_out _ _ _ _ h3.1]
    exact hE

/-! ### The change of the speed -/

theorem ssnu_singularHit_smul {q V : Conf ι ν} {μ : ℝ} (hμ : 0 < μ) (h : M.SingularHit q V) :
    M.SingularHit q (μ • V) := by
  refine ⟨h.1, fun ⟨c, hc, hc'⟩ => h.2 ⟨c, hc, ?_⟩⟩
  rw [map_smul, real_inner_smul_right] at hc'
  exact neg_of_mul_neg_right hc' hμ.le

theorem ssnu_scale {μ : ℝ} (hμ : 0 < μ) (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    EndsSingular q V s l →
      EndsSingular q (μ • V) (s / μ) (l.map fun a => (a.1, a.2 / μ)) ∧
        endState q (μ • V) (s / μ) (l.map fun a => (a.1, a.2 / μ)) =
          ((endState q V s l).1, μ • (endState q V s l).2) := by
  have hfl : ∀ (V : Conf ι ν) (s : ℝ), (s / μ) • μ • V = s • V := fun V s => by
    rw [smul_smul, div_mul_cancel₀ _ hμ.ne']
  have hfree : ∀ (q V : Conf ι ν) (s : ℝ), (∀ u ∈ Ioo 0 s, M.UStrict (q + u • V)) →
      ∀ u ∈ Ioo 0 (s / μ), M.UStrict (q + u • μ • V) := by
    intro q V s h u hu
    rw [smul_smul]
    exact h _ ⟨mul_pos hu.1 hμ, (lt_div_iff₀ hμ).1 hu.2⟩
  induction l with
  | nil =>
    intro q V s h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨⟨div_pos h1 hμ, hfree q V s h2, ?_⟩, ?_⟩
    · rw [hfl]; exact ssnu_singularHit_smul hμ h3
    · simp only [List.map_nil, endState, hfl]
  | cons a l ih =>
    intro q V s h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    obtain ⟨h6, h7⟩ := ih _ _ _ h5
    have hout : a.1.out (q + s • V) (μ • V) = μ • a.1.out (q + s • V) V := map_smul _ _ _
    refine ⟨⟨div_pos h1 hμ, hfree q V s h2, ?_, ?_, ?_⟩, ?_⟩
    · change a.1.Only (q + (s / μ) • μ • V)
      rw [hfl]; exact h3
    · change inner ℝ (a.1.rel (q + (s / μ) • μ • V)) (a.1.e.relVel (μ • V)) < 0
      rw [hfl, map_smul, real_inner_smul_right]
      exact mul_neg_of_pos_of_neg hμ h4
    · change EndsSingular (q + (s / μ) • μ • V) (a.1.out (q + (s / μ) • μ • V) (μ • V)) (a.2 / μ)
        (l.map fun a => (a.1, a.2 / μ))
      rw [hfl, hout]; exact h6
    · change endState (q + (s / μ) • μ • V) (a.1.out (q + (s / μ) • μ • V) (μ • V)) (a.2 / μ)
        (l.map fun a => (a.1, a.2 / μ)) = _
      rw [hfl, hout]; exact h7

theorem ssnu_kinetic_unit {V : Conf ι ν} (h : V ≠ 0) :
    M.kinetic ((M.massNorm V)⁻¹ • V) = 1 / 2 := by
  have h1 := mInner_self_pos (M := M) h
  have h2 : M.massNorm V * M.massNorm V = M.massInner V V := Real.mul_self_sqrt h1.le
  have h3 := (Comp.comp_massNorm_pos (M := M) h).ne'
  unfold kinetic
  rw [mInner_smul_left, mInner_smul_right, ← h2]
  field_simp

/-- A state that runs into a singularity and is not locally ergodic comes from a bad incoming singular
state. -/
theorem ssnu_exists_bad (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) {T : ℝ → M.UPhase → M.UPhase}
    (hT : M.IsUBilliardFlow T) (hloc : LocalErgodicity T) {x : M.LState}
    (hx : x ∈ M.interiorStates) {s : ℝ} {l : List (M.Contact × ℝ)}
    (h : EndsSingular x.1 x.2.1 s l) (hbad : ¬ LocallyErgodic T x) :
    ∃ z ∈ {z ∈ M.incomingSingular | ¬ M.GoodIncoming z}, ∃ β : ℝ,
      (z.1, β • z.2) = endState x.1 x.2.1 s l := by
  have hV : x.2.1 ≠ 0 := fun h0 => hx.2 (Subtype.ext h0)
  set μ := (M.massNorm x.2.1)⁻¹
  have hμ : 0 < μ := inv_pos.2 (Comp.comp_massNorm_pos hV)
  obtain ⟨h1, h2⟩ := ssnu_scale hμ l _ _ _ h
  have hE : M.kinetic (μ • x.2.1) = 1 / 2 := ssnu_kinetic_unit hV
  refine ⟨_, ⟨ssnu_endState_mem _ _ _ _ h1 (M.velSpace.smul_mem _ x.2.2) hE, fun hg => hbad ?_⟩,
    μ⁻¹, ?_⟩
  · have h3 : LocallyErgodic T ((x.1, μ • x.2) : M.LState) :=
      locallyErgodic_of_good hν hN hloc (x := (x.1, μ • x.2)) ⟨hx.1, smul_ne_zero hμ.ne' hx.2⟩ hE
        h1 hg
    have h4 := (Comp.locallyErgodic_invariant hT (one_le_two.trans hν) hN h3).2.1 _ (inv_pos.2 hμ)
    rwa [smul_smul, inv_mul_cancel₀ hμ.ne', one_smul] at h4
  · rw [h2, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]

/-! ### The theorem -/

/-- Almost every state that runs into a singularity soon is locally ergodic, in the dimension of the
hypersurfaces of the space of lifted states. -/
theorem singularSoon_null (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate)
    (hA : M.Ansatz) {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T)
    (hloc : LocalErgodicity T) (N : ℕ) (ℓ₀ ℓ₁ : ℝ) :
    μH[(Module.finrank ℝ M.LState : ℝ) - 1]
      {x ∈ M.singularSoon N ℓ₀ ℓ₁ | ¬ LocallyErgodic T x} = 0 := by
  have := Brid.countable_contact M
  set d : ℝ := (Module.finrank ℝ (Conf ι ν) + Module.finrank ℝ M.velSpace : ℝ) - 3 with hd
  have hd0 : 0 < d := by
    have h1 : Module.finrank ℝ (Conf ι ν) = Fintype.card ι * ν := by
      rw [Module.finrank_pi_fintype]; simp
    have h2 : 2 * 2 ≤ Fintype.card ι * ν := Nat.mul_le_mul hN hν
    have h3 : (4 : ℝ) ≤ Module.finrank ℝ (Conf ι ν) := by rw [h1]; exact_mod_cast h2
    have h4 : (0 : ℝ) ≤ Module.finrank ℝ M.velSpace := Nat.cast_nonneg _
    linarith
  have hdim : (Module.finrank ℝ M.LState : ℝ) - 1 = d + 1 + 1 := by
    rw [hd, Module.finrank_prod]; push_cast; ring
  rw [hdim]
  have hB : μH[d] {z ∈ M.incomingSingular | ¬ M.GoodIncoming z} = 0 :=
    bad_incoming_null hν hN hM hA
  set B := {z ∈ M.incomingSingular | ¬ M.GoodIncoming z}
  have hprod : μH[d + 1 + 1] ((B ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) = 0 :=
    ssnu_prod_null (by linarith) (ssnu_prod_null hd0 hB)
  have hiso : Isometry fun x : M.LState => ((x.1, x.2.1) : Conf ι ν × Conf ι ν) :=
    isometry_id.prodMap isometry_subtypeVal
  rw [← hiso.hausdorffMeasure_image (Or.inl (by linarith))]
  have hcs : ∀ cs : List M.Contact, μH[d + 1 + 1] (ssnuMap cs ''
      {p ∈ (B ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ) | DifferentiableAt ℝ (ssnuMap cs) p}) = 0 := by
    intro cs
    refine ssnu_image_null ?_ (by linarith) (measure_mono_null (sep_subset _ _) hprod)
    rintro p ⟨-, hp⟩
    exact hp
  refine measure_mono_null ?_ (measure_iUnion_null hcs)
  rintro _ ⟨x, ⟨⟨hx, s, l, h, -⟩, hbad⟩, rfl⟩
  obtain ⟨z, hz, β, hβ⟩ := ssnu_exists_bad hν hN hT hloc hx h hbad
  obtain ⟨h1, h2⟩ := ssnu_map_eq h hβ
  exact mem_iUnion.2 ⟨l.map Prod.fst, ((z, β), s), ⟨⟨⟨hz, mem_univ _⟩, mem_univ _⟩, h2⟩, h1⟩

end Ssnu

alias singularSoon_null := Ssnu.singularSoon_null

end Model

end HardBallsBox
