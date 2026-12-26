-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.DistortionDefs

/-!
# A `K`-flow is mixing

Let `𝒜` be the σ-algebra of a `K`-flow `T`, and let `𝒢 s` be the measurable sets that agree with a set
of `T s ⁻¹ 𝒜` up to a null set. These σ-algebras decrease with `s`, and only null sets and their
complements belong to all of them. So the orthogonal projections of an indicator function to the square
integrable functions that are measurable for `𝒢 n` converge to a constant. Hence a fixed set is nearly
independent of all sets of `𝒢 n`, uniformly, when `n` is large. The preimages under `T t` of a set of
`𝒢 (-N)` belong to `𝒢 n` for large `t`. The passage to all measurable sets is a monotone class argument.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace KMix

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The projections to a decreasing sequence of closed subspaces converge, and the limit lies in all of
them. -/
theorem exists_tendsto_projection (K : ℕ → Submodule ℝ H) (hK : Antitone K)
    (hc : ∀ n, IsClosed (K n : Set H)) (x : H) :
    ∃ y, (∀ n, y ∈ K n) ∧ ∀ ε > (0 : ℝ), ∃ n, ∃ p ∈ K n, ‖p - y‖ ≤ ε ∧
      ∀ w ∈ K n, inner ℝ x w = inner ℝ p w := by
  have : ∀ n, CompleteSpace (K n) := fun n => (hc n).completeSpace_coe
  have hmono : Monotone fun n => (K n)ᗮ := fun m n hmn => Submodule.orthogonal_le (hK hmn)
  have hlim := Submodule.starProjection_tendsto_closure_iSup (fun n => (K n)ᗮ) hmono x
  set z := (⨆ i, (K i)ᗮ).topologicalClosure.starProjection x
  have hlim' : Tendsto (fun n => (K n).starProjection x) atTop (𝓝 (x - z)) := by
    have h := (tendsto_const_nhds (x := x)).sub hlim
    refine h.congr fun n => ?_
    rw [Submodule.starProjection_orthogonal_val]
    abel
  refine ⟨x - z, fun n => ?_, fun ε hε => ?_⟩
  · refine (hc n).mem_of_tendsto hlim' ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    exact hK hk ((K k).starProjection_apply_mem x)
  · obtain ⟨n, hn⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 hlim').eventually_le_const hε).exists
    refine ⟨n, _, (K n).starProjection_apply_mem x, hn, fun w hw => ?_⟩
    have h := (K n).starProjection_inner_eq_zero x w hw
    rw [inner_sub_left] at h
    linarith

end Hilbert

section Flow

variable {X : Type*} (𝒜 : MeasurableSpace X) [m0 : MeasurableSpace X] (μ : Measure X) (T : ℝ → X → X)

/-- The measurable sets that agree, up to a null set, with the preimage under `T s` of a set of `𝒜`. -/
@[instance_reducible]
def past (s : ℝ) : MeasurableSpace X := m0 ⊓ eventuallyMeasurableSpace (𝒜.comap (T s)) (ae μ)

variable {μ T 𝒜}

theorem past_iff {s : ℝ} {E : Set X} :
    MeasurableSet[past 𝒜 μ T s] E ↔
      MeasurableSet E ∧ ∃ B, MeasurableSet[𝒜] B ∧ E =ᵐ[μ] T s ⁻¹' B := by
  rw [past, MeasurableSpace.measurableSet_inf]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨B', ⟨B, hB, rfl⟩, h⟩
    exact ⟨B, hB, h⟩
  · rintro ⟨B, hB, h⟩
    exact ⟨T s ⁻¹' B, ⟨B, hB, rfl⟩, h⟩

theorem past_le (s : ℝ) : past 𝒜 μ T s ≤ m0 := inf_le_left

theorem past_congr {s : ℝ} {E F : Set X} (hE : MeasurableSet E) (h : E =ᵐ[μ] F)
    (hF : MeasurableSet[past 𝒜 μ T s] F) : MeasurableSet[past 𝒜 μ T s] E := by
  obtain ⟨-, B, hB, h'⟩ := past_iff.1 hF
  exact past_iff.2 ⟨hE, B, hB, h.trans h'⟩

variable (hT : ∀ t, MeasurePreserving (T t) μ μ)
  (hadd : ∀ s t, ∀ᵐ x ∂μ, T (s + t) x = T s (T t x))

include hT hadd

/-- The preimage under `T t` moves the past by the time `t`. -/
theorem past_shift {s t : ℝ} {E : Set X} (hE : MeasurableSet[past 𝒜 μ T s] E) :
    MeasurableSet[past 𝒜 μ T (s + t)] (T t ⁻¹' E) := by
  obtain ⟨hE0, B, hB, h⟩ := past_iff.1 hE
  refine past_iff.2 ⟨(hT t).measurable hE0, B, hB, ?_⟩
  refine ((hT t).quasiMeasurePreserving.preimage_ae_eq h).trans ?_
  filter_upwards [hadd s t] with x hx
  exact iff_of_eq (congrArg (· ∈ B) hx.symm)

theorem past_antitone
    (h1 : ∀ t ≥ 0, ∀ E, MeasurableSet[𝒜] E → ∃ B, MeasurableSet[𝒜] B ∧ E =ᵐ[μ] T (-t) ⁻¹' B) :
    Antitone (past 𝒜 μ T) := by
  intro s s' hs E hE
  obtain ⟨hE0, B, hB, h⟩ := past_iff.1 hE
  obtain ⟨B', hB', h'⟩ := h1 (s' - s) (sub_nonneg.2 hs) B hB
  refine past_iff.2 ⟨hE0, B', hB', h.trans ?_⟩
  refine ((hT s').quasiMeasurePreserving.preimage_ae_eq h').trans ?_
  filter_upwards [hadd (-(s' - s)) s'] with x hx
  have h2 : -(s' - s) + s' = s := by ring
  rw [h2] at hx
  exact iff_of_eq (congrArg (· ∈ B') hx.symm)

variable [IsProbabilityMeasure μ]

/-- A set is nearly independent of all sets of a late past. -/
theorem nearly_independent
    (h1 : ∀ t ≥ 0, ∀ E, MeasurableSet[𝒜] E → ∃ B, MeasurableSet[𝒜] B ∧ E =ᵐ[μ] T (-t) ⁻¹' B)
    (h3 : ∀ E, MeasurableSet E → (∀ t : ℝ, ∃ B, MeasurableSet[𝒜] B ∧ E =ᵐ[μ] T t ⁻¹' B) →
      μ E = 0 ∨ μ Eᶜ = 0) {A : Set X} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ E, MeasurableSet[past 𝒜 μ T n] E →
      |μ.real (A ∩ E) - μ.real A * μ.real E| ≤ ε := by
  have hanti := past_antitone (𝒜 := 𝒜) hT hadd h1
  let K : ℕ → Submodule ℝ (Lp ℝ 2 μ) := fun n => lpMeas ℝ ℝ (past 𝒜 μ T n) 2 μ
  have hK : Antitone K := by
    intro m n hmn f hf
    rw [mem_lpMeas_iff_aestronglyMeasurable] at hf ⊢
    exact hf.mono (hanti (by exact_mod_cast hmn))
  have hc : ∀ n, IsClosed (K n : Set (Lp ℝ 2 μ)) := fun n =>
    isClosed_aestronglyMeasurable (past_le _)
  let ind : ∀ E : Set X, MeasurableSet E → Lp ℝ 2 μ := fun E hE =>
    indicatorConstLp 2 hE (measure_ne_top μ E) (1 : ℝ)
  have hin : ∀ (E F : Set X) (hE : MeasurableSet E) (hF : MeasurableSet F),
      inner ℝ (ind E hE) (ind F hF) = μ.real (E ∩ F) := by
    intro E F hE hF
    rw [L2.inner_indicatorConstLp_indicatorConstLp]
    simp
  have hmem : ∀ (n : ℕ) (E : Set X) (hE : MeasurableSet[past 𝒜 μ T n] E),
      ind E (past_le _ E hE) ∈ K n := fun n E hE =>
    mem_lpMeas_indicatorConstLp (past_le _) hE (measure_ne_top μ E)
  obtain ⟨y, hy, hlim⟩ := exists_tendsto_projection K hK hc (ind A hA)
  -- the limit is constant
  obtain ⟨c, hyc⟩ : ∃ c : ℝ, y =ᵐ[μ] fun _ => c := by
    refine exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU => ?_
    have hS : MeasurableSet (y ⁻¹' U) := (Lp.stronglyMeasurable y).measurable hU
    have hpast : ∀ t : ℝ, ∃ B, MeasurableSet[𝒜] B ∧ y ⁻¹' U =ᵐ[μ] T t ⁻¹' B := by
      intro t
      obtain ⟨n, hn⟩ := exists_nat_ge t
      obtain ⟨g, hg, hyg⟩ := mem_lpMeas_iff_aestronglyMeasurable.1 (hy n)
      have h : MeasurableSet[past 𝒜 μ T n] (y ⁻¹' U) := by
        refine past_congr hS ?_ (hg.measurable hU)
        filter_upwards [hyg] with x hx
        exact iff_of_eq (congrArg (· ∈ U) hx)
      exact (past_iff.1 (hanti hn _ h)).2
    rcases h3 _ hS hpast with h | h
    · exact Or.inr (measure_eq_zero_iff_ae_notMem.1 h)
    · refine Or.inl ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with x hx
      simpa using hx
  have hyc' : y = c • ind univ .univ := by
    refine Lp.ext ?_
    filter_upwards [hyc, Lp.coeFn_smul c (ind univ .univ),
      indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ) (hμs := measure_ne_top μ univ)
        (c := (1 : ℝ))] with x h h' h''
    rw [h, h', Pi.smul_apply, h'']
    simp
  -- the constant is the measure of `A`
  have hproj : ∀ δ > (0 : ℝ), |μ.real A - c| ≤ δ ∧ ∃ n : ℕ, ∀ E, MeasurableSet[past 𝒜 μ T n] E →
      |μ.real (A ∩ E) - c * μ.real E| ≤ δ := by
    intro δ hδ
    obtain ⟨n, p, -, hp, hw⟩ := hlim δ hδ
    have key : ∀ E, MeasurableSet[past 𝒜 μ T n] E → |μ.real (A ∩ E) - c * μ.real E| ≤ δ := by
      intro E hE
      have hE0 := past_le _ E hE
      have h : μ.real (A ∩ E) - c * μ.real E = inner ℝ (p - y) (ind E hE0) := by
        rw [inner_sub_left, ← hw _ (hmem n E hE), hin A E hA hE0, hyc', real_inner_smul_left,
          hin univ E .univ hE0, univ_inter]
      have hnorm : ‖ind E hE0‖ ≤ 1 := by
        have h2 : ‖ind E hE0‖ ^ 2 ≤ 1 := by
          rw [← real_inner_self_eq_norm_sq, hin E E hE0 hE0, inter_self]
          exact measureReal_le_one
        nlinarith [norm_nonneg (ind E hE0)]
      rw [h]
      calc |inner ℝ (p - y) (ind E hE0)| ≤ ‖p - y‖ * ‖ind E hE0‖ := abs_real_inner_le_norm _ _
        _ ≤ δ * 1 := mul_le_mul hp hnorm (norm_nonneg _) hδ.le
        _ = δ := mul_one δ
    refine ⟨?_, n, key⟩
    simpa using key univ (@MeasurableSet.univ _ (past 𝒜 μ T n))
  have hcA : c = μ.real A := by
    by_contra hne
    have h : 0 < |μ.real A - c| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
    have := (hproj _ (half_pos h)).1
    linarith
  obtain ⟨n, hn⟩ := (hproj ε hε).2
  exact ⟨n, fun E hE => hcA ▸ hn E hE⟩

/-- The mixing property for the sets that are generated by the pasts. -/
theorem mixing_generated
    (h1 : ∀ t ≥ 0, ∀ E, MeasurableSet[𝒜] E → ∃ B, MeasurableSet[𝒜] B ∧ E =ᵐ[μ] T (-t) ⁻¹' B)
    (h3 : ∀ E, MeasurableSet E → (∀ t : ℝ, ∃ B, MeasurableSet[𝒜] B ∧ E =ᵐ[μ] T t ⁻¹' B) →
      μ E = 0 ∨ μ Eᶜ = 0) {A : Set X} (hA : MeasurableSet A) (B : Set X)
    (hB : MeasurableSet[⨆ s, past 𝒜 μ T s] B) :
    Tendsto (fun t => μ.real (A ∩ T t ⁻¹' B)) atTop (𝓝 (μ.real A * μ.real B)) := by
  have hanti := past_antitone (𝒜 := 𝒜) hT hadd h1
  have hle : (⨆ s, past 𝒜 μ T s) ≤ m0 := iSup_le past_le
  have hpi : IsPiSystem {s | ∃ t, MeasurableSet[past 𝒜 μ T t] s} := by
    rintro E ⟨s, hE⟩ F ⟨t, hF⟩ -
    exact ⟨min s t, MeasurableSet.inter (hanti (min_le_left s t) E hE) (hanti (min_le_right s t) F hF)⟩
  induction B, hB using MeasurableSpace.induction_on_inter
    (MeasurableSpace.measurableSpace_iSup_eq (past 𝒜 μ T)) hpi with
  | empty => simp
  | basic E hE =>
    obtain ⟨s, hE⟩ := hE
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n, hn⟩ := nearly_independent hT hadd h1 h3 hA (half_pos hε)
    refine ⟨n - s, fun t ht => ?_⟩
    have h := hn _ (hanti (by linarith : (n : ℝ) ≤ s + t) _ (past_shift hT hadd hE))
    rw [measureReal_def μ (T t ⁻¹' E), (hT t).measure_preimage (past_le _ E hE).nullMeasurableSet,
      ← measureReal_def] at h
    rw [Real.dist_eq]
    linarith
  | compl E hE ih =>
    have hE0 := hle E hE
    have h1' : ∀ t, μ.real (A ∩ T t ⁻¹' Eᶜ) = μ.real A - μ.real (A ∩ T t ⁻¹' E) := by
      intro t
      have h := measureReal_inter_add_sdiff (μ := μ) (s := A) ((hT t).measurable hE0)
      rw [preimage_compl, ← sdiff_eq]
      linarith
    simp_rw [h1']
    rw [probReal_compl_eq_one_sub hE0, mul_sub, mul_one]
    exact tendsto_const_nhds.sub ih
  | iUnion f hd hf ih =>
    have hf0 : ∀ i, MeasurableSet (f i) := fun i => hle _ (hf i)
    have sum_real : ∀ {g : ℕ → Set X}, Pairwise (Function.onFun Disjoint g) → (∀ i, MeasurableSet (g i)) →
        HasSum (fun i => μ.real (g i)) (μ.real (⋃ i, g i)) := by
      intro g hg hg0
      have hne : ∑' i, μ (g i) ≠ ∞ := by
        rw [← measure_iUnion hg hg0]
        exact measure_ne_top μ _
      rw [measureReal_def, measure_iUnion hg hg0, ENNReal.tsum_toReal_eq fun i => measure_ne_top μ _]
      exact ENNReal.hasSum_toReal hne
    have hsum : ∀ (C : Set X) (t : ℝ), MeasurableSet C →
        HasSum (fun i => μ.real (C ∩ T t ⁻¹' f i)) (μ.real (C ∩ T t ⁻¹' ⋃ i, f i)) := by
      intro C t hC
      rw [preimage_iUnion, inter_iUnion]
      refine sum_real ?_ fun i => hC.inter ((hT t).measurable (hf0 i))
      exact fun i j hij => (((hd hij).preimage (T t)).inter_left' C).inter_right' C
    have hsum0 : HasSum (fun i => μ.real (f i)) (μ.real (⋃ i, f i)) :=
      sum_real hd hf0
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun t i => μ.real (A ∩ T t ⁻¹' f i)) (g := fun i => μ.real A * μ.real (f i))
      (bound := fun i => μ.real (f i)) hsum0.summable ih (.of_forall fun t i => ?_)
    · rw [(hsum0.mul_left (μ.real A)).tsum_eq] at h
      exact h.congr fun t => (hsum A t hA).tsum_eq
    · rw [Real.norm_of_nonneg measureReal_nonneg]
      refine (measureReal_mono inter_subset_right).trans_eq ?_
      rw [measureReal_def, (hT t).measure_preimage (hf0 i).nullMeasurableSet, ← measureReal_def]

theorem mixing_of_pasts (h𝒜 : 𝒜 ≤ m0)
    (h1 : ∀ t ≥ 0, ∀ E, MeasurableSet[𝒜] E → ∃ B, MeasurableSet[𝒜] B ∧ E =ᵐ[μ] T (-t) ⁻¹' B)
    (h2 : ∀ E, MeasurableSet E → ∃ B, MeasurableSet[⨆ t : ℝ, 𝒜.comap (T t)] B ∧ E =ᵐ[μ] B)
    (h3 : ∀ E, MeasurableSet E → (∀ t : ℝ, ∃ B, MeasurableSet[𝒜] B ∧ E =ᵐ[μ] T t ⁻¹' B) →
      μ E = 0 ∨ μ Eᶜ = 0) : MixingFlow μ T := by
  intro A B hA hB
  obtain ⟨B', hB', hBB'⟩ := h2 B hB
  have hle : (⨆ t : ℝ, 𝒜.comap (T t)) ≤ ⨆ s, past 𝒜 μ T s := by
    refine iSup_mono fun t => le_inf ?_ le_eventuallyMeasurableSpace
    rintro _ ⟨C, hC, rfl⟩
    exact (hT t).measurable (h𝒜 C hC)
  have h := mixing_generated hT hadd h1 h3 hA B' (hle _ hB')
  rw [← ENNReal.tendsto_toReal_iff (fun t => measure_ne_top μ _)
    (ENNReal.mul_ne_top (measure_ne_top μ A) (measure_ne_top μ B)), ENNReal.toReal_mul,
    measure_congr hBB']
  refine h.congr fun t => ?_
  rw [measureReal_def]
  congr 1
  refine measure_congr ?_
  filter_upwards [(hT t).quasiMeasurePreserving.preimage_ae_eq hBB'.symm] with x hx
  exact and_congr_right fun _ => hx

end Flow

end KMix

/-- **A `K`-flow is mixing.** -/
theorem KFlow.mixing {X : Type*} [m : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : ℝ → X → X} (hT : ∀ t, MeasurePreserving (T t) μ μ)
    (hadd : ∀ s t, ∀ᵐ x ∂μ, T (s + t) x = T s (T t x)) (hK : KFlow μ T) : MixingFlow μ T := by
  obtain ⟨𝒜, h𝒜, h1, h2, h3⟩ := hK
  exact @KMix.mixing_of_pasts X 𝒜 m μ T hT hadd ‹_› h𝒜 h1 h2 h3

end HardBallsBox
