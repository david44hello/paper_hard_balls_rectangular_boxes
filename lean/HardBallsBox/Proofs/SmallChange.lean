-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Top

/-!
# Sets that hardly change under small translations

A measurable set in a product whose change under the translation by `ε p` in the first factor is `o(ε)`,
for every `p`, does not change at all under the translations, up to null sets: a translation by `p` is
the composition of `N` translations by `p / N`. By Fubini's theorem almost every slice of the set is
null or conull.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology Metric
open scoped BigOperators ENNReal NNReal

section Translations

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [FiniteDimensional ℝ Y] [BorelSpace X] [BorelSpace Y] in
/-- The set of the pairs of a translation vector and a point at which the membership in `A` changes is
measurable. -/
theorem smch_measurableSet_change [MeasurableAdd₂ X] {Q : Set X} (hQ : MeasurableSet Q) {B : Set Y}
    (hB : MeasurableSet B) {A : Set (X × Y)} (hA : MeasurableSet A) :
    MeasurableSet {z : X × (X × Y) | z.2.1 ∈ Q ∧ z.2.1 + z.1 ∈ Q ∧ z.2.2 ∈ B ∧
      ¬ (z.2 ∈ A ↔ (z.2.1 + z.1, z.2.2) ∈ A)} := by
  have h1 : Measurable fun z : X × (X × Y) => z.2.1 + z.1 := by fun_prop
  have h2 : Measurable fun z : X × (X × Y) => (z.2.1 + z.1, z.2.2) := by fun_prop
  have e1 : MeasurableSet {z : X × (X × Y) | z.2.1 ∈ Q} :=
    (measurable_fst.comp measurable_snd) hQ
  have e2 : MeasurableSet {z : X × (X × Y) | z.2.1 + z.1 ∈ Q} := h1 hQ
  have e3 : MeasurableSet {z : X × (X × Y) | z.2.2 ∈ B} :=
    (measurable_snd.comp measurable_snd) hB
  have e4 : MeasurableSet {z : X × (X × Y) | z.2 ∈ A} := measurable_snd hA
  have e5 : MeasurableSet {z : X × (X × Y) | (z.2.1 + z.1, z.2.2) ∈ A} := h2 hA
  exact e1.inter (e2.inter (e3.inter (e4.iff e5).compl))

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- When the membership in `A` differs at the two ends of a segment in `Q`, it differs at the two ends of
one of the `N` equal parts of the segment. -/
theorem smch_exists_step {Q : Set X} (hQc : Convex ℝ Q) {A : Set (X × Y)} {p : X} {N : ℕ}
    (hN : 0 < N) {y : X × Y} (h0 : y.1 ∈ Q) (h1 : y.1 + p ∈ Q)
    (hne : ¬ (y ∈ A ↔ (y.1 + p, y.2) ∈ A)) :
    ∃ k < N, y.1 + ((k : ℝ) * (N : ℝ)⁻¹) • p ∈ Q ∧
      y.1 + ((k : ℝ) * (N : ℝ)⁻¹) • p + (N : ℝ)⁻¹ • p ∈ Q ∧
      ¬ ((y.1 + ((k : ℝ) * (N : ℝ)⁻¹) • p, y.2) ∈ A ↔
        (y.1 + ((k : ℝ) * (N : ℝ)⁻¹) • p + (N : ℝ)⁻¹ • p, y.2) ∈ A) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hstep : ∀ k : ℕ, y.1 + ((k : ℝ) * (N : ℝ)⁻¹) • p + (N : ℝ)⁻¹ • p =
      y.1 + (((k + 1 : ℕ) : ℝ) * (N : ℝ)⁻¹) • p := by
    intro k
    rw [add_assoc, ← add_smul]
    push_cast
    ring_nf
  have hmem : ∀ k ≤ N, y.1 + ((k : ℝ) * (N : ℝ)⁻¹) • p ∈ Q := by
    intro k hk
    refine hQc.add_smul_mem h0 h1 ⟨by positivity, ?_⟩
    rw [← div_eq_mul_inv, div_le_one hN']
    exact_mod_cast hk
  by_contra hcon
  push Not at hcon
  have hall : ∀ k ≤ N, (y ∈ A ↔ (y.1 + ((k : ℝ) * (N : ℝ)⁻¹) • p, y.2) ∈ A) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h2 := hcon k (by omega) (hmem k (by omega)) (by rw [hstep]; exact hmem _ hk)
      rw [hstep] at h2
      exact (ih (by omega)).trans h2
  apply hne
  have h3 := hall N le_rfl
  rwa [mul_inv_cancel₀ hN'.ne', one_smul] at h3

/-- When a set changes under the translation by `ε p` only by `o(ε)`, then it does not change under the
translation by `p`, up to a null set. -/
theorem smch_change_null (μ : Measure X) [μ.IsAddHaarMeasure] (κ : Measure Y)
    [κ.IsAddHaarMeasure] {Q : Set X} (hQ : IsOpen Q) (hQc : Convex ℝ Q) {B : Set Y} (hB : IsOpen B)
    {A : Set (X × Y)} (hA : MeasurableSet A) (p : X)
    (h : ∀ δ > (0 : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, (μ.prod κ)
      {y | y.1 ∈ Q ∧ y.1 + ε • p ∈ Q ∧ y.2 ∈ B ∧ ¬ (y ∈ A ↔ (y.1 + ε • p, y.2) ∈ A)} ≤
        ENNReal.ofReal (δ * ε)) :
    (μ.prod κ) {y | y.1 ∈ Q ∧ y.1 + p ∈ Q ∧ y.2 ∈ B ∧ ¬ (y ∈ A ↔ (y.1 + p, y.2) ∈ A)} = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) bot_le
  rw [zero_add]
  have hlim : Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hNδ, hN⟩ :=
    ((hlim.eventually (h δ (by exact_mod_cast hδ))).and (eventually_gt_atTop 0)).exists
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set E : Set (X × Y) := {y | y.1 ∈ Q ∧ y.1 + (N : ℝ)⁻¹ • p ∈ Q ∧ y.2 ∈ B ∧
    ¬ (y ∈ A ↔ (y.1 + (N : ℝ)⁻¹ • p, y.2) ∈ A)} with hE
  have hEm : MeasurableSet E :=
    (measurable_const.prodMk measurable_id :
      Measurable fun y : X × Y => ((N : ℝ)⁻¹ • p, y))
      (smch_measurableSet_change hQ.measurableSet hB.measurableSet hA)
  have hT : ∀ a : X, MeasurePreserving (fun y : X × Y => (y.1 + a, y.2)) (μ.prod κ) (μ.prod κ) :=
    fun a => (measurePreserving_add_right μ a).prod (MeasurePreserving.id κ)
  calc (μ.prod κ) {y | y.1 ∈ Q ∧ y.1 + p ∈ Q ∧ y.2 ∈ B ∧ ¬ (y ∈ A ↔ (y.1 + p, y.2) ∈ A)}
      ≤ (μ.prod κ) (⋃ k ∈ Finset.range N,
          (fun y : X × Y => (y.1 + ((k : ℝ) * (N : ℝ)⁻¹) • p, y.2)) ⁻¹' E) := by
        refine measure_mono fun y hy => ?_
        obtain ⟨h0, h1, h2, h3⟩ := hy
        obtain ⟨k, hk, hk0, hk1, hk2⟩ := smch_exists_step hQc hN h0 h1 h3
        exact mem_biUnion (Finset.mem_range.2 hk) ⟨hk0, hk1, h2, hk2⟩
    _ ≤ ∑ k ∈ Finset.range N, (μ.prod κ)
          ((fun y : X × Y => (y.1 + ((k : ℝ) * (N : ℝ)⁻¹) • p, y.2)) ⁻¹' E) :=
        measure_biUnion_finset_le _ _
    _ = ∑ _k ∈ Finset.range N, (μ.prod κ) E :=
        Finset.sum_congr rfl fun k _ => (hT _).measure_preimage hEm.nullMeasurableSet
    _ = N * (μ.prod κ) E := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ N * ENNReal.ofReal (δ * (N : ℝ)⁻¹) := by gcongr
    _ = δ := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hN'.le,
          mul_comm (δ : ℝ), mul_inv_cancel_left₀ hN'.ne', ENNReal.ofReal_coe_nnreal]

/-- When a set changes under the translation by `ε p` in the first factor only by `o(ε)`, for every `p`,
then almost every slice of it is null or conull. -/
theorem slices_trivial_of_small_change (μ : Measure X) [μ.IsAddHaarMeasure] (κ : Measure Y)
    [κ.IsAddHaarMeasure] {Q : Set X} (hQ : IsOpen Q) (hQc : Convex ℝ Q) {B : Set Y} (hB : IsOpen B)
    {A : Set (X × Y)} (hA : MeasurableSet A)
    (h : ∀ p : X, ∀ δ > (0 : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, (μ.prod κ)
      {y | y.1 ∈ Q ∧ y.1 + ε • p ∈ Q ∧ y.2 ∈ B ∧ ¬ (y ∈ A ↔ (y.1 + ε • p, y.2) ∈ A)} ≤
        ENNReal.ofReal (δ * ε)) :
    ∀ᵐ v ∂κ, v ∈ B → (∀ᵐ q ∂μ, q ∈ Q → (q, v) ∈ A) ∨ ∀ᵐ q ∂μ, q ∈ Q → (q, v) ∉ A := by
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · exact Eventually.of_forall fun v _ => Or.inl (Eventually.of_forall fun q hq => hq.elim)
  have hS := smch_measurableSet_change hQ.measurableSet hB.measurableSet hA
  have h1 : ∀ᵐ p ∂μ, ∀ᵐ y ∂(μ.prod κ), ¬ (y.1 ∈ Q ∧ y.1 + p ∈ Q ∧ y.2 ∈ B ∧
      ¬ (y ∈ A ↔ (y.1 + p, y.2) ∈ A)) := by
    refine Eventually.of_forall fun p => ?_
    rw [ae_iff]
    simpa only [not_not] using smch_change_null μ κ hQ hQc hB hA p (h p)
  have h2 : ∀ᵐ y ∂(μ.prod κ), ∀ᵐ p ∂μ, ¬ (y.1 ∈ Q ∧ y.1 + p ∈ Q ∧ y.2 ∈ B ∧
      ¬ (y ∈ A ↔ (y.1 + p, y.2) ∈ A)) :=
    (Measure.ae_ae_comm hS.compl).1 h1
  have h3 := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := κ) (ν := μ)).quasiMeasurePreserving.ae h2)
  filter_upwards [h3] with v hv hvB
  have hQpos : μ Q ≠ 0 := (hQ.measure_pos μ hne).ne'
  obtain ⟨q, hq, hqv⟩ : ∃ q ∈ Q, ∀ᵐ p ∂μ, ¬ (q ∈ Q ∧ q + p ∈ Q ∧ v ∈ B ∧
      ¬ ((q, v) ∈ A ↔ (q + p, v) ∈ A)) := by
    by_contra hcon
    refine hQpos (measure_mono_null (fun q hq => ?_) (ae_iff.1 hv))
    exact fun hq' => hcon ⟨q, hq, hq'⟩
  have h4 : ∀ᵐ q' ∂μ, q' ∈ Q → ((q, v) ∈ A ↔ (q', v) ∈ A) := by
    have h5 := (measurePreserving_sub_right μ q).quasiMeasurePreserving.ae hqv
    filter_upwards [h5] with q' hq' hq'Q
    by_contra hcon
    rw [add_sub_cancel] at hq'
    exact hq' ⟨hq, hq'Q, hvB, hcon⟩
  by_cases hqA : (q, v) ∈ A
  · exact Or.inl (h4.mono fun q' hq' hq'Q => (hq' hq'Q).1 hqA)
  · exact Or.inr (h4.mono fun q' hq' hq'Q hcon => hqA ((hq' hq'Q).2 hcon))

end Translations

end HardBallsBox
