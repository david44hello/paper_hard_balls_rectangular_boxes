-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.WallBase
public import HardBallsBox.Proofs.PhaseNull
public import HardBallsBox.Proofs.Components

/-!
# The Liouville measure and the volume of lifted states; thin layers over a wall

Lebesgue measure on a period box is pushed to a multiple of the Haar measure of the unfolded reduced
torus, because every translate of the box is a fundamental domain of the same lattice. Hence the
Liouville measure is a multiple of the push-forward of the volume of a bounded set of lifted states,
and it dominates the push-forward of the volume of every bounded set of interior states. A thin
layer `δ/2 < φ < δ` over a wall has a volume of at least a multiple of `δ`: a small ball is covered
by the translates of the layer along a direction in which `φ` increases, and their number is at
most a multiple of `1/δ`.
-/

public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal Pointwise

namespace Model

namespace Phco

/-! ### Two general facts -/

/-- The push-forward to a compact quotient of the Haar measure on a set `B` is at most a multiple of
the Haar measure of the quotient, when `B - Q` has finite measure for an open set `Q`. -/
theorem phco_quotient_le {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [SecondCountableTopology G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (H : AddSubgroup G) [MeasurableSpace (G ⧸ H)]
    [BorelSpace (G ⧸ H)] [CompactSpace (G ⧸ H)] {B B' Q : Set G} (hQ : IsOpen Q)
    (hQ0 : Q.Nonempty) (hB' : MeasurableSet B') (hfin : (Measure.addHaar : Measure G) B' ≠ ⊤)
    (hsub : ∀ b ∈ B, ∀ g ∈ Q, b - g ∈ B') :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ A : Set (G ⧸ H), MeasurableSet A →
      (Measure.addHaar : Measure G) (B ∩ (QuotientAddGroup.mk : G → G ⧸ H) ⁻¹' A) ≤
        C * (Measure.addHaar : Measure (G ⧸ H)) A := by
  have hmk : Continuous (QuotientAddGroup.mk : G → G ⧸ H) := QuotientAddGroup.continuous_mk
  set P : Set (G ⧸ H) := (QuotientAddGroup.mk : G → G ⧸ H) '' Q with hP
  have hPo : IsOpen P := QuotientAddGroup.isOpenMap_coe _ hQ
  have hP0 : (Measure.addHaar : Measure (G ⧸ H)) P ≠ 0 :=
    (hPo.measure_pos _ (hQ0.image _)).ne'
  have hPt : (Measure.addHaar : Measure (G ⧸ H)) P ≠ ⊤ := measure_ne_top _ _
  refine ⟨(Measure.addHaar : Measure G) B' / (Measure.addHaar : Measure (G ⧸ H)) P,
    ENNReal.div_ne_top hfin hP0, fun A hA => ?_⟩
  have hsum : Continuous fun p : G × (G ⧸ H) => (QuotientAddGroup.mk p.1 : G ⧸ H) + p.2 :=
    (hmk.comp continuous_fst).add continuous_snd
  have hS : MeasurableSet {p : G × (G ⧸ H) | p.1 ∈ B' ∧
      (QuotientAddGroup.mk p.1 : G ⧸ H) + p.2 ∈ A} :=
    (measurable_fst hB').inter (hsum.measurable hA)
  have h1 : ((Measure.addHaar : Measure G).prod (Measure.addHaar : Measure (G ⧸ H)))
      {p : G × (G ⧸ H) | p.1 ∈ B' ∧ (QuotientAddGroup.mk p.1 : G ⧸ H) + p.2 ∈ A} =
      (Measure.addHaar : Measure G) B' * (Measure.addHaar : Measure (G ⧸ H)) A := by
    rw [Measure.prod_apply hS]
    have h : ∀ g : G, (Measure.addHaar : Measure (G ⧸ H)) (Prod.mk g ⁻¹'
        {p : G × (G ⧸ H) | p.1 ∈ B' ∧ (QuotientAddGroup.mk p.1 : G ⧸ H) + p.2 ∈ A}) =
        B'.indicator (fun _ => (Measure.addHaar : Measure (G ⧸ H)) A) g := by
      intro g
      by_cases hg : g ∈ B'
      · rw [indicator_of_mem hg, ← measure_preimage_add _ (QuotientAddGroup.mk g : G ⧸ H) A]
        congr 1
        ext x
        simp [hg]
      · rw [indicator_of_notMem hg]
        convert measure_empty (μ := (Measure.addHaar : Measure (G ⧸ H)))
        ext x
        simp [hg]
    simp only [h]
    rw [lintegral_indicator hB', setLIntegral_const, mul_comm]
  have h2 : (Measure.addHaar : Measure G) (B ∩ (QuotientAddGroup.mk : G → G ⧸ H) ⁻¹' A) *
      (Measure.addHaar : Measure (G ⧸ H)) P ≤
      ((Measure.addHaar : Measure G).prod (Measure.addHaar : Measure (G ⧸ H)))
        {p : G × (G ⧸ H) | p.1 ∈ B' ∧ (QuotientAddGroup.mk p.1 : G ⧸ H) + p.2 ∈ A} := by
    rw [Measure.prod_apply_symm hS, ← setLIntegral_const]
    refine (setLIntegral_mono' hPo.measurableSet ?_).trans (setLIntegral_le_lintegral _ _)
    rintro x ⟨g, hg, rfl⟩
    rw [← measure_preimage_add_right (Measure.addHaar : Measure G) g
      (B ∩ (QuotientAddGroup.mk : G → G ⧸ H) ⁻¹' A)]
    refine measure_mono ?_
    rintro y ⟨hy, hyA⟩
    refine ⟨?_, hyA⟩
    have := hsub _ hy g hg
    simpa using this
  rw [ENNReal.mul_div_right_comm.symm, ENNReal.le_div_iff_mul_le (Or.inl hP0) (Or.inl hPt), ← h1]
  exact h2

/-- The layer between the heights `δ/2` and `δ` of a function with a nonzero derivative has a volume
of at least a multiple of `δ`, near a zero of the function. -/
theorem phco_layer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {ψ : E → ℝ}
    {ψ' : E →L[ℝ] ℝ} {x₁ : E} (h : HasStrictFDerivAt ψ ψ' x₁) (h0 : ψ x₁ = 0) {ξ : E}
    (hξ : ψ' ξ = 1) {U : Set E} (hU : U ∈ 𝓝 x₁) :
    ∃ c > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo 0 δ₀,
      ENNReal.ofReal (c * δ) ≤ μ {x ∈ U | δ / 2 < ψ x ∧ ψ x < δ} := by
  have hn : 0 < ‖ξ‖ + 1 := by positivity
  obtain ⟨s, hs, happ⟩ := h.approximates_deriv_on_nhds
    (c := Real.toNNReal (1 / (4 * (‖ξ‖ + 1)))) (Or.inr (Real.toNNReal_pos.2 (by positivity)))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hs hU)
  set T : ℝ := r / (2 * (‖ξ‖ + 1)) with hT
  have hT0 : 0 < T := by positivity
  have hTn : T * ‖ξ‖ < r / 2 := by
    have h1 : T * (‖ξ‖ + 1) = r / 2 := by rw [hT]; field_simp
    nlinarith
  -- the function along the lines in the direction `ξ`
  have hinc : ∀ x t t', x + t • ξ ∈ Metric.ball x₁ r → x + t' • ξ ∈ Metric.ball x₁ r →
      |ψ (x + t' • ξ) - ψ (x + t • ξ) - (t' - t)| ≤ |t' - t| / 4 := by
    intro x t t' ht ht'
    have h1 := happ _ (hball ht').1 _ (hball ht).1
    have h2 : x + t' • ξ - (x + t • ξ) = (t' - t) • ξ := by module
    rw [h2, map_smul, hξ, smul_eq_mul, mul_one, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs,
      Real.coe_toNNReal _ (by positivity)] at h1
    refine h1.trans ?_
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg (t' - t), norm_nonneg ξ]
  obtain ⟨r₁, hr₁, hsmall⟩ : ∃ r₁ > 0, ∀ x ∈ Metric.ball x₁ r₁, |ψ x| < T / 2 := by
    have h1 : ∀ᶠ x in 𝓝 x₁, |ψ x| < T / 2 := by
      have h2 : Tendsto (fun x => |ψ x|) (𝓝 x₁) (𝓝 |ψ x₁|) := h.continuousAt.abs
      rw [h0, abs_zero] at h2
      exact h2.eventually (gt_mem_nhds (by positivity))
    obtain ⟨r₁, h2, h3⟩ := Metric.mem_nhds_iff.1 h1
    exact ⟨r₁, h2, fun x hx => h3 hx⟩
  set r₂ := min r₁ (r / 2) with hr₂
  have hr₂0 : 0 < r₂ := lt_min hr₁ (by positivity)
  have hmem : ∀ x ∈ Metric.ball x₁ r₂, ∀ t, |t| ≤ T → x + t • ξ ∈ Metric.ball x₁ r := by
    intro x hx t ht
    rw [mem_ball_iff_norm] at hx ⊢
    have h1 : x + t • ξ - x₁ = (x - x₁) + t • ξ := by module
    have h2 : ‖t • ξ‖ ≤ T * ‖ξ‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    have h3 : r₂ ≤ r / 2 := min_le_right _ _
    rw [h1]
    linarith [norm_add_le (x - x₁) (t • ξ)]
  set m : ℝ≥0∞ := μ (Metric.ball x₁ r₂) with hm
  have hm0 : m ≠ 0 := (Metric.measure_ball_pos μ x₁ hr₂0).ne'
  have hmt : m ≠ ⊤ := measure_ball_lt_top.ne
  have hmr : 0 < m.toReal := ENNReal.toReal_pos hm0 hmt
  refine ⟨m.toReal / (9 * T), by positivity, T / 4, by positivity, ?_⟩
  rintro δ ⟨hδ, hδT⟩
  set S : Set E := {x ∈ U | δ / 2 < ψ x ∧ ψ x < δ} with hS
  set N : ℕ := ⌈8 * T / δ⌉₊ with hN
  have hN1 : 8 * T / δ ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) < 8 * T / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN1
  set η : ℝ := 2 * T / N with hη
  have hη0 : 0 < η := by positivity
  have hηδ : η ≤ δ / 4 := by
    rw [div_le_iff₀ hδ] at hN1
    rw [hη, div_le_div_iff₀ hN0 (by norm_num)]
    linarith
  have hNη : N * η = 2 * T := by rw [hη]; field_simp
  have hcover : Metric.ball x₁ r₂ ⊆ ⋃ k ∈ Finset.range (N + 1),
      (fun x => x + (-T + k * η) • ξ) ⁻¹' S := by
    intro x hx
    have hψx := hsmall x (Metric.ball_subset_ball (min_le_left _ _) hx)
    rw [abs_lt] at hψx
    have hx0 : x + (0 : ℝ) • ξ = x := by simp
    have hb : ∀ k : ℕ, k ≤ N → x + (-T + k * η) • ξ ∈ Metric.ball x₁ r := by
      intro k hk
      refine hmem x hx _ ?_
      have h1 : (k : ℝ) * η ≤ N * η := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hη0.le
      have h2 : 0 ≤ (k : ℝ) * η := by positivity
      rw [abs_le]
      constructor <;> linarith
    have hbx : x + (0 : ℝ) • ξ ∈ Metric.ball x₁ r := hmem x hx 0 (by simpa using hT0.le)
    have hlast : δ / 2 < ψ (x + (-T + (N : ℕ) * η) • ξ) := by
      have h1 := hinc x 0 (-T + (N : ℕ) * η) hbx (hb N le_rfl)
      rw [hx0, hNη, show -T + 2 * T - 0 = T by ring, abs_of_pos hT0, abs_le] at h1
      rw [hNη]
      linarith [h1.1]
    have hfirst : ¬ δ / 2 < ψ (x + (-T + (0 : ℕ) * η) • ξ) := by
      have h1 := hinc x 0 (-T + (0 : ℕ) * η) hbx (hb 0 (Nat.zero_le _))
      rw [hx0, show -T + ((0 : ℕ) : ℝ) * η - 0 = -T by simp, abs_neg, abs_of_pos hT0,
        abs_le] at h1
      linarith [h1.2]
    classical
    have hex : ∃ k : ℕ, δ / 2 < ψ (x + (-T + k * η) • ξ) := ⟨N, hlast⟩
    have hkN : Nat.find hex ≤ N := Nat.find_min' hex hlast
    obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h1 => hfirst ?_
      have h2 := Nat.find_spec hex
      rwa [h1] at h2
    have h1 : δ / 2 < ψ (x + (-T + (j + 1 : ℕ) * η) • ξ) := by
      have h2 := Nat.find_spec hex
      rwa [hj] at h2
    have h2 : ¬ δ / 2 < ψ (x + (-T + (j : ℕ) * η) • ξ) := Nat.find_min hex (by omega)
    have h3 := hinc x (-T + (j : ℕ) * η) (-T + (j + 1 : ℕ) * η) (hb j (by omega))
      (hb (j + 1) (by omega))
    rw [show -T + ((j + 1 : ℕ) : ℝ) * η - (-T + (j : ℕ) * η) = η by push_cast; ring,
      abs_of_pos hη0, abs_le] at h3
    refine mem_iUnion₂.2 ⟨j + 1, Finset.mem_range.2 (by omega),
      (hball (hb (j + 1) (by omega))).2, h1, ?_⟩
    linarith [h3.2]
  have hle : m ≤ ((N + 1 : ℕ) : ℝ≥0∞) * μ S := by
    refine (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans ?_)
    simp only [measure_preimage_add_right, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact le_rfl
  have hN3 : ((N + 1 : ℕ) : ℝ) * δ ≤ 9 * T := by
    have h1 : (N : ℝ) * δ < 8 * T + δ := by
      have := mul_lt_mul_of_pos_right hN2 hδ
      rwa [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul] at this
    push_cast
    linarith
  have hfin : ((N + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (m.toReal / (9 * T) * δ) ≤ m := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_toReal_le
    calc ((N + 1 : ℕ) : ℝ) * (m.toReal / (9 * T) * δ)
        = m.toReal / (9 * T) * (((N + 1 : ℕ) : ℝ) * δ) := by ring
      _ ≤ m.toReal / (9 * T) * (9 * T) := mul_le_mul_of_nonneg_left hN3 (by positivity)
      _ = m.toReal := by field_simp
  exact (ENNReal.mul_le_mul_iff_right (by simp) (ENNReal.natCast_ne_top _)).1 (hfin.trans hle)

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### The period box -/

variable (M) in
/-- The basis of the lattice of the periods. -/
noncomputable def phcoBasis : Module.Basis (Σ _ : ι, Fin ν) ℝ (Conf ι ν) :=
  (Pi.basis fun _ : ι => (EuclideanSpace.basisFun (Fin ν) ℝ).toBasis).isUnitSMul
    (w := fun p => M.period p.2) fun p => (Brid.period_pos M p.2).ne'.isUnit

theorem phcoBasis_mem (p : Σ _ : ι, Fin ν) : phcoBasis M p ∈ M.utranslations := by
  obtain ⟨i, s⟩ := p
  have h : phcoBasis M ⟨i, s⟩ = M.period s • Pi.single i (EuclideanSpace.single s (1 : ℝ)) := by
    rw [phcoBasis, Module.Basis.isUnitSMul_apply, Pi.basis_apply]
    simp
  have h1 : ∀ j t, phcoBasis M ⟨i, s⟩ j t = (if j = i ∧ t = s then 1 else 0 : ℤ) * M.period t := by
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

theorem phco_span_mem {g : Conf ι ν} (hg : g ∈ Submodule.span ℤ (range (phcoBasis M))) :
    g ∈ M.utranslations := by
  have h : Submodule.span ℤ (range (phcoBasis M)) ≤ AddSubgroup.toIntSubmodule M.utranslations := by
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact phcoBasis_mem p
  exact h hg

variable (M) in
/-- Lebesgue measure on a bounded fundamental domain of the lattice of the periods is pushed to a
positive multiple of the Haar measure of the unfolded reduced torus. -/
theorem phco_map_box : ∃ B : Set (Conf ι ν), MeasurableSet B ∧ Bornology.IsBounded B ∧
    ∃ k : ℝ≥0, k ≠ 0 ∧ ((Measure.addHaar : Measure (Conf ι ν)).restrict B).map M.uproj =
      k • (Measure.addHaar : Measure M.UReduced) := by
  have := Brid.compactSpace_uReduced M
  have hmk : Continuous M.uproj := QuotientAddGroup.continuous_mk
  set b := phcoBasis M with hb
  set B := ZSpan.fundamentalDomain b with hB
  have hBm : MeasurableSet B := ZSpan.fundamentalDomain_measurableSet b
  have hBb : Bornology.IsBounded B := ZSpan.fundamentalDomain_isBounded b
  have hB0 : (Measure.addHaar : Measure (Conf ι ν)) B ≠ 0 :=
    ZSpan.measure_fundamentalDomain_ne_zero b
  have hfd := ZSpan.isAddFundamentalDomain' b (Measure.addHaar : Measure (Conf ι ν))
  set κ := ((Measure.addHaar : Measure (Conf ι ν)).restrict B).map M.uproj with hκ
  have hinv : κ.IsAddLeftInvariant := by
    refine ⟨fun x => ?_⟩
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hadd : Measurable fun y : M.UReduced => M.uproj a + y :=
      (continuous_const_add (M.uproj a)).measurable
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply hadd hA, hκ, Measure.map_apply hmk.measurable (hadd hA),
      Measure.map_apply hmk.measurable hA, Measure.restrict_apply (hmk.measurable (hadd hA)),
      Measure.restrict_apply (hmk.measurable hA)]
    have h1 := hfd.vadd_of_comm (G' := Conf ι ν) a
    have hA' : ∀ g : (Submodule.span ℤ (range b)).toAddSubgroup,
        (fun x : Conf ι ν => g +ᵥ x) ⁻¹' (M.uproj ⁻¹' A) = M.uproj ⁻¹' A := by
      intro g
      ext y
      have h2 : M.uproj (g +ᵥ y) = M.uproj y := by
        change M.uproj ((g : Conf ι ν) + y) = _
        rw [add_comm]
        exact Comp.comp_uproj_add (phco_span_mem g.2)
      change M.uproj (g +ᵥ y) ∈ A ↔ M.uproj y ∈ A
      rw [h2]
    have hcount : Countable (Submodule.span ℤ (range b)).toAddSubgroup :=
      inferInstanceAs (Countable (Submodule.span ℤ (range b)))
    rw [hfd.measure_set_eq h1 (hmk.measurable hA) hA',
      ← measure_preimage_add (Measure.addHaar : Measure (Conf ι ν)) a
        (M.uproj ⁻¹' A ∩ (a +ᵥ ZSpan.fundamentalDomain b))]
    congr 1
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
      neg_add_cancel_left]
    rfl
  have hfin : IsFiniteMeasure κ := by
    have : IsFiniteMeasure ((Measure.addHaar : Measure (Conf ι ν)).restrict B) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hBb.measure_lt_top⟩
    exact Measure.isFiniteMeasure_map _ _
  refine ⟨B, hBm, hBb, _, ?_, Measure.isAddLeftInvariant_eq_smul κ
    (Measure.addHaar : Measure M.UReduced)⟩
  intro h0
  have h1 := Measure.isAddLeftInvariant_eq_smul κ (Measure.addHaar : Measure M.UReduced)
  rw [h0, zero_smul] at h1
  have h2 : κ univ = (Measure.addHaar : Measure (Conf ι ν)) B := by
    rw [hκ, Measure.map_apply hmk.measurable MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ]
  rw [h1] at h2
  exact hB0 (by simpa using h2.symm)

/-! ### The Liouville measure as a push-forward -/

theorem phco_measurable_uproj : Measurable M.uproj :=
  (QuotientAddGroup.continuous_mk : Continuous M.uproj).measurable

theorem phco_measurableSet_strict : MeasurableSet {q : Conf ι ν | M.UStrict q} :=
  (Brid.isOpen_uStrict M).measurableSet

theorem phco_mem_interiorStates {q : Conf ι ν} {v : M.velSpace} (hq : M.UStrict q)
    (hv : 0 < M.kinetic v.1) : ((q, v) : M.LState) ∈ M.interiorStates := by
  refine ⟨hq, ?_⟩
  rintro rfl
  simp [kinetic, massInner] at hv

theorem phco_shell_bounded :
    Bornology.IsBounded {v : M.velSpace | 0 < M.kinetic v.1 ∧ M.kinetic v.1 ≤ 1 / 2} :=
  Metric.isBounded_closedBall.subset M.shell_subset_closedBall

variable (M) in
theorem phco_uliouville₀_eq : ∃ D : Set M.LState, MeasurableSet D ∧ Bornology.IsBounded D ∧
    D ⊆ M.interiorStates ∧ ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
      M.uliouville₀ = c • ((Measure.addHaar : Measure M.LState).restrict D).map M.toPhase := by
  obtain ⟨B, hBm, hBb, k, hk, hmap⟩ := phco_map_box M
  set S : Set M.velSpace := {v | 0 < M.kinetic v.1 ∧ M.kinetic v.1 ≤ 1 / 2} with hS
  set B' : Set (Conf ι ν) := B ∩ {q | M.UStrict q} with hB'
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by simpa using hk
  have h1 : (Measure.addHaar : Measure M.UReduced).restrict M.uconfSpace =
      (k : ℝ≥0∞)⁻¹ • ((Measure.addHaar : Measure (Conf ι ν)).restrict B').map M.uproj := by
    have h2 : (Measure.addHaar : Measure M.UReduced) =
        (k : ℝ≥0∞)⁻¹ • ((Measure.addHaar : Measure (Conf ι ν)).restrict B).map M.uproj := by
      rw [hmap, ENNReal.smul_def, smul_smul, ENNReal.inv_mul_cancel hk0 ENNReal.coe_ne_top,
        one_smul]
    conv_lhs => rw [h2]
    rw [Measure.restrict_smul, Measure.restrict_map phco_measurable_uproj
      (Brid.measurableSet_uconfSpace M), Measure.restrict_restrict
      (phco_measurable_uproj (Brid.measurableSet_uconfSpace M))]
    congr 2
    refine Measure.restrict_congr_set ?_
    filter_upwards [Brid.ae_uAdmissible_iff M] with q hq
    change (M.uproj q ∈ M.uconfSpace ∧ q ∈ B) ↔ (q ∈ B ∧ M.UStrict q)
    rw [uproj_mem_uconfSpace, hq, and_comm]
  set c₁ := Measure.addHaarScalarFactor
    ((Measure.addHaar : Measure (Conf ι ν)).prod (Measure.addHaar : Measure M.velSpace))
    (Measure.addHaar : Measure M.LState) with hc₁
  have h3 : (Measure.addHaar : Measure (Conf ι ν)).prod (Measure.addHaar : Measure M.velSpace) =
      c₁ • (Measure.addHaar : Measure M.LState) := Measure.isAddLeftInvariant_eq_smul _ _
  have hc₁0 : (c₁ : ℝ≥0∞) ≠ 0 := by
    simpa using (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'
  refine ⟨B' ×ˢ S, (hBm.inter phco_measurableSet_strict).prod M.measurableSet_shell,
    (hBb.subset inter_subset_left).prod phco_shell_bounded, ?_, (k : ℝ≥0∞)⁻¹ * c₁,
    mul_ne_zero (ENNReal.inv_ne_zero.2 ENNReal.coe_ne_top) hc₁0,
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hk0) ENNReal.coe_ne_top, ?_⟩
  · rintro ⟨q, v⟩ ⟨hq, hv⟩
    exact phco_mem_interiorStates hq.2 hv.1
  · rw [uliouville₀, h1, sphereMeasure, Measure.prod_smul_left,
      Measure.map_prod_map _ _ phco_measurable_uproj M.measurable_toUnitSpeed,
      Measure.prod_restrict, h3, Measure.restrict_smul, Measure.map_smul, ENNReal.smul_def,
      smul_smul]
    · rfl
    · exact (phco_measurable_uproj.prodMap M.measurable_toUnitSpeed).aemeasurable

/-! ### The velocities of a bounded energy -/

theorem phco_kinetic_smul (c : ℝ) (v : M.velSpace) :
    M.kinetic (c • v).1 = c ^ 2 * M.kinetic v.1 := by
  change 1 / 2 * M.massInner (c • v.1) (c • v.1) = c ^ 2 * (1 / 2 * M.massInner v.1 v.1)
  rw [mInner_smul_self]
  ring

/-- The push-forward of the volume of the velocities in a bounded set is at most a multiple of the
measure on the sphere. -/
theorem phco_velocity_le {R : Set M.velSpace} (hR : Bornology.IsBounded R) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ A : Set M.velSpace, MeasurableSet A →
      (Measure.addHaar : Measure M.velSpace) ({v ∈ R | v ≠ 0} ∩ M.toUnitSpeed ⁻¹' A) ≤
        C * M.sphereMeasure A := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ v ∈ R, M.kinetic v.1 ≤ K := by
    have h1 := hR.isCompact_closure.bddAbove_image M.continuous_kinetic.continuousOn
    obtain ⟨K, hK⟩ := h1
    exact ⟨K, fun v hv => hK ⟨v, subset_closure hv, rfl⟩⟩
  set r : ℝ := 1 + 2 * |K| with hr
  have hr1 : 1 ≤ r := by have := abs_nonneg K; linarith
  have hr0 : 0 < r := by linarith
  refine ⟨ENNReal.ofReal |r ^ Module.finrank ℝ M.velSpace|, ENNReal.ofReal_ne_top, fun A hA => ?_⟩
  rw [sphereMeasure, Measure.map_apply M.measurable_toUnitSpeed hA,
    Measure.restrict_apply (M.measurable_toUnitSpeed hA), ← Measure.addHaar_smul]
  refine measure_mono ?_
  rintro v ⟨⟨hvR, hv0⟩, hvA⟩
  refine ⟨r⁻¹ • v, ⟨?_, ?_, ?_⟩, smul_inv_smul₀ hr0.ne' v⟩
  · rw [mem_preimage, Brid.toUnitSpeed_smul (inv_pos.2 hr0)]
    exact hvA
  · rw [phco_kinetic_smul]
    have h1 : 0 < M.massInner v.1 v.1 := mInner_self_pos fun h => hv0 (Subtype.ext h)
    unfold kinetic
    positivity
  · rw [phco_kinetic_smul, inv_pow, inv_mul_le_iff₀ (by positivity)]
    have h1 := hK v hvR
    have h2 := le_abs_self K
    nlinarith

/-- The push-forward of the volume of the positions in a bounded set is at most a multiple of the Haar
measure. -/
theorem phco_position_le {R : Set (Conf ι ν)} (hR : Bornology.IsBounded R) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ A : Set M.UReduced, MeasurableSet A →
      (Measure.addHaar : Measure (Conf ι ν)) (R ∩ M.uproj ⁻¹' A) ≤
        C * (Measure.addHaar : Measure M.UReduced) A := by
  have := Brid.compactSpace_uReduced M
  obtain ⟨K, hK⟩ := hR.subset_closedBall 0
  refine phco_quotient_le M.utranslations (B' := Metric.closedBall 0 (K + 1))
    (Q := Metric.ball 0 1) Metric.isOpen_ball ⟨0, by simp⟩ Metric.isClosed_closedBall.measurableSet
    measure_closedBall_lt_top.ne fun b hb g hg => ?_
  have h1 := hK hb
  rw [mem_closedBall_zero_iff] at h1 ⊢
  rw [mem_ball_zero_iff] at hg
  linarith [norm_sub_le b g]

/-! ### The comparison -/

/-- The normalized Liouville measure is a multiple of the volume of the lifted states in a bounded
measurable set of interior states, and the volume in every bounded set is bounded by a multiple of
the Liouville measure. -/
theorem phase_compare (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) :
    (∃ D : Set M.LState, MeasurableSet D ∧ Bornology.IsBounded D ∧ D ⊆ M.interiorStates ∧
      ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ A : Set M.UPhase, MeasurableSet A →
        M.uliouville A = c * (Measure.addHaar : Measure M.LState) (D ∩ M.toPhase ⁻¹' A)) ∧
    ∀ D : Set M.LState, MeasurableSet D → Bornology.IsBounded D → D ⊆ M.interiorStates →
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ A : Set M.UPhase, MeasurableSet A →
        (Measure.addHaar : Measure M.LState) (D ∩ M.toPhase ⁻¹' A) ≤ C * M.uliouville A := by
  have hmeas := Brid.measurable_toPhase (M := M)
  have htop := Brid.uliouville₀_univ_ne_top M
  constructor
  · obtain ⟨D, hDm, hDb, hDi, c, hc0, hct, h⟩ := phco_uliouville₀_eq M
    have h1 : ∀ A : Set M.UPhase, MeasurableSet A →
        M.uliouville₀ A = c * (Measure.addHaar : Measure M.LState) (D ∩ M.toPhase ⁻¹' A) := by
      intro A hA
      rw [h, smul_apply, smul_eq_mul, Measure.map_apply hmeas hA,
        Measure.restrict_apply (hmeas hA), inter_comm]
    refine ⟨D, hDm, hDb, hDi, ?_⟩
    by_cases h0 : M.uliouville₀ univ = 0
    · refine ⟨1, one_ne_zero, ENNReal.one_ne_top, fun A hA => ?_⟩
      have h2 : M.uliouville₀ A = 0 := measure_mono_null (subset_univ _) h0
      rw [Brid.uliouville_eq_zero_iff.2 h2, one_mul]
      rw [h1 A hA] at h2
      exact ((mul_eq_zero.1 h2).resolve_left hc0).symm
    · refine ⟨(M.uliouville₀ univ)⁻¹ * c, mul_ne_zero (ENNReal.inv_ne_zero.2 htop) hc0,
        ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 h0) hct, fun A hA => ?_⟩
      rw [uliouville, smul_apply, smul_eq_mul, h1 A hA, mul_assoc]
  · intro D hDm hDb hDi
    set R₁ : Set (Conf ι ν) := Prod.fst '' D with hR₁
    set R₂ : Set M.velSpace := Prod.snd '' D with hR₂
    obtain ⟨C₁, hC₁, h1⟩ := phco_position_le (M := M) hDb.image_fst
    obtain ⟨C₂, hC₂, h2⟩ := phco_velocity_le hDb.image_snd
    set c₁ := Measure.addHaarScalarFactor (Measure.addHaar : Measure M.LState)
      ((Measure.addHaar : Measure (Conf ι ν)).prod (Measure.addHaar : Measure M.velSpace)) with hc₁
    have h3 : (Measure.addHaar : Measure M.LState) =
        c₁ • (Measure.addHaar : Measure (Conf ι ν)).prod (Measure.addHaar : Measure M.velSpace) :=
      Measure.isAddLeftInvariant_eq_smul _ _
    set R₁' : Set (Conf ι ν) := R₁ ∩ {q | M.UStrict q} with hR₁'
    set R₂' : Set M.velSpace := {v ∈ R₂ | v ≠ 0} with hR₂'
    have h4 : ((Measure.addHaar : Measure (Conf ι ν)).restrict R₁').map M.uproj ≤
        C₁ • (Measure.addHaar : Measure M.UReduced).restrict M.uconfSpace := by
      refine Measure.le_iff.2 fun A hA => ?_
      rw [Measure.map_apply phco_measurable_uproj hA,
        Measure.restrict_apply (phco_measurable_uproj hA), smul_apply, smul_eq_mul,
        Measure.restrict_apply hA]
      refine (measure_mono ?_).trans (h1 _ (hA.inter (Brid.measurableSet_uconfSpace M)))
      rintro q ⟨hqA, hq, hqs⟩
      exact ⟨hq, hqA, interior_subset ((Comp.comp_strict_iff_mem q).1 hqs)⟩
    have h5 : ((Measure.addHaar : Measure M.velSpace).restrict R₂').map M.toUnitSpeed ≤
        C₂ • M.sphereMeasure := by
      refine Measure.le_iff.2 fun A hA => ?_
      rw [Measure.map_apply M.measurable_toUnitSpeed hA,
        Measure.restrict_apply (M.measurable_toUnitSpeed hA), smul_apply, smul_eq_mul, inter_comm]
      exact h2 A hA
    have : IsFiniteMeasure ((Measure.addHaar : Measure M.UReduced).restrict M.uconfSpace) := by
      have := Brid.compactSpace_uReduced M
      infer_instance
    have hfin : IsFiniteMeasure (C₂ • M.sphereMeasure) := Measure.smul_finite _ hC₂
    refine ⟨c₁ * (C₁ * (C₂ * M.uliouville₀ univ)), ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.mul_ne_top hC₁ (ENNReal.mul_ne_top hC₂ htop)), fun A hA => ?_⟩
    have h6 : M.uliouville₀ A = M.uliouville₀ univ * M.uliouville A := by
      by_cases h0 : M.uliouville₀ univ = 0
      · rw [h0, zero_mul]
        exact measure_mono_null (subset_univ _) h0
      · rw [uliouville, smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel h0 htop,
          one_mul]
    calc (Measure.addHaar : Measure M.LState) (D ∩ M.toPhase ⁻¹' A)
        ≤ (Measure.addHaar : Measure M.LState) (M.toPhase ⁻¹' A ∩ R₁' ×ˢ R₂') := by
          refine measure_mono ?_
          rintro x ⟨hx, hxA⟩
          exact ⟨hxA, ⟨⟨x, hx, rfl⟩, (hDi hx).1⟩, ⟨x, hx, rfl⟩, (hDi hx).2⟩
      _ = c₁ * ((((Measure.addHaar : Measure (Conf ι ν)).restrict R₁').map M.uproj).prod
            (((Measure.addHaar : Measure M.velSpace).restrict R₂').map M.toUnitSpeed)) A := by
          rw [Measure.map_prod_map _ _ phco_measurable_uproj M.measurable_toUnitSpeed,
            Measure.prod_restrict]
          change _ = c₁ * (Measure.map M.toPhase _) A
          rw [Measure.map_apply hmeas hA, Measure.restrict_apply (hmeas hA), h3, smul_apply,
            ENNReal.smul_def, smul_eq_mul]
      _ ≤ c₁ * ((C₁ • (Measure.addHaar : Measure M.UReduced).restrict M.uconfSpace).prod
            (C₂ • M.sphereMeasure)) A := by
          gcongr
      _ = c₁ * (C₁ * (C₂ * M.uliouville₀ univ)) * M.uliouville A := by
          have h7 : (C₁ • (Measure.addHaar : Measure M.UReduced).restrict M.uconfSpace).prod
              (C₂ • M.sphereMeasure) = C₁ • C₂ • M.uliouville₀ := by
            rw [Measure.prod_smul_left, uliouville₀]
            congr 1
            refine Measure.ext fun F hF => ?_
            rw [Measure.prod_apply hF, smul_apply, Measure.prod_apply hF, smul_eq_mul,
              ← lintegral_const_mul _ (measurable_measure_prodMk_left hF)]
            rfl
          rw [h7, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, h6]
          ring

/-! ### The layer over a wall -/

theorem phco_massNorm_sq (v : Conf ι ν) : M.massNorm v ^ 2 = M.massInner v v :=
  Real.sq_sqrt (mInner_self_nonneg v)

theorem phco_kinetic_eq (v : Conf ι ν) : M.kinetic v = M.massNorm v ^ 2 / 2 := by
  rw [phco_massNorm_sq, kinetic]; ring

theorem phco_massNorm_nonneg (v : Conf ι ν) : 0 ≤ M.massNorm v := Real.sqrt_nonneg _

theorem phco_massNorm_eq {v w : Conf ι ν} (h : M.kinetic v = M.kinetic w) :
    M.massNorm v = M.massNorm w := by
  rw [phco_kinetic_eq, phco_kinetic_eq] at h
  exact (pow_left_inj₀ (phco_massNorm_nonneg v) (phco_massNorm_nonneg w) two_ne_zero).1
    (by linarith)

theorem phco_pos {x : M.LState} (hx : x ∈ M.interiorStates) : 0 < M.massNorm x.2.1 :=
  Comp.comp_massNorm_pos fun h => hx.2 (Subtype.ext h)

/-- The image of an open set of interior states, cut down to one speed, is measurable. -/
theorem phco_measurable_image {O : Set M.LState} (hO : IsOpen O) (hOi : O ⊆ M.interiorStates)
    {x₁ : M.LState} (hx : x₁ ∈ M.interiorStates) :
    MeasurableSet (M.toPhase '' {x ∈ O | M.kinetic x.2.1 = M.kinetic x₁.2.1}) := by
  set b := M.massNorm x₁.2.1 with hb
  have hb0 : 0 < b := phco_pos hx
  have hP : IsOpenMap (Prod.map M.uproj (id : M.velSpace → M.velSpace)) :=
    (QuotientAddGroup.isOpenMap_coe : IsOpenMap M.uproj).prodMap IsOpenMap.id
  have hcont : Continuous fun y : M.UPhase => (y.1, b • y.2) := by fun_prop
  have h : M.toPhase '' {x ∈ O | M.kinetic x.2.1 = M.kinetic x₁.2.1} =
      {y : M.UPhase | M.kinetic y.2.1 = 1 / 2} ∩ (fun y : M.UPhase => (y.1, b • y.2)) ⁻¹'
        (Prod.map M.uproj (id : M.velSpace → M.velSpace) '' O) := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxO, hk⟩, rfl⟩
      have hx0 := phco_pos (hOi hxO)
      have h1 : M.massNorm x.2.1 = b := phco_massNorm_eq hk
      refine ⟨M.kinetic_toUnitSpeed (by rw [phco_kinetic_eq]; positivity), x, hxO, ?_⟩
      refine Prod.ext rfl ?_
      change x.2 = b • ((M.massNorm x.2.1)⁻¹ • x.2)
      rw [h1, smul_inv_smul₀ hb0.ne']
    · rintro ⟨hy, x, hxO, hxy⟩
      have h1 : M.uproj x.1 = y.1 := congrArg Prod.fst hxy
      have h2 : x.2 = b • y.2 := congrArg Prod.snd hxy
      have h3 : M.massNorm y.2.1 = 1 := by
        have h4 : M.kinetic y.2.1 = 1 / 2 := hy
        rw [phco_kinetic_eq] at h4
        exact (pow_left_inj₀ (phco_massNorm_nonneg _) zero_le_one two_ne_zero).1 (by linarith)
      refine ⟨x, ⟨hxO, ?_⟩, Prod.ext h1 ?_⟩
      · rw [h2, phco_kinetic_smul, phco_kinetic_eq, phco_kinetic_eq, h3]
        ring
      · change M.toUnitSpeed x.2 = y.2
        rw [h2, Comp.comp_toUnitSpeed_smul hb0, toUnitSpeed, h3, inv_one, one_smul]
  rw [h]
  exact (measurableSet_eq_fun (M.continuous_kinetic.measurable.comp measurable_snd)
    measurable_const).inter (hcont.measurable (hP _ hO).measurableSet)

variable (M) in
/-- The state with the same position and direction and with the speed `b`. -/
@[expose] noncomputable def phcoSpeed (b : ℝ) (x : M.LState) : M.LState :=
  (x.1, (b / M.massNorm x.2.1) • x.2)

theorem phcoSpeed_self {x : M.LState} (hx : x ∈ M.interiorStates) :
    phcoSpeed M (M.massNorm x.2.1) x = x := by
  rw [phcoSpeed, div_self (phco_pos hx).ne', one_smul]

theorem phcoSpeed_toPhase {b : ℝ} (hb : 0 < b) {x : M.LState} (hx : x ∈ M.interiorStates) :
    M.toPhase (phcoSpeed M b x) = M.toPhase x :=
  Prod.ext rfl (Comp.comp_toUnitSpeed_smul (div_pos hb (phco_pos hx)) x.2)

theorem phcoSpeed_kinetic (b : ℝ) {x : M.LState} (hx : x ∈ M.interiorStates) :
    M.kinetic (phcoSpeed M b x).2.1 = b ^ 2 / 2 := by
  have h := (phco_pos hx).ne'
  change M.kinetic ((b / M.massNorm x.2.1) • x.2).1 = _
  rw [phco_kinetic_smul, phco_kinetic_eq]
  field_simp

theorem phco_contDiffAt_speed (b : ℝ) {x : M.LState} (hx : x ∈ M.interiorStates) :
    ContDiffAt ℝ 1 (phcoSpeed M b) x := by
  have h1 : ContDiff ℝ 1 fun y : M.LState => y.2.1 :=
    M.velSpace.subtypeL.contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ 1 fun y : M.LState => M.massInner y.2.1 y.2.1 := by
    unfold massInner
    refine ContDiff.sum fun i _ => contDiff_const.mul ?_
    have h3 : ContDiff ℝ 1 fun y : M.LState => y.2.1 i := contDiff_pi.1 h1 i
    exact h3.inner ℝ h3
  have h3 : ContDiffAt ℝ 1 (fun y : M.LState => M.massNorm y.2.1) x := by
    unfold massNorm
    exact h2.contDiffAt.sqrt (mInner_self_pos fun h => hx.2 (Subtype.ext h)).ne'
  exact contDiffAt_fst.prodMk ((contDiffAt_const.div h3 (phco_pos hx).ne').smul contDiffAt_snd)

/-- Along a tangent vector whose velocity component is orthogonal to the velocity the change to a fixed
speed has the identity as its derivative. -/
theorem phco_hasDerivAt_speed {x : M.LState} (hx : x ∈ M.interiorStates) {ξ : M.LState}
    (h : M.massInner ξ.2.1 x.2.1 = 0) :
    HasDerivAt (fun t : ℝ => phcoSpeed M (M.massNorm x.2.1) (x + t • ξ)) ξ 0 := by
  set b := M.massNorm x.2.1 with hb
  have hb0 : 0 < b := phco_pos hx
  set W := M.massInner ξ.2.1 ξ.2.1 with hW
  have h1 : ∀ t : ℝ, M.massNorm (x + t • ξ).2.1 = √(b ^ 2 + t ^ 2 * W) := by
    intro t
    have h2 : (x + t • ξ).2.1 = x.2.1 + t • ξ.2.1 := rfl
    rw [massNorm, h2, mInner_add_left, mInner_add_right, mInner_add_right, mInner_smul_left,
      mInner_smul_left, mInner_smul_right, mInner_smul_right, mInner_comm x.2.1 ξ.2.1, h, hb,
      phco_massNorm_sq]
    congr 1
    ring
  have h2 : HasDerivAt (fun t : ℝ => b ^ 2 + t ^ 2 * W) 0 0 := by
    have h3 := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const W).const_add (b ^ 2)
    simpa using h3
  have h3 : HasDerivAt (fun t : ℝ => b / √(b ^ 2 + t ^ 2 * W)) 0 0 := by
    have h4 := (hasDerivAt_const (0 : ℝ) b).fun_div (h2.sqrt (by simp [hb0.ne']))
      (by simp [hb0.ne', Real.sqrt_sq hb0.le])
    simpa using h4
  have h7 : HasDerivAt (fun t : ℝ => (x + t • ξ).1) ξ.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ.1).const_add x.1
  have h8 : HasDerivAt (fun t : ℝ => (x + t • ξ).2) ξ.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ.2).const_add x.2
  have h5 := h7.prodMk (h3.fun_smul h8)
  have h6 : (fun t : ℝ => phcoSpeed M b (x + t • ξ)) =
      fun t : ℝ => ((x + t • ξ).1, (b / √(b ^ 2 + t ^ 2 * W)) • (x + t • ξ).2) := by
    funext t
    rw [phcoSpeed, h1]
  rw [h6]
  convert h5 using 1
  refine Prod.ext rfl ?_
  simp [Real.sqrt_sq hb0.le, hb0.ne']

/-- The layer between the heights `δ/2` and `δ` over a wall is a measurable set of the phase space, and
its measure is at least a multiple of `δ`. All states of the layer are taken with the same speed. -/
theorem layer_lower (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {T : ℝ → M.UPhase → M.UPhase}
    {W : Set M.LState} {φ : M.LState → ℝ} {n : M.LState → Conf ι ν × Conf ι ν}
    (hw : IsWall T W φ n) {x₁ : M.LState} (hx : x₁ ∈ W) (h0 : φ x₁ = 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hρW : Metric.ball x₁ ρ ⊆ W) :
    ∃ c > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo 0 δ₀,
      MeasurableSet (M.toPhase '' {x ∈ Metric.ball x₁ ρ |
        M.kinetic x.2.1 = M.kinetic x₁.2.1 ∧ δ / 2 < φ x ∧ φ x < δ}) ∧
      ENNReal.ofReal (c * δ) ≤ M.uliouville (M.toPhase '' {x ∈ Metric.ball x₁ ρ |
        M.kinetic x.2.1 = M.kinetic x₁.2.1 ∧ δ / 2 < φ x ∧ φ x < δ}) := by
  have hi : x₁ ∈ M.interiorStates := hw.subset hx
  have hball : Metric.ball x₁ ρ ⊆ M.interiorStates := hρW.trans hw.subset
  set b := M.massNorm x₁.2.1 with hb
  have hb0 : 0 < b := phco_pos hi
  -- the layer is measurable
  have hmeas : ∀ δ, MeasurableSet (M.toPhase '' {x ∈ Metric.ball x₁ ρ |
      M.kinetic x.2.1 = M.kinetic x₁.2.1 ∧ δ / 2 < φ x ∧ φ x < δ}) := by
    intro δ
    have hO : IsOpen (Metric.ball x₁ ρ ∩ φ ⁻¹' Ioo (δ / 2) δ) :=
      (hw.smooth.continuousOn.mono hρW).isOpen_inter_preimage Metric.isOpen_ball isOpen_Ioo
    convert phco_measurable_image hO (inter_subset_left.trans hball) hi using 2
    ext x
    exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
  -- the function of the wall at the fixed speed
  have hself : phcoSpeed M b x₁ = x₁ := phcoSpeed_self hi
  have hσ := phco_contDiffAt_speed b hi
  have hφ : ContDiffAt ℝ 1 φ x₁ :=
    (hw.smooth.contDiffAt (hw.isOpen.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  have hψ : ContDiffAt ℝ 1 (fun x => φ (phcoSpeed M b x)) x₁ := by
    refine ContDiffAt.comp (g := φ) x₁ ?_ hσ
    rwa [hself]
  have hstrict := hψ.hasStrictFDerivAt_fderiv one_ne_zero
  obtain ⟨hn0, hz, hwz, -, hwV, hd⟩ := hw.conormal x₁ hx h0
  set ξ : M.LState := ((n x₁).1, ⟨(n x₁).2, hwz⟩) with hξ
  have hpos : 0 < fderiv ℝ φ x₁ ξ := by
    rw [hd]
    have h1 := mInner_self_nonneg (M := M) (n x₁).1
    have h2 := mInner_self_nonneg (M := M) (n x₁).2
    by_cases h3 : (n x₁).1 = 0
    · have h4 : (n x₁).2 ≠ 0 := fun h => hn0 (Prod.ext h3 h)
      exact add_pos_of_nonneg_of_pos h1 (mInner_self_pos h4)
    · exact add_pos_of_pos_of_nonneg (mInner_self_pos h3) h2
  have hder : fderiv ℝ (fun x => φ (phcoSpeed M b x)) x₁ ξ = fderiv ℝ φ x₁ ξ := by
    have h4 : HasDerivAt (fun t : ℝ => x₁ + t • ξ) ξ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add x₁
    have h5 := hstrict.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h4 (by simp)
    have h6 := (hφ.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (phco_hasDerivAt_speed hi (ξ := ξ) hwV) (by simp [← hb, hself])
    exact h5.unique h6
  have hone : fderiv ℝ (fun x => φ (phcoSpeed M b x)) x₁ ((fderiv ℝ φ x₁ ξ)⁻¹ • ξ) = 1 := by
    rw [map_smul, hder, smul_eq_mul, inv_mul_cancel₀ hpos.ne']
  have hU : {x : M.LState | x ∈ Metric.ball x₁ ρ ∧ phcoSpeed M b x ∈ Metric.ball x₁ ρ} ∈ 𝓝 x₁ := by
    have h1 : phcoSpeed M b ⁻¹' Metric.ball x₁ ρ ∈ 𝓝 x₁ :=
      hσ.continuousAt.preimage_mem_nhds (by rw [hself]; exact Metric.ball_mem_nhds _ hρ)
    exact inter_mem (Metric.ball_mem_nhds _ hρ) h1
  obtain ⟨c, hc, δ₀, hδ₀, hlayer⟩ := phco_layer (Measure.addHaar : Measure M.LState) hstrict
    (by simp only [hself, h0]) hone hU
  obtain ⟨C, hC, hcmp⟩ := (phase_compare (M := M) hν hN).2 (Metric.ball x₁ ρ)
    Metric.isOpen_ball.measurableSet Metric.isBounded_ball hball
  have hC1 : 0 < C.toReal + 1 := by have := ENNReal.toReal_nonneg (a := C); linarith
  refine ⟨c / (C.toReal + 1), by positivity, δ₀, hδ₀, fun δ hδ => ⟨hmeas δ, ?_⟩⟩
  have h1 : ENNReal.ofReal (c * δ) ≤ ENNReal.ofReal (C.toReal + 1) *
      M.uliouville (M.toPhase '' {x ∈ Metric.ball x₁ ρ |
        M.kinetic x.2.1 = M.kinetic x₁.2.1 ∧ δ / 2 < φ x ∧ φ x < δ}) := by
    refine (hlayer δ hδ).trans ((measure_mono ?_).trans ((hcmp _ (hmeas δ)).trans ?_))
    · rintro x ⟨⟨hx1, hx2⟩, hx3⟩
      refine ⟨hx1, phcoSpeed M b x, ⟨hx2, ?_, hx3⟩, phcoSpeed_toPhase hb0 (hball hx1)⟩
      rw [phcoSpeed_kinetic b (hball hx1), phco_kinetic_eq]
    · gcongr
      exact (ENNReal.le_ofReal_iff_toReal_le hC hC1.le).2 (by linarith)
  have h2 : ENNReal.ofReal (c * δ) =
      ENNReal.ofReal (C.toReal + 1) * ENNReal.ofReal (c / (C.toReal + 1) * δ) := by
    rw [← ENNReal.ofReal_mul hC1.le]
    congr 1
    field_simp
  rw [h2] at h1
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hC1).ne' ENNReal.ofReal_ne_top).1 h1

end Phco

alias phase_compare := Phco.phase_compare
alias layer_lower := Phco.layer_lower

end Model

end HardBallsBox
