-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.ReductionBase
public import HardBallsBox.Proofs.Slices
public import HardBallsBox.Proofs.SingularChart
public import HardBallsBox.Proofs.OutgoingSufficient

/-!
# Hypersurfaces in products

An analytic hypersurface `φ = 0` in a product `E₁ × E₂`. Where the conormal has a component in the
second factor, the first component of the points is generic. Where it has none on an open part, the
hypersurface is locally a product of a hypersurface in `E₁` with an open set in `E₂`, so that the
second component is free.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal ContDiff

namespace Model

namespace Ffac

/-- Near a point where the derivative of `φ` does not vanish on the kernel of `p`, the map `p` has a
Lipschitz inverse on the level sets of `φ`. -/
private theorem ffac_level {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → ℝ} {x₀ : E}
    {φ' : E →L[ℝ] ℝ} (hφ : HasStrictFDerivAt φ φ' x₀) (p : E →L[ℝ] F)
    (hp : ∀ v, p v = 0 → φ' v = 0 → v = 0) :
    ∃ K : ℝ≥0, ∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧ ∀ x ∈ U, ∀ y ∈ U, φ x = φ y →
      dist x y ≤ K * dist (p x) (p y) := by
  obtain ⟨K, hK, hanti⟩ := (LinearMap.exists_antilipschitzWith
    ((p.prod φ' : E →L[ℝ] F × ℝ) : E →ₗ[ℝ] F × ℝ) (by
      rw [LinearMap.ker_eq_bot']
      intro v hv
      have hv' : (p v, φ' v) = 0 := hv
      exact hp v (congrArg Prod.fst hv') (congrArg Prod.snd hv')))
  have hKpos : (0 : ℝ) < K := hK
  have hbound : ∀ v, ‖v‖ ≤ K * max ‖p v‖ |φ' v| := fun v => by
    have := hanti.le_mul_dist v 0
    rw [dist_zero_right, map_zero, dist_zero_right] at this
    exact this
  have hlo := hφ.isLittleO.def (show (0 : ℝ) < 1 / (2 * K) by positivity)
  rw [nhds_prod_eq] at hlo
  obtain ⟨V, hV, hVV⟩ := (eventually_prod_self_iff'.1 hlo)
  obtain ⟨U, hUV, hU, hxU⟩ := mem_nhds_iff.1 hV
  refine ⟨2 * K, U, hU, hxU, fun x hx y hy hxy => ?_⟩
  have h1 := hVV x (hUV hx) y (hUV hy)
  simp only [hxy, sub_self, zero_sub, norm_neg, Real.norm_eq_abs] at h1
  have h2 := hbound (x - y)
  have h3 : K * |φ' (x - y)| ≤ ‖x - y‖ / 2 := by
    calc K * |φ' (x - y)| ≤ K * (1 / (2 * K) * ‖x - y‖) := by gcongr
      _ = ‖x - y‖ / 2 := by field_simp
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  push_cast
  rcases le_total ‖p (x - y)‖ |φ' (x - y)| with h | h
  · rw [max_eq_right h] at h2
    have h4 : ‖x - y‖ ≤ 0 := by linarith [norm_nonneg (x - y)]
    exact h4.trans (by positivity)
  · rw [max_eq_left h] at h2
    have : (0 : ℝ) ≤ K * ‖p (x - y)‖ := by positivity
    linarith

/-- A set is null when its image under a map with a Lipschitz inverse is null. -/
private theorem ffac_image_null {E F : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace F] [MeasurableSpace F] [BorelSpace F] {s : Set E} {p : E → F} {K : ℝ≥0}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ K * dist (p x) (p y)) {d : ℝ} (hd : 0 ≤ d)
    (h0 : μH[d] (p '' s) = 0) : μH[d] s = 0 := by
  have hanti : AntilipschitzWith K (fun x : s => p x) :=
    AntilipschitzWith.of_le_mul_dist fun x y => h x x.2 y y.2
  have h1 := hanti.le_hausdorffMeasure_image hd univ
  have h2 : (fun x : s => p x) '' univ = p '' s := by
    rw [image_univ, image_eq_range]
  rw [h2, h0, mul_zero, nonpos_iff_eq_zero] at h1
  have h3 := (isometry_subtype_coe (s := s)).hausdorffMeasure_image (Or.inl hd) univ
  rw [h1, image_univ, Subtype.range_coe] at h3
  exact h3

/-- A linear map onto a coordinate space with a given line as kernel. -/
private theorem ffac_projection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ξ : E} (hξ : ξ ≠ 0) :
    ∃ (m : ℕ) (p : E →L[ℝ] (Fin m → ℝ)), Module.finrank ℝ E = m + 1 ∧
      ∀ v, p v = 0 → ∃ a : ℝ, v = a • ξ := by
  have h1 : Module.finrank ℝ (E ⧸ Submodule.span ℝ {ξ}) + 1 = Module.finrank ℝ E := by
    have := Submodule.finrank_quotient_add_finrank (Submodule.span ℝ {ξ})
    rwa [finrank_span_singleton hξ] at this
  set m := Module.finrank ℝ (E ⧸ Submodule.span ℝ {ξ}) with hm
  let e : (E ⧸ Submodule.span ℝ {ξ}) ≃ₗ[ℝ] (Fin m → ℝ) := LinearEquiv.ofFinrankEq _ _ (by simp [hm])
  refine ⟨m, LinearMap.toContinuousLinearMap (e.toLinearMap.comp (Submodule.mkQ _)), h1.symm,
    fun v hv => ?_⟩
  have hv' : e (Submodule.Quotient.mk v) = 0 := hv
  rw [LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at hv'
  obtain ⟨a, ha⟩ := hv'
  exact ⟨a, ha.symm⟩

section Products

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]

/-- The zeros in an open set of a function that is continuous there form a measurable set. -/
private theorem ffac_measurable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {V : Set X} (hV : IsOpen V) {φ : X → ℝ} (hφ : ContinuousOn φ V) :
    MeasurableSet {x ∈ V | φ x = 0} := by
  have hopen : IsOpen (V ∩ φ ⁻¹' {0}ᶜ) := hφ.isOpen_inter_preimage hV isOpen_compl_singleton
  have hSeq : {x ∈ V | φ x = 0} = V \ (V ∩ φ ⁻¹' {0}ᶜ) := by
    ext y
    simp only [mem_setOf_eq, Set.mem_sdiff, mem_inter_iff, mem_preimage, mem_compl_iff,
      mem_singleton_iff, not_and, not_not]
    tauto
  rw [hSeq]
  exact hV.measurableSet.diff hopen.measurableSet

/-- The case of a product: the second component is free. -/
private theorem ffac_product (μ₂ : Measure E₂) [μ₂.IsAddHaarMeasure] {φ : E₁ × E₂ → ℝ}
    {U₁ : Set E₁} {U₂ : Set E₂} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hφc : ContinuousOn φ (U₁ ×ˢ U₂)) {x₀ : E₁ × E₂} (hx₀ : x₀ ∈ U₁ ×ˢ U₂)
    (hφ : ContDiffAt ℝ 1 φ x₀) {ξ : E₁} (hξ : fderiv ℝ φ x₀ (ξ, 0) ≠ 0)
    (hprod : ∀ a ∈ U₁, ∀ b ∈ U₂, ∀ b' ∈ U₂, φ (a, b) = 0 → φ (a, b') = 0)
    {A : Set (E₁ × E₂)} (hA : MeasurableSet A) {b₀ : E₂} (hb₀ : b₀ ∈ U₂)
    (hZ : μH[(Module.finrank ℝ E₁ : ℝ) - 1]
      {a ∈ U₁ | φ (a, b₀) = 0 ∧ μ₂ {y | (a, y) ∈ A} ≠ 0} = 0) :
    ∃ O ∈ 𝓝 x₀, μH[(Module.finrank ℝ (E₁ × E₂) : ℝ) - 1] {x ∈ O | φ x = 0 ∧ x ∈ A} = 0 := by
  have : ProperSpace E₁ := FiniteDimensional.proper_real E₁
  have : ProperSpace E₂ := FiniteDimensional.proper_real E₂
  have : SecondCountableTopology E₁ := secondCountable_of_proper
  have : SecondCountableTopology E₂ := secondCountable_of_proper
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    exact hξ (by simp [show ((0 : E₁), (0 : E₂)) = 0 from rfl])
  obtain ⟨m, p₁, hm, hp₁⟩ := ffac_projection hξ0
  have hstrict : HasStrictFDerivAt φ (fderiv ℝ φ x₀) x₀ :=
    hφ.hasStrictFDerivAt' ((hφ.differentiableAt one_ne_zero).hasFDerivAt) one_ne_zero
  let p : E₁ × E₂ →L[ℝ] (Fin m → ℝ) × E₂ :=
    (p₁.comp (ContinuousLinearMap.fst ℝ E₁ E₂)).prod (ContinuousLinearMap.snd ℝ E₁ E₂)
  have hpv : ∀ v : E₁ × E₂, p v = (p₁ v.1, v.2) := fun v => rfl
  obtain ⟨K, U, hU, hxU, hK⟩ := ffac_level hstrict p (fun v hv hv' => by
    rw [hpv, Prod.mk_eq_zero] at hv
    obtain ⟨a, ha⟩ := hp₁ _ hv.1
    have hv2 : v = a • (ξ, (0 : E₂)) := by
      rw [Prod.smul_mk, smul_zero, ← ha, ← hv.2]
    rw [hv2, map_smul, smul_eq_mul, mul_eq_zero, or_iff_left hξ] at hv'
    rw [hv2, hv', zero_smul])
  obtain ⟨V₁, V₂, hV₁, hxV₁, hV₂, hxV₂, hV⟩ := mem_nhds_prod_iff'.1
    ((hU.inter (hU₁.prod hU₂)).mem_nhds ⟨hxU, hx₀⟩)
  have hVo : IsOpen (V₁ ×ˢ V₂) := hV₁.prod hV₂
  refine ⟨V₁ ×ˢ V₂, hVo.mem_nhds ⟨hxV₁, hxV₂⟩, ?_⟩
  set B : Set (E₁ × E₂) := {x ∈ V₁ ×ˢ V₂ | φ x = 0 ∧ x ∈ A} with hBdef
  have hB : MeasurableSet B := by
    have h1 : B = {x ∈ V₁ ×ˢ V₂ | φ x = 0} ∩ A := by
      ext x
      simp only [hBdef, mem_setOf_eq, mem_inter_iff, and_assoc]
    rw [h1]
    exact (ffac_measurable hVo (hφc.mono fun x hx => (hV hx).2)).inter hA
  have hanti : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ K * dist (p x) (p y) := fun x hx y hy =>
    hK x (hV hx.1).1 y (hV hy.1).1 (hx.2.1.trans hy.2.1.symm)
  have hdim : (Module.finrank ℝ (E₁ × E₂) : ℝ) - 1 = (Module.finrank ℝ ((Fin m → ℝ) × E₂) : ℝ) := by
    rw [Module.finrank_prod, Module.finrank_prod, hm, Module.finrank_fin_fun]
    push_cast
    ring
  rw [hdim]
  refine ffac_image_null hanti (Nat.cast_nonneg _) ?_
  have hmeas : MeasurableSet (p '' B) := by
    refine hB.image_of_continuousOn_injOn p.continuous.continuousOn ?_
    intro x hx y hy hxy
    have h1 := hanti x hx y hy
    rw [hxy, dist_self, mul_zero] at h1
    exact dist_le_zero.1 h1
  have : ((volume : Measure (Fin m → ℝ)).prod μ₂).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume μ₂
  refine (Measure.absolutelyContinuous_isAddHaarMeasure _ ((volume : Measure (Fin m → ℝ)).prod μ₂)) ?_
  rw [Measure.measure_prod_null hmeas]
  have hdim1 : (Module.finrank ℝ E₁ : ℝ) - 1 = m := by
    rw [hm]
    push_cast
    ring
  rw [hdim1] at hZ
  have h2 : (μH[(m : ℝ)] : Measure (Fin m → ℝ)) = volume := by
    simpa using hausdorffMeasure_pi_real (ι := Fin m)
  have h3 : volume (p₁ '' {a ∈ U₁ | φ (a, b₀) = 0 ∧ μ₂ {y | (a, y) ∈ A} ≠ 0}) = 0 := by
    have h4 := p₁.lipschitzWith.hausdorffMeasure_image_le (Nat.cast_nonneg m)
      {a ∈ U₁ | φ (a, b₀) = 0 ∧ μ₂ {y | (a, y) ∈ A} ≠ 0}
    rw [hZ, mul_zero, h2] at h4
    exact nonpos_iff_eq_zero.1 h4
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with u hu
  by_cases hne : ∃ x ∈ B, p₁ x.1 = u
  · obtain ⟨x, hx, hxu⟩ := hne
    have hxU₁ : x.1 ∈ U₁ := (hV hx.1).2.1
    have hzero : μ₂ {y | (x.1, y) ∈ A} = 0 := by
      by_contra h
      exact hu ⟨x.1, ⟨hxU₁, hprod _ hxU₁ x.2 (hV hx.1).2.2 _ hb₀ hx.2.1, h⟩, hxu⟩
    refine measure_mono_null ?_ hzero
    rintro b ⟨x', hx', hx'u⟩
    rw [hpv, Prod.mk.injEq] at hx'u
    have hb : b ∈ V₂ := hx'u.2 ▸ hx'.1.2
    have hb2 : b ∈ U₂ := hx'u.2 ▸ (hV hx'.1).2.2
    have h5 : ((x.1, b) : E₁ × E₂) ∈ V₁ ×ˢ V₂ := ⟨hx.1.1, hb⟩
    have h6 : φ (x.1, b) = 0 := hprod _ hxU₁ x.2 (hV hx.1).2.2 _ hb2 hx.2.1
    have h7 := hK (x.1, b) (hV h5).1 x' (hV hx'.1).1 (h6.trans hx'.2.1.symm)
    rw [hpv, hpv, hxu, hx'u.1, hx'u.2, dist_self, mul_zero] at h7
    have h8 : ((x.1, b) : E₁ × E₂) = x' := dist_le_zero.1 h7
    change (x.1, b) ∈ A
    rw [h8]
    exact hx'.2.2
  · refine measure_mono_null (t := ∅) ?_ measure_empty
    rintro b ⟨x', hx', hx'u⟩
    rw [hpv, Prod.mk.injEq] at hx'u
    exact hne ⟨x', hx', hx'u.1⟩

/-- A part `A` of an analytic hypersurface in a product is null when it is null outside a null set `N` of
the first factor, and when almost all second components are excluded for almost all first
components on the hypersurfaces of the first factor. Where the conormal has a second component,
the first component is generic. Otherwise the second component is free. -/
theorem null_of_free_factor (μ₁ : Measure E₁) [μ₁.IsAddHaarMeasure] (μ₂ : Measure E₂)
    [μ₂.IsAddHaarMeasure] {N : Set E₁} (hN : μ₁ N = 0) {W : Set (E₁ × E₂)} (hW : IsOpen W)
    {φ : E₁ × E₂ → ℝ} (hφ : AnalyticOnNhd ℝ φ W)
    (hd : ∀ x ∈ W, φ x = 0 → fderiv ℝ φ x ≠ 0) {P : Set (E₁ →L[ℝ] ℝ)}
    (hP : ∀ x ∈ W, φ x = 0 → (fderiv ℝ φ x).comp (ContinuousLinearMap.inr ℝ E₁ E₂) = 0 →
      (fderiv ℝ φ x).comp (ContinuousLinearMap.inl ℝ E₁ E₂) ∈ P)
    {A : Set (E₁ × E₂)} (hA : MeasurableSet A)
    (h1 : μH[(Module.finrank ℝ (E₁ × E₂) : ℝ) - 1] {x ∈ W | φ x = 0 ∧ x ∈ A ∧ x.1 ∉ N} = 0)
    (h2 : ∀ (W₁ : Set E₁) (φ₁ : E₁ → ℝ), IsOpen W₁ → AnalyticOnNhd ℝ φ₁ W₁ →
      (∀ x ∈ W₁, φ₁ x = 0 → fderiv ℝ φ₁ x ∈ P) →
      μH[(Module.finrank ℝ E₁ : ℝ) - 1]
        {x ∈ W₁ | φ₁ x = 0 ∧ μ₂ {y | (x, y) ∈ A} ≠ 0} = 0) :
    μH[(Module.finrank ℝ (E₁ × E₂) : ℝ) - 1] {x ∈ W | φ x = 0 ∧ x ∈ A} = 0 := by
  have : ProperSpace E₁ := FiniteDimensional.proper_real E₁
  have : ProperSpace E₂ := FiniteDimensional.proper_real E₂
  have : SecondCountableTopology E₁ := secondCountable_of_proper
  have : SecondCountableTopology E₂ := secondCountable_of_proper
  have hφ1 : ContDiffOn ℝ 1 φ W := fun x hx => ((hφ x hx).contDiffAt).contDiffWithinAt
  -- the points with a generic first component
  have hB₂ : μH[(Module.finrank ℝ (E₁ × E₂) : ℝ) - 1]
      {x ∈ W | φ x = 0 ∧ x.1 ∈ N ∧ ∃ ξ : E₂, fderiv ℝ φ x (0, ξ) ≠ 0} = 0 :=
    null_of_projection μ₁ hN hW hφ1 (fun x hx => hx.1) fun x hx => hx.2
  -- the points where the conormal has no second component
  have hB₃ : μH[(Module.finrank ℝ (E₁ × E₂) : ℝ) - 1]
      {x ∈ W | φ x = 0 ∧ x ∈ A ∧ ∀ ξ : E₂, fderiv ℝ φ x (0, ξ) = 0} = 0 := by
    refine measure_null_of_locally_null _ fun x₀ hx₀ => ?_
    obtain ⟨hxW, h0, -, hz0⟩ := hx₀
    have hW0 : ∀ᶠ z in 𝓝 x₀, z ∈ W := hW.mem_nhds hxW
    suffices h : ∃ O ∈ 𝓝 x₀, μH[(Module.finrank ℝ (E₁ × E₂) : ℝ) - 1]
        {x ∈ O | φ x = 0 ∧ x ∈ A ∧ ∀ ξ : E₂, fderiv ℝ φ x (0, ξ) = 0} = 0 by
      obtain ⟨O, hO, h⟩ := h
      refine ⟨_ ∩ O, inter_mem_nhdsWithin _ hO, measure_mono_null ?_ h⟩
      rintro x ⟨hx, hxO⟩
      exact ⟨hxO, hx.2⟩
    by_cases hev : ∀ᶠ z in 𝓝 x₀, φ z = 0 → ∀ b, fderiv ℝ φ z (0, b) = 0
    · obtain ⟨O, hO, hOprod⟩ := zero_locus_product ((hφ x₀ hxW).contDiffAt) h0 (hd x₀ hxW h0) hev
      obtain ⟨U₁, U₂, hU₁, hxU₁, hU₂, hxU₂, hU⟩ := mem_nhds_prod_iff'.1
        (Filter.inter_mem hO (Filter.inter_mem hW0 hev))
      have hin : ∀ a ∈ U₁, ∀ b ∈ U₂, (a, b) ∈ O ∧ (a, b) ∈ W ∧
          (φ (a, b) = 0 → ∀ b', fderiv ℝ φ (a, b) (0, b') = 0) := fun a ha b hb => hU ⟨ha, hb⟩
      obtain ⟨ξ, hξ⟩ : ∃ ξ : E₁, fderiv ℝ φ x₀ (ξ, 0) ≠ 0 := by
        by_contra hno
        push Not at hno
        refine hd x₀ hxW h0 (ContinuousLinearMap.ext fun v => ?_)
        have hv : v = (v.1, 0) + (0, v.2) := by simp
        rw [hv, map_add, hno, hz0, add_zero, zero_apply]
      have hslice : ∀ a : E₁, HasFDerivAt (fun a => ((a, x₀.2) : E₁ × E₂))
          (ContinuousLinearMap.inl ℝ E₁ E₂) a := fun a => hasFDerivAt_prodMk_left a x₀.2
      have hφ₁ : AnalyticOnNhd ℝ (fun a => φ (a, x₀.2)) U₁ := fun a ha =>
        (hφ (a, x₀.2) (hin a ha _ hxU₂).2.1).comp₂ analyticAt_id analyticAt_const
      have hfd : ∀ a ∈ U₁, fderiv ℝ (fun a => φ (a, x₀.2)) a =
          (fderiv ℝ φ (a, x₀.2)).comp (ContinuousLinearMap.inl ℝ E₁ E₂) := fun a ha =>
        HasFDerivAt.fderiv (HasFDerivAt.comp a
          ((hφ (a, x₀.2) (hin a ha _ hxU₂).2.1).differentiableAt.hasFDerivAt) (hslice a))
      have hZ := h2 U₁ (fun a => φ (a, x₀.2)) hU₁ hφ₁ fun a ha ha0 => by
        rw [hfd a ha]
        refine hP _ (hin a ha _ hxU₂).2.1 ha0 (ContinuousLinearMap.ext fun b => ?_)
        exact (hin a ha _ hxU₂).2.2 ha0 b
      obtain ⟨O', hO', hnull⟩ := ffac_product μ₂ hU₁ hU₂
        (hφ1.continuousOn.mono fun x hx => (hin x.1 hx.1 x.2 hx.2).2.1) (x₀ := x₀) ⟨hxU₁, hxU₂⟩
        ((hφ x₀ hxW).contDiffAt) hξ
        (fun a ha b hb b' hb' h => (hOprod a b b' (hin a ha b hb).1 (hin a ha b' hb').1).1 h)
        hA hxU₂ hZ
      refine ⟨O', hO', measure_mono_null ?_ hnull⟩
      rintro x ⟨hx1, hx2, hx3, -⟩
      exact ⟨hx1, hx2, hx3⟩
    · -- the second component of the conormal is not identically zero on the hypersurface
      let bE := Module.finBasis ℝ E₂
      obtain ⟨k, hk⟩ : ∃ k, ∃ᶠ z in 𝓝 x₀, φ z = 0 ∧ fderiv ℝ φ z (0, bE k) ≠ 0 := by
        by_contra hno
        simp only [not_exists, not_frequently] at hno
        have hall : ∀ᶠ z in 𝓝 x₀, ∀ k, ¬ (φ z = 0 ∧ fderiv ℝ φ z (0, bE k) ≠ 0) :=
          eventually_all.2 hno
        refine hev (hall.mono fun z hz hz1 => ?_)
        have hlin : ((fderiv ℝ φ z).comp (ContinuousLinearMap.inr ℝ E₁ E₂)).toLinearMap = 0 :=
          bE.ext fun k => by
            by_contra hne
            exact hz k ⟨hz1, hne⟩
        intro b
        exact LinearMap.congr_fun hlin b
      have hg : AnalyticAt ℝ (fun z => fderiv ℝ φ z (0, bE k)) x₀ :=
        ((ContinuousLinearMap.apply ℝ ℝ ((0 : E₁), bE k)).analyticAt _).comp (hφ x₀ hxW).fderiv
      obtain ⟨O, hO, hnull⟩ := Outs.outs_null_section (f := φ) (g := fun z => fderiv ℝ φ z (0, bE k))
        ((hφ x₀ hxW).contDiffAt) h0 (by
          obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ φ x₀ v ≠ 0 := by
            by_contra hno
            push Not at hno
            exact hd x₀ hxW h0 (ContinuousLinearMap.ext hno)
          intro c
          exact ⟨(c / fderiv ℝ φ x₀ v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩)
        hg.contDiffAt hk (d := (Module.finrank ℝ (E₁ × E₂) : ℝ) - 1) (by simp)
      refine ⟨O, hO, measure_mono_null ?_ hnull⟩
      rintro x ⟨hx1, hx2, -, hx3⟩
      exact ⟨hx1, hx2, hx3 _⟩
  refine measure_mono_null (t := _ ∪ (_ ∪ _)) ?_
    (measure_union_null h1 (measure_union_null hB₂ hB₃))
  rintro x ⟨hxW, h0, hxA⟩
  by_cases hxN : x.1 ∈ N
  · by_cases hx2 : ∃ ξ : E₂, fderiv ℝ φ x (0, ξ) ≠ 0
    · exact Or.inr (Or.inl ⟨hxW, h0, hxN, hx2⟩)
    · push Not at hx2
      exact Or.inr (Or.inr ⟨hxW, h0, hxA, hx2⟩)
  · exact Or.inl ⟨hxW, h0, hxA, hxN⟩

/-- The local statement for two factors, at a point where the first component of the conormal belongs to
`P₁`. -/
private theorem ffac_side (μ₁ : Measure E₁) [μ₁.IsAddHaarMeasure] (μ₂ : Measure E₂)
    [μ₂.IsAddHaarMeasure] {N₁ : Set E₁} (hN₁ : μ₁ N₁ = 0)
    {P₁ : Set (E₁ →L[ℝ] ℝ)} (hP₁ : IsOpen P₁) (h01 : (0 : E₁ →L[ℝ] ℝ) ∉ P₁)
    {W : Set (E₁ × E₂)} (hW : IsOpen W) {φ : E₁ × E₂ → ℝ} (hφ : AnalyticOnNhd ℝ φ W)
    {A : Set (E₁ × E₂)} (hA : MeasurableSet A)
    (h1 : ∀ᵐ y ∂μ₂, ∀ (W₁ : Set E₁) (φ₁ : E₁ → ℝ), IsOpen W₁ → AnalyticOnNhd ℝ φ₁ W₁ →
      (∀ x ∈ W₁, φ₁ x = 0 → fderiv ℝ φ₁ x ∈ P₁) →
      μH[(Module.finrank ℝ E₁ : ℝ) - 1] {x ∈ W₁ | φ₁ x = 0 ∧ x ∉ N₁ ∧ (x, y) ∈ A} = 0)
    (h1' : ∀ (W₁ : Set E₁) (φ₁ : E₁ → ℝ), IsOpen W₁ → AnalyticOnNhd ℝ φ₁ W₁ →
      (∀ x ∈ W₁, φ₁ x = 0 → fderiv ℝ φ₁ x ∈ P₁) →
      μH[(Module.finrank ℝ E₁ : ℝ) - 1] {x ∈ W₁ | φ₁ x = 0 ∧ μ₂ {y | (x, y) ∈ A} ≠ 0} = 0)
    {x₀ : E₁ × E₂} (hxW : x₀ ∈ W)
    (hx₀ : (fderiv ℝ φ x₀).comp (ContinuousLinearMap.inl ℝ E₁ E₂) ∈ P₁) :
    ∃ O ∈ 𝓝 x₀, μH[(Module.finrank ℝ (E₁ × E₂) : ℝ) - 1] {x ∈ O | φ x = 0 ∧ x ∈ A} = 0 := by
  have hcont : ContinuousAt
      (fun x => (fderiv ℝ φ x).comp (ContinuousLinearMap.inl ℝ E₁ E₂)) x₀ :=
    ((hφ x₀ hxW).fderiv.continuousAt).clm_comp continuousAt_const
  obtain ⟨W', hW'sub, hW', hxW'⟩ := mem_nhds_iff.1
    (Filter.inter_mem (hW.mem_nhds hxW) (hcont.preimage_mem_nhds (hP₁.mem_nhds hx₀)))
  have hW'W : ∀ x ∈ W', x ∈ W := fun x hx => (hW'sub hx).1
  have hW'P : ∀ x ∈ W', (fderiv ℝ φ x).comp (ContinuousLinearMap.inl ℝ E₁ E₂) ∈ P₁ :=
    fun x hx => (hW'sub hx).2
  have hφ' : AnalyticOnNhd ℝ φ W' := hφ.mono hW'W
  have hφ1 : ContDiffOn ℝ 1 φ W' := fun x hx => ((hφ' x hx).contDiffAt).contDiffWithinAt
  have hne : ∀ x ∈ W', ∃ ξ : E₁, fderiv ℝ φ x (ξ, 0) ≠ 0 := by
    intro x hx
    by_contra hno
    push Not at hno
    refine h01 ?_
    have : (fderiv ℝ φ x).comp (ContinuousLinearMap.inl ℝ E₁ E₂) = 0 :=
      ContinuousLinearMap.ext hno
    exact this ▸ hW'P x hx
  refine ⟨W', hW'.mem_nhds hxW', ?_⟩
  refine null_of_free_factor μ₁ μ₂ (N := toMeasurable μ₁ N₁) ((measure_toMeasurable _).trans hN₁)
    hW' hφ' (fun x hx _ h => ?_) (P := P₁) (fun x hx _ _ => hW'P x hx) hA ?_ h1'
  · obtain ⟨ξ, hξ⟩ := hne x hx
    exact hξ (by rw [h, zero_apply])
  have : ProperSpace E₁ := FiniteDimensional.proper_real E₁
  have : ProperSpace E₂ := FiniteDimensional.proper_real E₂
  have : SecondCountableTopology E₁ := secondCountable_of_proper
  have : SecondCountableTopology E₂ := secondCountable_of_proper
  refine null_of_slices μ₂ hW' hφ1 ?_ (fun x hx => hx.1) (fun x hx => ⟨hx.2.1, hne x hx.1⟩) ?_
  · have h2 : {x ∈ W' | φ x = 0 ∧ x ∈ A ∧ x.1 ∉ toMeasurable μ₁ N₁} =
        {x ∈ W' | φ x = 0} ∩ (A ∩ (Prod.fst ⁻¹' (toMeasurable μ₁ N₁)ᶜ)) := by
      ext x
      simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_compl_iff, and_assoc]
    rw [h2]
    exact (ffac_measurable hW' hφ1.continuousOn).inter
      (hA.inter (measurable_fst (measurableSet_toMeasurable _ _).compl))
  · filter_upwards [h1] with y hy
    have hmk : Continuous fun a : E₁ => ((a, y) : E₁ × E₂) := by fun_prop
    refine measure_mono_null ?_ (hy ((fun a => (a, y)) ⁻¹' W') (fun a => φ (a, y))
      (hW'.preimage hmk) (fun a ha => (hφ' (a, y) ha).comp₂ analyticAt_id analyticAt_const) ?_)
    · rintro a ⟨ha, ha0, haA, haN⟩
      exact ⟨ha, ha0, fun h => haN (subset_toMeasurable _ _ h), haA⟩
    · intro a ha ha0
      have h3 : fderiv ℝ (fun a => φ (a, y)) a =
          (fderiv ℝ φ (a, y)).comp (ContinuousLinearMap.inl ℝ E₁ E₂) :=
        HasFDerivAt.fderiv (HasFDerivAt.comp a
          ((hφ' (a, y) ha).differentiableAt.hasFDerivAt) (hasFDerivAt_prodMk_left a y))
      rw [h3]
      exact hW'P _ ha

/-- Two independent factors: a part `A` of an analytic hypersurface whose conormals have a component in
`P₁` or a component in `P₂` is null, when the slices of `A` are null on the hypersurfaces with
conormals in `P₁` (in `P₂`), outside a null set, and when they have volume zero for almost all
states on these hypersurfaces. -/
theorem null_of_factors (μ₁ : Measure E₁) [μ₁.IsAddHaarMeasure] (μ₂ : Measure E₂)
    [μ₂.IsAddHaarMeasure] {N₁ : Set E₁} (hN₁ : μ₁ N₁ = 0) {N₂ : Set E₂} (hN₂ : μ₂ N₂ = 0)
    {P₁ : Set (E₁ →L[ℝ] ℝ)} (hP₁ : IsOpen P₁) (h01 : (0 : E₁ →L[ℝ] ℝ) ∉ P₁)
    {P₂ : Set (E₂ →L[ℝ] ℝ)} (hP₂ : IsOpen P₂) (h02 : (0 : E₂ →L[ℝ] ℝ) ∉ P₂)
    {W : Set (E₁ × E₂)} (hW : IsOpen W) {φ : E₁ × E₂ → ℝ} (hφ : AnalyticOnNhd ℝ φ W)
    (hd : ∀ x ∈ W, φ x = 0 → (fderiv ℝ φ x).comp (ContinuousLinearMap.inl ℝ E₁ E₂) ∈ P₁ ∨
      (fderiv ℝ φ x).comp (ContinuousLinearMap.inr ℝ E₁ E₂) ∈ P₂)
    {A : Set (E₁ × E₂)} (hA : MeasurableSet A)
    (h1 : ∀ᵐ y ∂μ₂, ∀ (W₁ : Set E₁) (φ₁ : E₁ → ℝ), IsOpen W₁ → AnalyticOnNhd ℝ φ₁ W₁ →
      (∀ x ∈ W₁, φ₁ x = 0 → fderiv ℝ φ₁ x ∈ P₁) →
      μH[(Module.finrank ℝ E₁ : ℝ) - 1] {x ∈ W₁ | φ₁ x = 0 ∧ x ∉ N₁ ∧ (x, y) ∈ A} = 0)
    (h1' : ∀ (W₁ : Set E₁) (φ₁ : E₁ → ℝ), IsOpen W₁ → AnalyticOnNhd ℝ φ₁ W₁ →
      (∀ x ∈ W₁, φ₁ x = 0 → fderiv ℝ φ₁ x ∈ P₁) →
      μH[(Module.finrank ℝ E₁ : ℝ) - 1] {x ∈ W₁ | φ₁ x = 0 ∧ μ₂ {y | (x, y) ∈ A} ≠ 0} = 0)
    (h2 : ∀ᵐ x ∂μ₁, ∀ (W₂ : Set E₂) (φ₂ : E₂ → ℝ), IsOpen W₂ → AnalyticOnNhd ℝ φ₂ W₂ →
      (∀ y ∈ W₂, φ₂ y = 0 → fderiv ℝ φ₂ y ∈ P₂) →
      μH[(Module.finrank ℝ E₂ : ℝ) - 1] {y ∈ W₂ | φ₂ y = 0 ∧ y ∉ N₂ ∧ (x, y) ∈ A} = 0)
    (h2' : ∀ (W₂ : Set E₂) (φ₂ : E₂ → ℝ), IsOpen W₂ → AnalyticOnNhd ℝ φ₂ W₂ →
      (∀ y ∈ W₂, φ₂ y = 0 → fderiv ℝ φ₂ y ∈ P₂) →
      μH[(Module.finrank ℝ E₂ : ℝ) - 1] {y ∈ W₂ | φ₂ y = 0 ∧ μ₁ {x | (x, y) ∈ A} ≠ 0} = 0) :
    μH[(Module.finrank ℝ (E₁ × E₂) : ℝ) - 1] {x ∈ W | φ x = 0 ∧ x ∈ A} = 0 := by
  have : ProperSpace E₁ := FiniteDimensional.proper_real E₁
  have : ProperSpace E₂ := FiniteDimensional.proper_real E₂
  have : SecondCountableTopology E₁ := secondCountable_of_proper
  have : SecondCountableTopology E₂ := secondCountable_of_proper
  refine measure_null_of_locally_null _ fun x₀ hx₀ => ?_
  obtain ⟨hxW, h0, -⟩ := hx₀
  suffices h : ∃ O ∈ 𝓝 x₀, μH[(Module.finrank ℝ (E₁ × E₂) : ℝ) - 1]
      {x ∈ O | φ x = 0 ∧ x ∈ A} = 0 by
    obtain ⟨O, hO, h⟩ := h
    refine ⟨_ ∩ O, inter_mem_nhdsWithin _ hO, measure_mono_null ?_ h⟩
    rintro x ⟨hx, hxO⟩
    exact ⟨hxO, hx.2⟩
  rcases hd x₀ hxW h0 with hx | hx
  · exact ffac_side μ₁ μ₂ hN₁ hP₁ h01 hW hφ hA h1 h1' hxW hx
  · -- exchange the factors
    let e : (E₂ × E₁) ≃L[ℝ] (E₁ × E₂) := ContinuousLinearEquiv.prodComm ℝ E₂ E₁
    have he : ∀ x, e x = (x.2, x.1) := fun x => rfl
    have hiso : Isometry e := fun x y => by
      rw [he, he, Prod.edist_eq, Prod.edist_eq, max_comm]
    have hφe : AnalyticOnNhd ℝ (fun x => φ (e x)) (e ⁻¹' W) := fun x hx =>
      (hφ (e x) hx).comp (e.toContinuousLinearMap.analyticAt x)
    have hxe : e (x₀.2, x₀.1) = x₀ := rfl
    obtain ⟨O, hO, hnull⟩ := ffac_side (φ := fun x => φ (e x)) (x₀ := (x₀.2, x₀.1)) μ₂ μ₁ hN₂ hP₂
      h02 (hW.preimage e.continuous) hφe (A := e ⁻¹' A) (e.continuous.measurable hA) h2 h2' hxW (by
        have h3 : fderiv ℝ (fun x => φ (e x)) (x₀.2, x₀.1) =
            (fderiv ℝ φ x₀).comp e.toContinuousLinearMap :=
          HasFDerivAt.fderiv (HasFDerivAt.comp (x₀.2, x₀.1)
            ((hφ x₀ hxW).differentiableAt.hasFDerivAt) (e.toContinuousLinearMap.hasFDerivAt))
        rw [h3]
        exact hx)
    refine ⟨e.symm ⁻¹' O, e.symm.continuous.continuousAt.preimage_mem_nhds hO, ?_⟩
    have h4 := hiso.hausdorffMeasure_image (d := (Module.finrank ℝ (E₂ × E₁) : ℝ) - 1)
      (Or.inr e.surjective) {x ∈ O | φ (e x) = 0 ∧ x ∈ e ⁻¹' A}
    rw [hnull] at h4
    have hfin : (Module.finrank ℝ (E₁ × E₂) : ℝ) - 1 = (Module.finrank ℝ (E₂ × E₁) : ℝ) - 1 := by
      rw [Module.finrank_prod, Module.finrank_prod, add_comm]
    rw [hfin]
    refine measure_mono_null ?_ h4
    rintro x ⟨hxO, hx0, hxA⟩
    exact ⟨e.symm x, ⟨hxO, by rwa [e.apply_symm_apply], by
      rw [mem_preimage, e.apply_symm_apply]; exact hxA⟩, e.apply_symm_apply x⟩

end Products

end Ffac

alias null_of_free_factor := Ffac.null_of_free_factor
alias null_of_factors := Ffac.null_of_factors

end Model

alias null_of_free_factor := Model.null_of_free_factor
alias null_of_factors := Model.null_of_factors

end HardBallsBox
