-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.TailBase
public import HardBallsBox.Proofs.DistBase
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Slices and projections of hypersurfaces

Near a point where the derivative of `φ` does not vanish on a direction, the projection along this
direction is injective on a level set of `φ`, with a Lipschitz inverse. So a part of the level set
is null when its projection is null.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Slic

/-- Near a point where the derivative of `φ` does not vanish on the kernel of `p`, the map `p` has a
Lipschitz inverse on the level sets of `φ`. -/
private theorem exists_antilipschitz_level {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
private theorem null_of_image_null {E F : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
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
private theorem exists_projection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

section Slices

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]

theorem null_of_slices (μ₂ : Measure E₂) [μ₂.IsAddHaarMeasure] {W : Set (E₁ × E₂)} (hW : IsOpen W)
    {φ : E₁ × E₂ → ℝ} (hφ : ContDiffOn ℝ 1 φ W) {B : Set (E₁ × E₂)} (hB : MeasurableSet B)
    (hBW : B ⊆ W) (h0 : ∀ x ∈ B, φ x = 0 ∧ ∃ ξ : E₁, fderiv ℝ φ x (ξ, 0) ≠ 0)
    (h : ∀ᵐ y ∂μ₂, μH[(Module.finrank ℝ E₁ : ℝ) - 1] {x | (x, y) ∈ B} = 0) :
    μH[(Module.finrank ℝ (E₁ × E₂) : ℝ) - 1] B = 0 := by
  have : ProperSpace E₁ := FiniteDimensional.proper_real E₁
  have : ProperSpace E₂ := FiniteDimensional.proper_real E₂
  have : SecondCountableTopology E₁ := secondCountable_of_proper
  have : SecondCountableTopology E₂ := secondCountable_of_proper
  refine measure_null_of_locally_null B fun x₀ hx₀ => ?_
  obtain ⟨-, ξ, hξ⟩ := h0 x₀ hx₀
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    exact hξ (by simp [show ((0 : E₁), (0 : E₂)) = 0 from rfl])
  obtain ⟨m, p₁, hm, hp₁⟩ := exists_projection hξ0
  have hstrict : HasStrictFDerivAt φ (fderiv ℝ φ x₀) x₀ :=
    (hφ.contDiffAt (hW.mem_nhds (hBW hx₀))).hasStrictFDerivAt' (((hφ.contDiffAt (hW.mem_nhds (hBW hx₀))).differentiableAt
      one_ne_zero).hasFDerivAt) one_ne_zero
  let p : E₁ × E₂ →L[ℝ] E₂ × (Fin m → ℝ) :=
    (ContinuousLinearMap.snd ℝ E₁ E₂).prod (p₁.comp (ContinuousLinearMap.fst ℝ E₁ E₂))
  have hpv : ∀ v : E₁ × E₂, p v = (v.2, p₁ v.1) := fun v => rfl
  obtain ⟨K, U, hU, hxU, hK⟩ := exists_antilipschitz_level hstrict p (fun v hv hv' => by
    rw [hpv, Prod.mk_eq_zero] at hv
    obtain ⟨a, ha⟩ := hp₁ _ hv.2
    have hv2 : v = a • (ξ, (0 : E₂)) := by
      rw [Prod.smul_mk, smul_zero, ← ha, ← hv.1]
    rw [hv2, map_smul, smul_eq_mul, mul_eq_zero, or_iff_left hξ] at hv'
    rw [hv2, hv', zero_smul])
  refine ⟨B ∩ U, inter_mem_nhdsWithin B (hU.mem_nhds hxU), ?_⟩
  have hanti : ∀ x ∈ B ∩ U, ∀ y ∈ B ∩ U, dist x y ≤ K * dist (p x) (p y) := fun x hx y hy =>
    hK x hx.2 y hy.2 ((h0 x hx.1).1.trans (h0 y hy.1).1.symm)
  have hdim : (Module.finrank ℝ (E₁ × E₂) : ℝ) - 1 = (Module.finrank ℝ (E₂ × (Fin m → ℝ)) : ℝ) := by
    rw [Module.finrank_prod, Module.finrank_prod, hm, Module.finrank_fin_fun]
    push_cast
    ring
  rw [hdim]
  refine null_of_image_null hanti (Nat.cast_nonneg _) ?_
  -- the image is measurable, so Fubini applies
  have hmeas : MeasurableSet (p '' (B ∩ U)) := by
    refine (hB.inter hU.measurableSet).image_of_continuousOn_injOn p.continuous.continuousOn ?_
    intro x hx y hy hxy
    have h1 := hanti x hx y hy
    rw [hxy, dist_self, mul_zero] at h1
    exact dist_le_zero.1 h1
  have : (μ₂.prod (volume : Measure (Fin m → ℝ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure μ₂ volume
  refine (Measure.absolutelyContinuous_isAddHaarMeasure _ (μ₂.prod (volume : Measure (Fin m → ℝ)))) ?_
  rw [Measure.measure_prod_null hmeas]
  filter_upwards [h] with y hy
  have hdim1 : (Module.finrank ℝ E₁ : ℝ) - 1 = m := by
    rw [hm]
    push_cast
    ring
  rw [hdim1] at hy
  have h2 : (μH[(m : ℝ)] : Measure (Fin m → ℝ)) = volume := by
    simpa using hausdorffMeasure_pi_real (ι := Fin m)
  have h3 : volume (p₁ '' {x | (x, y) ∈ B}) = 0 := by
    have h4 := p₁.lipschitzWith.hausdorffMeasure_image_le (Nat.cast_nonneg m) {x | (x, y) ∈ B}
    rw [hy, mul_zero, h2] at h4
    exact nonpos_iff_eq_zero.1 h4
  refine measure_mono_null ?_ h3
  rintro u ⟨x, hx, hxu⟩
  rw [hpv, Prod.mk.injEq] at hxu
  refine ⟨x.1, ?_, hxu.2⟩
  rw [mem_ofPred_eq, ← hxu.1]
  exact hx.1

theorem null_of_projection (μ₁ : Measure E₁) [μ₁.IsAddHaarMeasure] {N : Set E₁} (hN : μ₁ N = 0)
    {W : Set (E₁ × E₂)} (hW : IsOpen W) {φ : E₁ × E₂ → ℝ} (hφ : ContDiffOn ℝ 1 φ W)
    {B : Set (E₁ × E₂)} (hBW : B ⊆ W)
    (h0 : ∀ x ∈ B, φ x = 0 ∧ x.1 ∈ N ∧ ∃ ξ : E₂, fderiv ℝ φ x (0, ξ) ≠ 0) :
    μH[(Module.finrank ℝ (E₁ × E₂) : ℝ) - 1] B = 0 := by
  have : ProperSpace E₁ := FiniteDimensional.proper_real E₁
  have : ProperSpace E₂ := FiniteDimensional.proper_real E₂
  have : SecondCountableTopology E₁ := secondCountable_of_proper
  have : SecondCountableTopology E₂ := secondCountable_of_proper
  refine measure_null_of_locally_null B fun x₀ hx₀ => ?_
  obtain ⟨-, -, ξ, hξ⟩ := h0 x₀ hx₀
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    exact hξ (by simp [show ((0 : E₁), (0 : E₂)) = 0 from rfl])
  obtain ⟨m, p₂, hm, hp₂⟩ := exists_projection hξ0
  have hstrict : HasStrictFDerivAt φ (fderiv ℝ φ x₀) x₀ :=
    (hφ.contDiffAt (hW.mem_nhds (hBW hx₀))).hasStrictFDerivAt' (((hφ.contDiffAt (hW.mem_nhds (hBW hx₀))).differentiableAt
      one_ne_zero).hasFDerivAt) one_ne_zero
  let p : E₁ × E₂ →L[ℝ] E₁ × (Fin m → ℝ) :=
    (ContinuousLinearMap.fst ℝ E₁ E₂).prod (p₂.comp (ContinuousLinearMap.snd ℝ E₁ E₂))
  have hpv : ∀ v : E₁ × E₂, p v = (v.1, p₂ v.2) := fun v => rfl
  obtain ⟨K, U, hU, hxU, hK⟩ := exists_antilipschitz_level hstrict p (fun v hv hv' => by
    rw [hpv, Prod.mk_eq_zero] at hv
    obtain ⟨a, ha⟩ := hp₂ _ hv.2
    have hv2 : v = a • ((0 : E₁), ξ) := by
      rw [Prod.smul_mk, smul_zero, ← ha, ← hv.1]
    rw [hv2, map_smul, smul_eq_mul, mul_eq_zero, or_iff_left hξ] at hv'
    rw [hv2, hv', zero_smul])
  refine ⟨B ∩ U, inter_mem_nhdsWithin B (hU.mem_nhds hxU), ?_⟩
  have hanti : ∀ x ∈ B ∩ U, ∀ y ∈ B ∩ U, dist x y ≤ K * dist (p x) (p y) := fun x hx y hy =>
    hK x hx.2 y hy.2 ((h0 x hx.1).1.trans (h0 y hy.1).1.symm)
  have hdim : (Module.finrank ℝ (E₁ × E₂) : ℝ) - 1 = (Module.finrank ℝ (E₁ × (Fin m → ℝ)) : ℝ) := by
    rw [Module.finrank_prod, Module.finrank_prod, hm, Module.finrank_fin_fun]
    push_cast
    ring
  rw [hdim]
  refine null_of_image_null hanti (Nat.cast_nonneg _) ?_
  have : (μ₁.prod (volume : Measure (Fin m → ℝ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure μ₁ volume
  refine (Measure.absolutelyContinuous_isAddHaarMeasure _ (μ₁.prod (volume : Measure (Fin m → ℝ)))) ?_
  refine measure_mono_null (t := N ×ˢ univ) ?_ (by rw [Measure.prod_prod, hN, zero_mul])
  rintro u ⟨x, hx, rfl⟩
  exact ⟨(h0 x hx.1).2.1, mem_univ _⟩

end Slices

end Slic

alias null_of_slices := Slic.null_of_slices
alias null_of_projection := Slic.null_of_projection

end HardBallsBox
