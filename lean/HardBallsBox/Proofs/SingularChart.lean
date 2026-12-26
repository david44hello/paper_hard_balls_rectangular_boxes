-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Virtual
public import HardBallsBox.Proofs.ConstantRank
public import HardBallsBox.Proofs.Persistence

/-!
# Smooth hypersurfaces and the singular chart

General facts on the zero set of a function with a nonvanishing derivative and on maps of constant
rank, and the analytic hypersurface of the states with a simple past singularity of a given type.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open Set Filter Topology Module
open scoped BigOperators ContDiff

section General

variable {A B E F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Near a zero `z₀` with `Df(z₀) e = 1` every line in the direction `e` meets the zero set, at a
distance that is controlled by the value of `f`. -/
theorem sing_zero_on_line {f : E → ℝ} {z₀ e : E} (hf : ContDiffAt ℝ 1 f z₀) (h0 : f z₀ = 0)
    (hd : fderiv ℝ f z₀ e = 1) :
    ∀ᶠ z in 𝓝 z₀, ∃ s : ℝ, |s| ≤ 2 * |f z| ∧ f (z + s • e) = 0 := by
  have hst := hf.hasStrictFDerivAt_fderiv one_ne_zero
  have hc : ∀ᶠ z in 𝓝 z₀, ContinuousAt f z :=
    (hf.eventually (by simp)).mono fun y hy => hy.continuousAt
  have hε : (0 : ℝ) < (2 * (‖e‖ + 1))⁻¹ := by positivity
  have h1 : ∀ᶠ p : E × E in 𝓝 (z₀, z₀),
      ‖f p.1 - f p.2 - fderiv ℝ f z₀ (p.1 - p.2)‖ ≤ (2 * (‖e‖ + 1))⁻¹ * ‖p.1 - p.2‖ :=
    hst.isLittleO.def hε
  have ht : Tendsto (fun p : E × ℝ => p.1 + p.2 • e) (𝓝 (z₀, 0)) (𝓝 z₀) := by
    have : Continuous fun p : E × ℝ => p.1 + p.2 • e := by fun_prop
    simpa using this.tendsto (z₀, (0 : ℝ))
  have ht' : Tendsto (fun p : E × ℝ => (p.1 + p.2 • e, p.1)) (𝓝 (z₀, 0)) (𝓝 (z₀, z₀)) :=
    ht.prodMk_nhds (continuous_fst.tendsto (z₀, (0 : ℝ)))
  have h2 := (ht'.eventually h1).and (ht.eventually hc)
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at h2
  obtain ⟨pa, hpa, pb, hpb, h3⟩ := h2
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hpb
  have hsmall : ∀ᶠ z in 𝓝 z₀, 2 * |f z| < δ := by
    have h4 : ContinuousAt (fun z => 2 * |f z|) z₀ := continuousAt_const.mul hf.continuousAt.abs
    exact h4.eventually (gt_mem_nhds (by simpa [h0] using hδ))
  filter_upwards [hpa, hsmall] with z hz hzδ
  have hP : ∀ s ∈ Icc (-(2 * |f z|)) (2 * |f z|),
      |f (z + s • e) - f z - s| ≤ |s| / 2 ∧ ContinuousAt f (z + s • e) := by
    intro s hs
    obtain ⟨h5, h6⟩ := h3 hz (hball (y := s) (by
      rw [Real.dist_eq, sub_zero]; exact (abs_le.2 hs).trans_lt hzδ))
    refine ⟨?_, h6⟩
    simp only [add_sub_cancel_left, map_smul, hd, smul_eq_mul, mul_one, norm_smul,
      Real.norm_eq_abs] at h5
    refine h5.trans ?_
    have h7 : ‖e‖ * (‖e‖ + 1)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith
    have h8 : (2 * (‖e‖ + 1))⁻¹ * (|s| * ‖e‖) = |s| / 2 * (‖e‖ * (‖e‖ + 1)⁻¹) := by
      rw [mul_inv]; ring
    rw [h8]
    exact mul_le_of_le_one_right (by positivity) h7
  have hle : -(2 * |f z|) ≤ 2 * |f z| := by have := abs_nonneg (f z); linarith
  have hcont : ContinuousOn (fun s : ℝ => f (z + s • e)) (Icc (-(2 * |f z|)) (2 * |f z|)) := by
    intro s hs
    refine ContinuousAt.continuousWithinAt ?_
    exact ContinuousAt.comp (g := f) (f := fun s : ℝ => z + s • e) (hP s hs).2
      (by fun_prop)
  have ha := abs_nonneg (f z)
  have e1 := (hP _ (left_mem_Icc.2 hle)).1
  have e2 := (hP _ (right_mem_Icc.2 hle)).1
  rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * |f z|)] at e1
  rw [abs_of_nonneg (by positivity : 0 ≤ 2 * |f z|)] at e2
  have h9 := neg_abs_le (f z)
  have h10 := le_abs_self (f z)
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc hle hcont
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith [(abs_le.1 e1).2], by linarith [(abs_le.1 e2).1]⟩)
  exact ⟨s, abs_le.2 hs, hs0⟩

/-- If the derivative of `F` in the directions of the second factor vanishes on the smooth zero set
of `F`, then the zero set is locally a product with the second factor. -/
theorem zero_locus_product {f : A × B → ℝ} {z₀ : A × B} (hf : ContDiffAt ℝ 2 f z₀) (h0 : f z₀ = 0)
    (hd : fderiv ℝ f z₀ ≠ 0) (hz : ∀ᶠ z in 𝓝 z₀, f z = 0 → ∀ b, fderiv ℝ f z (0, b) = 0) :
    ∃ O ∈ 𝓝 z₀, ∀ a b b', (a, b) ∈ O → (a, b') ∈ O → (f (a, b) = 0 ↔ f (a, b') = 0) := by
  have hf1 : ContDiffAt ℝ 1 f z₀ := hf.of_le (by norm_num)
  -- a direction with derivative one
  obtain ⟨e, he⟩ : ∃ e, fderiv ℝ f z₀ e = 1 := by
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ f z₀ v ≠ 0 := by
      by_contra h
      push Not at h
      exact hd (ContinuousLinearMap.ext h)
    exact ⟨(fderiv ℝ f z₀ v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]⟩
  have hline := sing_zero_on_line hf1 h0 he
  -- the derivative is Lipschitz near `z₀`
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) z₀ := hf.fderiv_right (m := 1) (by norm_num)
  obtain ⟨K, t, ht, hK⟩ := hfd.exists_lipschitzOnWith
  have hdiff : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ f z :=
    (hf1.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  have hshift : ∀ᶠ p : (A × B) × ℝ in 𝓝 (z₀, 0),
      p.1 + p.2 • e ∈ t ∧ (f (p.1 + p.2 • e) = 0 → ∀ b, fderiv ℝ f (p.1 + p.2 • e) (0, b) = 0) := by
    have hc : Continuous fun p : (A × B) × ℝ => p.1 + p.2 • e := by fun_prop
    have h1 : Tendsto (fun p : (A × B) × ℝ => p.1 + p.2 • e) (𝓝 (z₀, 0)) (𝓝 z₀) := by
      simpa using hc.tendsto (z₀, (0 : ℝ))
    exact h1.eventually (Filter.Eventually.and ht hz)
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hshift
  obtain ⟨pa, hpa, pb, hpb, h3⟩ := hshift
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hpb
  have hsmall : ∀ᶠ z in 𝓝 z₀, 2 * |f z| < δ := by
    have h4 : ContinuousAt (fun z => 2 * |f z|) z₀ := continuousAt_const.mul hf.continuousAt.abs
    exact h4.eventually (gt_mem_nhds (by simpa [h0] using hδ))
  -- the derivative along the second factor is bounded by the value
  have hbound : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ f z ∧
      ∀ b, |fderiv ℝ f z (0, b)| ≤ (2 * K * ‖e‖ * ‖b‖) * |f z| := by
    filter_upwards [hline, ht, hdiff, hpa, hsmall] with z ⟨s, hs, hs0⟩ hzt hzd hzp hzδ
    refine ⟨hzd, fun b => ?_⟩
    obtain ⟨h5, h6⟩ := h3 hzp (hball (y := s) (by
      rw [Real.dist_eq, sub_zero]; exact hs.trans_lt hzδ))
    have h7 : fderiv ℝ f z (0, b) = (fderiv ℝ f z - fderiv ℝ f (z + s • e)) (0, b) := by
      rw [sub_apply, h6 hs0 b, sub_zero]
    have h8 : ‖fderiv ℝ f z - fderiv ℝ f (z + s • e)‖ ≤ K * (|s| * ‖e‖) := by
      have := hK.norm_sub_le hzt h5
      rwa [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs] at this
    have h9 : ‖((0 : A), b)‖ ≤ ‖b‖ := by simp [Prod.norm_def]
    rw [h7, ← Real.norm_eq_abs]
    calc _ ≤ ‖fderiv ℝ f z - fderiv ℝ f (z + s • e)‖ * ‖((0 : A), b)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K * ((2 * |f z|) * ‖e‖)) * ‖b‖ := by gcongr; exact h8.trans (by gcongr)
      _ = _ := by ring
  obtain ⟨ε, hε, hO⟩ := Metric.eventually_nhds_iff_ball.1 hbound
  have key : ∀ a b b', (a, b) ∈ Metric.ball z₀ ε → (a, b') ∈ Metric.ball z₀ ε →
      f (a, b) = 0 → f (a, b') = 0 := by
    intro a b b' hb hb' hab
    set c : ℝ → A × B := fun t => (a, b) + t • ((0 : A), b' - b) with hc
    have hcd : ∀ t, HasDerivAt c ((0 : A), b' - b) t := fun t => by
      have h1 := ((hasDerivAt_id t).smul_const ((0 : A), b' - b)).const_add (a, b)
      rw [one_smul] at h1
      exact h1
    have hc1 : c 1 = (a, b') := by simp [hc]
    have hc0 : c 0 = (a, b) := by simp [hc]
    have hcb : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ Metric.ball z₀ ε := fun t ht => by
      have h1 := (convex_ball z₀ ε).add_smul_sub_mem hb hb' ht
      have h2 : (a, b') - (a, b) = ((0 : A), b' - b) := by simp
      rwa [h2] at h1
    have hder : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun t => f (c t)) (fderiv ℝ f (c t) (0, b' - b)) t := fun t ht =>
      (hO _ (hcb t ht)).1.hasFDerivAt.comp_hasDerivAt t (hcd t)
    have h1 := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun t => f (c t))
      (f' := fun t => fderiv ℝ f (c t) (0, b' - b)) (δ := 0) (K := 2 * K * ‖e‖ * ‖b' - b‖) (ε := 0)
      (a := 0) (b := 1) (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hder t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (by simp only [hc0, hab, norm_zero, le_refl])
      (fun t ht => by
        rw [add_zero]
        exact (hO _ (hcb t (Ico_subset_Icc_self ht))).2 _) 1 (right_mem_Icc.2 zero_le_one)
    rw [gronwallBound_ε0_δ0] at h1
    have h2 := norm_le_zero_iff.1 h1
    rwa [hc1] at h2
  exact ⟨Metric.ball z₀ ε, Metric.ball_mem_nhds _ hε, fun a b b' hb hb' =>
    ⟨key a b b' hb hb', key a b' b hb' hb⟩⟩

/-- If the derivative of `F` in some direction of the second factor does not vanish at a zero, then
the zero set projects onto a neighbourhood in the first factor. -/
theorem zero_locus_open {f : A × B → ℝ} {a₀ : A} {b₀ : B} (hf : ContDiffAt ℝ 1 f (a₀, b₀))
    (h0 : f (a₀, b₀) = 0) {b : B} (hd : fderiv ℝ f (a₀, b₀) (0, b) ≠ 0) :
    ∀ O ∈ 𝓝 (a₀, b₀), ∀ᶠ a in 𝓝 a₀, ∃ b', (a, b') ∈ O ∧ f (a, b') = 0 := by
  intro O hO
  set b₁ := (fderiv ℝ f (a₀, b₀) (0, b))⁻¹ • b with hb₁
  have he : fderiv ℝ f (a₀, b₀) (0, b₁) = 1 := by
    have h1 : ((0 : A), b₁) = (fderiv ℝ f (a₀, b₀) (0, b))⁻¹ • ((0 : A), b) := by simp [hb₁]
    rw [h1, map_smul, smul_eq_mul, inv_mul_cancel₀ hd]
  have hline := sing_zero_on_line hf h0 he
  have hshift : ∀ᶠ p : (A × B) × ℝ in 𝓝 ((a₀, b₀), 0), p.1 + p.2 • ((0 : A), b₁) ∈ O := by
    have hc : Continuous fun p : (A × B) × ℝ => p.1 + p.2 • ((0 : A), b₁) := by fun_prop
    have h1 : Tendsto (fun p : (A × B) × ℝ => p.1 + p.2 • ((0 : A), b₁)) (𝓝 ((a₀, b₀), 0))
        (𝓝 (a₀, b₀)) := by
      simpa using hc.tendsto ((a₀, b₀), (0 : ℝ))
    exact h1.eventually hO
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hshift
  obtain ⟨pa, hpa, pb, hpb, h3⟩ := hshift
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hpb
  have hsmall : ∀ᶠ z in 𝓝 (a₀, b₀), 2 * |f z| < δ := by
    have h4 : ContinuousAt (fun z => 2 * |f z|) (a₀, b₀) :=
      continuousAt_const.mul hf.continuousAt.abs
    exact h4.eventually (gt_mem_nhds (by simpa [h0] using hδ))
  have hin : Tendsto (fun a : A => (a, b₀)) (𝓝 a₀) (𝓝 (a₀, b₀)) :=
    (Continuous.prodMk_left b₀).tendsto a₀
  filter_upwards [hin.eventually (hline.and (hpa.and hsmall))] with a ⟨⟨s, hs, hs0⟩, hp, haδ⟩
  have h5 := h3 hp (hball (y := s) (by rw [Real.dist_eq, sub_zero]; exact hs.trans_lt haδ))
  have h6 : (a, b₀) + s • ((0 : A), b₁) = (a, b₀ + s • b₁) := by simp
  rw [h6] at hs0 h5
  exact ⟨_, h5, hs0⟩

/-- A function that vanishes on a smooth hypersurface has a proportional derivative there. -/
theorem fderiv_proportional {φ f : E → ℝ} {x : E} (hφ : ContDiffAt ℝ 1 φ x) (h0 : φ x = 0)
    (hd : fderiv ℝ φ x ≠ 0) (hf : ContDiffAt ℝ 1 f x) (hz : ∀ᶠ y in 𝓝 x, φ y = 0 → f y = 0) :
    ∃ c : ℝ, fderiv ℝ f x = c • fderiv ℝ φ x := by
  have hrank : ∀ y, fderiv ℝ φ y ≠ 0 →
      finrank ℝ (LinearMap.range (fderiv ℝ φ y).toLinearMap) = 1 := by
    intro y hy
    have h1 : LinearMap.range (fderiv ℝ φ y).toLinearMap = ⊤ :=
      LinearMap.range_eq_top.2 (LinearMap.surjective fun h => hy (by ext v; exact LinearMap.congr_fun h v))
    rw [h1, finrank_top, finrank_self]
  have hne : ∀ᶠ y in 𝓝 x, fderiv ℝ φ y ≠ 0 :=
    (hφ.fderiv_right (m := 0) (by simp)).continuousAt.eventually_ne hd
  have hr : ∀ᶠ y in 𝓝 x, finrank ℝ (LinearMap.range (fderiv ℝ φ y).toLinearMap) =
      finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) :=
    hne.mono fun y hy => (hrank y hy).trans (hrank x hd).symm
  have hker : ∀ ξ, fderiv ℝ φ x ξ = 0 → fderiv ℝ f x ξ = 0 := by
    intro ξ hξ
    obtain ⟨γ, hγ0, hγd, hγ⟩ := exists_curve_in_fibre one_ne_zero hφ hr hξ
    have h1 : HasDerivAt (fun s => f (γ s)) (fderiv ℝ f x ξ) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := f) (0 : ℝ)
        (by rw [hγ0]; exact (hf.differentiableAt (by simp)).hasFDerivAt) hγd
    have hγt : Tendsto γ (𝓝 0) (𝓝 x) := by
      have := hγd.continuousAt.tendsto
      rwa [hγ0] at this
    have h2 : (fun s => f (γ s)) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      filter_upwards [hγ, hγt.eventually hz] with s hs1 hs2
      exact hs2 (hs1.trans h0)
    exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h2)
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ φ x v ≠ 0 := by
    by_contra h
    push Not at h
    exact hd (ContinuousLinearMap.ext h)
  refine ⟨fderiv ℝ f x v / fderiv ℝ φ x v, ?_⟩
  ext w
  have h1 := hker (w - (fderiv ℝ φ x w / fderiv ℝ φ x v) • v) (by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, sub_self])
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h1
  rw [h1, smul_apply, smul_eq_mul]
  ring

/-- Near a point of constant rank, two points with the same value have the same nearby values. -/
theorem exists_same_values {f : E → F} {x₀ : E} (hf : ContDiffAt ℝ 1 f x₀)
    (hr : ∀ᶠ y in 𝓝 x₀, finrank ℝ (LinearMap.range (fderiv ℝ f y).toLinearMap) =
      finrank ℝ (LinearMap.range (fderiv ℝ f x₀).toLinearMap)) :
    ∃ O ∈ 𝓝 x₀, ∀ z ∈ O, ∀ x ∈ O, f z = f x → ∀ N ∈ 𝓝 z, ∀ᶠ w in 𝓝 x, ∃ w' ∈ N, f w' = f w := by
  obtain ⟨L, hL, U, hU, hsep⟩ := crank_core hf hr
  have hc : ContinuousAt (fun y => L ∘L fderiv ℝ f y) x₀ :=
    continuousAt_const.clm_comp (hf.fderiv_right (m := 0) (by simp)).continuousAt
  have hsurj₀ : LinearMap.range (L ∘L fderiv ℝ f x₀).toLinearMap = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro w
    obtain ⟨v, hv⟩ := w.2
    refine ⟨v, ?_⟩
    change L (fderiv ℝ f x₀ v) = w
    rw [show fderiv ℝ f x₀ v = (w : F) from hv, hL]
  have hsurj : ∀ᶠ y in 𝓝 x₀, LinearMap.range (L ∘L fderiv ℝ f y).toLinearMap = ⊤ := by
    filter_upwards [crank_eventually_le hc] with y hy
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
    rwa [hsurj₀, finrank_top] at hy
  have hcd : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ 1 f y := hf.eventually (by simp)
  refine ⟨{y | U ∈ 𝓝 y ∧ LinearMap.range (L ∘L fderiv ℝ f y).toLinearMap = ⊤ ∧ ContDiffAt ℝ 1 f y},
    (eventually_eventually_nhds.2 hU).and (hsurj.and hcd), ?_⟩
  rintro z ⟨hz1, hz2, hz3⟩ x ⟨hx1, -, hx3⟩ hzx N hN
  have hs : HasStrictFDerivAt (fun y => L (f y)) (L ∘L fderiv ℝ f z) z :=
    L.hasStrictFDerivAt.comp z (hz3.hasStrictFDerivAt_fderiv one_ne_zero)
  have hmap := hs.map_nhds_eq_of_surj hz2
  have h1 : (fun y => L (f y)) '' (N ∩ U) ∈ 𝓝 (L (f x)) := by
    rw [← hzx, ← hmap]
    exact image_mem_map (inter_mem hN hz1)
  have h2 : ContinuousAt (fun y => L (f y)) x := L.continuous.continuousAt.comp hx3.continuousAt
  filter_upwards [h2.eventually h1, hx1] with w ⟨w', ⟨hw1, hw2⟩, hw3⟩ hw
  exact ⟨w', hw1, hsep _ hw2 _ hw hw3⟩

end General

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν} {n : ℕ}

section SingularChart

theorem Contact.sing_rel_sub (c : M.Contact) (q V : Conf ι ν) (u : ℝ) :
    c.rel (q - u • V) = c.rel q - u • c.e.relVel V := by
  simp only [Contact.rel, map_sub, map_smul]; abel

theorem sing_mInner_smul_lift (e : M.Symbol) (a : ℝ) (z : EuclideanSpace ℝ (Fin ν))
    (p : Conf ι ν) :
    M.massInner (a • e.lift z) p = a * (e.redMass * inner ℝ z (e.relVel p)) := by
  rw [mInner_smul_left, mInner_comm, mInner_lift, real_inner_comm]

/-- Before a tangent or outgoing contact the distance is larger. -/
theorem sing_lt_before {y U : EuclideanSpace ℝ (Fin ν)} {D u : ℝ} (hD : 0 ≤ D) (hy : ‖y‖ = D)
    (h : 0 ≤ inner ℝ y U) (hU : U ≠ 0) (hu : 0 < u) : D < ‖y + u • U‖ := by
  rw [← sq_lt_sq₀ hD (norm_nonneg _), norm_add_smul_sq, hy]
  have : 0 ≤ 2 * u * inner ℝ y U := by positivity
  have : 0 < u ^ 2 * ‖U‖ ^ 2 := by positivity
  linarith

/-- The contacts outside of `E` stay away along the backward flights up to a continuous time. -/
theorem sing_persist (E : Set M.Contact) {x₀ : Conf ι ν × Conf ι ν} {σ : Conf ι ν × Conf ι ν → ℝ}
    (hσ : ContinuousAt σ x₀) (h0 : 0 < σ x₀)
    (h : ∀ u ∈ Icc 0 (σ x₀), ∀ c : M.Contact, c ∉ E →
      2 * M.radius < ‖c.rel (x₀.1 - u • x₀.2)‖) :
    ∀ᶠ x in 𝓝 x₀, 0 < σ x ∧ ∀ u ∈ Icc 0 (σ x), ∀ c : M.Contact, c ∉ E →
      2 * M.radius < ‖c.rel (x.1 - u • x.2)‖ := by
  have h1 := eventually_flight (M := M) E (q₀ := x₀.1) (V₀ := -x₀.2) h0 (by
    intro u hu c hc
    rw [smul_neg, ← sub_eq_add_neg]
    exact h u hu c hc)
  have h2 : ContinuousAt (fun x : Conf ι ν × Conf ι ν => ((x.1, -x.2), σ x)) x₀ :=
    (by fun_prop : ContinuousAt (fun x : Conf ι ν × Conf ι ν => (x.1, -x.2)) x₀).prodMk hσ
  filter_upwards [h2.eventually h1, hσ.eventually (lt_mem_nhds h0)] with x hx hx0
  refine ⟨hx0, fun u hu c hc => ?_⟩
  have h3 := hx u hu c hc
  rwa [smul_neg, ← sub_eq_add_neg] at h3

/-- The backward flight up to a tangent or outgoing contact is free. -/
theorem Contact.sing_free (c : M.Contact) {q V : Conf ι ν} {s u : ℝ}
    (h : ‖c.rel (q - s • V)‖ = 2 * M.radius)
    (h' : 0 ≤ inner ℝ (c.rel (q - s • V)) (c.e.relVel V)) (hU : c.e.relVel V ≠ 0) (hu : u < s) :
    2 * M.radius < ‖c.rel (q - u • V)‖ := by
  have hr := M.radius_pos
  have h1 : c.rel (q - u • V) = c.rel (q - s • V) + (s - u) • c.e.relVel V := by
    rw [c.sing_rel_sub, c.sing_rel_sub]; module
  rw [h1]
  exact sing_lt_before (by positivity) h h' hU (sub_pos.2 hu)

/-! ### Tangency -/

/-- The time of the closest approach of a contact in the past. -/
noncomputable def Contact.singTime (c : M.Contact) (x : Conf ι ν × Conf ι ν) : ℝ :=
  inner ℝ (c.rel x.1) (c.e.relVel x.2) / ‖c.e.relVel x.2‖ ^ 2

/-- The polynomial that vanishes when the line of the relative motion is tangent to the cylinder. -/
noncomputable def Contact.singPoly (c : M.Contact) (x : Conf ι ν × Conf ι ν) : ℝ :=
  ‖c.rel x.1‖ ^ 2 * ‖c.e.relVel x.2‖ ^ 2 - inner ℝ (c.rel x.1) (c.e.relVel x.2) ^ 2 -
    (2 * M.radius) ^ 2 * ‖c.e.relVel x.2‖ ^ 2

theorem Contact.singTime_mul (c : M.Contact) {x : Conf ι ν × Conf ι ν} (hU : c.e.relVel x.2 ≠ 0) :
    c.singTime x * ‖c.e.relVel x.2‖ ^ 2 = inner ℝ (c.rel x.1) (c.e.relVel x.2) := by
  unfold Contact.singTime
  exact div_mul_cancel₀ _ (by positivity)

theorem Contact.singTime_inner (c : M.Contact) {x : Conf ι ν × Conf ι ν}
    (hU : c.e.relVel x.2 ≠ 0) :
    inner ℝ (c.rel (x.1 - c.singTime x • x.2)) (c.e.relVel x.2) = 0 := by
  rw [c.sing_rel_sub, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    c.singTime_mul hU, sub_self]

theorem Contact.singTime_eq (c : M.Contact) {x : Conf ι ν × Conf ι ν} {s : ℝ}
    (hU : c.e.relVel x.2 ≠ 0) (h : inner ℝ (c.rel (x.1 - s • x.2)) (c.e.relVel x.2) = 0) :
    c.singTime x = s := by
  rw [c.sing_rel_sub, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    ← c.singTime_mul hU, ← sub_mul] at h
  exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right (by positivity))

theorem Contact.singPoly_eq (c : M.Contact) {x : Conf ι ν × Conf ι ν} (hU : c.e.relVel x.2 ≠ 0) :
    c.singPoly x = ‖c.e.relVel x.2‖ ^ 2 *
      (‖c.rel (x.1 - c.singTime x • x.2)‖ ^ 2 - (2 * M.radius) ^ 2) := by
  have h1 := c.singTime_mul hU
  have h2 : c.rel x.1 - c.singTime x • c.e.relVel x.2 =
      c.rel x.1 + (-c.singTime x) • c.e.relVel x.2 := by module
  rw [c.sing_rel_sub, h2, norm_add_smul_sq]
  unfold Contact.singPoly
  rw [← h1]
  ring

theorem Contact.singPoly_eq_zero_iff (c : M.Contact) {x : Conf ι ν × Conf ι ν}
    (hU : c.e.relVel x.2 ≠ 0) :
    c.singPoly x = 0 ↔ ‖c.rel (x.1 - c.singTime x • x.2)‖ = 2 * M.radius := by
  have hr := M.radius_pos
  rw [c.singPoly_eq hU, mul_eq_zero, or_iff_right (by positivity), sub_eq_zero,
    sq_eq_sq₀ (norm_nonneg _) (by positivity)]

theorem Contact.sing_contDiff_rel (c : M.Contact) {N : WithTop ℕ∞} :
    ContDiff ℝ N fun x : Conf ι ν × Conf ι ν => c.rel x.1 :=
  ((relL c.e).contDiff.comp contDiff_fst).sub contDiff_const

theorem Contact.sing_contDiff_relVel (c : M.Contact) {N : WithTop ℕ∞} :
    ContDiff ℝ N fun x : Conf ι ν × Conf ι ν => c.e.relVel x.2 :=
  (relL c.e).contDiff.comp contDiff_snd

theorem Contact.contDiff_singPoly (c : M.Contact) {N : WithTop ℕ∞} : ContDiff ℝ N c.singPoly := by
  have h1 := c.sing_contDiff_rel (N := N)
  have h2 := c.sing_contDiff_relVel (N := N)
  exact (((h1.norm_sq ℝ).mul (h2.norm_sq ℝ)).sub ((h1.inner ℝ h2).pow 2)).sub
    (contDiff_const.mul (h2.norm_sq ℝ))

theorem Contact.continuousAt_singTime (c : M.Contact) {x : Conf ι ν × Conf ι ν}
    (hU : c.e.relVel x.2 ≠ 0) : ContinuousAt c.singTime x := by
  have h1 := (c.sing_contDiff_rel (N := 0)).continuous
  have h2 := (c.sing_contDiff_relVel (N := 0)).continuous
  exact (h1.inner h2).continuousAt.div (h2.norm.pow 2).continuousAt (by positivity)

/-- The derivative of the tangency polynomial at a zero. -/
theorem Contact.fderiv_singPoly (c : M.Contact) {x : Conf ι ν × Conf ι ν}
    (hU : c.e.relVel x.2 ≠ 0) (h0 : c.singPoly x = 0) (ξ : Conf ι ν × Conf ι ν) :
    fderiv ℝ c.singPoly x ξ = 2 * ‖c.e.relVel x.2‖ ^ 2 *
      inner ℝ (c.rel (x.1 - c.singTime x • x.2)) (c.e.relVel (ξ.1 - c.singTime x • ξ.2)) := by
  have hy : HasFDerivAt (fun x : Conf ι ν × Conf ι ν => c.rel x.1)
      ((relL c.e).comp (ContinuousLinearMap.fst ℝ (Conf ι ν) (Conf ι ν))) x :=
    ((relL c.e).hasFDerivAt.comp x hasFDerivAt_fst).sub_const (M.shiftVec c.n)
  have hu : HasFDerivAt (fun x : Conf ι ν × Conf ι ν => c.e.relVel x.2)
      ((relL c.e).comp (ContinuousLinearMap.snd ℝ (Conf ι ν) (Conf ι ν))) x :=
    (relL c.e).hasFDerivAt.comp x hasFDerivAt_snd
  have h1 := ((hy.norm_sq.mul hu.norm_sq).sub ((hy.inner ℝ hu).pow 2)).sub
    (hu.norm_sq.const_mul ((2 * M.radius) ^ 2))
  have h2 : fderiv ℝ c.singPoly x = _ := HasFDerivAt.fderiv h1
  have h3 := c.singTime_mul hU
  have h4 : ‖c.rel x.1‖ ^ 2 = (2 * M.radius) ^ 2 + c.singTime x ^ 2 * ‖c.e.relVel x.2‖ ^ 2 := by
    have hU' : ‖c.e.relVel x.2‖ ^ 2 ≠ 0 := by positivity
    refine mul_left_cancel₀ hU' ?_
    unfold Contact.singPoly at h0
    rw [← h3] at h0
    linear_combination h0
  rw [h2, c.sing_rel_sub, map_sub, map_smul]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, innerSL_apply_apply, relL_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, nsmul_eq_mul, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (c.e.relVel x.2) (c.e.relVel ξ.1), h4, ← h3]
  push_cast
  ring

/-! ### Double contacts -/

theorem Contact.sing_contDiffAt_hitTime (c : M.Contact) {N : WithTop ℕ∞} {z : Conf ι ν × Conf ι ν}
    (hU : c.e.relVel z.2 ≠ 0)
    (hd : 0 < inner ℝ (c.rel z.1) (c.e.relVel z.2) ^ 2 -
      ‖c.e.relVel z.2‖ ^ 2 * (‖c.rel z.1‖ ^ 2 - (2 * M.radius) ^ 2)) :
    ContDiffAt ℝ N c.hitTime z := by
  have h1 := (c.sing_contDiff_rel (N := N)).contDiffAt (x := z)
  have h2 := (c.sing_contDiff_relVel (N := N)).contDiffAt (x := z)
  have h3 := h1.inner ℝ h2
  have h4 := h2.norm_sq ℝ
  have h5 := h1.norm_sq ℝ
  have h6 := (h3.neg.sub (((h3.pow 2).sub (h4.mul (h5.sub contDiffAt_const))).sqrt hd.ne')).div h4
    (by positivity)
  exact h6.congr_of_eventuallyEq (Eventually.of_forall fun z => c.hitTime_def z)

/-- The time of the outgoing contact in the past. -/
noncomputable def Contact.singBack (c : M.Contact) (x : Conf ι ν × Conf ι ν) : ℝ :=
  c.hitTime (x.1, -x.2)

/-- The properties of the past contact time at a state that has an outgoing contact. -/
theorem Contact.singBack_props (c : M.Contact) {x : Conf ι ν × Conf ι ν} {s : ℝ}
    (h : ‖c.rel (x.1 - s • x.2)‖ = 2 * M.radius)
    (h' : 0 < inner ℝ (c.rel (x.1 - s • x.2)) (c.e.relVel x.2)) :
    c.singBack x = s ∧ AnalyticAt ℝ c.singBack x ∧
      (∀ ξ, fderiv ℝ c.singBack x ξ = M.massInner
        (((c.e.redMass * inner ℝ (c.rel (x.1 - s • x.2)) (c.e.relVel x.2))⁻¹) •
          c.e.lift (c.rel (x.1 - s • x.2))) (ξ.1 - s • ξ.2)) ∧
      ∀ᶠ y in 𝓝 x, ‖c.rel (y.1 - c.singBack y • y.2)‖ = 2 * M.radius ∧
        0 < inner ℝ (c.rel (y.1 - c.singBack y • y.2)) (c.e.relVel y.2) := by
  have hq : x.1 + s • (-x.2) = x.1 - s • x.2 := by rw [smul_neg, ← sub_eq_add_neg]
  have hn : ‖c.rel (x.1 + s • (-x.2))‖ = 2 * M.radius := by rw [hq]; exact h
  have hn' : inner ℝ (c.rel (x.1 + s • (-x.2))) (c.e.relVel (-x.2)) < 0 := by
    rw [hq, map_neg, inner_neg_right]; linarith
  have hU : c.e.relVel (-x.2) ≠ 0 := by
    intro h0; rw [h0, inner_zero_right] at hn'; exact lt_irrefl _ hn'
  have hd : 0 < inner ℝ (c.rel x.1) (c.e.relVel (-x.2)) ^ 2 -
      ‖c.e.relVel (-x.2)‖ ^ 2 * (‖c.rel x.1‖ ^ 2 - (2 * M.radius) ^ 2) := by
    rw [c.disc_eq hn]; have := hn'.ne; positivity
  have hneg : ContDiff ℝ ω fun x : Conf ι ν × Conf ι ν => (x.1, -x.2) :=
    contDiff_fst.prodMk contDiff_snd.neg
  have hcd : ContDiffAt ℝ ω c.singBack x :=
    ContDiffAt.comp (g := c.hitTime) (f := fun x : Conf ι ν × Conf ι ν => (x.1, -x.2)) x
      (c.sing_contDiffAt_hitTime (z := (x.1, -x.2)) hU hd) hneg.contDiffAt
  refine ⟨c.hitTime_eq hn hn', hcd.analyticAt, fun ξ => ?_, ?_⟩
  · obtain ⟨L, hL, hL'⟩ := c.hasFDerivAt_hitTime hn hn'
    have h1 : HasFDerivAt (fun x : Conf ι ν × Conf ι ν => (x.1, -x.2))
        ((ContinuousLinearMap.fst ℝ (Conf ι ν) (Conf ι ν)).prod
          (-ContinuousLinearMap.snd ℝ (Conf ι ν) (Conf ι ν))) x :=
      hasFDerivAt_fst.prodMk hasFDerivAt_snd.neg
    have h2 : HasFDerivAt c.singBack _ x := HasFDerivAt.comp (g := c.hitTime) x hL h1
    rw [h2.fderiv]
    change L (ξ.1, -ξ.2) = _
    rw [hL', c.hitVar_apply, hq, map_neg, inner_neg_right, sing_mInner_smul_lift, smul_neg,
      ← sub_eq_add_neg]
    have h3 := (redMass_pos c.e).ne'
    have h4 := h'.ne'
    field_simp
  · have c1 := (c.sing_contDiff_rel (N := 0)).continuous
    have c2 := (c.sing_contDiff_relVel (N := 0)).continuous
    have c3 : Continuous fun y : Conf ι ν × Conf ι ν => c.e.relVel (-y.2) := by
      have := c2.neg
      simp only [map_neg]
      exact this
    have e1 : ∀ᶠ y : Conf ι ν × Conf ι ν in 𝓝 x, c.e.relVel (-y.2) ≠ 0 :=
      c3.continuousAt.eventually_ne hU
    have c4 : Continuous fun y : Conf ι ν × Conf ι ν =>
        inner ℝ (c.rel y.1) (c.e.relVel (-y.2)) ^ 2 -
          ‖c.e.relVel (-y.2)‖ ^ 2 * (‖c.rel y.1‖ ^ 2 - (2 * M.radius) ^ 2) :=
      ((c1.inner c3).pow 2).sub ((c3.norm.pow 2).mul ((c1.norm.pow 2).sub continuous_const))
    filter_upwards [e1, c4.continuousAt.eventually (lt_mem_nhds hd)] with y hy1 hy2
    obtain ⟨h1, h2⟩ := c.hitTime_spec hy1 hy2
    have hq' : y.1 + c.hitTime (y.1, -y.2) • (-y.2) = y.1 - c.singBack y • y.2 := by
      rw [smul_neg, ← sub_eq_add_neg]; rfl
    rw [hq'] at h1 h2
    rw [map_neg, inner_neg_right] at h2
    exact ⟨h1, by linarith⟩

end SingularChart

section Physical

variable (cs : Fin n → M.Contact)

variable (M) in
/-- Near a state on a past singular flow-out, the states with a nearby singularity of the same type
form a smooth analytic hypersurface `φ = 0`, contained in the same flow-out, with the conormal `(α,
-σ α)`, where `-σ` is the time of the singularity (Proposition 4.3), and one fixed contact is active
at the singularity, with a nonzero relative velocity. -/
theorem exists_singular_chart {a : Set M.Contact} {x₀ : Conf ι ν × Conf ι ν}
    (h : M.PastSingularAt a x₀) :
    ∃ (W : Set (Conf ι ν × Conf ι ν)) (φ : Conf ι ν × Conf ι ν → ℝ) (c : M.Contact),
      IsOpen W ∧ x₀ ∈ W ∧ AnalyticOnNhd ℝ φ W ∧ φ x₀ = 0 ∧
      ∀ x ∈ W, φ x = 0 → M.PastSingularAt a x ∧ ∃ σ > (0 : ℝ), ∃ α ∈ M.velSpace, α ≠ 0 ∧
        (∀ ξ, fderiv ℝ φ x ξ = M.massInner α (ξ.1 - σ • ξ.2)) ∧
        c.e.relVel x.2 ≠ 0 ∧ ‖c.rel (x.1 - σ • x.2)‖ = 2 * M.radius := by
  have hr := M.radius_pos
  obtain ⟨σ₀, hσ₀, hfree, hsing, hact⟩ := h
  rcases hsing with ⟨c, honly, htan, hU⟩ | ⟨c₁, c₂, hne, hn₁, hn₂, hoth, hli, ho₁, ho₂⟩
  · -- a tangency
    have ht : c.singTime x₀ = σ₀ := c.singTime_eq hU htan
    have e1 := sing_persist (M := M) {c} (c.continuousAt_singTime hU) (by rw [ht]; exact hσ₀) (by
      rw [ht]
      intro u hu c' hc'
      rcases hu.2.eq_or_lt with rfl | hu1
      · exact honly.2 c' hc'
      · exact hfree u ⟨hu.1, hu1⟩ c')
    have e2 : ∀ᶠ x : Conf ι ν × Conf ι ν in 𝓝 x₀, c.e.relVel x.2 ≠ 0 :=
      (c.sing_contDiff_relVel (N := 0)).continuous.continuousAt.eventually_ne hU
    obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 (e1.and e2)
    refine ⟨W, c.singPoly, c, hWo, hxW, fun x _ => ?_, ?_, ?_⟩
    · exact (c.contDiff_singPoly (N := ω)).contDiffAt.analyticAt
    · rw [c.singPoly_eq_zero_iff hU, ht]; exact honly.1
    intro x hx h0
    obtain ⟨⟨hpos, hflight⟩, hUx⟩ := hW x hx
    have hnx := (c.singPoly_eq_zero_iff hUx).1 h0
    have hin := c.singTime_inner hUx
    refine ⟨⟨c.singTime x, hpos, fun u hu c' => ?_, Or.inl ⟨c, ⟨hnx, fun c' hc' => ?_⟩, hin, hUx⟩,
      fun c' => ?_⟩, c.singTime x, hpos, (2 * ‖c.e.relVel x.2‖ ^ 2 / c.e.redMass) •
        c.e.lift (c.rel (x.1 - c.singTime x • x.2)), ?_, ?_, fun ξ => ?_, hUx, hnx⟩
    · by_cases hc : c' = c
      · rw [hc]; exact c.sing_free hnx hin.ge hUx hu.2
      · exact hflight u ⟨hu.1, hu.2.le⟩ c' hc
    · exact hflight _ ⟨hpos.le, le_rfl⟩ c' hc'
    · rw [← hact c']
      constructor
      · intro h1
        by_contra h2
        have h3 : c' ≠ c := fun h3 => h2 (h3 ▸ honly.1)
        exact (hflight _ ⟨hpos.le, le_rfl⟩ c' h3).ne' h1
      · intro h1
        have h3 : c' = c := by_contra fun h2 => (honly.2 c' h2).ne' h1
        rw [h3]; exact hnx
    · exact M.velSpace.smul_mem _ (normalSpace_le _ (lift_mem _ _))
    · intro h1
      have h2 := (smul_eq_zero.1 h1).resolve_left (by have := redMass_pos c.e; positivity)
      have h3 := relVel_lift c.e (c.rel (x.1 - c.singTime x • x.2))
      rw [h2, map_zero] at h3
      rw [← h3, norm_zero] at hnx
      linarith
    · rw [c.fderiv_singPoly hUx h0, sing_mInner_smul_lift]
      have := (redMass_pos c.e).ne'
      field_simp
  · -- a double contact
    obtain ⟨ht₁, ha₁, hd₁, hev₁⟩ := c₁.singBack_props hn₁ ho₁
    obtain ⟨ht₂, ha₂, hd₂, hev₂⟩ := c₂.singBack_props hn₂ ho₂
    have e1 := sing_persist (M := M) {c₁, c₂} ha₁.continuousAt (by rw [ht₁]; exact hσ₀) (by
      rw [ht₁]
      intro u hu c' hc'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc'
      rcases hu.2.eq_or_lt with rfl | hu1
      · exact hoth c' hc'.1 hc'.2
      · exact hfree u ⟨hu.1, hu1⟩ c')
    have hcl : ∀ (c : M.Contact), AnalyticAt ℝ c.singBack x₀ →
        ContinuousAt (fun x : Conf ι ν × Conf ι ν => c.e.lift (c.rel (x.1 - c.singBack x • x.2)))
          x₀ := by
      intro c hc
      refine (liftL c.e).continuous.continuousAt.comp (c.continuous_rel.continuousAt.comp ?_)
      exact continuousAt_fst.sub (hc.continuousAt.smul continuousAt_snd)
    have e2 : ∀ᶠ x : Conf ι ν × Conf ι ν in 𝓝 x₀, LinearIndependent ℝ
        ![c₁.e.lift (c₁.rel (x.1 - c₁.singBack x • x.2)),
          c₂.e.lift (c₂.rel (x.1 - c₂.singBack x • x.2))] := by
      have h1 : ContinuousAt (fun x : Conf ι ν × Conf ι ν =>
          ![c₁.e.lift (c₁.rel (x.1 - c₁.singBack x • x.2)),
            c₂.e.lift (c₂.rel (x.1 - c₂.singBack x • x.2))]) x₀ := by
        rw [continuousAt_pi]
        intro i
        fin_cases i
        · exact hcl c₁ ha₁
        · exact hcl c₂ ha₂
      refine h1.eventually (isOpen_setOfPred_linearIndependent.mem_nhds ?_)
      change LinearIndependent ℝ ![c₁.e.lift (c₁.rel (x₀.1 - c₁.singBack x₀ • x₀.2)),
        c₂.e.lift (c₂.rel (x₀.1 - c₂.singBack x₀ • x₀.2))]
      rw [ht₁, ht₂]
      exact hli
    obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1
      ((e1.and e2).and ((hev₁.and hev₂).and
        (ha₁.eventually_analyticAt.and ha₂.eventually_analyticAt)))
    refine ⟨W, fun x => c₁.singBack x - c₂.singBack x, c₁, hWo, hxW, fun x hx => ?_, ?_, ?_⟩
    · obtain ⟨-, -, h1, h2⟩ := hW x hx
      exact h1.sub h2
    · simp only [ht₁, ht₂, sub_self]
    intro x hx h0
    obtain ⟨⟨⟨hpos, hflight⟩, hlix⟩, ⟨⟨m₁, o₁⟩, ⟨m₂, o₂⟩⟩, a₁, a₂⟩ := hW x hx
    have h12 : c₂.singBack x = c₁.singBack x := (sub_eq_zero.1 h0).symm
    rw [h12] at hlix m₂ o₂
    set s := c₁.singBack x with hs
    have hU₁ : c₁.e.relVel x.2 ≠ 0 := by
      intro h1; rw [h1, inner_zero_right] at o₁; exact lt_irrefl _ o₁
    have hU₂ : c₂.e.relVel x.2 ≠ 0 := by
      intro h1; rw [h1, inner_zero_right] at o₂; exact lt_irrefl _ o₂
    obtain ⟨-, -, d₁, -⟩ := c₁.singBack_props m₁ o₁
    obtain ⟨-, -, d₂, -⟩ := c₂.singBack_props m₂ o₂
    have hr₁ := redMass_pos c₁.e
    refine ⟨⟨s, hpos, fun u hu c' => ?_, Or.inr ⟨c₁, c₂, hne, m₁, m₂, fun c' h1 h2 => ?_, hlix,
      o₁, o₂⟩, fun c' => ?_⟩, s, hpos,
      (c₁.e.redMass * inner ℝ (c₁.rel (x.1 - s • x.2)) (c₁.e.relVel x.2))⁻¹ •
          c₁.e.lift (c₁.rel (x.1 - s • x.2)) -
        (c₂.e.redMass * inner ℝ (c₂.rel (x.1 - s • x.2)) (c₂.e.relVel x.2))⁻¹ •
          c₂.e.lift (c₂.rel (x.1 - s • x.2)), ?_, ?_, fun ξ => ?_, hU₁, m₁⟩
    · by_cases hc : c' = c₁
      · rw [hc]; exact c₁.sing_free m₁ o₁.le hU₁ hu.2
      by_cases hc' : c' = c₂
      · rw [hc']; exact c₂.sing_free m₂ o₂.le hU₂ hu.2
      exact hflight u ⟨hu.1, hu.2.le⟩ c' (by simp [hc, hc'])
    · exact hflight _ ⟨hpos.le, le_rfl⟩ c' (by simp [h1, h2])
    · rw [← hact c']
      constructor
      · intro h1
        by_contra h2
        have h3 : c' ≠ c₁ := fun h3 => h2 (h3 ▸ hn₁)
        have h4 : c' ≠ c₂ := fun h4 => h2 (h4 ▸ hn₂)
        exact (hflight _ ⟨hpos.le, le_rfl⟩ c' (by simp [h3, h4])).ne' h1
      · intro h1
        by_cases h3 : c' = c₁
        · rw [h3]; exact m₁
        by_cases h4 : c' = c₂
        · rw [h4]; exact m₂
        exact absurd h1 (hoth c' h3 h4).ne'
    · exact M.velSpace.sub_mem (M.velSpace.smul_mem _ (normalSpace_le _ (lift_mem _ _)))
        (M.velSpace.smul_mem _ (normalSpace_le _ (lift_mem _ _)))
    · intro h1
      have h2 := (LinearIndependent.pair_iff.1 hlix)
        (c₁.e.redMass * inner ℝ (c₁.rel (x.1 - s • x.2)) (c₁.e.relVel x.2))⁻¹
        (-(c₂.e.redMass * inner ℝ (c₂.rel (x.1 - s • x.2)) (c₂.e.relVel x.2))⁻¹)
        (by rw [neg_smul, ← sub_eq_add_neg]; exact h1)
      exact (by positivity : (c₁.e.redMass *
        inner ℝ (c₁.rel (x.1 - s • x.2)) (c₁.e.relVel x.2))⁻¹ ≠ 0) h2.1
    · rw [mInner_sub_left, ← d₁, ← d₂]
      have h3 := (a₁.differentiableAt.hasFDerivAt.sub a₂.differentiableAt.hasFDerivAt).fderiv
      exact DFunLike.congr_fun h3 ξ

end Physical

end Model

end HardBallsBox
