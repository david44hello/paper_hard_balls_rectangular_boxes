-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.DistBase
public import HardBallsBox.Proofs.TwoPoint
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# The flux through a hypersurface along lifted segments

The points of a hypersurface are moved along the lifts of parallel segments under a local
diffeomorphism. The lifts are unique, depend continuously on their initial point and their length,
and lifts from different points of the hypersurface do not meet. In straightening coordinates the
volume of the points that are reached is an iterated integral over the hypersurface and the lifts,
and the calculus along a single lift bounds the density at its beginning.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Flux

/-! ### Lifts of segments -/

section Lifts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Ψ : E → E}
  {Ω : Set E} {a : E}

/-- Near a point of `Ω` the map is a homeomorphism. -/
theorem local_inv (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 2 Ψ Ω)
    (hdet : ∀ x ∈ Ω, (fderiv ℝ Ψ x).det ≠ 0) {x : E} (hx : x ∈ Ω) :
    ∃ e : OpenPartialHomeomorph E E, x ∈ e.source ∧ ∀ y, e y = Ψ y := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 : ContDiffAt ℝ 2 Ψ x := hΨ.contDiffAt (hΩ.mem_nhds hx)
  let e := (fderiv ℝ Ψ x).toContinuousLinearEquivOfDetNeZero (hdet _ hx)
  have he : (e : E →L[ℝ] E) = fderiv ℝ Ψ x :=
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _
  have hf : HasStrictFDerivAt Ψ (e : E →L[ℝ] E) x := by
    rw [he]
    exact h1.hasStrictFDerivAt' (h1.differentiableAt two_ne_zero).hasFDerivAt two_ne_zero
  exact ⟨hf.toOpenPartialHomeomorph Ψ, hf.mem_toOpenPartialHomeomorph_source, fun y => by
    rw [hf.toOpenPartialHomeomorph_coe]⟩

/-- Two lifts of the same curve that agree at one time agree at all times. -/
theorem lifts_agree (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 2 Ψ Ω)
    (hdet : ∀ x ∈ Ω, (fderiv ℝ Ψ x).det ≠ 0) {c c' : ℝ → E} {τ : ℝ} (hc : ContinuousOn c (Icc 0 τ))
    (hc' : ContinuousOn c' (Icc 0 τ)) (hcΩ : ∀ s ∈ Icc 0 τ, c s ∈ Ω)
    (h : ∀ s ∈ Icc 0 τ, Ψ (c s) = Ψ (c' s)) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc 0 τ) (h0 : c s₀ = c' s₀) :
    ∀ s ∈ Icc 0 τ, c s = c' s := by
  have hconn : PreconnectedSpace (Icc 0 τ) := Subtype.preconnectedSpace isPreconnected_Icc
  have hr : Continuous fun s : Icc 0 τ => c s := continuousOn_iff_continuous_restrict.1 hc
  have hr' : Continuous fun s : Icc 0 τ => c' s := continuousOn_iff_continuous_restrict.1 hc'
  have hclopen : IsClopen {s : Icc 0 τ | c s = c' s} := by
    refine ⟨isClosed_eq hr hr', isOpen_iff_mem_nhds.2 fun s hs => ?_⟩
    obtain ⟨e, he, heq⟩ := local_inv hΩ hΨ hdet (hcΩ s s.2)
    have h1 : ∀ᶠ s' : Icc 0 τ in 𝓝 s, c (s' : ℝ) ∈ e.source :=
      hr.continuousAt.eventually (e.open_source.mem_nhds he)
    have h2 : ∀ᶠ s' : Icc 0 τ in 𝓝 s, c' (s' : ℝ) ∈ e.source := by
      have hs' : c (s : ℝ) = c' s := hs
      rw [hs'] at he
      exact hr'.continuousAt.eventually (e.open_source.mem_nhds he)
    filter_upwards [h1, h2] with s' h3 h4
    refine e.injOn h3 h4 ?_
    rw [heq, heq]
    exact h s' s'.2
  have huniv := hclopen.eq_univ ⟨⟨s₀, hs₀⟩, h0⟩
  intro s hs
  have : (⟨s, hs⟩ : Icc 0 τ) ∈ {s : Icc 0 τ | c s = c' s} := by
    rw [huniv]
    trivial
  exact this

theorem lifts_curve (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 2 Ψ Ω)
    (hdet : ∀ x ∈ Ω, (fderiv ℝ Ψ x).det ≠ 0) {x : E} {τ : ℝ} {c c' : ℝ → E}
    (hc : ContinuousOn c (Icc 0 τ)) (hc0 : c 0 = x) (h : ∀ s ∈ Icc 0 τ, c s ∈ Ω ∧ Ψ (c s) = Ψ x + s • a)
    (hc' : ContinuousOn c' (Icc 0 τ)) (hc0' : c' 0 = x)
    (h' : ∀ s ∈ Icc 0 τ, c' s ∈ Ω ∧ Ψ (c' s) = Ψ x + s • a) : ∀ s ∈ Icc 0 τ, c s = c' s :=
  fun s hs => lifts_agree hΩ hΨ hdet hc hc' (fun r hr => (h r hr).1)
    (fun r hr => (h r hr).2.trans (h' r hr).2.symm) (s₀ := 0) ⟨le_rfl, hs.1.trans hs.2⟩
    (hc0.trans hc0'.symm) s hs

theorem lifts_unique (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 2 Ψ Ω)
    (hdet : ∀ x ∈ Ω, (fderiv ℝ Ψ x).det ≠ 0) {x y y' : E} {τ : ℝ} (hτ : 0 ≤ τ)
    (h : LiftsTo Ψ Ω a x y τ) (h' : LiftsTo Ψ Ω a x y' τ) : y = y' := by
  obtain ⟨c, h1, h2, h3, h4⟩ := h
  obtain ⟨c', h1', h2', h3', h4'⟩ := h'
  rw [← h3, ← h3']
  exact lifts_curve hΩ hΨ hdet h1 h2 h4 h1' h2' h4' τ ⟨hτ, le_rfl⟩

theorem lifts_unique_start (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 2 Ψ Ω)
    (hdet : ∀ x ∈ Ω, (fderiv ℝ Ψ x).det ≠ 0) {x x' y : E} {τ : ℝ} (hτ : 0 ≤ τ)
    (h : LiftsTo Ψ Ω a x y τ) (h' : LiftsTo Ψ Ω a x' y τ) : x = x' := by
  obtain ⟨c, h1, h2, h3, h4⟩ := h
  obtain ⟨c', h1', h2', h3', h4'⟩ := h'
  have h5 : Ψ x = Ψ x' := by
    have h6 := (h4 τ ⟨hτ, le_rfl⟩).2
    have h7 := (h4' τ ⟨hτ, le_rfl⟩).2
    rw [h3] at h6
    rw [h3', h6] at h7
    exact add_right_cancel h7
  rw [← h2, ← h2']
  refine lifts_agree hΩ hΨ hdet h1 h1' (fun r hr => (h4 r hr).1) (fun r hr => ?_)
    (s₀ := τ) ⟨hτ, le_rfl⟩ (h3.trans h3'.symm) 0 ⟨le_rfl, hτ⟩
  rw [(h4 r hr).2, (h4' r hr).2, h5]

theorem lifts_split {x y : E} {τ σ : ℝ} (hσ : 0 ≤ σ) (hστ : σ ≤ τ) (h : LiftsTo Ψ Ω a x y τ) :
    ∃ z, LiftsTo Ψ Ω a x z σ ∧ LiftsTo Ψ Ω a z y (τ - σ) := by
  obtain ⟨c, h1, h2, h3, h4⟩ := h
  refine ⟨c σ, ⟨c, h1.mono (Icc_subset_Icc_right hστ), h2, rfl, fun s hs =>
    h4 s ⟨hs.1, hs.2.trans hστ⟩⟩, fun s => c (σ + s), ?_, by simp, by simp [h3], fun s hs => ?_⟩
  · refine h1.comp (by fun_prop) fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · have h5 := h4 (σ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨h5.1, ?_⟩
    rw [h5.2, (h4 σ ⟨hσ, hστ⟩).2, add_smul, add_assoc]

theorem lifts_concat {x y z : E} {σ ρ : ℝ} (hσ : 0 ≤ σ) (hρ : 0 ≤ ρ) (h : LiftsTo Ψ Ω a x y σ)
    (h' : LiftsTo Ψ Ω a y z ρ) : LiftsTo Ψ Ω a x z (σ + ρ) := by
  obtain ⟨c, h1, h2, h3, h4⟩ := h
  obtain ⟨d, h1', h2', h3', h4'⟩ := h'
  have hy : Ψ y = Ψ x + σ • a := by rw [← h3]; exact (h4 σ ⟨hσ, le_rfl⟩).2
  have hright : ∀ s, σ ≤ s → (if s ≤ σ then c s else d (s - σ)) = d (s - σ) := by
    intro s hs
    split_ifs with h
    · rw [le_antisymm h hs, sub_self, h3, h2']
    · rfl
  refine ⟨fun s => if s ≤ σ then c s else d (s - σ), ?_, ?_, ?_, fun s hs => ?_⟩
  · rw [← Icc_union_Icc_eq_Icc hσ (by linarith : σ ≤ σ + ρ)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact h1.congr fun s hs => if_pos hs.2
    · have h5 : ContinuousOn (fun s => d (s - σ)) (Icc σ (σ + ρ)) :=
        h1'.comp (by fun_prop) fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact h5.congr fun s hs => hright s hs.1
  · simp only
    rw [if_pos hσ, h2]
  · simp only
    rw [hright _ (by linarith), add_sub_cancel_left, h3']
  · by_cases h : s ≤ σ
    · simp only [if_pos h]
      exact h4 s ⟨hs.1, h⟩
    · push Not at h
      simp only
      rw [hright s h.le]
      have h5 := h4' (s - σ) ⟨by linarith, by linarith [hs.2]⟩
      refine ⟨h5.1, ?_⟩
      rw [h5.2, hy, add_assoc, ← add_smul, add_sub_cancel]

/-- Local inverses on balls of a uniform radius along a compact set. -/
theorem uniform_inv (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 2 Ψ Ω)
    (hdet : ∀ x ∈ Ω, (fderiv ℝ Ψ x).det ≠ 0) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ ρ > (0 : ℝ), ∀ y₀ ∈ K, ∃ g : E → E, ContinuousOn g (Metric.ball (Ψ y₀) ρ) ∧
      (∀ v ∈ Metric.ball (Ψ y₀) ρ, g v ∈ Ω ∧ Ψ (g v) = v) ∧ ∀ᶠ y in 𝓝 y₀, g (Ψ y) = y := by
  refine hK.induction_on (p := fun S => ∃ ρ > (0 : ℝ), ∀ y₀ ∈ S, ∃ g : E → E,
    ContinuousOn g (Metric.ball (Ψ y₀) ρ) ∧ (∀ v ∈ Metric.ball (Ψ y₀) ρ, g v ∈ Ω ∧ Ψ (g v) = v) ∧
      ∀ᶠ y in 𝓝 y₀, g (Ψ y) = y) ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
  · rintro S T hST ⟨ρ, hρ, h⟩
    exact ⟨ρ, hρ, fun y hy => h y (hST hy)⟩
  · rintro S T ⟨ρ, hρ, h⟩ ⟨ρ', hρ', h'⟩
    have key : ∀ y₀ : E, ∀ r > min ρ ρ' - 1, (∃ g : E → E, ContinuousOn g (Metric.ball (Ψ y₀) r) ∧
        (∀ v ∈ Metric.ball (Ψ y₀) r, g v ∈ Ω ∧ Ψ (g v) = v) ∧ ∀ᶠ y in 𝓝 y₀, g (Ψ y) = y) →
        min ρ ρ' ≤ r → ∃ g : E → E, ContinuousOn g (Metric.ball (Ψ y₀) (min ρ ρ')) ∧
        (∀ v ∈ Metric.ball (Ψ y₀) (min ρ ρ'), g v ∈ Ω ∧ Ψ (g v) = v) ∧ ∀ᶠ y in 𝓝 y₀, g (Ψ y) = y := by
      rintro y₀ r - ⟨g, h1, h2, h3⟩ hr
      have hsub := Metric.ball_subset_ball (x := Ψ y₀) hr
      exact ⟨g, h1.mono hsub, fun v hv => h2 v (hsub hv), h3⟩
    refine ⟨min ρ ρ', lt_min hρ hρ', fun y hy => ?_⟩
    rcases hy with hy | hy
    · exact key y ρ (by linarith [min_le_left ρ ρ']) (h y hy) (min_le_left _ _)
    · exact key y ρ' (by linarith [min_le_right ρ ρ']) (h' y hy) (min_le_right _ _)
  · intro y₀ hy₀
    obtain ⟨e, he, heq⟩ := local_inv hΩ hΨ hdet (hKΩ hy₀)
    have hopen : IsOpen (e.target ∩ e.symm ⁻¹' Ω) := e.symm.isOpen_inter_preimage hΩ
    have hmem : Ψ y₀ ∈ e.target ∩ e.symm ⁻¹' Ω := by
      rw [← heq]
      refine ⟨e.map_source he, ?_⟩
      rw [mem_preimage, e.left_inv he]
      exact hKΩ hy₀
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen _ hmem
    have hΨc : ContinuousAt Ψ y₀ := (hΨ.contDiffAt (hΩ.mem_nhds (hKΩ hy₀))).continuousAt
    refine ⟨{y | y ∈ e.source ∧ Ψ y ∈ Metric.ball (Ψ y₀) (ρ / 2)}, mem_nhdsWithin_of_mem_nhds
      (inter_mem (e.open_source.mem_nhds he)
        (hΨc.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hρ)))), ρ / 2, half_pos hρ, ?_⟩
    rintro y ⟨hy1, hy2⟩
    have hsub : Metric.ball (Ψ y) (ρ / 2) ⊆ e.target ∩ e.symm ⁻¹' Ω := fun v hv => by
      refine hball ?_
      rw [Metric.mem_ball] at hv hy2 ⊢
      linarith [dist_triangle v (Ψ y) (Ψ y₀)]
    refine ⟨e.symm, e.continuousOn_symm.mono fun v hv => (hsub hv).1, fun v hv => ⟨(hsub hv).2, ?_⟩,
      ?_⟩
    · rw [← heq, e.right_inv (hsub hv).1]
    · filter_upwards [e.open_source.mem_nhds hy1] with y' hy'
      rw [← heq, e.left_inv hy']

/-- Lifts depend continuously on their initial point and their length. -/
theorem lift_stable (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 2 Ψ Ω)
    (hdet : ∀ x ∈ Ω, (fderiv ℝ Ψ x).det ≠ 0) {x₀ y₀ : E} {τ₀ : ℝ} (hτ : 0 ≤ τ₀)
    (h : LiftsTo Ψ Ω a x₀ y₀ τ₀) {O : Set E} (hO : O ∈ 𝓝 y₀) :
    ∀ᶠ w : E × ℝ in 𝓝 (x₀, τ₀), 0 ≤ w.2 → ∃ y ∈ O, LiftsTo Ψ Ω a w.1 y w.2 := by
  obtain ⟨c, h1, h2, h3, h4⟩ := h
  have hK : IsCompact (c '' Icc 0 τ₀) := isCompact_Icc.image_of_continuousOn h1
  obtain ⟨ρ, hρ, hinv⟩ := uniform_inv hΩ hΨ hdet hK (by rintro _ ⟨s, hs, rfl⟩; exact (h4 s hs).1)
  obtain ⟨n, hn⟩ := exists_nat_gt ((τ₀ + 1) * ‖a‖ / (ρ / 2))
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hstep : ∀ t : ℝ, 0 ≤ t → t ≤ (τ₀ + 1) / n → ‖t • a‖ < ρ / 2 := by
    intro t ht0 ht
    rw [norm_smul, Real.norm_of_nonneg ht0]
    calc t * ‖a‖ ≤ (τ₀ + 1) / n * ‖a‖ := by gcongr
      _ = (τ₀ + 1) * ‖a‖ / n := by ring
      _ < ρ / 2 := by
          rw [div_lt_iff₀ hn0]
          rw [div_lt_iff₀ (half_pos hρ)] at hn
          linarith
  have hev : ∀ᶠ w : E × ℝ in 𝓝 (x₀, τ₀), w.2 < τ₀ + 1 :=
    continuous_snd.continuousAt.eventually (gt_mem_nhds (lt_add_one τ₀))
  have key : ∀ i : ℕ, i ≤ n → ∀ O ∈ 𝓝 (c (i * (τ₀ / n))), ∀ᶠ w : E × ℝ in 𝓝 (x₀, τ₀), 0 ≤ w.2 →
      ∃ y ∈ O, LiftsTo Ψ Ω a w.1 y (i * (w.2 / n)) := by
    intro i
    induction i with
    | zero =>
      intro _ O hO
      rw [Nat.cast_zero, zero_mul, h2] at hO
      have hx₀ : x₀ ∈ Ω := by
        rw [← h2]
        exact (h4 0 ⟨le_rfl, hτ⟩).1
      have h5 : ∀ᶠ w : E × ℝ in 𝓝 (x₀, τ₀), w.1 ∈ O ∩ Ω :=
        continuous_fst.continuousAt.eventually (inter_mem hO (hΩ.mem_nhds hx₀))
      filter_upwards [h5] with w hw _
      refine ⟨w.1, hw.1, fun _ => w.1, continuousOn_const, rfl, rfl, fun s hs => ⟨hw.2, ?_⟩⟩
      rw [Nat.cast_zero, zero_mul] at hs
      rw [le_antisymm hs.2 hs.1, zero_smul, add_zero]
    | succ i ih =>
      intro hi O hO
      have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
      set θ₀ : ℝ := τ₀ / n with hθ₀
      have hθ0 : 0 ≤ θ₀ := by positivity
      have hnθ : n * θ₀ = τ₀ := by rw [hθ₀]; field_simp
      have hσ : (i * θ₀ : ℝ) ∈ Icc 0 τ₀ := ⟨by positivity, by nlinarith⟩
      have hσ' : ∀ s ∈ Icc 0 θ₀, (i * θ₀ + s : ℝ) ∈ Icc 0 τ₀ := fun s hs =>
        ⟨by linarith [hs.1, hσ.1], by nlinarith [hs.2]⟩
      obtain ⟨g, hg1, hg2, hg3⟩ := hinv (c (i * θ₀)) ⟨_, hσ, rfl⟩
      have hθle : θ₀ ≤ (τ₀ + 1) / n := by rw [hθ₀]; gcongr; linarith
      -- the lift near the point
      have hmem : ∀ y, Ψ y ∈ Metric.ball (Ψ (c (i * θ₀))) (ρ / 2) → ∀ t : ℝ, 0 ≤ t →
          t ≤ (τ₀ + 1) / n → Ψ y + t • a ∈ Metric.ball (Ψ (c (i * θ₀))) ρ := by
        intro y hy t ht0 ht
        rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
        have h5 : Ψ y + t • a - Ψ (c (i * θ₀)) = (Ψ y - Ψ (c (i * θ₀))) + t • a := by abel
        rw [h5]
        linarith [norm_add_le (Ψ y - Ψ (c (i * θ₀))) (t • a), hstep t ht0 ht]
      have hcurve : ∀ y, y ∈ Ω → Ψ y ∈ Metric.ball (Ψ (c (i * θ₀))) (ρ / 2) → g (Ψ y) = y →
          ∀ t : ℝ, 0 ≤ t → t ≤ (τ₀ + 1) / n → ContinuousOn (fun s : ℝ => g (Ψ y + s • a)) (Icc 0 t) ∧
            ∀ s ∈ Icc 0 t, g (Ψ y + s • a) ∈ Ω ∧ Ψ (g (Ψ y + s • a)) = Ψ y + s • a := by
        intro y _ hy _ t _ ht
        have h5 : ∀ s ∈ Icc 0 t, Ψ y + s • a ∈ Metric.ball (Ψ (c (i * θ₀))) ρ := fun s hs =>
          hmem y hy s hs.1 (hs.2.trans ht)
        exact ⟨hg1.comp (by fun_prop) h5, fun s hs => hg2 _ (h5 s hs)⟩
      have hself : g (Ψ (c (i * θ₀))) = c (i * θ₀) := hg3.self_of_nhds
      have hΩc : c (i * θ₀) ∈ Ω := (h4 _ hσ).1
      have hend : c ((i + 1 : ℕ) * θ₀) = g (Ψ (c (i * θ₀)) + θ₀ • a) := by
        obtain ⟨h5, h6⟩ := hcurve _ hΩc (Metric.mem_ball_self (half_pos hρ)) hself θ₀ hθ0 hθle
        have h7 := lifts_curve (a := a) hΩ hΨ hdet (x := c (i * θ₀)) (c := fun s => c (i * θ₀ + s))
          (h1.comp (by fun_prop) hσ') (by simp) (fun s hs => ⟨(h4 _ (hσ' s hs)).1, by
            rw [(h4 _ (hσ' s hs)).2, (h4 _ hσ).2, add_smul, add_assoc]⟩) h5 (by simp [hself]) h6 θ₀
          ⟨hθ0, le_rfl⟩
        rw [← h7, show ((i + 1 : ℕ) : ℝ) * θ₀ = i * θ₀ + θ₀ by push_cast; ring]
      rw [hend] at hO
      have hΨc : ContinuousAt Ψ (c (i * θ₀)) := (hΨ.contDiffAt (hΩ.mem_nhds hΩc)).continuousAt
      have hcont : ContinuousAt (fun w : E × ℝ => g (Ψ w.1 + w.2 • a)) (c (i * θ₀), θ₀) := by
        have h5 : ContinuousAt (fun w : E × ℝ => Ψ w.1 + w.2 • a) (c (i * θ₀), θ₀) :=
          (ContinuousAt.comp (f := Prod.fst) (x := (c (i * θ₀), θ₀)) hΨc continuousAt_fst).add
            (by fun_prop)
        refine ContinuousAt.comp (g := g) (f := fun w : E × ℝ => Ψ w.1 + w.2 • a) ?_ h5
        exact hg1.continuousAt (Metric.isOpen_ball.mem_nhds
          (hmem _ (Metric.mem_ball_self (half_pos hρ)) θ₀ hθ0 hθle))
      have h5 := hcont.eventually hO
      rw [nhds_prod_eq, eventually_prod_iff] at h5
      obtain ⟨pa, hpa, pb, hpb, hpab⟩ := h5
      have h6 : ∀ᶠ y in 𝓝 (c (i * θ₀)), pa y ∧ g (Ψ y) = y ∧
          Ψ y ∈ Metric.ball (Ψ (c (i * θ₀))) (ρ / 2) ∧ y ∈ Ω :=
        hpa.and (hg3.and ((hΨc.eventually (Metric.ball_mem_nhds _ (half_pos hρ))).and
          (hΩ.mem_nhds hΩc)))
      have h7 : ∀ᶠ w : E × ℝ in 𝓝 (x₀, τ₀), pb (w.2 / n) := by
        have : Tendsto (fun w : E × ℝ => w.2 / n) (𝓝 (x₀, τ₀)) (𝓝 (τ₀ / n)) :=
          (by fun_prop : Continuous fun w : E × ℝ => w.2 / n).tendsto (x₀, τ₀)
        exact this.eventually hpb
      filter_upwards [ih (by omega) _ h6, h7, hev] with w hw1 hw2 hw3 hw0
      obtain ⟨y, ⟨hy1, hy2, hy3, hy4⟩, hy5⟩ := hw1 hw0
      have hwn0 : 0 ≤ w.2 / n := by positivity
      have hwn : w.2 / n ≤ (τ₀ + 1) / n := by gcongr
      obtain ⟨h8, h9⟩ := hcurve y hy4 hy3 hy2 _ hwn0 hwn
      refine ⟨g (Ψ y + (w.2 / n) • a), hpab hy1 hw2, ?_⟩
      have h10 : LiftsTo Ψ Ω a y (g (Ψ y + (w.2 / n) • a)) (w.2 / n) :=
        ⟨_, h8, by simp [hy2], rfl, h9⟩
      have h11 := lifts_concat (by positivity) hwn0 hy5 h10
      have h12 : ((i + 1 : ℕ) : ℝ) * (w.2 / n) = i * (w.2 / n) + w.2 / n := by
        push_cast
        ring
      rw [h12]
      exact h11
  have hnn : (n : ℝ) * (τ₀ / n) = τ₀ := by field_simp
  have h5 := key n le_rfl O (by rw [hnn, h3]; exact hO)
  filter_upwards [h5] with w hw hw0
  obtain ⟨y, hy, hy'⟩ := hw hw0
  refine ⟨y, hy, ?_⟩
  have : (n : ℝ) * (w.2 / n) = w.2 := by field_simp
  rwa [this] at hy'

/-! ### The endpoint of a lift as a function -/

open Classical in
/-- The endpoint of the lift of length `w.2` from `w.1`. -/
@[expose] noncomputable def fl (Ψ : E → E) (Ω : Set E) (a : E) (w : E × ℝ) : E :=
  if h : ∃ y, LiftsTo Ψ Ω a w.1 y w.2 then h.choose else w.1

/-- The pairs of an initial point and a length for which there is a lift. -/
@[expose] def dom (Ψ : E → E) (Ω : Set E) (a : E) : Set (E × ℝ) :=
  {w | 0 ≤ w.2 ∧ ∃ y, LiftsTo Ψ Ω a w.1 y w.2}

theorem fl_spec {w : E × ℝ} (h : w ∈ dom Ψ Ω a) : LiftsTo Ψ Ω a w.1 (fl Ψ Ω a w) w.2 := by
  unfold fl
  rw [dif_pos h.2]
  exact h.2.choose_spec

theorem fl_eq (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 2 Ψ Ω) (hdet : ∀ x ∈ Ω, (fderiv ℝ Ψ x).det ≠ 0)
    {x y : E} {τ : ℝ} (hτ : 0 ≤ τ) (h : LiftsTo Ψ Ω a x y τ) : fl Ψ Ω a (x, τ) = y :=
  lifts_unique hΩ hΨ hdet hτ (fl_spec (w := (x, τ)) ⟨hτ, y, h⟩) h

theorem dom_nhds (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 2 Ψ Ω) (hdet : ∀ x ∈ Ω, (fderiv ℝ Ψ x).det ≠ 0)
    {w : E × ℝ} (hw : w ∈ dom Ψ Ω a) {O : Set E} (hO : O ∈ 𝓝 (fl Ψ Ω a w)) :
    ∀ᶠ w' in 𝓝 w, 0 ≤ w'.2 → w' ∈ dom Ψ Ω a ∧ fl Ψ Ω a w' ∈ O := by
  filter_upwards [lift_stable hΩ hΨ hdet hw.1 (fl_spec hw) hO] with w' hw' h0
  obtain ⟨y, hy, hy'⟩ := hw' h0
  exact ⟨⟨h0, y, hy'⟩, by rwa [show fl Ψ Ω a w' = y from fl_eq hΩ hΨ hdet h0 hy']⟩

theorem fl_continuousOn (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 2 Ψ Ω)
    (hdet : ∀ x ∈ Ω, (fderiv ℝ Ψ x).det ≠ 0) : ContinuousOn (fl Ψ Ω a) (dom Ψ Ω a) := by
  intro w hw O hO
  rw [mem_map]
  refine mem_nhdsWithin_iff_eventually.2 ?_
  filter_upwards [dom_nhds hΩ hΨ hdet hw hO] with w' hw' h
  exact (hw' h.1).2

theorem measurableSet_dom [MeasurableSpace E] [BorelSpace E] (hΩ : IsOpen Ω)
    (hΨ : ContDiffOn ℝ 2 Ψ Ω) (hdet : ∀ x ∈ Ω, (fderiv ℝ Ψ x).det ≠ 0) :
    MeasurableSet (dom Ψ Ω a) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have h1 : dom Ψ Ω a = {w : E × ℝ | 0 ≤ w.2} ∩ interior (dom Ψ Ω a ∪ {w : E × ℝ | w.2 < 0}) := by
    ext w
    constructor
    · intro hw
      refine ⟨hw.1, mem_interior_iff_mem_nhds.2 ?_⟩
      filter_upwards [dom_nhds hΩ hΨ hdet hw univ_mem] with w' hw'
      by_cases h : 0 ≤ w'.2
      · exact Or.inl (hw' h).1
      · exact Or.inr (not_le.1 h)
    · rintro ⟨h1, h2⟩
      rcases interior_subset h2 with h | h
      · exact h
      · exact absurd (show (0 : ℝ) ≤ w.2 from h1) (not_le.2 (show w.2 < 0 from h))
  rw [h1]
  exact (measurableSet_le measurable_const measurable_snd).inter isOpen_interior.measurableSet

/-- The points from which there is a lift of a given positive length form an open set. -/
theorem isOpen_liftable (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 2 Ψ Ω)
    (hdet : ∀ x ∈ Ω, (fderiv ℝ Ψ x).det ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    IsOpen {y | ∃ z, LiftsTo Ψ Ω a y z ε} := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have h1 := dom_nhds hΩ hΨ hdet (w := (y, ε)) (a := a) ⟨hε, hy⟩ univ_mem
  have h2 : Tendsto (fun y' : E => (y', ε)) (𝓝 y) (𝓝 (y, ε)) :=
    (by fun_prop : Continuous fun y' : E => (y', ε)).tendsto y
  filter_upwards [h2.eventually h1] with y' hy'
  exact (hy' hε).1.2

end Lifts

/-! ### Calculus along a lift -/

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Ψ : E → E}
  {Ω : Set E} {a : E}

/-- The determinant is a smooth function of the linear map. -/
theorem contDiff_det : ContDiff ℝ 1 fun A : E →L[ℝ] E => A.det := by
  classical
  let b := Module.finBasis ℝ E
  have h1 : (fun A : E →L[ℝ] E => A.det) =
      fun A => ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)), (Equiv.Perm.sign σ : ℤ) •
        ∏ i, b.repr (A (b i)) (σ i) := by
    funext A
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [LinearMap.toMatrix_apply]
    rfl
  rw [h1]
  refine ContDiff.sum fun σ _ => ?_
  refine ContDiff.const_smul _ (contDiff_prod fun i _ => ?_)
  let L : (E →L[ℝ] E) →ₗ[ℝ] ℝ :=
    { toFun := fun A => b.repr (A (b i)) (σ i)
      map_add' := fun A B => by simp
      map_smul' := fun c A => by simp }
  exact (LinearMap.toContinuousLinearMap L).contDiff

/-- The direction of the lifts. -/
@[expose] noncomputable def dir (Ψ : E → E) (a : E) (y : E) : E := (fderiv ℝ Ψ y).inverse a

theorem dir_spec (hdet : ∀ x ∈ Ω, (fderiv ℝ Ψ x).det ≠ 0) {y : E} (hy : y ∈ Ω) :
    fderiv ℝ Ψ y (dir Ψ a y) = a ∧ ∀ ξ, fderiv ℝ Ψ y ξ = a → ξ = dir Ψ a y := by
  let e := (fderiv ℝ Ψ y).toContinuousLinearEquivOfDetNeZero (hdet _ hy)
  have he : (e : E →L[ℝ] E) = fderiv ℝ Ψ y :=
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _
  have h1 : dir Ψ a y = e.symm a := by
    unfold dir
    rw [← he, ContinuousLinearMap.inverse_equiv]
    rfl
  rw [h1, ← he]
  refine ⟨e.apply_symm_apply a, fun ξ hξ => ?_⟩
  rw [← hξ]
  exact (e.symm_apply_apply ξ).symm

theorem dir_continuousOn (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 2 Ψ Ω)
    (hdet : ∀ x ∈ Ω, (fderiv ℝ Ψ x).det ≠ 0) : ContinuousOn (dir Ψ a) Ω := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro y hy
  have h1 : ContinuousAt (fderiv ℝ Ψ) y :=
    (hΨ.contDiffAt (hΩ.mem_nhds hy)).continuousAt_fderiv two_ne_zero
  let e := (fderiv ℝ Ψ y).toContinuousLinearEquivOfDetNeZero (hdet _ hy)
  have he : (e : E →L[ℝ] E) = fderiv ℝ Ψ y :=
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _
  have h2 : ContinuousAt (ContinuousLinearMap.inverse : (E →L[ℝ] E) → (E →L[ℝ] E))
      (fderiv ℝ Ψ y) := by
    rw [← he]
    exact (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) e).continuousAt
  have h3 : ContinuousAt (fun z => (fderiv ℝ Ψ z).inverse) y := ContinuousAt.comp h2 h1
  exact (h3.clm_apply continuousAt_const).continuousWithinAt

theorem lift_deriv (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 2 Ψ Ω)
    (hdet : ∀ x ∈ Ω, (fderiv ℝ Ψ x).det ≠ 0) {x : E} {τ : ℝ} {c : ℝ → E}
    (hc : ContinuousOn c (Icc 0 τ)) (hl : ∀ s ∈ Icc 0 τ, c s ∈ Ω ∧ Ψ (c s) = Ψ x + s • a) {s : ℝ}
    (hs : s ∈ Icc 0 τ) : HasDerivWithinAt c (dir Ψ a (c s)) (Icc 0 τ) s := by
  obtain ⟨ξ, h1, h2⟩ := Model.Twop.lift_hasDerivWithinAt hΩ hΨ hdet hc hl hs
  rwa [(dir_spec hdet (hl s hs).1).2 ξ h1] at h2

/-- The function `φ` decreases along the lifts. -/
theorem phi_decrease (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 2 Ψ Ω)
    (hdet : ∀ x ∈ Ω, (fderiv ℝ Ψ x).det ≠ 0) {φ : E → ℝ} (hφ : ContDiffOn ℝ 1 φ Ω) {r : ℝ}
    (hr : ∀ x ∈ Ω, ∀ ξ, fderiv ℝ Ψ x ξ = a → fderiv ℝ φ x ξ ≤ -r) {x y : E} {τ : ℝ} (hτ : 0 ≤ τ)
    (h : LiftsTo Ψ Ω a x y τ) : φ y ≤ φ x - r * τ := by
  obtain ⟨c, hc, hc0, hcτ, hl⟩ := h
  have hd : ∀ s ∈ Icc 0 τ, HasDerivWithinAt (fun s => φ (c s))
      (fderiv ℝ φ (c s) (dir Ψ a (c s))) (Icc 0 τ) s := fun s hs =>
    ((hφ.contDiffAt (hΩ.mem_nhds (hl s hs).1)).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivWithinAt s (lift_deriv hΩ hΨ hdet hc hl hs)
  have h1 := image_le_of_deriv_right_le_deriv_boundary (f := fun s => φ (c s))
    (f' := fun s => fderiv ℝ φ (c s) (dir Ψ a (c s))) (B := fun s => φ x - r * s)
    (B' := fun _ => -r) (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1)))
    (by simp [hc0]) (by fun_prop)
    (fun s _ => by
      have h2 := ((hasDerivAt_id s).const_mul r).const_sub (φ x)
      simpa using h2.hasDerivWithinAt)
    (fun s hs => hr _ (hl s ⟨hs.1, hs.2.le⟩).1 _ (dir_spec hdet (hl s ⟨hs.1, hs.2.le⟩).1).1)
    (⟨hτ, le_rfl⟩ : τ ∈ Icc 0 τ)
  simp only [hcτ] at h1
  exact h1

/-- The endpoints of the lifts from a level set of `φ` are different for different lifts. -/
theorem fl_injOn (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 2 Ψ Ω)
    (hdet : ∀ x ∈ Ω, (fderiv ℝ Ψ x).det ≠ 0) {φ : E → ℝ} (hφ : ContDiffOn ℝ 1 φ Ω) {r : ℝ}
    (hr0 : 0 < r) (hr : ∀ x ∈ Ω, ∀ ξ, fderiv ℝ Ψ x ξ = a → fderiv ℝ φ x ξ ≤ -r) {A : Set E}
    (hA : ∀ x ∈ A, φ x = 0) : InjOn (fl Ψ Ω a) (dom Ψ Ω a ∩ {w | w.1 ∈ A}) := by
  have key : ∀ w ∈ dom Ψ Ω a ∩ {w | w.1 ∈ A}, ∀ w' ∈ dom Ψ Ω a ∩ {w | w.1 ∈ A},
      fl Ψ Ω a w = fl Ψ Ω a w' → w'.2 ≤ w.2 → w = w' := by
    rintro w ⟨hw, hwA⟩ w' ⟨hw', hwA'⟩ heq hle
    obtain ⟨z, h1, h2⟩ := lifts_split (σ := w.2 - w'.2) (by linarith) (by linarith [hw'.1])
      (fl_spec hw)
    rw [sub_sub_cancel, heq] at h2
    have h3 : z = w'.1 := lifts_unique_start hΩ hΨ hdet hw'.1 h2 (fl_spec hw')
    have h4 := phi_decrease hΩ hΨ hdet hφ hr (by linarith) h1
    rw [h3, hA _ hwA', hA _ hwA] at h4
    have h5 : w.2 = w'.2 := by nlinarith
    refine Prod.ext ?_ h5
    rw [← h3]
    refine lifts_unique hΩ hΨ hdet le_rfl (x := w.1) (τ := 0) (a := a) ?_ (by rwa [h5, sub_self] at h1)
    obtain ⟨c, h6, h7, -, h8⟩ := fl_spec hw
    refine ⟨fun _ => w.1, continuousOn_const, rfl, rfl, fun s hs => ⟨?_, ?_⟩⟩
    · have := (h8 0 ⟨le_rfl, hw.1⟩).1
      rwa [h7] at this
    · rw [le_antisymm hs.2 hs.1, zero_smul, add_zero]
  intro w hw w' hw' heq
  rcases le_total w'.2 w.2 with h | h
  · exact key w hw w' hw' heq h
  · exact (key w' hw' w hw heq.symm h).symm

/-- The absolute value of the Jacobian. -/
@[expose] noncomputable def jac (Ψ : E → E) (y : E) : ℝ := |(fderiv ℝ Ψ y).det|

/-- The reciprocal of the Jacobian at the beginning of a lift is bounded by its value at the end and the
integral of the logarithmic derivative. -/
theorem weight_le (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 2 Ψ Ω)
    (hdet : ∀ x ∈ Ω, (fderiv ℝ Ψ x).det ≠ 0) {D : E → ℝ≥0∞}
    (hD : ∀ x ∈ Ω, ENNReal.ofReal
      |fderiv ℝ (fun y => Real.log |(fderiv ℝ Ψ y).det|) x (dir Ψ a x)| ≤ D x) {x : E} {τ : ℝ}
    (hτ : 0 ≤ τ) {c : ℝ → E} (hc : ContinuousOn c (Icc 0 τ)) (hc0 : c 0 = x)
    (hl : ∀ s ∈ Icc 0 τ, c s ∈ Ω ∧ Ψ (c s) = Ψ x + s • a) :
    ENNReal.ofReal (jac Ψ x)⁻¹ ≤ ENNReal.ofReal (jac Ψ (c τ))⁻¹ +
      ∫⁻ s in Icc 0 τ, D (c s) * ENNReal.ofReal (jac Ψ (c s))⁻¹ := by
  set lg : E → ℝ := fun y => Real.log |(fderiv ℝ Ψ y).det| with hlg
  have hexp : ∀ y ∈ Ω, (jac Ψ y)⁻¹ = Real.exp (-lg y) := fun y hy => by
    rw [Real.exp_neg, hlg, Real.exp_log (abs_pos.2 (hdet y hy)), jac]
  have hlgs : ContDiffOn ℝ 1 lg Ω := by
    have h1 : ContDiffOn ℝ 1 (fun y => (fderiv ℝ Ψ y).det) Ω :=
      contDiff_det.comp_contDiffOn (hΨ.fderiv_of_isOpen hΩ (by norm_num))
    have h2 : lg = fun y => Real.log ((fderiv ℝ Ψ y).det) := by
      funext y
      simp only [hlg, Real.log_abs]
    rw [h2]
    exact h1.log hdet
  set G : ℝ → ℝ := fun s => Real.exp (-lg (c s)) with hG
  set G' : ℝ → ℝ := fun s =>
    Real.exp (-lg (c s)) * -(fderiv ℝ lg (c s) (dir Ψ a (c s))) with hG'
  have hcΩ : MapsTo c (Icc 0 τ) Ω := fun s hs => (hl s hs).1
  have hd : ∀ s ∈ Icc 0 τ, HasDerivWithinAt G (G' s) (Icc 0 τ) s := fun s hs => by
    have h1 : HasDerivWithinAt (fun s => lg (c s)) (fderiv ℝ lg (c s) (dir Ψ a (c s))) (Icc 0 τ) s :=
      ((hlgs.contDiffAt (hΩ.mem_nhds (hl s hs).1)).differentiableAt
        one_ne_zero).hasFDerivAt.comp_hasDerivWithinAt s (lift_deriv hΩ hΨ hdet hc hl hs)
    exact h1.neg.exp
  have hG'c : ContinuousOn G' (Icc 0 τ) := by
    have h1 : ContinuousOn (fun s => fderiv ℝ lg (c s) (dir Ψ a (c s))) (Icc 0 τ) :=
      ((hlgs.continuousOn_fderiv_of_isOpen hΩ le_rfl).comp hc hcΩ).clm_apply
        ((dir_continuousOn hΩ hΨ hdet).comp hc hcΩ)
    exact ((hlgs.continuousOn.comp hc hcΩ).neg.rexp).mul h1.neg
  have hint : IntervalIntegrable G' volume 0 τ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hτ]
    exact hG'c.integrableOn_Icc
  have hftc : ∫ s in (0 : ℝ)..τ, G' s = G τ - G 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right ?_ (fun s hs => ?_) hint
    · rw [uIcc_of_le hτ]
      exact fun s hs => (hd s hs).continuousWithinAt
    · rw [min_eq_left hτ, max_eq_right hτ] at hs
      exact ((hd s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt
  have h1 : G 0 ≤ G τ + ∫ s in Icc 0 τ, |G' s| := by
    have h2 : |∫ s in (0 : ℝ)..τ, G' s| ≤ ∫ s in (0 : ℝ)..τ, |G' s| :=
      intervalIntegral.abs_integral_le_integral_abs hτ
    rw [hftc, intervalIntegral.integral_of_le hτ, ← integral_Icc_eq_integral_Ioc] at h2
    linarith [neg_abs_le (G τ - G 0)]
  have h2 : ENNReal.ofReal (∫ s in Icc 0 τ, |G' s|) = ∫⁻ s in Icc 0 τ, ENNReal.ofReal |G' s| :=
    ofReal_integral_eq_lintegral_ofReal (hG'c.abs.integrableOn_Icc)
      (Eventually.of_forall fun s => abs_nonneg _)
  have hx : x ∈ Ω := by rw [← hc0]; exact (hl 0 ⟨le_rfl, hτ⟩).1
  rw [hexp x hx, hexp _ (hl τ ⟨hτ, le_rfl⟩).1]
  calc ENNReal.ofReal (Real.exp (-lg x)) = ENNReal.ofReal (G 0) := by rw [hG]; simp only [hc0]
    _ ≤ ENNReal.ofReal (G τ + ∫ s in Icc 0 τ, |G' s|) := ENNReal.ofReal_le_ofReal h1
    _ ≤ ENNReal.ofReal (G τ) + ENNReal.ofReal (∫ s in Icc 0 τ, |G' s|) := ENNReal.ofReal_add_le
    _ = ENNReal.ofReal (G τ) + ∫⁻ s in Icc 0 τ, ENNReal.ofReal |G' s| := by rw [h2]
    _ ≤ _ := by
        refine add_le_add le_rfl (setLIntegral_mono' measurableSet_Icc fun s hs => ?_)
        rw [hexp _ (hl s hs).1, hG']
        simp only
        rw [abs_mul, abs_neg, Real.abs_exp, mul_comm, ENNReal.ofReal_mul (abs_nonneg _)]
        gcongr
        exact hD _ (hl s hs).1

/-! ### The inequality on a single lift -/

/-- The integral of the weights along a lift. -/
theorem fiber_le [MeasurableSpace E] (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 2 Ψ Ω)
    (hdet : ∀ x ∈ Ω, (fderiv ℝ Ψ x).det ≠ 0) {D : E → ℝ≥0∞}
    (hD : ∀ x ∈ Ω, ENNReal.ofReal
      |fderiv ℝ (fun y => Real.log |(fderiv ℝ Ψ y).det|) x (dir Ψ a x)| ≤ D x) {x : E} {ε η : ℝ}
    (hε : 0 < ε) (hεη : ε ≤ η) (hx : ∃ y, LiftsTo Ψ Ω a x y ε) :
    ENNReal.ofReal (jac Ψ x)⁻¹ ≤ ∫⁻ τ in {τ | τ ∈ Ico 0 η ∧ (x, τ) ∈ dom Ψ Ω a},
      (ENNReal.ofReal (1 / η) + D (fl Ψ Ω a (x, τ)) +
        {y | ¬ ∃ z, LiftsTo Ψ Ω a y z ε}.indicator (fun _ => ENNReal.ofReal (1 / ε))
          (fl Ψ Ω a (x, τ))) * ENNReal.ofReal (jac Ψ (fl Ψ Ω a (x, τ)))⁻¹ := by
  have hη : 0 < η := hε.trans_le hεη
  set I : Set ℝ := {τ | τ ∈ Ico 0 η ∧ (x, τ) ∈ dom Ψ Ω a} with hI
  set j : ℝ → ℝ≥0∞ := fun τ => ENNReal.ofReal (jac Ψ (fl Ψ Ω a (x, τ)))⁻¹ with hj
  set X : ℝ≥0∞ := ∫⁻ τ in I, D (fl Ψ Ω a (x, τ)) * j τ with hX
  set j0 : ℝ≥0∞ := ENNReal.ofReal (jac Ψ x)⁻¹ with hj0
  have hdown : ∀ τ σ : ℝ, (∃ y, LiftsTo Ψ Ω a x y τ) → 0 ≤ σ → σ ≤ τ → (x, σ) ∈ dom Ψ Ω a := by
    rintro τ σ ⟨y, hy⟩ h1 h2
    obtain ⟨z, hz, -⟩ := lifts_split h1 h2 hy
    exact ⟨h1, z, hz⟩
  -- the bound by one later point
  have hone : ∀ τ ∈ I, j0 ≤ j τ + X := by
    rintro τ ⟨hτ, hτd⟩
    obtain ⟨c, hc, hc0, hcτ, hl⟩ := fl_spec hτd
    simp only at hc0 hcτ hl hc
    have hcs : ∀ s ∈ Icc 0 τ, fl Ψ Ω a (x, s) = c s := fun s hs =>
      fl_eq hΩ hΨ hdet hs.1 ⟨c, hc.mono (Icc_subset_Icc_right hs.2), hc0, rfl, fun r hr =>
        hl r ⟨hr.1, hr.2.trans hs.2⟩⟩
    have h1 := weight_le hΩ hΨ hdet hD hτ.1 hc hc0 hl
    refine h1.trans (add_le_add ?_ ?_)
    · rw [hj]
      simp only
      rw [hcτ]
    · have h2 : ∫⁻ s in Icc 0 τ, D (c s) * ENNReal.ofReal (jac Ψ (c s))⁻¹ =
          ∫⁻ s in Icc 0 τ, D (fl Ψ Ω a (x, s)) * j s := by
        refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
        simp only [hj, hcs s hs]
      rw [h2]
      exact lintegral_mono_set fun s hs => ⟨⟨hs.1, hs.2.trans_lt hτ.2⟩,
        hdown τ s hτd.2 hs.1 hs.2⟩
  -- the average over a part of the interval
  have havg : ∀ (V : Set ℝ) (v : ℝ), 0 < v → V ⊆ I → MeasurableSet V →
      volume V = ENNReal.ofReal v → j0 ≤ ENNReal.ofReal (1 / v) * (∫⁻ τ in V, j τ) + X := by
    intro V v hv hVI hVm hVv
    have h1 : ENNReal.ofReal v * j0 ≤ (∫⁻ τ in V, j τ) + ENNReal.ofReal v * X := by
      calc ENNReal.ofReal v * j0 = ∫⁻ _ in V, j0 := by
            rw [setLIntegral_const, hVv, mul_comm]
        _ ≤ ∫⁻ τ in V, (j τ + X) := setLIntegral_mono' hVm fun τ hτ => hone τ (hVI hτ)
        _ = (∫⁻ τ in V, j τ) + ENNReal.ofReal v * X := by
            rw [lintegral_add_right _ measurable_const, setLIntegral_const, hVv, mul_comm X]
    have h2 : ENNReal.ofReal (1 / v) * ENNReal.ofReal v = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hv.ne', ENNReal.ofReal_one]
    calc j0 = ENNReal.ofReal (1 / v) * (ENNReal.ofReal v * j0) := by
          rw [← mul_assoc, h2, one_mul]
      _ ≤ ENNReal.ofReal (1 / v) * ((∫⁻ τ in V, j τ) + ENNReal.ofReal v * X) := by gcongr
      _ = _ := by rw [mul_add, ← mul_assoc, h2, one_mul]
  by_cases hfull : ∀ τ ∈ Ico 0 η, (x, τ) ∈ dom Ψ Ω a
  · have hIη : I = Ico 0 η := by
      ext τ
      exact ⟨fun h => h.1, fun h => ⟨h, hfull τ h⟩⟩
    refine (havg I η hη subset_rfl (by rw [hIη]; exact measurableSet_Ico)
      (by rw [hIη, Real.volume_Ico, sub_zero])).trans ?_
    calc ENNReal.ofReal (1 / η) * (∫⁻ τ in I, j τ) + X
        = (∫⁻ τ in I, ENNReal.ofReal (1 / η) * j τ) + X := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∫⁻ τ in I, (ENNReal.ofReal (1 / η) * j τ + D (fl Ψ Ω a (x, τ)) * j τ) :=
          le_lintegral_add _ _
      _ ≤ _ := by
          refine lintegral_mono fun τ => ?_
          rw [← add_mul]
          exact mul_le_mul' le_self_add le_rfl
  · push Not at hfull
    obtain ⟨τ₁, hτ₁, hτ₁'⟩ := hfull
    have hεdom : (x, ε) ∈ dom Ψ Ω a := ⟨hε.le, hx⟩
    have hετ : ε < τ₁ := by
      by_contra h
      push Not at h
      exact hτ₁' (hdown ε τ₁ hx hτ₁.1 h)
    have hbdd : BddAbove I := ⟨η, fun τ hτ => hτ.1.2.le⟩
    have hεI : ε ∈ I := ⟨⟨hε.le, hετ.trans hτ₁.2⟩, hεdom⟩
    set ℓ : ℝ := sSup I with hℓ
    have hεℓ : ε ≤ ℓ := le_csSup hbdd hεI
    have hℓτ : ℓ ≤ τ₁ := csSup_le ⟨ε, hεI⟩ fun τ hτ => by
      by_contra h
      push Not at h
      exact hτ₁' (hdown τ τ₁ hτ.2.2 hτ₁.1 h.le)
    have hℓη : ℓ < η := hℓτ.trans_lt hτ₁.2
    have hVI : Ioo (ℓ - ε) ℓ ⊆ I := by
      intro τ hτ
      obtain ⟨σ, hσ, hτσ⟩ := exists_lt_of_lt_csSup ⟨ε, hεI⟩ hτ.2
      have h0 : 0 ≤ τ := by linarith [hτ.1]
      exact ⟨⟨h0, hτ.2.trans hℓη⟩, hdown σ τ hσ.2.2 h0 hτσ.le⟩
    have hbad : ∀ τ ∈ Ioo (ℓ - ε) ℓ, ¬ ∃ z, LiftsTo Ψ Ω a (fl Ψ Ω a (x, τ)) z ε := by
      rintro τ hτ ⟨z, hz⟩
      have h1 := lifts_concat (hVI hτ).1.1 hε.le (fl_spec (hVI hτ).2) hz
      have h2 : ℓ < min (τ + ε) ((ℓ + η) / 2) :=
        lt_min (by linarith [hτ.1]) (by linarith)
      have h3 : min (τ + ε) ((ℓ + η) / 2) ∈ I :=
        ⟨⟨by linarith, (min_le_right _ _).trans_lt (by linarith)⟩,
          hdown _ _ ⟨z, h1⟩ (by linarith) (min_le_left _ _)⟩
      exact absurd (le_csSup hbdd h3) (not_le.2 h2)
    refine (havg (Ioo (ℓ - ε) ℓ) ε hε hVI measurableSet_Ioo
      (by rw [Real.volume_Ioo, sub_sub_cancel])).trans ?_
    set Bd : Set E := {y | ¬ ∃ z, LiftsTo Ψ Ω a y z ε} with hBd
    calc ENNReal.ofReal (1 / ε) * (∫⁻ τ in Ioo (ℓ - ε) ℓ, j τ) + X
        = (∫⁻ τ in Ioo (ℓ - ε) ℓ, ENNReal.ofReal (1 / ε) * j τ) + X := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = (∫⁻ τ in Ioo (ℓ - ε) ℓ, Bd.indicator (fun _ => ENNReal.ofReal (1 / ε))
            (fl Ψ Ω a (x, τ)) * j τ) + X := by
          congr 1
          refine setLIntegral_congr_fun measurableSet_Ioo fun τ hτ => ?_
          rw [indicator_of_mem (hbad τ hτ)]
      _ ≤ (∫⁻ τ in I, Bd.indicator (fun _ => ENNReal.ofReal (1 / ε))
            (fl Ψ Ω a (x, τ)) * j τ) + X := by
          gcongr
      _ ≤ ∫⁻ τ in I, (Bd.indicator (fun _ => ENNReal.ofReal (1 / ε)) (fl Ψ Ω a (x, τ)) * j τ +
            D (fl Ψ Ω a (x, τ)) * j τ) := le_lintegral_add _ _
      _ ≤ _ := by
          refine lintegral_mono fun τ => ?_
          rw [← add_mul]
          exact mul_le_mul' ((add_comm _ _).le.trans (add_le_add le_add_self le_rfl)) le_rfl

end Calculus

/-! ### Linear coordinates that are adapted to a functional -/

section Linear

theorem det_lower {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] (R : E₁ →ₗ[ℝ] E₂)
    (S : E₂ →ₗ[ℝ] E₂) (L : (E₁ × E₂) →ₗ[ℝ] (E₁ × E₂)) (hL : ∀ ξ, L ξ = (ξ.1, R ξ.1 + S ξ.2)) :
    LinearMap.det L = LinearMap.det S := by
  classical
  let b₁ := Module.finBasis ℝ E₁
  let b₂ := Module.finBasis ℝ E₂
  rw [← LinearMap.det_toMatrix (b₁.prod b₂), ← LinearMap.det_toMatrix b₂ S]
  have h : LinearMap.toMatrix (b₁.prod b₂) (b₁.prod b₂) L =
      Matrix.fromBlocks 1 0 (LinearMap.toMatrix b₁ b₂ R) (LinearMap.toMatrix b₂ b₂ S) := by
    ext (i | i) (j | j)
    · simp only [LinearMap.toMatrix_apply, hL, Matrix.fromBlocks_apply₁₁, Module.Basis.prod_repr_inl,
        Module.Basis.prod_apply_inl_fst, Module.Basis.repr_self, Finsupp.single_apply,
        Matrix.one_apply, @eq_comm _ i j]
    · simp [LinearMap.toMatrix_apply, hL]
    · simp [LinearMap.toMatrix_apply, hL]
    · simp [LinearMap.toMatrix_apply, hL]
  rw [h, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

theorem det_shear {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] (R : E₂ →ₗ[ℝ] E₁)
    (L : (E₁ × E₂) →ₗ[ℝ] (E₁ × E₂)) (hL : ∀ ξ, L ξ = (ξ.1 + R ξ.2, ξ.2)) :
    LinearMap.det L = 1 := by
  classical
  let b₁ := Module.finBasis ℝ E₁
  let b₂ := Module.finBasis ℝ E₂
  rw [← LinearMap.det_toMatrix (b₁.prod b₂)]
  have h : LinearMap.toMatrix (b₁.prod b₂) (b₁.prod b₂) L =
      Matrix.fromBlocks 1 (LinearMap.toMatrix b₂ b₁ R) 0 1 := by
    ext (i | i) (j | j)
    · simp only [LinearMap.toMatrix_apply, hL, Matrix.fromBlocks_apply₁₁, Module.Basis.prod_repr_inl,
        Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inl_snd, map_zero, add_zero,
        Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply, @eq_comm _ i j]
    · simp [LinearMap.toMatrix_apply, hL]
    · simp [LinearMap.toMatrix_apply, hL]
    · simp only [LinearMap.toMatrix_apply, hL, Matrix.fromBlocks_apply₂₂, Module.Basis.prod_repr_inr,
        Module.Basis.prod_apply_inr_snd, Module.Basis.repr_self, Finsupp.single_apply,
        Matrix.one_apply, @eq_comm _ i j]
  rw [h, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, one_mul]

/-- The splitting of a vector into the coordinates different from `i` and the coordinate `i`. -/
noncomputable def coordSplit {k : ℕ} (i : Fin (k + 1)) :
    (Fin (k + 1) → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) × ℝ where
  toFun v := (fun j => v (i.succAbove j), v i)
  map_add' v w := rfl
  map_smul' c v := rfl
  invFun p := i.insertNth p.2 p.1
  left_inv v := by
    funext j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j, rfl⟩
    · simp
    · simp
  right_inv p := by
    ext j
    · simp
    · simp

/-- Finitely many coordinate systems, such that for every functional one of them is well adapted to its
kernel. -/
theorem exists_coords {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} (hk : Module.finrank ℝ E = k + 1) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ Q : Fin (k + 1) → E ≃L[ℝ] (Fin k → ℝ) × ℝ,
      ∀ l : E →L[ℝ] ℝ, l ≠ 0 → ∃ i, l ((Q i).symm (0, 1)) ≠ 0 ∧
        |l ((Q i).symm (0, 1))| ≤ C₂ * ‖l‖ ∧ ∀ w, l w = 0 → ‖w‖ ≤ C₁ * ‖(Q i w).1‖ := by
  let b : Module.Basis (Fin (k + 1)) ℝ E := Module.finBasisOfFinrankEq ℝ E hk
  let e : E ≃ₗ[ℝ] (Fin (k + 1) → ℝ) := b.equivFun
  let eL : E ≃L[ℝ] (Fin (k + 1) → ℝ) := e.toContinuousLinearEquiv
  let Q : Fin (k + 1) → E ≃L[ℝ] (Fin k → ℝ) × ℝ := fun i =>
    (e.trans (coordSplit i)).toContinuousLinearEquiv
  have hQ : ∀ i w, Q i w = (fun j => e w (i.succAbove j), e w i) := fun i w => rfl
  have hQs : ∀ i, (Q i).symm (0, 1) = b i := by
    intro i
    rw [ContinuousLinearEquiv.symm_apply_eq, hQ]
    have h1 : ∀ j, e (b i) j = if i = j then 1 else 0 := fun j => by
      simp [e, Module.Basis.equivFun_apply, Finsupp.single_apply]
    ext j
    · simp only [h1, Pi.zero_apply]
      rw [if_neg (Fin.succAbove_ne i j).symm]
    · simp only [h1, if_true]
  refine ⟨‖(eL.symm : (Fin (k + 1) → ℝ) →L[ℝ] E)‖ * (k + 1) + 1, by positivity,
    (∑ j, ‖b j‖) + 1, by positivity, Q, fun l hl => ?_⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |l (b j)|) Finset.univ_nonempty
  have hne : l (b i) ≠ 0 := by
    intro h0
    refine hl ?_
    have h1 : ∀ j, l (b j) = 0 := fun j => by
      have := hi j (Finset.mem_univ j)
      simp only [h0, abs_zero] at this
      exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
    have h2 : (l : E →ₗ[ℝ] ℝ) = 0 := b.ext fun j => by simpa using h1 j
    ext w
    exact LinearMap.congr_fun h2 w
  refine ⟨i, by rwa [hQs], ?_, fun w hw => ?_⟩
  · rw [hQs]
    calc |l (b i)| = ‖l (b i)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖l‖ * ‖b i‖ := l.le_opNorm _
      _ ≤ ‖l‖ * ((∑ j, ‖b j‖) + 1) := by
          gcongr
          have := Finset.single_le_sum (f := fun j => ‖b j‖) (fun j _ => norm_nonneg _)
            (Finset.mem_univ i)
          linarith
      _ = _ := mul_comm _ _
  · set m : ℝ := ‖(Q i w).1‖ with hm
    have hm0 : 0 ≤ m := norm_nonneg _
    have hcoord : ∀ j, |e w (i.succAbove j)| ≤ m := fun j => by
      have := norm_le_pi_norm (Q i w).1 j
      rwa [hQ, Real.norm_eq_abs] at this
    have hsum : l w = e w i * l (b i) + ∑ j, e w (i.succAbove j) * l (b (i.succAbove j)) := by
      have h1 : w = ∑ j, e w j • b j := (b.sum_equivFun w).symm
      conv_lhs => rw [h1, map_sum]
      simp only [map_smul, smul_eq_mul]
      rw [Fin.sum_univ_succAbove _ i]
    rw [hw] at hsum
    have hwi : |e w i| ≤ k * m := by
      have h1 : |e w i| * |l (b i)| ≤ k * m * |l (b i)| := by
        rw [← abs_mul, show e w i * l (b i) =
          -∑ j, e w (i.succAbove j) * l (b (i.succAbove j)) by linarith, abs_neg]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ j, |e w (i.succAbove j) * l (b (i.succAbove j))| ≤ ∑ _j : Fin k, m * |l (b i)| := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul]
              exact mul_le_mul (hcoord j) (hi _ (Finset.mem_univ _)) (abs_nonneg _) hm0
          _ = k * m * |l (b i)| := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      exact le_of_mul_le_mul_right h1 (abs_pos.2 hne)
    have hew : ‖e w‖ ≤ (k + 1) * m := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      rw [Real.norm_eq_abs]
      rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j, rfl⟩
      · linarith
      · have := hcoord j
        have h2 : 0 ≤ (k : ℝ) * m := by positivity
        linarith
    have hw1 : w = eL.symm (e w) := (eL.symm_apply_apply w).symm
    calc ‖w‖ = ‖(eL.symm : (Fin (k + 1) → ℝ) →L[ℝ] E) (e w)‖ := by
          rw [ContinuousLinearEquiv.coe_coe, ← hw1]
      _ ≤ ‖(eL.symm : (Fin (k + 1) → ℝ) →L[ℝ] E)‖ * ‖e w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖(eL.symm : (Fin (k + 1) → ℝ) →L[ℝ] E)‖ * ((k + 1) * m) := by gcongr
      _ ≤ (‖(eL.symm : (Fin (k + 1) → ℝ) →L[ℝ] E)‖ * (k + 1) + 1) * m := by nlinarith

/-- The coordinates in which the vector `ξ` is the last basis vector and which agree on the kernel of
`l` with the first coordinates of `Q`. -/
theorem exists_adapted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} (Q : E ≃L[ℝ] (Fin k → ℝ) × ℝ) (l : E →L[ℝ] ℝ) {ξ : E} (hξ : l ξ ≠ 0) :
    ∃ P : E →L[ℝ] (Fin k → ℝ) × ℝ, P ξ = (0, 1) ∧ (∀ w, l w = 0 → (P w).1 = (Q w).1) ∧
      (Q.symm.toContinuousLinearMap.comp P).det = l (Q.symm (0, 1)) / l ξ := by
  let P : E →L[ℝ] (Fin k → ℝ) × ℝ :=
    ((ContinuousLinearMap.fst ℝ _ _).comp Q.toContinuousLinearMap -
      ((l ξ)⁻¹ • l).smulRight (Q ξ).1).prod ((l ξ)⁻¹ • l)
  have hP : ∀ v, P v = ((Q v).1 - ((l ξ)⁻¹ * l v) • (Q ξ).1, (l ξ)⁻¹ * l v) := fun v => rfl
  refine ⟨P, ?_, fun w hw => ?_, ?_⟩
  · rw [hP, inv_mul_cancel₀ hξ, one_smul, sub_self]
  · rw [hP, hw, mul_zero, zero_smul, sub_zero]
  · let R₁ : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
      (l ξ)⁻¹ • ((l : E →ₗ[ℝ] ℝ).comp (Q.symm.toLinearEquiv.toLinearMap.comp (LinearMap.inl ℝ _ _)))
    let S₁ : ℝ →ₗ[ℝ] ℝ := (l (Q.symm (0, 1)) / l ξ) • LinearMap.id
    let Tri : ((Fin k → ℝ) × ℝ) →ₗ[ℝ] ((Fin k → ℝ) × ℝ) :=
      (LinearMap.fst ℝ _ _).prod (R₁.comp (LinearMap.fst ℝ _ _) + S₁.comp (LinearMap.snd ℝ _ _))
    let R₂ : ℝ →ₗ[ℝ] (Fin k → ℝ) := -(LinearMap.id.smulRight (Q ξ).1)
    let Sh : ((Fin k → ℝ) × ℝ) →ₗ[ℝ] ((Fin k → ℝ) × ℝ) :=
      (LinearMap.fst ℝ _ _ + R₂.comp (LinearMap.snd ℝ _ _)).prod (LinearMap.snd ℝ _ _)
    have h1 : LinearMap.det Tri = l (Q.symm (0, 1)) / l ξ := by
      rw [det_lower R₁ S₁ Tri fun ξ => rfl]
      simp [S₁]
    have h2 : LinearMap.det Sh = 1 := det_shear R₂ Sh fun ξ => rfl
    have h3 : (P : E →ₗ[ℝ] (Fin k → ℝ) × ℝ).comp Q.symm.toLinearEquiv.toLinearMap = Sh.comp Tri := by
      refine LinearMap.ext fun y => ?_
      have h4 : l (Q.symm y) = l (Q.symm (y.1, 0)) + y.2 * l (Q.symm (0, 1)) := by
        rw [← smul_eq_mul, ← map_smul, ← map_smul, ← map_add, ← map_add]
        congr 2
        ext <;> simp
      have h5 : (Tri y) = (y.1, (l ξ)⁻¹ * l (Q.symm y)) := by
        change (y.1, (l ξ)⁻¹ * l (Q.symm (y.1, 0)) + (l (Q.symm (0, 1)) / l ξ) * y.2) = _
        rw [h4]
        congr 1
        ring
      rw [LinearMap.comp_apply, LinearMap.comp_apply, h5]
      change P (Q.symm y) = (y.1 + -(((l ξ)⁻¹ * l (Q.symm y)) • (Q ξ).1), (l ξ)⁻¹ * l (Q.symm y))
      rw [hP, Q.apply_symm_apply, sub_eq_add_neg]
    have h6 := LinearMap.det_conj ((Q.symm.toContinuousLinearMap.comp P : E →L[ℝ] E) : E →ₗ[ℝ] E)
      Q.toLinearEquiv
    have h7 : (Q.toLinearEquiv.toLinearMap ∘ₗ
        ((Q.symm.toContinuousLinearMap.comp P : E →L[ℝ] E) : E →ₗ[ℝ] E) ∘ₗ
          Q.toLinearEquiv.symm.toLinearMap) = Sh.comp Tri := by
      rw [← h3]
      refine LinearMap.ext fun y => ?_
      change Q (Q.symm (P (Q.symm y))) = P (Q.symm y)
      rw [Q.apply_symm_apply]
    rw [h7, LinearMap.det_comp, h1, h2, one_mul] at h6
    exact h6.symm

end Linear

/-! ### The local estimate -/

section LocalEstimate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ψ : E → E} {Ω : Set E} {a : E}

/-- The measure of a set is bounded by the measure of its image under a map with a Lipschitz inverse. -/
theorem measure_le_image {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {s : Set X} {p : X → Y} {K : ℝ≥0}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ K * dist (p x) (p y)) {d : ℝ} (hd : 0 ≤ d) :
    μH[d] s ≤ (K : ℝ≥0∞) ^ d * μH[d] (p '' s) := by
  have hanti : AntilipschitzWith K (fun x : s => p x) :=
    AntilipschitzWith.of_le_mul_dist fun x y => h x x.2 y y.2
  have h1 := hanti.le_hausdorffMeasure_image hd univ
  have h2 : (fun x : s => p x) '' univ = p '' s := by
    rw [image_univ, image_eq_range]
  have h3 := (isometry_subtype_coe (s := s)).hausdorffMeasure_image (Or.inl hd) univ
  rw [image_univ, Subtype.range_coe] at h3
  rw [h3]
  rwa [h2] at h1

/-- The points that are reached by lifts of length less than `η` from a set. -/
@[expose] noncomputable def reach (Ψ : E → E) (Ω : Set E) (a : E) (η : ℝ) (B : Set E) : Set E :=
  fl Ψ Ω a '' (dom Ψ Ω a ∩ {w | w.1 ∈ B ∧ w.2 ∈ Ico 0 η})

theorem measurableSet_reach (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 2 Ψ Ω)
    (hdet : ∀ x ∈ Ω, (fderiv ℝ Ψ x).det ≠ 0) {φ : E → ℝ} (hφ : ContDiffOn ℝ 1 φ Ω) {r : ℝ}
    (hr0 : 0 < r) (hr : ∀ x ∈ Ω, ∀ ξ, fderiv ℝ Ψ x ξ = a → fderiv ℝ φ x ξ ≤ -r) {B : Set E}
    (hB : MeasurableSet B) (hB0 : ∀ x ∈ B, φ x = 0) (η : ℝ) : MeasurableSet (reach Ψ Ω a η B) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : SecondCountableTopology E := secondCountable_of_proper
  have hm : MeasurableSet (dom Ψ Ω a ∩ {w : E × ℝ | w.1 ∈ B ∧ w.2 ∈ Ico 0 η}) :=
    (measurableSet_dom hΩ hΨ hdet).inter ((measurable_fst hB).inter (measurable_snd measurableSet_Ico))
  refine hm.image_of_continuousOn_injOn ((fl_continuousOn hΩ hΨ hdet).mono inter_subset_left) ?_
  exact (fl_injOn hΩ hΨ hdet hφ hr0 hr hB0).mono (inter_subset_inter_right _ fun w hw => hw.1)

theorem local_flux (μ : Measure E) [μ.IsAddHaarMeasure] (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 2 Ψ Ω)
    {φ : E → ℝ} (hφ : ContDiffOn ℝ 1 φ Ω) {ε η r K : ℝ} (hε : 0 < ε) (hεη : ε ≤ η) (hr0 : 0 < r)
    (hK0 : 0 < K) (hdet : ∀ x ∈ Ω, (fderiv ℝ Ψ x).det ≠ 0) (hK : ∀ x ∈ Ω, ‖fderiv ℝ φ x‖ ≤ K)
    (hr : ∀ x ∈ Ω, ∀ ξ, fderiv ℝ Ψ x ξ = a → fderiv ℝ φ x ξ ≤ -r) {D : E → ℝ≥0∞}
    (hDm : Measurable D) (hD : ∀ x ∈ Ω, ENNReal.ofReal
      |fderiv ℝ (fun y => Real.log |(fderiv ℝ Ψ y).det|) x (dir Ψ a x)| ≤ D x) {k : ℕ}
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (Q : E ≃L[ℝ] (Fin k → ℝ) × ℝ) {q : ℝ≥0}
    (hq : μ.map Q = q • (volume : Measure ((Fin k → ℝ) × ℝ))) {x₁ : E} (hx₁ : x₁ ∈ Ω)
    (hQ0 : fderiv ℝ φ x₁ (Q.symm (0, 1)) ≠ 0)
    (hQ1 : |fderiv ℝ φ x₁ (Q.symm (0, 1))| ≤ C₂ * ‖fderiv ℝ φ x₁‖)
    (hQ2 : ∀ w, fderiv ℝ φ x₁ w = 0 → ‖w‖ ≤ C₁ * ‖(Q w).1‖) :
    ∃ U, IsOpen U ∧ x₁ ∈ U ∧ ∀ B, MeasurableSet B → B ⊆ U →
      (∀ x ∈ B, φ x = 0 ∧ ∃ y, LiftsTo Ψ Ω a x y ε) →
      (q : ℝ≥0∞) * ENNReal.ofReal (r / (2 * C₂ * K)) * μH[(k : ℝ)] B ≤
        ENNReal.ofReal (2 * C₁) ^ k * ∫⁻ y in reach Ψ Ω a η B, (ENNReal.ofReal (1 / η) + D y +
          {y | ¬ ∃ z, LiftsTo Ψ Ω a y z ε}.indicator (fun _ => ENNReal.ofReal (1 / ε)) y) ∂μ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : SecondCountableTopology E := secondCountable_of_proper
  set l := fderiv ℝ φ x₁ with hl
  set ξ := dir Ψ a x₁ with hξ
  obtain ⟨hξ1, -⟩ := dir_spec (a := a) hdet hx₁
  have hlξ : l ξ ≤ -r := hr x₁ hx₁ ξ hξ1
  have hlξ0 : l ξ ≠ 0 := by linarith
  obtain ⟨P, hP1, hP2, hP3⟩ := exists_adapted Q l hlξ0
  let L := (fderiv ℝ Ψ x₁).toContinuousLinearEquivOfDetNeZero (hdet _ hx₁)
  have hL : (L : E →L[ℝ] E) = fderiv ℝ Ψ x₁ :=
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _
  -- the straightening map
  let Ξ : E →L[ℝ] (Fin k → ℝ) × ℝ := P.comp L.symm.toContinuousLinearMap
  have hΞa : Ξ a = (0, 1) := by
    have h1 : L.symm a = ξ := by
      rw [ContinuousLinearEquiv.symm_apply_eq, ← hξ1, ← hL]
      rfl
    change P (L.symm a) = _
    rw [h1, hP1]
  set Θ : E → (Fin k → ℝ) × ℝ := fun x => Ξ (Ψ x) with hΘ
  let T : E →L[ℝ] E := Q.symm.toContinuousLinearMap.comp Ξ
  set f : E → E := fun x => T (Ψ x) with hf
  have hfΘ : ∀ x, f x = Q.symm (Θ x) := fun x => rfl
  have hJ₁ : 0 < jac Ψ x₁ := abs_pos.2 (hdet _ hx₁)
  -- the determinant of `T`
  have hTdet : |T.det| * jac Ψ x₁ = |l (Q.symm (0, 1))| / |l ξ| := by
    have h1 : (T.comp (fderiv ℝ Ψ x₁)) = Q.symm.toContinuousLinearMap.comp P := by
      rw [← hL]
      ext v
      change Q.symm (P (L.symm (L v))) = Q.symm (P v)
      rw [L.symm_apply_apply]
    have h2 : (T.comp (fderiv ℝ Ψ x₁)).det = T.det * (fderiv ℝ Ψ x₁).det := by
      simp only [ContinuousLinearMap.det]
      exact LinearMap.det_comp _ _
    rw [jac, ← abs_mul, ← h2, h1, hP3, abs_div]
  have hTdet0 : 0 < |T.det| := by
    have h1 : 0 < |T.det| * jac Ψ x₁ := by
      rw [hTdet]
      exact div_pos (abs_pos.2 hQ0) (abs_pos.2 hlξ0)
    exact pos_of_mul_pos_left h1 hJ₁.le
  -- the choice of the neighbourhood
  set κ : ℝ := 1 / (2 * (C₁ + ‖ξ‖ / r)) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : (C₁ + ‖ξ‖ / r) * κ = 1 / 2 := by
    rw [hκ]
    field_simp
  have hφs : HasStrictFDerivAt φ l x₁ := by
    have h1 := hφ.contDiffAt (hΩ.mem_nhds hx₁)
    exact h1.hasStrictFDerivAt' (h1.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have hΘs : HasStrictFDerivAt Θ P x₁ := by
    have h1 := hΨ.contDiffAt (hΩ.mem_nhds hx₁)
    have h2 := h1.hasStrictFDerivAt' (h1.differentiableAt two_ne_zero).hasFDerivAt two_ne_zero
    refine (Ξ.hasStrictFDerivAt.comp x₁ h2).congr_fderiv ?_
    rw [← hL]
    ext1 v
    change P (L.symm (L v)) = P v
    rw [L.symm_apply_apply]
  have hev1 := hφs.isLittleO.def hκ0
  have hev2 := hΘs.isLittleO.def hκ0
  rw [nhds_prod_eq] at hev1 hev2
  obtain ⟨V₁, hV₁, hVV₁⟩ := eventually_prod_self_iff'.1 hev1
  obtain ⟨V₂, hV₂, hVV₂⟩ := eventually_prod_self_iff'.1 hev2
  have hJc : ContinuousAt (jac Ψ) x₁ :=
    (contDiff_det.continuous.continuousAt.comp
      ((hΨ.contDiffAt (hΩ.mem_nhds hx₁)).continuousAt_fderiv two_ne_zero)).abs
  have hev3 : ∀ᶠ x in 𝓝 x₁, jac Ψ x < 2 * jac Ψ x₁ :=
    hJc.eventually (gt_mem_nhds (by linarith))
  obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.1
    (inter_mem (inter_mem hV₁ hV₂) (inter_mem hev3 (hΩ.mem_nhds hx₁)))
  refine ⟨U, hU, hxU, fun B hBm hBU hB => ?_⟩
  have hBΩ : B ⊆ Ω := fun x hx => (hUsub (hBU hx)).2.2
  have hB0 : ∀ x ∈ B, φ x = 0 := fun x hx => (hB x hx).1
  -- the first coordinates have a Lipschitz inverse on `B`
  set p : E → (Fin k → ℝ) := fun x => (Θ x).1 with hp
  have hanti : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ (Real.toNNReal (2 * C₁) : ℝ) * dist (p x) (p y) := by
    intro x hx y hy
    have h1 := hVV₁ x (hUsub (hBU hx)).1.1 y (hUsub (hBU hy)).1.1
    have h2 := hVV₂ x (hUsub (hBU hx)).1.2 y (hUsub (hBU hy)).1.2
    simp only [hB0 x hx, hB0 y hy, sub_self, zero_sub, norm_neg, Real.norm_eq_abs] at h1
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
    set v := x - y with hv
    set s : ℝ := l v / l ξ with hs
    have h3 : |s| * ‖ξ‖ ≤ ‖ξ‖ / r * (κ * ‖v‖) := by
      have h4 : |s| ≤ κ * ‖v‖ / r := by
        rw [hs, abs_div]
        have h5 : r ≤ |l ξ| := by
          rw [abs_of_neg (by linarith)]
          linarith
        gcongr
      calc |s| * ‖ξ‖ ≤ κ * ‖v‖ / r * ‖ξ‖ := by gcongr
        _ = _ := by ring
    have h4 : l (v - s • ξ) = 0 := by
      rw [map_sub, map_smul, smul_eq_mul, hs, div_mul_cancel₀ _ hlξ0, sub_self]
    have h5 : (Q (v - s • ξ)).1 = (P v).1 := by
      rw [← hP2 _ h4, map_sub, map_smul, hP1]
      simp
    have h6 := hQ2 _ h4
    rw [h5] at h6
    have h7 : ‖(P v).1‖ ≤ ‖p x - p y‖ + κ * ‖v‖ := by
      have h8 : (P v).1 = (p x - p y) - (Θ x - Θ y - P v).1 := by
        simp only [hp, Prod.fst_sub]
        abel
      rw [h8]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      exact (norm_fst_le _).trans h2
    have h8 : ‖v‖ ≤ ‖v - s • ξ‖ + |s| * ‖ξ‖ := by
      calc ‖v‖ = ‖(v - s • ξ) + s • ξ‖ := by rw [sub_add_cancel]
        _ ≤ ‖v - s • ξ‖ + ‖s • ξ‖ := norm_add_le _ _
        _ = _ := by rw [norm_smul, Real.norm_eq_abs]
    have h9 : C₁ * ‖(P v).1‖ ≤ C₁ * (‖p x - p y‖ + κ * ‖v‖) := by gcongr
    have h10 : C₁ * (κ * ‖v‖) + ‖ξ‖ / r * (κ * ‖v‖) = ‖v‖ / 2 := by
      calc _ = (C₁ + ‖ξ‖ / r) * κ * ‖v‖ := by ring
        _ = _ := by rw [hκ1]; ring
    linarith
  have hpinj : InjOn p B := fun x hx y hy hxy => by
    have h1 := hanti x hx y hy
    rw [hxy, dist_self, mul_zero] at h1
    exact dist_le_zero.1 h1
  have hΘc : ContinuousOn Θ Ω := Ξ.continuous.comp_continuousOn hΨ.continuousOn
  have hZm : MeasurableSet (p '' B) :=
    hBm.image_of_continuousOn_injOn (continuous_fst.comp_continuousOn (hΘc.mono hBΩ)) hpinj
  have hHB : μH[(k : ℝ)] B ≤ ENNReal.ofReal (2 * C₁) ^ k * volume (p '' B) := by
    have h1 := measure_le_image hanti (Nat.cast_nonneg k)
    have h2 : (μH[(k : ℝ)] : Measure (Fin k → ℝ)) = volume := by
      simpa using hausdorffMeasure_pi_real (ι := Fin k)
    rw [h2, ENNReal.rpow_natCast] at h1
    exact h1
  -- the map `f` on the set that is reached
  set S := reach Ψ Ω a η B with hS
  have hSm : MeasurableSet S := measurableSet_reach hΩ hΨ hdet hφ hr0 hr hBm hB0 η
  have hSΩ : S ⊆ Ω := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨c, -, -, h3, h4⟩ := fl_spec hw.1
    rw [← h3]
    exact (h4 _ ⟨hw.1.1, le_rfl⟩).1
  have hΘfl : ∀ w ∈ dom Ψ Ω a, Θ (fl Ψ Ω a w) = ((Θ w.1).1, (Θ w.1).2 + w.2) := by
    intro w hw
    obtain ⟨c, -, -, h3, h4⟩ := fl_spec hw
    have h5 := (h4 _ ⟨hw.1, le_rfl⟩).2
    rw [h3] at h5
    simp only [hΘ]
    rw [h5, map_add, map_smul, hΞa]
    ext <;> simp
  have hfinj : InjOn f S := by
    rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ heq
    rw [hfΘ, hfΘ] at heq
    have h1 := Q.symm.injective heq
    rw [hΘfl _ hw.1, hΘfl _ hw'.1, Prod.mk.injEq] at h1
    have h2 : w.1 = w'.1 := hpinj hw.2.1 hw'.2.1 h1.1
    have h3 : w.2 = w'.2 := by
      have h4 := h1.2
      rw [h2] at h4
      exact add_left_cancel h4
    rw [Prod.ext h2 h3]
  have hfd : ∀ y ∈ S, HasFDerivWithinAt f (T.comp (fderiv ℝ Ψ y)) S y := fun y hy =>
    (T.hasFDerivAt.comp y ((hΨ.contDiffAt (hΩ.mem_nhds (hSΩ hy))).differentiableAt
      two_ne_zero).hasFDerivAt).hasFDerivWithinAt
  have hdetf : ∀ y, |(T.comp (fderiv ℝ Ψ y)).det| = |T.det| * jac Ψ y := fun y => by
    have h2 : (T.comp (fderiv ℝ Ψ y)).det = T.det * (fderiv ℝ Ψ y).det := by
      simp only [ContinuousLinearMap.det]
      exact LinearMap.det_comp _ _
    rw [h2, abs_mul, jac]
  -- the integrand and its transport
  set Bd : Set E := {y | ¬ ∃ z, LiftsTo Ψ Ω a y z ε} with hBd
  have hBdm : MeasurableSet Bd := (isOpen_liftable hΩ hΨ hdet hε.le).measurableSet.compl
  set G : E → ℝ≥0∞ := fun y => ENNReal.ofReal (1 / η) + D y +
    Bd.indicator (fun _ => ENNReal.ofReal (1 / ε)) y with hG
  have hGm : Measurable G := (measurable_const.add hDm).add (measurable_const.indicator hBdm)
  have hjm : Measurable (jac Ψ) :=
    (contDiff_det.continuous.measurable.comp (measurable_fderiv ℝ Ψ)).abs
  set H : E → ℝ≥0∞ := fun y => ENNReal.ofReal (|T.det| * jac Ψ y)⁻¹ * G y with hH
  have hHm : Measurable H := ((measurable_const.mul hjm).inv.ennreal_ofReal).mul hGm
  have hemb : MeasurableEmbedding (S.domRestrict f) := measurableEmbedding_of_fderivWithin hSm hfd hfinj
  set g : E → ℝ≥0∞ := Function.extend (S.domRestrict f) (fun y : S => H y) 0 with hg
  have hgm : Measurable g := hemb.measurable_extend (hHm.comp measurable_subtype_coe) measurable_const
  have hgf : ∀ y ∈ S, g (f y) = H y := fun y hy =>
    hemb.injective.extend_apply (fun y : S => H y) 0 ⟨y, hy⟩
  have hg0 : ∀ y, y ∉ f '' S → g y = 0 := by
    intro y hy
    refine Function.extend_apply' _ _ _ ?_
    rintro ⟨z, hz⟩
    exact hy ⟨z, z.2, hz⟩
  have hint : ∫⁻ y in S, G y ∂μ = q * ∫⁻ z, ∫⁻ s, g (Q.symm (z, s)) := by
    calc ∫⁻ y in S, G y ∂μ = ∫⁻ y in S, ENNReal.ofReal |(T.comp (fderiv ℝ Ψ y)).det| * g (f y) ∂μ := by
          refine setLIntegral_congr_fun hSm fun y hy => ?_
          have h1 : 0 < |T.det| * jac Ψ y := mul_pos hTdet0 (abs_pos.2 (hdet y (hSΩ hy)))
          simp only [hgf y hy, hH]
          rw [hdetf, ← mul_assoc, ← ENNReal.ofReal_mul h1.le, mul_inv_cancel₀ h1.ne',
            ENNReal.ofReal_one, one_mul]
      _ = ∫⁻ y in f '' S, g y ∂μ :=
          (lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hSm hfd hfinj g).symm
      _ = ∫⁻ y, g y ∂μ := by
          rw [← lintegral_indicator (measurable_image_of_fderivWithin hSm hfd hfinj)]
          refine lintegral_congr fun y => ?_
          by_cases hy : y ∈ f '' S
          · rw [indicator_of_mem hy]
          · rw [indicator_of_notMem hy, hg0 y hy]
      _ = ∫⁻ w, g (Q.symm w) ∂(μ.map Q) := by
          rw [lintegral_map (f := fun w => g (Q.symm w)) (hgm.comp Q.symm.continuous.measurable)
            Q.continuous.measurable]
          simp only [ContinuousLinearEquiv.symm_apply_apply]
      _ = q * ∫⁻ w, g (Q.symm w) := by
          rw [hq, lintegral_smul_measure]
          rfl
      _ = _ := by
          rw [Measure.volume_eq_prod, lintegral_prod (fun w => g (Q.symm w))
            (hgm.comp Q.symm.continuous.measurable).aemeasurable]
  -- the integral over a line
  set m : ℝ≥0∞ := ENNReal.ofReal (r / (2 * C₂ * K)) with hm
  have hline : ∀ z ∈ p '' B, m ≤ ∫⁻ s, g (Q.symm (z, s)) := by
    rintro _ ⟨x, hx, rfl⟩
    have hxΩ := hBΩ hx
    have hJx : 0 < jac Ψ x := abs_pos.2 (hdet x hxΩ)
    have hfib := fiber_le hΩ hΨ hdet hD hε hεη (hB x hx).2
    set I : Set ℝ := {τ | τ ∈ Ico 0 η ∧ (x, τ) ∈ dom Ψ Ω a} with hI
    have h1 : ∀ τ ∈ I, g (Q.symm (p x, (Θ x).2 + τ)) = ENNReal.ofReal |T.det|⁻¹ *
        (G (fl Ψ Ω a (x, τ)) * ENNReal.ofReal (jac Ψ (fl Ψ Ω a (x, τ)))⁻¹) := by
      intro τ hτ
      have h2 := hΘfl (x, τ) hτ.2
      have hmem : fl Ψ Ω a (x, τ) ∈ S := ⟨(x, τ), ⟨hτ.2, hx, hτ.1⟩, rfl⟩
      have h3 : Q.symm (p x, (Θ x).2 + τ) = f (fl Ψ Ω a (x, τ)) := by
        rw [hfΘ, h2]
      rw [h3, hgf _ hmem]
      simp only [hH]
      rw [mul_inv, ENNReal.ofReal_mul (by positivity)]
      ring
    calc m ≤ ENNReal.ofReal |T.det|⁻¹ * ENNReal.ofReal (jac Ψ x)⁻¹ := by
          rw [hm, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 : jac Ψ x ≤ 2 * jac Ψ x₁ := (hUsub (hBU hx)).2.1.le
          have h3 : |T.det| * jac Ψ x ≤ 2 * C₂ * K / r := by
            have h4 : r ≤ |l ξ| := by
              rw [abs_of_neg (by linarith)]
              linarith
            have h5 : |l (Q.symm (0, 1))| ≤ C₂ * K := hQ1.trans (by gcongr; exact hK _ hx₁)
            calc |T.det| * jac Ψ x ≤ |T.det| * (2 * jac Ψ x₁) := by gcongr
              _ = 2 * (|T.det| * jac Ψ x₁) := by ring
              _ = 2 * (|l (Q.symm (0, 1))| / |l ξ|) := by rw [hTdet]
              _ ≤ 2 * (C₂ * K / r) := by gcongr
              _ = _ := by ring
          rw [← mul_inv, ← inv_div]
          exact inv_anti₀ (by positivity) h3
      _ ≤ ENNReal.ofReal |T.det|⁻¹ * ∫⁻ τ in I, G (fl Ψ Ω a (x, τ)) *
            ENNReal.ofReal (jac Ψ (fl Ψ Ω a (x, τ)))⁻¹ := by gcongr
      _ = ∫⁻ τ in I, ENNReal.ofReal |T.det|⁻¹ * (G (fl Ψ Ω a (x, τ)) *
            ENNReal.ofReal (jac Ψ (fl Ψ Ω a (x, τ)))⁻¹) :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ = ∫⁻ τ in I, g (Q.symm (p x, (Θ x).2 + τ)) := by
          have hIm : MeasurableSet I := measurableSet_Ico.inter
            ((measurableSet_dom hΩ hΨ hdet).preimage measurable_prodMk_left)
          exact setLIntegral_congr_fun hIm fun τ hτ => (h1 τ hτ).symm
      _ ≤ ∫⁻ τ, g (Q.symm (p x, (Θ x).2 + τ)) := setLIntegral_le_lintegral _ _
      _ = ∫⁻ s, g (Q.symm (p x, s)) :=
          lintegral_add_left_eq_self (μ := volume) (fun s => g (Q.symm (p x, s))) _
  calc (q : ℝ≥0∞) * m * μH[(k : ℝ)] B
      ≤ (q : ℝ≥0∞) * m * (ENNReal.ofReal (2 * C₁) ^ k * volume (p '' B)) := by gcongr
    _ = ENNReal.ofReal (2 * C₁) ^ k * (q * ∫⁻ _ in p '' B, m) := by
        rw [setLIntegral_const]
        ring
    _ ≤ ENNReal.ofReal (2 * C₁) ^ k * (q * ∫⁻ z in p '' B, ∫⁻ s, g (Q.symm (z, s))) := by
        exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (setLIntegral_mono' hZm hline))
    _ ≤ ENNReal.ofReal (2 * C₁) ^ k * (q * ∫⁻ z, ∫⁻ s, g (Q.symm (z, s))) := by
        exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _))
    _ = _ := by rw [← hint]

end LocalEstimate

/-! ### The flux through a hypersurface -/

theorem flux_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ c₀ > (0 : ℝ), ∀ (Ω A S : Set E) (Ψ : E → E) (φ : E → ℝ) (a : E) (D : E → ℝ≥0∞) (η ε r K : ℝ),
      IsOpen Ω → ContDiffOn ℝ 2 Ψ Ω → ContDiffOn ℝ 1 φ Ω → 0 < ε → ε ≤ η → 0 < r → 0 < K →
      (∀ x ∈ Ω, (fderiv ℝ Ψ x).det ≠ 0 ∧ ‖fderiv ℝ φ x‖ ≤ K ∧
        ∀ ξ, fderiv ℝ Ψ x ξ = a → fderiv ℝ φ x ξ ≤ -r) →
      Measurable D → (∀ᵐ x ∂μ, x ∈ Ω → ∀ ξ, fderiv ℝ Ψ x ξ = a →
        ENNReal.ofReal |fderiv ℝ (fun y => Real.log |(fderiv ℝ Ψ y).det|) x ξ| ≤ D x) →
      MeasurableSet A → A ⊆ Ω → (∀ x ∈ A, φ x = 0 ∧ ∃ y, LiftsTo Ψ Ω a x y ε) →
      S = {y | ∃ x ∈ A, ∃ τ ∈ Ico 0 η, LiftsTo Ψ Ω a x y τ} →
      ENNReal.ofReal (c₀ * r / K) * μH[(Module.finrank ℝ E : ℝ) - 1] A ≤
        ENNReal.ofReal (1 / η) * μ S + ∫⁻ x in S, D x ∂μ +
          ENNReal.ofReal (1 / ε) * μ {y ∈ S | ¬ ∃ z, LiftsTo Ψ Ω a y z ε} := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : SecondCountableTopology E := secondCountable_of_proper
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with h0 | hpos
  · -- there is no hypersurface in dimension zero
    refine ⟨1, one_pos, ?_⟩
    intro Ω A S Ψ φ a D η ε r K hΩ hΨ hφ hε hεη hr0 hK0 h hDm hD hA hAΩ hA0 hS
    have hsub : Subsingleton E := Module.finrank_zero_iff.1 h0
    have hAe : A = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      have h1 := (h x (hAΩ hx)).2.2 0 (Subsingleton.elim _ _)
      rw [map_zero] at h1
      linarith
    rw [hAe, measure_empty, mul_zero]
    exact zero_le
  obtain ⟨k, hk⟩ : ∃ k, Module.finrank ℝ E = k + 1 := ⟨Module.finrank ℝ E - 1, by omega⟩
  obtain ⟨C₁, hC₁, C₂, hC₂, Q, hQ⟩ := exists_coords hk
  have : (volume : Measure ((Fin k → ℝ) × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hq : ∀ i, ∃ q : ℝ≥0, 0 < q ∧ μ.map (Q i) = q • (volume : Measure ((Fin k → ℝ) × ℝ)) := by
    intro i
    have : (μ.map (Q i)).IsAddHaarMeasure := (Q i).isAddHaarMeasure_map μ
    exact ⟨_, Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _,
      Measure.isAddLeftInvariant_eq_smul (μ.map (Q i)) volume⟩
  choose q hq0 hq using hq
  obtain ⟨q₀, hq₀, hq₀le⟩ : ∃ q₀ > (0 : ℝ≥0), ∀ i, q₀ ≤ q i := by
    obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ q Finset.univ_nonempty
    exact ⟨q i, hq0 i, fun j => hi j (Finset.mem_univ j)⟩
  refine ⟨q₀ / (2 * C₂ * (2 * C₁) ^ k), by positivity, ?_⟩
  intro Ω A S Ψ φ a D η ε r K hΩ hΨ hφ hε hεη hr0 hK0 h hDm hD hA hAΩ hA0 hS
  have hdet : ∀ x ∈ Ω, (fderiv ℝ Ψ x).det ≠ 0 := fun x hx => (h x hx).1
  have hK : ∀ x ∈ Ω, ‖fderiv ℝ φ x‖ ≤ K := fun x hx => (h x hx).2.1
  have hr : ∀ x ∈ Ω, ∀ ξ, fderiv ℝ Ψ x ξ = a → fderiv ℝ φ x ξ ≤ -r := fun x hx => (h x hx).2.2
  have hη : 0 < η := hε.trans_le hεη
  have hSreach : ∀ B : Set E, reach Ψ Ω a η B = {y | ∃ x ∈ B, ∃ τ ∈ Ico 0 η, LiftsTo Ψ Ω a x y τ} := by
    intro B
    ext y
    constructor
    · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨w.1, h2, w.2, h3, fl_spec h1⟩
    · rintro ⟨x, hx, τ, hτ, hy⟩
      exact ⟨(x, τ), ⟨⟨hτ.1, y, hy⟩, hx, hτ⟩, fl_eq hΩ hΨ hdet hτ.1 hy⟩
  -- a majorant that holds everywhere
  obtain ⟨D', hD'm, hD'e, hD'⟩ : ∃ D' : E → ℝ≥0∞, Measurable D' ∧ D' =ᵐ[μ] D ∧
      ∀ x ∈ Ω, ENNReal.ofReal
        |fderiv ℝ (fun y => Real.log |(fderiv ℝ Ψ y).det|) x (dir Ψ a x)| ≤ D' x := by
    rw [ae_iff] at hD
    set N := toMeasurable μ {x | ¬ (x ∈ Ω → ∀ ξ, fderiv ℝ Ψ x ξ = a →
      ENNReal.ofReal |fderiv ℝ (fun y => Real.log |(fderiv ℝ Ψ y).det|) x ξ| ≤ D x)} with hN
    have hN0 : μ N = 0 := by rw [hN, measure_toMeasurable, hD]
    refine ⟨fun x => D x + N.indicator (fun _ => ⊤) x,
      hDm.add (measurable_const.indicator (measurableSet_toMeasurable _ _)), ?_, fun x hx => ?_⟩
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with x hx
      rw [indicator_of_notMem hx, add_zero]
    · by_cases hxN : x ∈ N
      · simp [indicator_of_mem hxN]
      · have h1 : ¬ ¬ (x ∈ Ω → ∀ ξ, fderiv ℝ Ψ x ξ = a →
            ENNReal.ofReal |fderiv ℝ (fun y => Real.log |(fderiv ℝ Ψ y).det|) x ξ| ≤ D x) :=
          fun h2 => hxN (subset_toMeasurable _ _ h2)
        exact (not_not.1 h1 hx _ (dir_spec hdet hx).1).trans le_self_add
  set Bd : Set E := {y | ¬ ∃ z, LiftsTo Ψ Ω a y z ε} with hBd
  have hBdm : MeasurableSet Bd := (isOpen_liftable hΩ hΨ hdet hε.le).measurableSet.compl
  set G : E → ℝ≥0∞ := fun y => ENNReal.ofReal (1 / η) + D' y +
    Bd.indicator (fun _ => ENNReal.ofReal (1 / ε)) y with hG
  have hS' : S = reach Ψ Ω a η A := by rw [hS, hSreach]
  have hSm : MeasurableSet S := by
    rw [hS']
    exact measurableSet_reach hΩ hΨ hdet hφ hr0 hr hA (fun x hx => (hA0 x hx).1) η
  have hdim : (Module.finrank ℝ E : ℝ) - 1 = k := by
    rw [hk]
    push_cast
    ring
  rw [hdim]
  -- the right side as one integral
  have hright : ∫⁻ y in S, G y ∂μ = ENNReal.ofReal (1 / η) * μ S + ∫⁻ x in S, D x ∂μ +
      ENNReal.ofReal (1 / ε) * μ {y ∈ S | ¬ ∃ z, LiftsTo Ψ Ω a y z ε} := by
    have h1 : ∫⁻ x in S, D' x ∂μ = ∫⁻ x in S, D x ∂μ :=
      lintegral_congr_ae (ae_restrict_of_ae hD'e)
    simp only [hG]
    rw [lintegral_add_right _ (measurable_const.indicator hBdm), lintegral_add_right _ hD'm,
      setLIntegral_const, h1, lintegral_indicator_const hBdm, Measure.restrict_apply hBdm, inter_comm]
    rfl
  rw [← hright]
  -- a countable cover by sets with the local estimate
  have hloc : ∀ x ∈ A, ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ B, MeasurableSet B → B ⊆ U → B ⊆ A →
      ENNReal.ofReal (q₀ / (2 * C₂ * (2 * C₁) ^ k) * r / K) * μH[(k : ℝ)] B ≤
        ∫⁻ y in reach Ψ Ω a η B, G y ∂μ := by
    intro x hx
    have hxΩ := hAΩ hx
    have hl0 : fderiv ℝ φ x ≠ 0 := by
      intro h1
      have h2 := hr x hxΩ _ (dir_spec (a := a) hdet hxΩ).1
      rw [h1] at h2
      have h3 : (0 : E →L[ℝ] ℝ) (dir Ψ a x) = 0 := rfl
      linarith
    obtain ⟨i, hi0, hi1, hi2⟩ := hQ _ hl0
    obtain ⟨U, hU, hxU, hest⟩ := local_flux μ hΩ hΨ hφ hε hεη hr0 hK0 hdet hK hr hD'm hD' hC₁ hC₂
      (Q i) (hq i) hxΩ hi0 hi1 hi2
    refine ⟨U, hU, hxU, fun B hBm hBU hBA => ?_⟩
    have h1 := hest B hBm hBU fun y hy => hA0 y (hBA hy)
    have h2 : ENNReal.ofReal (q₀ / (2 * C₂ * (2 * C₁) ^ k) * r / K) =
        (ENNReal.ofReal (2 * C₁) ^ k)⁻¹ * ((q₀ : ℝ≥0∞) * ENNReal.ofReal (r / (2 * C₂ * K))) := by
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity),
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    have h3 : ENNReal.ofReal (2 * C₁) ^ k ≠ 0 := pow_ne_zero _ (by simpa using hC₁)
    have h4 : ENNReal.ofReal (2 * C₁) ^ k ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    calc ENNReal.ofReal (q₀ / (2 * C₂ * (2 * C₁) ^ k) * r / K) * μH[(k : ℝ)] B
        = (ENNReal.ofReal (2 * C₁) ^ k)⁻¹ *
            ((q₀ : ℝ≥0∞) * ENNReal.ofReal (r / (2 * C₂ * K)) * μH[(k : ℝ)] B) := by
          rw [h2, mul_assoc]
      _ ≤ (ENNReal.ofReal (2 * C₁) ^ k)⁻¹ *
            ((q i : ℝ≥0∞) * ENNReal.ofReal (r / (2 * C₂ * K)) * μH[(k : ℝ)] B) := by
          gcongr
          exact hq₀le i
      _ ≤ (ENNReal.ofReal (2 * C₁) ^ k)⁻¹ * (ENNReal.ofReal (2 * C₁) ^ k *
            ∫⁻ y in reach Ψ Ω a η B, G y ∂μ) := by gcongr
      _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel h3 h4, one_mul]
  choose! U hU hxU hest using hloc
  obtain ⟨t, htA, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := U) (s := A) fun x hx => mem_nhdsWithin_of_mem_nhds ((hU x hx).mem_nhds (hxU x hx))
  rcases A.eq_empty_or_nonempty with hAe | hAne
  · rw [hAe, measure_empty, mul_zero]
    exact zero_le
  have htne : t.Nonempty := by
    obtain ⟨x, hx⟩ := hAne
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (hcov hx)
    exact ⟨y, hy⟩
  obtain ⟨u, hu⟩ := htc.exists_eq_range htne
  have huA : ∀ n, u n ∈ A := fun n => htA (by rw [hu]; exact mem_range_self n)
  set B : ℕ → Set E := fun n => A ∩ disjointed (fun n => U (u n)) n with hB
  have hBm : ∀ n, MeasurableSet (B n) := fun n =>
    hA.inter (MeasurableSet.disjointed (fun n => (hU _ (huA n)).measurableSet) n)
  have hBA : ∀ n, B n ⊆ A := fun n => inter_subset_left
  have hBU : ∀ n, B n ⊆ U (u n) := fun n => inter_subset_right.trans (disjointed_subset _ _)
  have hBunion : A = ⋃ n, B n := by
    rw [hB, ← inter_iUnion, iUnion_disjointed]
    refine (inter_eq_left.2 fun x hx => ?_).symm
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
    rw [hu] at hy
    obtain ⟨n, rfl⟩ := hy
    exact mem_iUnion.2 ⟨n, hxy⟩
  have hBdisj : Pairwise (Function.onFun Disjoint fun n => reach Ψ Ω a η (B n)) := by
    intro n n' hne
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', heq⟩
    have h1 := fl_injOn hΩ hΨ hdet hφ hr0 hr (fun x hx => (hA0 x hx).1) ⟨hw'.1, hBA _ hw'.2.1⟩
      ⟨hw.1, hBA _ hw.2.1⟩ heq
    subst h1
    exact Set.disjoint_left.1 (disjoint_disjointed (fun n => U (u n)) hne) hw.2.1.2 hw'.2.1.2
  have hBreach : ⋃ n, reach Ψ Ω a η (B n) ⊆ S := by
    rw [hS']
    refine iUnion_subset fun n => image_mono fun w hw => ⟨hw.1, hBA n hw.2.1, hw.2.2⟩
  calc ENNReal.ofReal (q₀ / (2 * C₂ * (2 * C₁) ^ k) * r / K) * μH[(k : ℝ)] A
      ≤ ENNReal.ofReal (q₀ / (2 * C₂ * (2 * C₁) ^ k) * r / K) * ∑' n, μH[(k : ℝ)] (B n) := by
        gcongr
        conv_lhs => rw [hBunion]
        exact measure_iUnion_le _
    _ = ∑' n, ENNReal.ofReal (q₀ / (2 * C₂ * (2 * C₁) ^ k) * r / K) * μH[(k : ℝ)] (B n) :=
        ENNReal.tsum_mul_left.symm
    _ ≤ ∑' n, ∫⁻ y in reach Ψ Ω a η (B n), G y ∂μ :=
        ENNReal.tsum_le_tsum fun n => hest (u n) (huA n) (B n) (hBm n) (hBU n) (hBA n)
    _ = ∫⁻ y in ⋃ n, reach Ψ Ω a η (B n), G y ∂μ :=
        (lintegral_iUnion (fun n => measurableSet_reach hΩ hΨ hdet hφ hr0 hr (hBm n)
          (fun x hx => (hA0 x (hBA n hx)).1) η) hBdisj _).symm
    _ ≤ ∫⁻ y in S, G y ∂μ := lintegral_mono_set hBreach

end Flux

alias flux_le := Flux.flux_le

end HardBallsBox
