-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.MeetingPoint

/-!
# The meeting point of two leaves, with a bound at the common values only

The set of the times up to which the solution of the equation for the common change of the values
exists and stays within the expected distance is closed by compactness, and by the implicit function
theorem it contains a right neighbourhood of each of its points.
-/

public section

namespace HardBallsBox

open Set Filter Topology Metric
open scoped NNReal

section Leaves

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- An injective endomorphism is invertible. -/
theorem mept_invertible {G : X →L[ℝ] X} (hinj : ∀ w, G w = 0 → w = 0) : G.IsInvertible := by
  have hi : Function.Injective (G : X →ₗ[ℝ] X) := (injective_iff_map_eq_zero _).2 hinj
  exact ⟨(LinearEquiv.ofInjectiveEndo (G : X →ₗ[ℝ] X) hi).toContinuousLinearEquiv, by ext w; rfl⟩

/-- The common value moves a little further. -/
theorem mept_step {a : ℝ} {q p : X} {V W : X → X} {D D' : Set X}
    (hD : IsOpen D) (hD' : IsOpen D') (hV : ContDiffOn ℝ 2 V D) (hW : ContDiffOn ℝ 2 W D')
    (hb : closedBall q a ⊆ D)
    (hb' : ∀ u ∈ closedBall q a, ∀ s ∈ Icc (0 : ℝ) 1, u + s • p ∈ D')
    (hinj : ∀ u ∈ closedBall q a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ w,
      fderiv ℝ W (u + s • p) w = fderiv ℝ V u w → w = 0)
    (hbound : ∀ u ∈ closedBall q a, ∀ s ∈ Icc (0 : ℝ) 1, V u = W (u + s • p) → ∀ w,
      fderiv ℝ W (u + s • p) w - fderiv ℝ V u w = fderiv ℝ W (u + s • p) p → ‖w‖ ≤ a)
    (ha : 0 < a) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) {u : X} (hu : ‖u - q‖ ≤ a * s)
    (huv : V u = W (u + (1 - s) • p)) :
    ∀ᶠ t in 𝓝[>] s, ∃ u', ‖u' - q‖ ≤ a * t ∧ V u' = W (u' + (1 - t) • p) := by
  have hu1 : ‖u - q‖ < a := hu.trans_lt (by nlinarith [hs.2])
  have huB : u ∈ closedBall q a := by rw [mem_closedBall_iff_norm]; exact hu1.le
  have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  let f : ℝ × X → X := fun z => W (z.2 + (1 - z.1) • p) - V z.2
  have hWc : ContDiffAt ℝ 2 W (u + (1 - s) • p) :=
    hW.contDiffAt (hD'.mem_nhds (hb' u huB _ hs'))
  have hVc : ContDiffAt ℝ 2 V u := hV.contDiffAt (hD.mem_nhds (hb huB))
  have hf : ContDiffAt ℝ 1 f (s, u) := by
    have h1 : ContDiffAt ℝ 2 (fun z : ℝ × X => W (z.2 + (1 - z.1) • p)) (s, u) :=
      ContDiffAt.comp (s, u) (g := W) (f := fun z : ℝ × X => z.2 + (1 - z.1) • p) hWc
        (by fun_prop)
    have h2 : ContDiffAt ℝ 2 (fun z : ℝ × X => V z.2) (s, u) :=
      ContDiffAt.comp (s, u) (g := V) (f := fun z : ℝ × X => z.2) hVc (by fun_prop)
    exact (h1.sub h2).of_le (by norm_num)
  have hinr : ∀ w, (fderiv ℝ f (s, u) ∘L .inr ℝ ℝ X) w
      = fderiv ℝ W (u + (1 - s) • p) w - fderiv ℝ V u w := by
    intro w
    have h1 : HasFDerivAt f (fderiv ℝ f (s, u)) (s, u) :=
      (hf.differentiableAt (by norm_num)).hasFDerivAt
    have h2 : HasFDerivAt (fun x : X => ((s, x) : ℝ × X)) (.inr ℝ ℝ X) u :=
      hasFDerivAt_prodMk_right s u
    have h3 := h1.comp u h2
    have h4 : HasFDerivAt (fun x : X => W (x + (1 - s) • p) - V x)
        (fderiv ℝ W (u + (1 - s) • p) - fderiv ℝ V u) u := by
      refine HasFDerivAt.sub ?_ (hVc.differentiableAt (by norm_num)).hasFDerivAt
      have h5 : HasFDerivAt W (fderiv ℝ W (u + (1 - s) • p)) (u + (1 - s) • p) :=
        (hWc.differentiableAt (by norm_num)).hasFDerivAt
      exact (h5.comp u (f := fun x : X => x + (1 - s) • p)
        ((hasFDerivAt_id u).add_const _)).congr_fderiv (ContinuousLinearMap.comp_id _)
    rw [h3.unique h4]
    rfl
  have hinv : (fderiv ℝ f (s, u) ∘L .inr ℝ ℝ X).IsInvertible :=
    mept_invertible fun w hw => by
      rw [hinr, sub_eq_zero] at hw
      exact hinj u huB _ hs' w hw
  have hone : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  set ψ : ℝ → X := hf.implicitFunction hone hinv with hψ
  have hψs : ψ s = u := hf.implicitFunction_apply_self hone hinv
  have hψc : ContDiffAt ℝ 1 ψ s := hf.contDiffAt_implicitFunction hone hinv
  have hf0 : f (s, u) = 0 := sub_eq_zero.2 huv.symm
  have e1 : ∀ᶠ t in 𝓝 s, f (t, ψ t) = 0 := by
    have h := hf.eventually_apply_implicitFunction hone hinv
    rw [hf0] at h
    exact h
  have e2 : ∀ᶠ t in 𝓝 s, ContDiffAt ℝ 1 ψ t := hψc.eventually (by simp)
  have e3 : ∀ᶠ t in 𝓝 s, ψ t ∈ ball q a := by
    refine hψc.continuousAt.eventually (isOpen_ball.mem_nhds ?_)
    rw [hψs, mem_ball_iff_norm]
    exact hu1
  have e4 : ∀ᶠ t in 𝓝 s, t < 1 := gt_mem_nhds hs.2
  obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff.1
    ((e1.eventually_nhds.and e2).and (e3.and e4))
  have hnear : ∀ᶠ t in 𝓝[>] s, t ∈ Ioo s (s + ε) := Ioo_mem_nhdsGT (by linarith)
  filter_upwards [hnear] with t ht
  have hgood : ∀ x ∈ Icc s t, dist x s < ε := by
    intro x hx
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]
    linarith [hx.2, ht.2]
  have hder : ∀ x ∈ Icc s t, HasDerivWithinAt ψ (deriv ψ x) (Icc s t) x := fun x hx =>
    ((hall (hgood x hx)).1.2.differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt
  have hbd : ∀ x ∈ Ico s t, ‖deriv ψ x‖ ≤ a := by
    intro x hx
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hall (hgood x (Ico_subset_Icc_self hx))
    have hxI : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs.1, hx.1]⟩
    have hxB : ψ x ∈ closedBall q a := ball_subset_closedBall h3
    have hd : HasDerivAt ψ (deriv ψ x) x := (h2.differentiableAt (by norm_num)).hasDerivAt
    have hWd : HasFDerivAt W (fderiv ℝ W (ψ x + (1 - x) • p)) (ψ x + (1 - x) • p) :=
      ((hW.contDiffAt (hD'.mem_nhds (hb' _ hxB _ hxI))).differentiableAt
        (by norm_num)).hasFDerivAt
    have hVd : HasFDerivAt V (fderiv ℝ V (ψ x)) (ψ x) :=
      ((hV.contDiffAt (hD.mem_nhds (hb hxB))).differentiableAt (by norm_num)).hasFDerivAt
    have hin : HasDerivAt (fun y => ψ y + (1 - y) • p) (deriv ψ x + (-1 : ℝ) • p) x :=
      hd.add (((hasDerivAt_id x).const_sub 1).smul_const p)
    have h5 : HasDerivAt (fun y => W (ψ y + (1 - y) • p) - V (ψ y))
        (fderiv ℝ W (ψ x + (1 - x) • p) (deriv ψ x + (-1 : ℝ) • p) - fderiv ℝ V (ψ x) (deriv ψ x)) x :=
      (HasFDerivAt.comp_hasDerivAt (l := W) x hWd hin).sub (hVd.comp_hasDerivAt x hd)
    have h6 : (fun y => W (ψ y + (1 - y) • p) - V (ψ y)) =ᶠ[𝓝 x] fun _ => (0 : X) := h1
    have h7 := h5.unique ((hasDerivAt_const x (0 : X)).congr_of_eventuallyEq h6)
    refine hbound _ hxB _ hxI (sub_eq_zero.1 h1.self_of_nhds).symm _ ?_
    rw [map_add, map_smul, neg_one_smul] at h7
    rw [← sub_eq_zero, ← h7]
    abel
  have hmove := norm_image_sub_le_of_norm_deriv_le_segment' hder hbd t
    (right_mem_Icc.2 ht.1.le)
  refine ⟨ψ t, ?_, ?_⟩
  · calc ‖ψ t - q‖ = ‖(ψ t - ψ s) + (u - q)‖ := by rw [hψs]; congr 1; abel
      _ ≤ a * (t - s) + a * s := (norm_add_le _ _).trans (add_le_add hmove hu)
      _ = a * t := by ring
  · exact (sub_eq_zero.1 (hall (hgood t (right_mem_Icc.2 ht.1.le))).1.1.self_of_nhds).symm

/-- Two leaves meet when the equation for the common change of the values can be solved, with a uniform
bound at the pairs of points where the values agree. -/
theorem exists_meeting_point_of_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {C : ℝ} (hC : 0 < C) {q p : X} {V W : X → X} {D D' : Set X}
    (hD : IsOpen D) (hD' : IsOpen D') (hV : ContDiffOn ℝ 2 V D) (hW : ContDiffOn ℝ 2 W D')
    (hb : closedBall q (C * ‖p‖) ⊆ D)
    (hb' : ∀ u ∈ closedBall q (C * ‖p‖), ∀ s ∈ Icc (0 : ℝ) 1, u + s • p ∈ D')
    (h0 : V q = W (q + p))
    (hinj : ∀ u ∈ closedBall q (C * ‖p‖), ∀ s ∈ Icc (0 : ℝ) 1, ∀ w,
      fderiv ℝ W (u + s • p) w = fderiv ℝ V u w → w = 0)
    (hbound : ∀ u ∈ closedBall q (C * ‖p‖), ∀ s ∈ Icc (0 : ℝ) 1, V u = W (u + s • p) → ∀ w,
      fderiv ℝ W (u + s • p) w - fderiv ℝ V u w = fderiv ℝ W (u + s • p) p → ‖w‖ ≤ C * ‖p‖) :
    ∃ u ∈ closedBall q (C * ‖p‖), V u = W u := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact ⟨q, mem_closedBall_self (by positivity), by simpa using h0⟩
  have ha : 0 < C * ‖p‖ := mul_pos hC (norm_pos_iff.2 hp)
  set a : ℝ := C * ‖p‖ with hadef
  let S : Set ℝ := {s | ∃ u, ‖u - q‖ ≤ a * s ∧ V u = W (u + (1 - s) • p)}
  have hclosed : IsClosed (S ∩ Icc 0 1) := by
    refine IsSeqClosed.isClosed fun s s₀ hs hlim => ?_
    have hs₀ : s₀ ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto hlim (.of_forall fun n => (hs n).2)
    choose u hu huv using fun n => (hs n).1
    have huB : ∀ n, u n ∈ closedBall q a := fun n => by
      rw [mem_closedBall_iff_norm]
      exact (hu n).trans (by nlinarith [(hs n).2.2])
    obtain ⟨u₀, hu₀, φ, hφ, hlim'⟩ := (isCompact_closedBall q a).tendsto_subseq huB
    have hsφ : Tendsto (fun n => s (φ n)) atTop (𝓝 s₀) := hlim.comp hφ.tendsto_atTop
    refine ⟨⟨u₀, ?_, ?_⟩, hs₀⟩
    · exact le_of_tendsto_of_tendsto' ((hlim'.sub_const q).norm) (hsφ.const_mul a)
        fun n => hu (φ n)
    · have h1 : Tendsto (fun n => V (u (φ n))) atTop (𝓝 (V u₀)) :=
        ((hV.contDiffAt (hD.mem_nhds (hb hu₀))).continuousAt.tendsto).comp hlim'
      have h2 : Tendsto (fun n => u (φ n) + (1 - s (φ n)) • p) atTop (𝓝 (u₀ + (1 - s₀) • p)) :=
        hlim'.add ((hsφ.const_sub 1).smul_const p)
      have hmem : u₀ + (1 - s₀) • p ∈ D' :=
        hb' u₀ hu₀ _ ⟨by linarith [hs₀.2], by linarith [hs₀.1]⟩
      have h3 : Tendsto (fun n => W (u (φ n) + (1 - s (φ n)) • p)) atTop
          (𝓝 (W (u₀ + (1 - s₀) • p))) :=
        ((hW.contDiffAt (hD'.mem_nhds hmem)).continuousAt.tendsto).comp h2
      exact tendsto_nhds_unique h1 (h3.congr fun n => (huv (φ n)).symm)
  have hstart : (0 : ℝ) ∈ S := ⟨q, by simp, by simpa using h0⟩
  have hsub : Icc (0 : ℝ) 1 ⊆ S := hclosed.Icc_subset_of_forall_mem_nhdsWithin hstart
    fun s ⟨⟨u, hu, huv⟩, hs⟩ =>
      mept_step hD hD' hV hW hb hb' hinj hbound ha hs hu huv
  obtain ⟨u, hu, huv⟩ := hsub (right_mem_Icc.2 zero_le_one)
  refine ⟨u, ?_, by simpa using huv⟩
  rw [mem_closedBall_iff_norm]
  simpa using hu

end Leaves

end HardBallsBox
