-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Top

/-!
# The meeting point of two leaves

Two leaves, given as the graphs of `V` and `W` over one linear space, have a common point as soon as
the linearized equation for the common change of the values is solvable with a uniform bound: the
meeting point is the end point of an ordinary differential equation.
-/

public section

namespace HardBallsBox

open Set Filter Topology Metric
open scoped NNReal

section Leaves

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- A Lipschitz vector field on a closed ball whose length is at most the radius of the ball has an
integral curve that starts at the center and stays in the ball up to the time one. -/
theorem meet_exists_solution {a : ℝ} (ha : 0 ≤ a) {q : X} {f : ℝ → X → X} {K : ℝ≥0}
    (hf : ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ closedBall q a))
    (hlip : ∀ t ∈ Icc (0 : ℝ) 1, LipschitzOnWith K (f t) (closedBall q a))
    (hnorm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ closedBall q a, ‖f t u‖ ≤ a) :
    ∃ α : ℝ → X, α 0 = q ∧ ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ closedBall q a ∧
      HasDerivWithinAt α (f t (α t)) (Icc 0 1) t := by
  lift a to ℝ≥0 using ha
  have hP : IsPicardLindelof f (⟨0, by simp⟩ : Icc (0 : ℝ) 1) q a 0 a K :=
    { lipschitzOnWith := hlip
      continuousOn := fun u hu => hf.comp (f := fun t : ℝ => (t, u)) (by fun_prop)
        fun t ht => ⟨ht, hu⟩
      norm_le := hnorm
      mul_max_le := by simp }
  have hq : q ∈ closedBall q ((0 : ℝ≥0) : ℝ) := by simp
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hP hq
  have hmem : ∀ t, α.compProj t ∈ closedBall q a := fun t =>
    α.compProj_mem_closedBall hP.mul_max_le
  have heq : ∀ t ∈ Icc (0 : ℝ) 1, α.compProj t = ODE.picard f 0 q α.compProj t := by
    intro t ht
    rw [ODE.FunSpace.compProj_of_mem ht]
    exact (ODE.FunSpace.isFixedPt_next_iff hP hq).1 hα ⟨t, ht⟩
  refine ⟨α.compProj, ?_, fun t ht => ⟨hmem t, ?_⟩⟩
  · rw [heq 0 (by simp), ODE.picard_apply₀]
  · exact (ODE.hasDerivWithinAt_picard_Icc (by simp) hf α.continuous_compProj.continuousOn
      (fun s _ => hmem s) q ht).congr heq (heq t ht)

/-- The solution of a linear equation with an injective endomorphism depends smoothly on the
endomorphism and on the right side. -/
theorem meet_contDiffAt_inverse_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Y → X →L[ℝ] X} {b : Y → X} {y : Y} (hG : ContDiffAt ℝ 1 G y) (hb : ContDiffAt ℝ 1 b y)
    (hinj : ∀ w, G y w = 0 → w = 0) :
    ContDiffAt ℝ 1 (fun z => (G z).inverse (b z)) y ∧ G y ((G y).inverse (b y)) = b y := by
  have hi : Function.Injective (G y : X →ₗ[ℝ] X) :=
    (injective_iff_map_eq_zero _).2 hinj
  set e : X ≃L[ℝ] X := (LinearEquiv.ofInjectiveEndo (G y : X →ₗ[ℝ] X) hi).toContinuousLinearEquiv
    with he
  have hGe : G y = (e : X →L[ℝ] X) := by
    ext w
    rfl
  constructor
  · refine ContDiffAt.clm_apply ?_ hb
    have h := contDiffAt_map_inverse (𝕜 := ℝ) (n := 1) e
    rw [← hGe] at h
    exact h.comp y hG
  · rw [hGe, ContinuousLinearMap.inverse_equiv]
    exact e.apply_symm_apply _

/-- Two leaves, the graphs of `V` over a ball around `q` and of `W` near the segment translates of this
ball, with `V q = W (q + p)`, meet when the equation for the common change of the values can be solved
with a uniform bound. -/
theorem exists_meeting_point {C : ℝ} (hC : 0 ≤ C) {q p : X} {V W : X → X} {D D' : Set X}
    (hD : IsOpen D) (hD' : IsOpen D') (hV : ContDiffOn ℝ 2 V D) (hW : ContDiffOn ℝ 2 W D')
    (hb : closedBall q (C * ‖p‖) ⊆ D)
    (hb' : ∀ u ∈ closedBall q (C * ‖p‖), ∀ s ∈ Icc (0 : ℝ) 1, u + s • p ∈ D')
    (h0 : V q = W (q + p))
    (hinj : ∀ u ∈ closedBall q (C * ‖p‖), ∀ s ∈ Icc (0 : ℝ) 1, ∀ w,
      fderiv ℝ W (u + s • p) w = fderiv ℝ V u w → w = 0)
    (hbound : ∀ u ∈ closedBall q (C * ‖p‖), ∀ s ∈ Icc (0 : ℝ) 1, ∀ w,
      fderiv ℝ W (u + s • p) w - fderiv ℝ V u w = fderiv ℝ W (u + s • p) p → ‖w‖ ≤ C * ‖p‖) :
    ∃ u ∈ closedBall q (C * ‖p‖), V u = W u := by
  have ha : 0 ≤ C * ‖p‖ := by positivity
  set a : ℝ := C * ‖p‖ with hadef
  -- the vector field
  let G : ℝ × X → X →L[ℝ] X := fun z => fderiv ℝ W (z.2 + (1 - z.1) • p) - fderiv ℝ V z.2
  let b : ℝ × X → X := fun z => fderiv ℝ W (z.2 + (1 - z.1) • p) p
  let f : ℝ → X → X := fun s u => (G (s, u)).inverse (b (s, u))
  have hs' : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have key : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ closedBall q a,
      ContDiffAt ℝ 1 (Function.uncurry f) z ∧ G z (f z.1 z.2) = b z := by
    rintro ⟨s, u⟩ ⟨hs, hu⟩
    have hW' : ContDiffAt ℝ 1 (fderiv ℝ W) (u + (1 - s) • p) :=
      (hW.contDiffAt (hD'.mem_nhds (hb' u hu _ (hs' s hs)))).fderiv_right (by norm_num)
    have hV' : ContDiffAt ℝ 1 (fderiv ℝ V) u :=
      (hV.contDiffAt (hD.mem_nhds (hb hu))).fderiv_right (by norm_num)
    have h1 : ContDiffAt ℝ 1 (fun z : ℝ × X => fderiv ℝ W (z.2 + (1 - z.1) • p)) (s, u) :=
      ContDiffAt.comp (s, u) (g := fderiv ℝ W) (f := fun z : ℝ × X => z.2 + (1 - z.1) • p) hW'
        (by fun_prop)
    have h2 : ContDiffAt ℝ 1 (fun z : ℝ × X => fderiv ℝ V z.2) (s, u) :=
      ContDiffAt.comp (s, u) (g := fderiv ℝ V) (f := fun z : ℝ × X => z.2) hV' (by fun_prop)
    exact meet_contDiffAt_inverse_apply (G := G) (b := b) (h1.sub h2)
      (h1.clm_apply contDiffAt_const) fun w hw =>
        hinj u hu _ (hs' s hs) w (sub_eq_zero.1 hw)
  have hcd : ContDiffOn ℝ 1 (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ closedBall q a) :=
    fun z hz => (key z hz).1.contDiffWithinAt
  obtain ⟨K, hK⟩ : ∃ K, LipschitzOnWith K (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ closedBall q a) :=
    (hcd.locallyLipschitzOn ((convex_Icc 0 1).prod (convex_closedBall q a))
      ).exists_lipschitzOnWith_of_compact (isCompact_Icc.prod (isCompact_closedBall q a))
  obtain ⟨α, hα0, hα⟩ := meet_exists_solution ha (q := q) (f := f) (K := K) hcd.continuousOn
    (by
      intro t ht u hu v hv
      have h := hK (x := (t, u)) ⟨ht, hu⟩ (y := (t, v)) ⟨ht, hv⟩
      simpa [Prod.edist_eq] using h)
    (fun t ht u hu => hbound u hu _ (hs' t ht) _ (key (t, u) ⟨ht, hu⟩).2)
  -- the difference of the two values is constant along the curve
  have hder : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => V (α s) - W (α s + (1 - s) • p)) 0 (Icc 0 1) t := by
    intro t ht
    obtain ⟨hm, hd⟩ := hα t ht
    have hVd : HasFDerivAt V (fderiv ℝ V (α t)) (α t) :=
      ((hV.contDiffAt (hD.mem_nhds (hb hm))).differentiableAt (by norm_num)).hasFDerivAt
    have hWd : HasFDerivAt W (fderiv ℝ W (α t + (1 - t) • p)) (α t + (1 - t) • p) :=
      ((hW.contDiffAt (hD'.mem_nhds (hb' _ hm _ (hs' t ht)))).differentiableAt
        (by norm_num)).hasFDerivAt
    have hin : HasDerivWithinAt (fun s => α s + (1 - s) • p) (f t (α t) + (-1 : ℝ) • p)
        (Icc 0 1) t :=
      hd.add ((((hasDerivAt_id t).const_sub 1).smul_const p).hasDerivWithinAt)
    have h := (hVd.comp_hasDerivWithinAt t hd).sub
      (HasFDerivAt.comp_hasDerivWithinAt (l := W) t hWd hin)
    refine h.congr_deriv ?_
    have hk : fderiv ℝ W (α t + (1 - t) • p) (f t (α t)) - fderiv ℝ V (α t) (f t (α t))
        = fderiv ℝ W (α t + (1 - t) • p) p := (key (t, α t) ⟨ht, hm⟩).2
    rw [map_add, map_smul, ← hk]
    module
  have hconst := constant_of_has_deriv_right_zero (a := (0 : ℝ)) (b := 1)
    (fun t ht => (hder t ht).continuousWithinAt)
    (fun t ht => (hder t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) 1 (by simp)
  refine ⟨α 1, (hα 1 (by simp)).1, ?_⟩
  simpa [hα0, h0, sub_eq_zero] using hconst

end Leaves

end HardBallsBox
