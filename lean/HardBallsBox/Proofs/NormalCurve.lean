-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Top
public import HardBallsBox.Proofs.Mass

/-!
# Closed sets with restricted normals contain the curves of a rotation

A relatively closed set whose proximal normals are orthogonal to a skew linear field contains the
integral curves of this field that start in it. The square of the distance from the curve to the set
is continuous, and at every time it lies below a function that touches it there and has derivative
zero. So it does not increase.
-/

public section

namespace HardBallsBox

open Set Filter Topology Metric
open scoped BigOperators

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

omit [InnerProductSpace ℝ E] in
/-- The distance from `p` to a relatively closed subset `J` of `B` is attained when a closed ball
around `p` that contains a point of `J` lies in `B`. -/
theorem ncur_exists_nearest {J B : Set E} (hJ : IsOpen (B \ J)) {p q : E} (hq : q ∈ J)
    (hball : closedBall p (dist p q) ⊆ B) :
    ∃ V ∈ J, dist p V ≤ dist p q ∧ infDist p J = dist p V := by
  have hclosed : IsClosed (closedBall p (dist p q) ∩ J) := by
    have h : closedBall p (dist p q) ∩ J = closedBall p (dist p q) ∩ (B \ J)ᶜ := by
      ext u
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun h => h.2 h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by_contra fun h => h2 ⟨hball h1, h⟩⟩
    rw [h]
    exact isClosed_closedBall.inter hJ.isClosed_compl
  have hcomp : IsCompact (closedBall p (dist p q) ∩ J) :=
    (isCompact_closedBall p _).of_isClosed_subset hclosed inter_subset_left
  have hqK : q ∈ closedBall p (dist p q) ∩ J := ⟨by rw [mem_closedBall, dist_comm], hq⟩
  obtain ⟨V, hV, hVd⟩ := hcomp.exists_infDist_eq_dist ⟨q, hqK⟩ p
  have hVq : dist p V ≤ dist p q := hVd ▸ infDist_le_dist_of_mem hqK
  refine ⟨V, hV.2, hVq, le_antisymm (infDist_le_dist_of_mem hV.2) ?_⟩
  refine (le_infDist ⟨q, hq⟩).2 fun u hu => ?_
  by_cases h : dist p u ≤ dist p q
  · rw [← hVd]
    exact infDist_le_dist_of_mem ⟨by rw [mem_closedBall, dist_comm]; exact h, hu⟩
  · exact hVq.trans (not_le.1 h).le

omit [ProperSpace E] in
/-- A curve stays in `J` when at every time some nearest point `V` of `J` exists such that the
velocity of the curve is orthogonal to the segment from `V` to the curve. -/
theorem ncur_mem_of_nearest {J : Set E} {γ γ' : ℝ → E} {τ : ℝ}
    (hγ : ∀ t ∈ Icc 0 τ, HasDerivWithinAt γ (γ' t) (Icc 0 τ) t) (h0 : γ 0 ∈ J)
    (key : ∀ t ∈ Icc 0 τ, ∃ V ∈ J, infDist (γ t) J = dist (γ t) V ∧
      inner ℝ (γ t - V) (γ' t) = 0) :
    ∀ t ∈ Icc 0 τ, γ t ∈ J := by
  have hcont : ContinuousOn (fun t => infDist (γ t) J ^ 2) (Icc 0 τ) :=
    ((continuous_infDist_pt J).comp_continuousOn
      fun t ht => (hγ t ht).continuousWithinAt).pow 2
  have hle : ∀ ⦃t⦄, t ∈ Icc 0 τ → infDist (γ t) J ^ 2 ≤ (fun _ : ℝ => (0 : ℝ)) t := by
    refine image_le_of_liminf_slope_right_le_deriv_boundary (B' := fun _ => 0) hcont
      (by simp [infDist_zero_of_mem h0]) continuousOn_const
      (fun x _ => hasDerivWithinAt_const _ _ _) fun x hx r hr => ?_
    obtain ⟨V, hVJ, hVd, hV⟩ := key x (Ico_subset_Icc_self hx)
    have hD : HasDerivWithinAt (fun z => ‖γ z - V‖ ^ 2) 0 (Ioi x) x := by
      have h := ((hγ x (Ico_subset_Icc_self hx)).sub_const V).norm_sq
      rw [hV, mul_zero] at h
      exact h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem hx)
    have hslope := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hD
    refine Eventually.frequently ?_
    filter_upwards [hslope.eventually (gt_mem_nhds hr), self_mem_nhdsWithin] with z hz hxz
    refine lt_of_le_of_lt ?_ hz
    have hxz' : 0 < z - x := sub_pos.2 hxz
    have h1 : infDist (γ z) J ^ 2 ≤ ‖γ z - V‖ ^ 2 := by
      rw [← dist_eq_norm]
      exact pow_le_pow_left₀ infDist_nonneg (infDist_le_dist_of_mem hVJ) 2
    have h2 : infDist (γ x) J ^ 2 = ‖γ x - V‖ ^ 2 := by rw [hVd, dist_eq_norm]
    rw [slope_def_field, slope_def_field, h2]
    exact div_le_div_of_nonneg_right (sub_le_sub_right h1 _) hxz'.le
  intro t ht
  obtain ⟨V, hVJ, hVd, -⟩ := key t ht
  have h1 : infDist (γ t) J = 0 := by
    have := hle ht
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
  rw [hVd, dist_eq_zero] at h1
  exact h1 ▸ hVJ

/-- The statement in a proper inner product space: a relatively closed set whose normals are
orthogonal to a skew linear field contains the integral curves that start in it. -/
theorem ncur_curve_mem {J B : Set E} (hJ : IsOpen (B \ J)) {A : E →ₗ[ℝ] E}
    (hA : ∀ w, inner ℝ w (A w) = 0)
    (hnormal : ∀ V ∈ J, ∀ w, {u | ‖u - (V + w)‖ < ‖w‖} ⊆ B \ J → inner ℝ w (A V) = 0)
    {γ : ℝ → E} {τ : ℝ} (hγ : ∀ t ∈ Icc 0 τ, HasDerivWithinAt γ (A (γ t)) (Icc 0 τ) t)
    (h0 : γ 0 ∈ J) (hball : ∀ t ∈ Icc 0 τ, {u | ‖u - γ t‖ ≤ ‖γ t - γ 0‖} ⊆ B) :
    ∀ t ∈ Icc 0 τ, γ t ∈ J := by
  refine ncur_mem_of_nearest hγ h0 fun t ht => ?_
  have hsub : closedBall (γ t) (dist (γ t) (γ 0)) ⊆ B := fun u hu =>
    hball t ht (by rwa [mem_closedBall, dist_eq_norm, dist_eq_norm] at hu)
  obtain ⟨V, hVJ, hVq, hVd⟩ := ncur_exists_nearest hJ h0 hsub
  refine ⟨V, hVJ, hVd, ?_⟩
  have h1 : inner ℝ (γ t - V) (A V) = 0 := by
    refine hnormal V hVJ _ fun u hu => ?_
    rw [mem_ofPred_eq, add_sub_cancel, ← dist_eq_norm, ← dist_eq_norm] at hu
    refine ⟨hsub (mem_closedBall.2 (hu.le.trans hVq)), fun huJ => ?_⟩
    have := infDist_le_dist_of_mem (x := γ t) huJ
    rw [hVd, dist_comm (γ t) u] at this
    exact absurd hu (not_lt.2 this)
  have h2 := hA (γ t - V)
  rw [map_sub, inner_sub_right, h1, sub_zero] at h2
  exact h2

end General

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

omit [Fintype ι] [LinearOrder ι] in
/-- The scaling by the square roots of the masses, as a continuous linear isomorphism from the
lifted configurations to a Euclidean space. -/
theorem ncur_exists_scaling (M : Model ι ν) :
    ∃ T : Conf ι ν ≃L[ℝ] PiLp 2 (fun _ : ι => EuclideanSpace ℝ (Fin ν)),
      ∀ u i, T u i = √(M.mass i) • u i := by
  have hm : ∀ i, √(M.mass i) ≠ 0 := fun i => (Real.sqrt_pos.2 (M.mass_pos i)).ne'
  have h : ∃ S : Conf ι ν ≃L[ℝ] Conf ι ν, ∀ u i, S u i = √(M.mass i) • u i :=
    ⟨ContinuousLinearEquiv.piCongrRight fun i =>
      ContinuousLinearEquiv.smulLeft (Units.mk0 (√(M.mass i)) (hm i)), fun _ _ => rfl⟩
  obtain ⟨S, hS⟩ := h
  exact ⟨S.trans (PiLp.continuousLinearEquiv 2 ℝ _).symm, fun u i => hS u i⟩

omit [LinearOrder ι] in
/-- The scaling by the square roots of the masses carries the mass inner product to the Euclidean
one. -/
theorem ncur_exists_isometry (M : Model ι ν) :
    ∃ T : Conf ι ν ≃L[ℝ] PiLp 2 (fun _ : ι => EuclideanSpace ℝ (Fin ν)),
      ∀ u w, inner ℝ (T u) (T w) = M.massInner u w := by
  obtain ⟨T, hT⟩ := ncur_exists_scaling M
  refine ⟨T, fun u w => ?_⟩
  rw [PiLp.inner_apply, massInner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hT, hT, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    Real.mul_self_sqrt (M.mass_pos i).le]

set_option linter.unusedVariables false in
/-- A relatively closed set `J` in an open set `B`, all of whose normals are orthogonal to the rotation field
of a skew operator, contains the curves of this rotation that start in it. -/
theorem curve_mem_of_normal {J B : Set (Conf ι ν)} (hB : IsOpen B) (hJB : J ⊆ B)
    (hJ : IsOpen (B \ J)) {A : Conf ι ν →ₗ[ℝ] Conf ι ν}
    (hA : ∀ u w, M.massInner (A u) w = -M.massInner u (A w))
    (hnormal : ∀ V ∈ J, ∀ w, {u | M.massNorm (u - (V + w)) < M.massNorm w} ⊆ B \ J →
      M.massInner w (A V) = 0) {γ : ℝ → Conf ι ν} {τ : ℝ} (hτ : 0 ≤ τ)
    (hγ : ∀ t ∈ Icc 0 τ, HasDerivWithinAt γ (A (γ t)) (Icc 0 τ) t) (h0 : γ 0 ∈ J)
    (hball : ∀ t ∈ Icc 0 τ, {u | M.massNorm (u - γ t) ≤ M.massNorm (γ t - γ 0)} ⊆ B) :
    ∀ t ∈ Icc 0 τ, γ t ∈ J := by
  obtain ⟨T, hT⟩ := ncur_exists_isometry M
  have hN : ∀ u, ‖T u‖ = M.massNorm u := fun u => by
    rw [massNorm, ← hT, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hN' : ∀ x, ‖x‖ = M.massNorm (T.symm x) := fun x => by
    rw [← hN, T.apply_symm_apply]
  have hskew : ∀ w, M.massInner w (A w) = 0 := fun w => by
    have h := hA w w
    rw [mInner_comm] at h
    linarith
  have main := ncur_curve_mem (J := T.symm ⁻¹' J) (B := T.symm ⁻¹' B)
    (A := T.toLinearMap ∘ₗ A ∘ₗ T.symm.toLinearMap) (γ := fun t => T (γ t)) (τ := τ)
    (hJ.preimage T.symm.continuous) (fun x => ?_) (fun V hV w hw => ?_) (fun t ht => ?_)
    (by simpa using h0) (fun t ht x hx => ?_)
  · intro t ht
    simpa using main t ht
  · obtain ⟨w, rfl⟩ := T.surjective x
    simpa [hT] using hskew w
  · obtain ⟨w, rfl⟩ := T.surjective w
    obtain ⟨V, rfl⟩ := T.surjective V
    have h := hnormal V (by simpa using hV) w fun u hu => by
      have := @hw (T u) (by
        rw [mem_ofPred_eq, ← map_add, ← map_sub, hN, hN]
        exact hu)
      simpa using this
    simpa [hT] using h
  · have h := T.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht)
    have h' : (T.toLinearMap ∘ₗ A ∘ₗ T.symm.toLinearMap) (T (γ t)) = T (A (γ t)) := by simp
    rw [h']
    exact h
  · refine hball t ht ?_
    rw [mem_ofPred_eq, ← map_sub, hN, hN'] at hx
    simpa using hx

end Model

end HardBallsBox
