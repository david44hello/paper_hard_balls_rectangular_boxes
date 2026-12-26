-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.VirtualSpace
public import HardBallsBox.Virtual
public import HardBallsBox.Proofs.ConstantRank
public import HardBallsBox.Proofs.Conormal
public import HardBallsBox.Proofs.Neutral
public import HardBallsBox.Proofs.Mass

/-!
# The kernel of the derivative of the pair of velocity and neutral space

The neutral space of a virtual point is the kernel of an analytic family of linear maps. Where its
dimension is locally constant the orthogonal projection to it is smooth, and the kernel of the
derivative of the pair (last velocity, last neutral space) is given by linear equations in the
initial frame which do not contain the last collision direction. The curvature operators are
symmetric, nonnegative at incoming hits, and their kernels are the orthogonal complements of the
spaces of velocity variations.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open Set Filter Topology Module
open scoped BigOperators

namespace Model


variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν} {n : ℕ}

/-! ### Frames -/

theorem vker_norm_unit {ω : EuclideanSpace ℝ (Fin ν)} (h : ω ≠ 0) : ‖‖ω‖⁻¹ • ω‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

theorem vker_frame_succ (es : Fin n → M.Symbol) (ω : Fin n → EuclideanSpace ℝ (Fin ν)) {m : ℕ}
    (hm : m < n) : vframe es ω (m + 1) =
      (es ⟨m, hm⟩).refl (‖ω ⟨m, hm⟩‖⁻¹ • ω ⟨m, hm⟩) ∘ₗ vframe es ω m := by
  rw [vframe, dite_eq_left hm]

theorem vker_frame_succ_ge (es : Fin n → M.Symbol) (ω : Fin n → EuclideanSpace ℝ (Fin ν)) {m : ℕ}
    (hm : ¬ m < n) : vframe es ω (m + 1) = vframe es ω m := by
  rw [vframe, dite_eq_right hm]

theorem vker_frameInv_succ (es : Fin n → M.Symbol) (ω : Fin n → EuclideanSpace ℝ (Fin ν)) {m : ℕ}
    (hm : m < n) : vframeInv es ω (m + 1) =
      vframeInv es ω m ∘ₗ (es ⟨m, hm⟩).refl (‖ω ⟨m, hm⟩‖⁻¹ • ω ⟨m, hm⟩) := by
  rw [vframeInv, dite_eq_left hm]

theorem vker_frameInv_succ_ge (es : Fin n → M.Symbol) (ω : Fin n → EuclideanSpace ℝ (Fin ν))
    {m : ℕ} (hm : ¬ m < n) : vframeInv es ω (m + 1) = vframeInv es ω m := by
  rw [vframeInv, dite_eq_right hm]

/-- The frame after `j` hits depends only on the first `j` directions. -/
theorem vker_frame_congr (es : Fin n → M.Symbol) {ω ω' : Fin n → EuclideanSpace ℝ (Fin ν)} {j : ℕ}
    (h : ∀ i : Fin n, (i : ℕ) < j → ω i = ω' i) : vframe es ω j = vframe es ω' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h1 := ih fun i hi => h i (by omega)
    by_cases hj : j < n
    · rw [vker_frame_succ es ω hj, vker_frame_succ es ω' hj, h1, h ⟨j, hj⟩ (Nat.lt_succ_self j)]
    · rw [vker_frame_succ_ge es ω hj, vker_frame_succ_ge es ω' hj, h1]

theorem vker_neutral_le (es : Fin n → M.Symbol) (z : VPoint ι ν n) (k : ℕ) :
    vneutral es z k ≤ M.velSpace := inf_le_left

theorem vker_mem_neutral (es : Fin n → M.Symbol) {z : VPoint ι ν n} {k : ℕ} {u : Conf ι ν} :
    u ∈ vneutral es z k ↔ u ∈ M.velSpace ∧ ∀ i : Fin n, (i : ℕ) < k →
      (es i).relVel (vframe es z.2 i u) ∈ Submodule.span ℝ {(es i).relVel (vvel es z i)} := by
  simp only [vneutral, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap,
    LinearMap.comp_apply]

theorem vker_mem_space (es : Fin n → M.Symbol) {z : VPoint ι ν n} {i : Fin n} {w : Conf ι ν} :
    w ∈ vspace es z i ↔ vframe es z.2 i w ∈ (es i).normalSpace ∧
      M.massInner (vvel es z i) (vframe es z.2 i w) = 0 := by
  rw [vspace, Submodule.mem_comap, Submodule.mem_inf, LinearMap.mem_ker, massForm_apply]

/-- A vector of `𝒵` is neutral exactly when it is orthogonal to all spaces `W_i`. -/
theorem vker_mem_neutral_iff (es : Fin n → M.Symbol) {z : VPoint ι ν n} {k : ℕ}
    (h : ∀ i : Fin n, (i : ℕ) < k → z.2 i ≠ 0) {u : Conf ι ν} (hu : u ∈ M.velSpace) :
    u ∈ vneutral es z k ↔
      ∀ i : Fin n, (i : ℕ) < k → ∀ w ∈ vspace es z i, M.massInner u w = 0 := by
  rw [vker_mem_neutral, and_iff_right hu]
  refine forall₂_congr fun i hi => ?_
  obtain ⟨h1, h2, h3, -⟩ := vframe_props es (ω := z.2) (k := i) fun r hr => h r (by omega)
  rw [relVel_mem_span_iff]
  constructor
  · intro hx w hw
    rw [vker_mem_space] at hw
    rw [← h1]
    refine hx _ ⟨hw.1, normalSpace_le _ hw.1, fun b hb => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
    rw [mInner_smul_right, mInner_comm, hw.2, mul_zero]
  · rintro hx x ⟨hx1, hx2⟩
    have h4 := hx (vframeInv es z.2 i x) (by
      rw [vker_mem_space, h3]
      exact ⟨hx1, by rw [mInner_comm]; exact hx2.2 _ (Submodule.mem_span_singleton_self _)⟩)
    rwa [← h1, h3] at h4

/-! ### The projections of the mass metric -/

theorem vker_massIso_inner (u w : Conf ι ν) :
    inner ℝ (M.massIso u) (M.massIso w) = M.massInner u w := by
  rw [PiLp.inner_apply, massInner]
  refine Finset.sum_congr rfl fun i _ => ?_
  change inner ℝ (√(M.mass i) • u i) (√(M.mass i) • w i) = _
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    Real.mul_self_sqrt (M.mass_pos i).le]

theorem vker_massProj_apply (B : Submodule ℝ (Conf ι ν)) (v : Conf ι ν) :
    M.massProj B v = M.massIso.symm
      ((B.map M.massIso.toLinearEquiv.toLinearMap).starProjection (M.massIso v)) := rfl

theorem vker_massProj_mem (B : Submodule ℝ (Conf ι ν)) (v : Conf ι ν) : M.massProj B v ∈ B := by
  obtain ⟨b, hb, h⟩ := (B.map M.massIso.toLinearEquiv.toLinearMap).starProjection_apply_mem
    (M.massIso v)
  have h1 : M.massIso b = (B.map M.massIso.toLinearEquiv.toLinearMap).starProjection
    (M.massIso v) := h
  rw [vker_massProj_apply, ← h1, ContinuousLinearEquiv.symm_apply_apply]
  exact hb

theorem vker_massProj_orth (B : Submodule ℝ (Conf ι ν)) (v : Conf ι ν) {x : Conf ι ν}
    (hx : x ∈ B) : M.massInner (v - M.massProj B v) x = 0 := by
  rw [← vker_massIso_inner, map_sub, vker_massProj_apply, ContinuousLinearEquiv.apply_symm_apply]
  exact Submodule.starProjection_inner_eq_zero _ _ ⟨x, hx, rfl⟩

theorem vker_massProj_self (B : Submodule ℝ (Conf ι ν)) {v : Conf ι ν} (hv : v ∈ B) :
    M.massProj B v = v := by
  have h1 := vker_massProj_orth (M := M) B v (B.sub_mem hv (vker_massProj_mem (M := M) B v))
  exact (sub_eq_zero.1 (mInner_self_eq_zero.1 h1)).symm

theorem vker_massProj_inner (B : Submodule ℝ (Conf ι ν)) (v : Conf ι ν) {x : Conf ι ν}
    (hx : x ∈ B) : M.massInner (M.massProj B v) x = M.massInner v x := by
  have h1 := vker_massProj_orth (M := M) B v hx
  rw [mInner_sub_left] at h1
  linarith

theorem vker_massProj_symm (B : Submodule ℝ (Conf ι ν)) (u w : Conf ι ν) :
    M.massInner (M.massProj B u) w = M.massInner u (M.massProj B w) := by
  rw [← vker_massProj_inner B u (vker_massProj_mem B w), mInner_comm _ w,
    ← vker_massProj_inner B w (vker_massProj_mem B u), mInner_comm]

/-! ### Curvature -/

section Curvature

variable (es : Fin n → M.Symbol)

/-- The transversal part of a relative vector at a hit with relative position `ω` and relative
velocity `u`. -/
@[expose] noncomputable def vkerY (ω u x : EuclideanSpace ℝ (Fin ν)) : EuclideanSpace ℝ (Fin ν) :=
  x - ((inner ℝ ω u)⁻¹ * inner ℝ ω x) • u

theorem vker_kickAt_apply (e : M.Symbol) (ω : EuclideanSpace ℝ (Fin ν)) (V p : Conf ι ν) :
    e.kickAt ω V p = (-(2 / (2 * M.radius) ^ 2)) •
      (inner ℝ (e.relVel V) (vkerY ω (e.relVel V) (e.relVel p)) • e.lift ω +
        inner ℝ ω (e.relVel V) • e.lift (vkerY ω (e.relVel V) (e.relVel p))) := by
  have h1 : vkerY ω (e.relVel V) (e.relVel p) =
      e.relVel p + (-(inner ℝ ω (e.relVel V))⁻¹ * inner ℝ ω (e.relVel p)) • e.relVel V := by
    rw [vkerY, neg_mul, neg_smul, sub_eq_add_neg]
  rw [h1]
  rfl

theorem vker_kickAt_mem (e : M.Symbol) (ω : EuclideanSpace ℝ (Fin ν)) (V p : Conf ι ν) :
    e.kickAt ω V p ∈ e.normalSpace := by
  rw [vker_kickAt_apply]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (lift_mem _ _))
    (Submodule.smul_mem _ _ (lift_mem _ _)))

/-- The pairing of the kick with a reflected vector. -/
theorem vker_kickAt_pair (e : M.Symbol) {ω : EuclideanSpace ℝ (Fin ν)} (hω : ω ≠ 0)
    (V a b : Conf ι ν) (h : inner ℝ ω (e.relVel V) ≠ 0) :
    M.massInner (e.kickAt ω V a) (e.refl (‖ω‖⁻¹ • ω) b) =
      -(2 * e.redMass / (2 * M.radius) ^ 2 * inner ℝ ω (e.relVel V)) *
        inner ℝ (vkerY ω (e.relVel V) (e.relVel a)) (vkerY ω (e.relVel V) (e.relVel b)) := by
  have hn : ‖ω‖ ≠ 0 := norm_ne_zero_iff.2 hω
  set u := e.relVel V with hu
  set Ya := vkerY ω u (e.relVel a) with hYa
  have hR : e.relVel (e.refl (‖ω‖⁻¹ • ω) b) =
      e.relVel b - (2 * (‖ω‖⁻¹ * ‖ω‖⁻¹) * inner ℝ ω (e.relVel b)) • ω := by
    rw [relVel_refl]
    change e.relVel b - (2 * inner ℝ (‖ω‖⁻¹ • ω) (e.relVel b)) • (‖ω‖⁻¹ • ω) = _
    rw [real_inner_smul_left, smul_smul]
    congr 2; ring
  have hY : inner ℝ ω Ya = 0 := by
    rw [hYa, vkerY, inner_sub_right, real_inner_smul_right]
    field_simp
    ring
  have h1 : inner ℝ (e.relVel (e.refl (‖ω‖⁻¹ • ω) b)) ω = -inner ℝ ω (e.relVel b) := by
    rw [hR, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm]
    field_simp
    ring
  have h2 : inner ℝ (e.relVel (e.refl (‖ω‖⁻¹ • ω) b)) Ya = inner ℝ Ya (e.relVel b) := by
    rw [hR, inner_sub_left, real_inner_smul_left, hY, mul_zero, sub_zero, real_inner_comm]
  have h3 : inner ℝ Ya (vkerY ω u (e.relVel b)) =
      inner ℝ Ya (e.relVel b) - (inner ℝ ω u)⁻¹ * inner ℝ ω (e.relVel b) * inner ℝ u Ya := by
    rw [vkerY, inner_sub_right, real_inner_smul_right, real_inner_comm u Ya]
  rw [vker_kickAt_apply, ← hu, ← hYa, mInner_smul_left, mInner_add_left, mInner_smul_left,
    mInner_smul_left, mInner_comm (e.lift ω), mInner_comm (e.lift Ya), mInner_lift, mInner_lift,
    h1, h2, h3]
  field_simp
  ring

theorem vkerY_eq_zero_iff {ω u : EuclideanSpace ℝ (Fin ν)} (h : inner ℝ ω u ≠ 0)
    (x : EuclideanSpace ℝ (Fin ν)) : vkerY ω u x = 0 ↔ x ∈ Submodule.span ℝ {u} := by
  rw [Submodule.mem_span_singleton, vkerY]
  constructor
  · intro h1
    exact ⟨_, (sub_eq_zero.1 h1).symm⟩
  · rintro ⟨c, rfl⟩
    rw [real_inner_smul_right, sub_eq_zero]
    congr 1
    field_simp

theorem vker_theta_pair {z : VPoint ι ν n} {k : ℕ} (h : VGood es z k) (i : Fin n)
    (hi : (i : ℕ) < k) (p w : Conf ι ν) :
    M.massInner (vtheta es z i p) w =
      -(2 * (es i).redMass / (2 * M.radius) ^ 2 * inner ℝ (z.2 i) ((es i).relVel (vvel es z i))) *
        inner ℝ (vkerY (z.2 i) ((es i).relVel (vvel es z i)) ((es i).relVel (vframe es z.2 i p)))
          (vkerY (z.2 i) ((es i).relVel (vvel es z i)) ((es i).relVel (vframe es z.2 i w))) := by
  obtain ⟨h1, h2, h3, -⟩ := vframe_props es (ω := z.2) (k := i + 1)
    fun r hr => (h r (by omega)).1
  rw [← vker_kickAt_pair (es i) (h i hi).1 _ _ _ (h i hi).2, ← h1]
  have h4 : vframe es z.2 (i + 1) (vtheta es z i p) =
      (es i).kickAt (z.2 i) (vvel es z i) (vframe es z.2 i p) := h3 _
  rw [h4, vker_frame_succ es z.2 i.2]
  rfl

/-- The curvature operators are symmetric, nonnegative at an incoming hit, and `W_i` is the
orthogonal complement of the kernel. -/
theorem vtheta_props {z : VPoint ι ν n} {k : ℕ} (h : VGood es z k) (i : Fin n) (hi : (i : ℕ) < k) :
    (∀ p u, M.massInner (vtheta es z i p) u = M.massInner p (vtheta es z i u)) ∧
    (inner ℝ (z.2 i) ((es i).relVel (vvel es z i)) < 0 →
      ∀ p, 0 ≤ M.massInner (vtheta es z i p) p) ∧
    (∀ p, vtheta es z i p ∈ vspace es z i) ∧
    ∀ p, vtheta es z i p = 0 ↔ ∀ w ∈ vspace es z i, M.massInner p w = 0 := by
  have hμ := redMass_pos' (es i)
  have hr := M.radius_pos
  have hne := (h i hi).2
  obtain ⟨g1, g2, g3, -⟩ := vframe_props es (ω := z.2) (k := i) fun r hr => (h r (by omega)).1
  obtain ⟨-, -, g3', -⟩ := vframe_props es (ω := z.2) (k := i + 1)
    fun r hr => (h r (by omega)).1
  have hin : ∀ p, vtheta es z i p ∈ vspace es z i := by
    intro p
    rw [vker_mem_space]
    have h4 : vframe es z.2 (i + 1) (vtheta es z i p) =
        (es i).kickAt (z.2 i) (vvel es z i) (vframe es z.2 i p) := g3' _
    rw [vker_frame_succ es z.2 i.2, LinearMap.comp_apply] at h4
    have h5 := congrArg ((es i).refl (‖z.2 i‖⁻¹ • z.2 i)) h4
    rw [show (⟨(i : ℕ), i.2⟩ : Fin n) = i from rfl,
      refl_refl _ (vker_norm_unit (h i hi).1)] at h5
    refine ⟨?_, ?_⟩
    · rw [h5, refl_apply]
      exact Submodule.sub_mem _ (vker_kickAt_mem _ _ _ _) (Submodule.smul_mem _ _ (lift_mem _ _))
    · rw [vvel, g1, mInner_comm, vker_theta_pair es h i hi]
      have h6 : vkerY (z.2 i) ((es i).relVel (vvel es z i))
          ((es i).relVel (vframe es z.2 i z.1)) = 0 :=
        (vkerY_eq_zero_iff hne _).2 (Submodule.mem_span_singleton_self _)
      rw [h6, inner_zero_right, mul_zero]
  have hsymm : ∀ p u, M.massInner (vtheta es z i p) u = M.massInner p (vtheta es z i u) := by
    intro p u
    rw [mInner_comm p, vker_theta_pair es h i hi, vker_theta_pair es h i hi,
      real_inner_comm (vkerY _ _ ((es i).relVel (vframe es z.2 i p)))]
  refine ⟨hsymm, fun hlt p => ?_, hin, fun p => ⟨fun h0 w hw => ?_, fun h0 => ?_⟩⟩
  · rw [vker_theta_pair es h i hi]
    refine mul_nonneg ?_ real_inner_self_nonneg
    have : 0 ≤ 2 * (es i).redMass / (2 * M.radius) ^ 2 := by positivity
    nlinarith
  · have h1 := vker_theta_pair es h i hi p p
    rw [h0, mInner_zero_left] at h1
    have h2 : 2 * (es i).redMass / (2 * M.radius) ^ 2 ≠ 0 := by positivity
    have h3 := inner_self_eq_zero.1
      ((mul_eq_zero.1 h1.symm).resolve_left (neg_ne_zero.2 (mul_ne_zero h2 hne)))
    have h4 := (relVel_mem_span_iff (es i) _).1 ((vkerY_eq_zero_iff hne _).1 h3)
    rw [vker_mem_space] at hw
    rw [← g1]
    refine h4 _ ⟨hw.1, normalSpace_le _ hw.1, fun b hb => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
    rw [mInner_smul_right, mInner_comm, hw.2, mul_zero]
  · refine mInner_self_eq_zero (M := M).1 ?_
    rw [hsymm]
    exact h0 _ (hin _)

end Curvature

/-! ### Analytic families -/

section Analytic

variable (es : Fin n → M.Symbol)

theorem vker_contDiffAt_clm {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {N : WithTop ℕ∞} {f : X → E →L[ℝ] F} {x : X}
    (h : ∀ v, ContDiffAt ℝ N (fun y => f y v) x) : ContDiffAt ℝ N f x := by
  rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
  exact fun v => (h v).contDiffWithinAt

theorem vker_contDiffAt_linear {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {N : WithTop ℕ∞} (L : E →ₗ[ℝ] F) {f : X → E} {x : X}
    (h : ContDiffAt ℝ N f x) : ContDiffAt ℝ N (fun y => L (f y)) x :=
  L.toContinuousLinearMap.contDiff.contDiffAt.comp x h

theorem vker_contDiffAt_dir {N : WithTop ℕ∞} {z : VPoint ι ν n} {i : Fin n} (h : z.2 i ≠ 0) :
    ContDiffAt ℝ N (fun z : VPoint ι ν n => ‖z.2 i‖⁻¹ • z.2 i) z := by
  have h1 : ContDiffAt ℝ N (fun z : VPoint ι ν n => z.2 i) z :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => EuclideanSpace ℝ (Fin ν)) i).comp
      (ContinuousLinearMap.snd ℝ (Conf ι ν) (Fin n → EuclideanSpace ℝ (Fin ν)))).contDiff.contDiffAt
  exact ((h1.norm ℝ h).inv (norm_ne_zero_iff.2 h)).smul h1

/-- The transported value of a fixed vector is smooth. -/
theorem vker_contDiffAt_frame {N : WithTop ℕ∞} {z : VPoint ι ν n} {k : ℕ}
    (h : ∀ i : Fin n, (i : ℕ) < k → z.2 i ≠ 0) (w : Conf ι ν) :
    ContDiffAt ℝ N (fun z : VPoint ι ν n => vframe es z.2 k w) z := by
  have h1 : ContDiffAt ℝ N (fun z : VPoint ι ν n => vvel es z k) (w, z.2) :=
    contDiffAt_vvel es h
  have ha : ContDiffAt ℝ N (fun _ : VPoint ι ν n => w) z := contDiffAt_const
  have hb : ContDiffAt ℝ N (fun z : VPoint ι ν n => z.2) z := contDiffAt_snd
  have h2 : ContDiffAt ℝ N (fun z : VPoint ι ν n => ((w, z.2) : VPoint ι ν n)) z := ha.prodMk hb
  exact ContDiffAt.comp (g := fun z : VPoint ι ν n => vvel es z k)
    (f := fun z : VPoint ι ν n => ((w, z.2) : VPoint ι ν n)) z h1 h2

/-- The frame as a family of continuous linear maps. -/
theorem vker_contDiffAt_frameL {N : WithTop ℕ∞} {z : VPoint ι ν n} {k : ℕ}
    (h : ∀ i : Fin n, (i : ℕ) < k → z.2 i ≠ 0) :
    ContDiffAt ℝ N (fun z : VPoint ι ν n => (vframe es z.2 k).toContinuousLinearMap) z :=
  vker_contDiffAt_clm fun w => vker_contDiffAt_frame es h w

/-- The inverse frame as a family of continuous linear maps. -/
theorem vker_contDiffAt_frameInvL {N : WithTop ℕ∞} {z : VPoint ι ν n} {k : ℕ}
    (h : ∀ i : Fin n, (i : ℕ) < k → z.2 i ≠ 0) :
    ContDiffAt ℝ N (fun z : VPoint ι ν n => (vframeInv es z.2 k).toContinuousLinearMap) z := by
  induction k with
  | zero =>
    have h0 : ContDiffAt ℝ N (fun _ : VPoint ι ν n =>
      (LinearMap.id : Conf ι ν →ₗ[ℝ] Conf ι ν).toContinuousLinearMap) z := contDiffAt_const
    exact h0
  | succ k ih =>
    have h1 := ih fun i hi => h i (by omega)
    by_cases hk : k < n
    · have h2 : ContDiffAt ℝ N (fun z : VPoint ι ν n => ((es ⟨k, hk⟩).refl
          (‖z.2 ⟨k, hk⟩‖⁻¹ • z.2 ⟨k, hk⟩)).toContinuousLinearMap) z := by
        refine vker_contDiffAt_clm fun w => ?_
        have h3 := vker_contDiffAt_dir (N := N) (h ⟨k, hk⟩ (Nat.lt_succ_self k))
        have h4 : ContDiffAt ℝ N (fun z : VPoint ι ν n => w -
            (2 * inner ℝ (‖z.2 ⟨k, hk⟩‖⁻¹ • z.2 ⟨k, hk⟩) ((es ⟨k, hk⟩).relVel w)) •
              (es ⟨k, hk⟩).lift (‖z.2 ⟨k, hk⟩‖⁻¹ • z.2 ⟨k, hk⟩)) z :=
          contDiffAt_const.sub ((contDiffAt_const.mul (h3.inner ℝ contDiffAt_const)).smul
            (vker_contDiffAt_linear _ h3))
        refine h4.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
        exact refl_apply _ _ _
      refine (h1.clm_comp h2).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      ext1 w
      change vframeInv es z.2 (k + 1) w = _
      rw [vker_frameInv_succ es z.2 hk]
      rfl
    · refine h1.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      ext1 w
      change vframeInv es z.2 (k + 1) w = _
      rw [vker_frameInv_succ_ge es z.2 hk]
      rfl

/-- The linear equations of the neutral space at a virtual point. -/
@[expose] noncomputable def vkerEq (k : ℕ) (z : VPoint ι ν n) :
    Conf ι ν →ₗ[ℝ] ((Fin ν → ℝ) × (Fin n → EuclideanSpace ℝ (Fin ν))) :=
  (LinearMap.pi fun s => if s ∈ M.box then 0 else
    ∑ i, M.mass i • ((EuclideanSpace.proj s : EuclideanSpace ℝ (Fin ν) →L[ℝ] ℝ).toLinearMap ∘ₗ
      LinearMap.proj i)).prod
  (LinearMap.pi fun i => if (i : ℕ) < k then
    inner ℝ ((es i).relVel (vvel es z i)) ((es i).relVel (vvel es z i)) •
      ((es i).relVel ∘ₗ vframe es z.2 i) -
    ((innerₛₗ ℝ ((es i).relVel (vvel es z i))).comp ((es i).relVel ∘ₗ vframe es z.2 i)).smulRight
      ((es i).relVel (vvel es z i)) else 0)

theorem vkerEq_fst (k : ℕ) (z : VPoint ι ν n) (w : Conf ι ν) (s : Fin ν) :
    (vkerEq es k z w).1 s = if s ∈ M.box then 0 else ∑ i, M.mass i * w i s := by
  change (if s ∈ M.box then (0 : Conf ι ν →ₗ[ℝ] ℝ) else _) w = _
  split_ifs
  · rfl
  · simp [LinearMap.sum_apply]

theorem vkerEq_snd (k : ℕ) (z : VPoint ι ν n) (w : Conf ι ν) (i : Fin n) :
    (vkerEq es k z w).2 i = if (i : ℕ) < k then
      inner ℝ ((es i).relVel (vvel es z i)) ((es i).relVel (vvel es z i)) •
        (es i).relVel (vframe es z.2 i w) -
      inner ℝ ((es i).relVel (vvel es z i)) ((es i).relVel (vframe es z.2 i w)) •
        (es i).relVel (vvel es z i) else 0 := by
  change (if (i : ℕ) < k then _ else (0 : Conf ι ν →ₗ[ℝ] EuclideanSpace ℝ (Fin ν))) w = _
  split_ifs <;> rfl

theorem vkerEq_contDiffAt {N : WithTop ℕ∞} {k : ℕ} {z : VPoint ι ν n}
    (h : ∀ i : Fin n, (i : ℕ) < k → z.2 i ≠ 0) :
    ContDiffAt ℝ N (fun z => (vkerEq es k z).toContinuousLinearMap) z := by
  refine vker_contDiffAt_clm fun w => ?_
  have h1 : ContDiffAt ℝ N (fun z => (vkerEq es k z w).1) z := by
    rw [contDiffAt_pi]
    intro s
    simp only [vkerEq_fst]
    exact contDiffAt_const
  have h2 : ContDiffAt ℝ N (fun z => (vkerEq es k z w).2) z := by
    rw [contDiffAt_pi]
    intro i
    simp only [vkerEq_snd]
    by_cases hi : (i : ℕ) < k
    · simp only [hi, ite_true]
      have h3 : ContDiffAt ℝ N (fun z : VPoint ι ν n => (es i).relVel (vvel es z i)) z :=
        vker_contDiffAt_linear _ (contDiffAt_vvel es fun r hr => h r (by omega))
      have h4 : ContDiffAt ℝ N (fun z : VPoint ι ν n => (es i).relVel (vframe es z.2 i w)) z :=
        vker_contDiffAt_linear _ (vker_contDiffAt_frame es (fun r hr => h r (by omega)) w)
      exact ((h3.inner ℝ h3).smul h4).sub ((h3.inner ℝ h4).smul h3)
    · simp only [hi, ite_false]
      exact contDiffAt_const
  exact h1.prodMk h2

theorem vkerEq_ker {k : ℕ} {z : VPoint ι ν n} (h : VGood es z k) :
    LinearMap.ker (vkerEq es k z) = vneutral es z k := by
  ext w
  rw [LinearMap.mem_ker, vker_mem_neutral, Prod.ext_iff]
  refine and_congr ?_ ?_
  · rw [funext_iff]
    simp only [vkerEq_fst]
    constructor
    · intro h1 s hs
      have := h1 s
      rwa [ite_eq_right hs] at this
    · intro h1 s
      by_cases hs : s ∈ M.box
      · rw [ite_eq_left hs]; rfl
      · rw [ite_eq_right hs]; exact h1 s hs
  · rw [funext_iff]
    refine forall_congr' fun i => ?_
    rw [vkerEq_snd]
    by_cases hi : (i : ℕ) < k
    · rw [ite_eq_left hi]
      have hu : (es i).relVel (vvel es z i) ≠ 0 := fun h0 => (h i hi).2 (by rw [h0, inner_zero_right])
      have hu' := (real_inner_self_pos.2 hu).ne'
      constructor
      · intro h1 _
        rw [Submodule.mem_span_singleton]
        refine ⟨(inner ℝ ((es i).relVel (vvel es z i)) ((es i).relVel (vvel es z i)))⁻¹ *
          inner ℝ ((es i).relVel (vvel es z i)) ((es i).relVel (vframe es z.2 i w)), ?_⟩
        rw [mul_smul, ← sub_eq_zero.1 h1, smul_smul, inv_mul_cancel₀ hu', one_smul]
      · intro h1
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h1 hi)
        rw [← hc, real_inner_smul_right, smul_smul, mul_comm]
        exact sub_self _
    · rw [ite_eq_right hi]
      exact ⟨fun _ h1 => absurd h1 hi, fun _ => rfl⟩

/-- The neutral space is the kernel of an analytic family of linear maps. -/
theorem exists_analytic_neutral (k : ℕ) :
    ∃ A : VPoint ι ν n → (Conf ι ν →L[ℝ] ((Fin ν → ℝ) × (Fin n → EuclideanSpace ℝ (Fin ν)))),
      (∀ z, (∀ i : Fin n, (i : ℕ) < k → z.2 i ≠ 0) → AnalyticAt ℝ A z) ∧
      ∀ z, VGood es z k → LinearMap.ker (A z).toLinearMap = vneutral es z k := by
  refine ⟨fun z => (vkerEq es k z).toContinuousLinearMap, fun z hz => ?_, fun z hz => ?_⟩
  · have h1 := vkerEq_contDiffAt es (N := ⊤) hz
    rw [← contDiffWithinAt_univ] at h1
    have h2 := contDiffWithinAt_omega_iff_analyticWithinAt.1 h1
    rwa [analyticWithinAt_univ] at h2
  · rw [LinearMap.coe_toContinuousLinearMap]
    exact vkerEq_ker es hz

/-- Transversality of the first `k` hits is an open condition. -/
theorem vker_good_eventually {z : VPoint ι ν n} {k : ℕ} (h : VGood es z k) :
    ∀ᶠ z' in 𝓝 z, VGood es z' k := by
  unfold VGood
  rw [eventually_all]
  intro i
  by_cases hi : (i : ℕ) < k
  · have h1 : ContinuousAt (fun z : VPoint ι ν n => z.2 i) z :=
      ((continuous_apply i).comp continuous_snd).continuousAt
    have h2 : ContinuousAt (fun z : VPoint ι ν n => (es i).relVel (vvel es z i)) z :=
      (vker_contDiffAt_linear (N := 0) _
        (contDiffAt_vvel es fun r hr => (h r (by omega)).1)).continuousAt
    filter_upwards [h1.eventually_ne (h i hi).1, (h1.inner (𝕜 := ℝ) h2).eventually_ne (h i hi).2]
      with z' h3 h4 _
    exact ⟨h3, h4⟩
  · exact Eventually.of_forall fun _ h0 => absurd h0 hi

/-- Where the dimension of the neutral space is locally constant the projection is smooth. -/
theorem vker_contDiffAt_proj {N : WithTop ℕ∞} {z : VPoint ι ν n} {k : ℕ} (h : VGood es z k)
    (hd : ∀ᶠ z' in 𝓝 z, finrank ℝ (vneutral es z' k) = finrank ℝ (vneutral es z k)) :
    ContDiffAt ℝ N (fun z : VPoint ι ν n => M.massProj (vneutralEnd es z k)) z := by
  set B : VPoint ι ν n → (PiLp 2 (fun _ : ι => EuclideanSpace ℝ (Fin ν)) →L[ℝ]
      ((Fin ν → ℝ) × (Fin n → EuclideanSpace ℝ (Fin ν)))) := fun z =>
    ((vkerEq es k z).toContinuousLinearMap ∘L (vframeInv es z.2 k).toContinuousLinearMap) ∘L
      M.massIso.symm.toContinuousLinearMap with hB
  have hBc : ContDiffAt ℝ N B z :=
    ((vkerEq_contDiffAt es fun i hi => (h i hi).1).clm_comp
      (vker_contDiffAt_frameInvL es fun i hi => (h i hi).1)).clm_comp contDiffAt_const
  have hker : ∀ z', VGood es z' k → LinearMap.ker (B z').toLinearMap =
      (vneutralEnd es z' k).map M.massIso.toLinearEquiv.toLinearMap := by
    intro z' hz'
    obtain ⟨-, h2, h3, -⟩ := vframe_props es (ω := z'.2) (k := k) fun i hi => (hz' i hi).1
    ext x
    rw [LinearMap.mem_ker]
    have h4 : B z' x = vkerEq es k z' (vframeInv es z'.2 k (M.massIso.symm x)) := rfl
    change B z' x = 0 ↔ _
    rw [h4, ← LinearMap.mem_ker, vkerEq_ker es hz']
    constructor
    · intro h5
      exact ⟨M.massIso.symm x, ⟨_, h5, h3 _⟩, M.massIso.apply_symm_apply x⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have h6 : M.massIso.symm (M.massIso.toLinearEquiv.toLinearMap (vframe es z'.2 k y)) =
        vframe es z'.2 k y := M.massIso.symm_apply_apply _
      rw [h6, h2]
      exact hy
  have hfin : ∀ z', VGood es z' k → finrank ℝ (LinearMap.ker (B z').toLinearMap) =
      finrank ℝ (vneutral es z' k) := by
    intro z' hz'
    rw [hker z' hz', ← finrank_vneutralEnd es (z := z') (k := k) fun i hi => (hz' i hi).1]
    exact LinearEquiv.finrank_map_eq M.massIso.toLinearEquiv _
  have hg := vker_good_eventually es h
  have h1 := contDiffAt_ker_projection hBc (by
    filter_upwards [hd, hg] with z' h2 h3
    rw [hfin z' h3, hfin z h, h2])
  have h2 : ContDiffAt ℝ N (fun z' => M.massIso.symm.toContinuousLinearMap ∘L
      ((LinearMap.ker (B z').toLinearMap).starProjection ∘L
        M.massIso.toContinuousLinearMap)) z :=
    contDiffAt_const.clm_comp (h1.clm_comp contDiffAt_const)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hg] with z' h3
  rw [massProj]
  simp only [hker z' h3]

/-- Where the dimension of the neutral space is locally constant the pair `(V_k, N_k)` is smooth. -/
theorem contDiffAt_vpair {N : WithTop ℕ∞} {z : VPoint ι ν n} {k : ℕ} (h : VGood es z k)
    (hd : ∀ᶠ z' in 𝓝 z, finrank ℝ (vneutral es z' k) = finrank ℝ (vneutral es z k)) :
    ContDiffAt ℝ N (fun z : VPoint ι ν n => vpair es z k) z :=
  (contDiffAt_vvel es fun i hi => (h i hi).1).prodMk (vker_contDiffAt_proj es h hd)

end Analytic

/-! ### Curves of neutral vectors -/

section Curves

variable (es : Fin n → M.Symbol)

theorem vker_mInner_deriv {f g : ℝ → Conf ι ν} {f' g' : Conf ι ν} (hf : HasDerivAt f f' 0)
    (hg : HasDerivAt g g' 0) : HasDerivAt (fun s => M.massInner (f s) (g s))
      (M.massInner (f 0) g' + M.massInner f' (g 0)) 0 := by
  have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (((hasDerivAt_pi.1 hf i).inner ℝ (hasDerivAt_pi.1 hg i)).const_mul (M.mass i))
  refine h1.congr_deriv ?_
  simp only [massInner, mul_add, Finset.sum_add_distrib]

theorem vker_linear_deriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →ₗ[ℝ] F) {f : ℝ → E}
    {f' : E} (hf : HasDerivAt f f' 0) : HasDerivAt (fun s => L (f s)) (L f') 0 :=
  L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hf

/-- The derivative along a line. -/
theorem vker_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {z : E} (hf : DifferentiableAt ℝ f z)
    (ζ : E) : HasDerivAt (fun s : ℝ => f (z + s • ζ)) (fderiv ℝ f z ζ) 0 :=
  hf.hasFDerivAt.hasLineDerivAt ζ

theorem vker_line_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (z ζ : E) :
    Tendsto (fun s : ℝ => z + s • ζ) (𝓝 0) (𝓝 z) := by
  have h : Continuous fun s : ℝ => z + s • ζ := by fun_prop
  have h1 := h.tendsto 0
  rwa [zero_smul, add_zero] at h1

/-- The derivative of a reflected curve does not see the variation of the reflection when the
relative projection of the curve vanishes. -/
theorem vker_refl_deriv (e : M.Symbol) {f : ℝ → EuclideanSpace ℝ (Fin ν)} {u : ℝ → Conf ι ν}
    {f' : EuclideanSpace ℝ (Fin ν)} {u' : Conf ι ν} (hf : HasDerivAt f f' 0)
    (hu : HasDerivAt u u' 0) (h0 : e.relVel (u 0) = 0) :
    HasDerivAt (fun s => e.refl (f s) (u s)) (e.refl (f 0) u') 0 := by
  have h1 := hu.sub (((hf.inner ℝ (vker_linear_deriv e.relVel hu)).const_mul 2).smul
    (vker_linear_deriv e.lift hf))
  have h2 : (fun s => e.refl (f s) (u s)) =
      u - (fun s => 2 * inner ℝ (f s) (e.relVel (u s))) • fun s => e.lift (f s) := by
    funext s
    exact refl_apply _ _ _
  rw [h2]
  refine h1.congr_deriv ?_
  rw [refl_apply, h0]
  simp

theorem vker_sum_succ {E : Type*} [AddCommMonoid E] (f : Fin n → E) {j : ℕ} (hj : j < n) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < j + 1), f r = ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < j), f r + f ⟨j, hj⟩ := by
  have h : (Finset.univ.filter fun r : Fin n => (r : ℕ) < j + 1) =
      insert ⟨j, hj⟩ (Finset.univ.filter fun r : Fin n => (r : ℕ) < j) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [h, Finset.sum_insert (by simp), add_comm]

theorem vker_sum_succ_ge {E : Type*} [AddCommMonoid E] (f : Fin n → E) {j : ℕ} (hj : ¬ j < n) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < j + 1), f r = ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < j), f r := by
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

theorem vker_sum_Iic {E : Type*} [AddCommMonoid E] (f : Fin n → E) (i : Fin n) :
    ∑ r ∈ Finset.Iic i, f r = ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < i + 1), f r := by
  congr 1
  ext r
  simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
  omega

theorem vker_sum_split {E : Type*} [AddCommMonoid E] (f : Fin n → E) (i : Fin n) {k : ℕ}
    (hi : (i : ℕ) < k) : ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < k), f r =
      ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < i), f r + f i + ∑ r with i < r ∧ (r : ℕ) < k, f r := by
  rw [← vker_sum_succ f i.2, ← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter fun r : Fin n => (r : ℕ) < k) (fun r => (r : ℕ) < i + 1),
    Finset.filter_filter, Finset.filter_filter]
  congr 2
  · ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    omega

theorem vker_mInner_sum (s : Finset (Fin n)) (a : Fin n → ℝ) (η : Fin n → Conf ι ν)
    (w : Conf ι ν) : M.massInner (∑ r ∈ s, a r • η r) w = ∑ r ∈ s, a r * M.massInner (η r) w := by
  rw [← massForm_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [massForm_apply, mInner_smul_left]

theorem vker_mInner_sum' (s : Finset (Fin n)) (η : Fin n → Conf ι ν)
    (w : Conf ι ν) : M.massInner (∑ r ∈ s, η r) w = ∑ r ∈ s, M.massInner (η r) w := by
  have h := vker_mInner_sum (M := M) s (fun _ => 1) η w
  simpa only [one_smul, one_mul] using h

/-- The variations of the velocities in the initial frame. -/
theorem vker_vvel_deriv {z : VPoint ι ν n} {k : ℕ} (ζ : VPoint ι ν n) (η : Fin n → Conf ι ν)
    (hη : ∀ i : Fin n, (i : ℕ) < k → fderiv ℝ (fun z : VPoint ι ν n => vvel es z (i + 1)) z ζ =
      vframe es z.2 (i + 1) (ζ.1 + ∑ r ∈ Finset.Iic i, η r)) {j : ℕ} (hj : j ≤ k) :
    fderiv ℝ (fun z : VPoint ι ν n => vvel es z j) z ζ =
      vframe es z.2 j (ζ.1 + ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < j), η r) := by
  induction j with
  | zero =>
    have h1 : (fun z : VPoint ι ν n => vvel es z 0) = Prod.fst := rfl
    rw [h1, fderiv_fst]
    simp [vframe]
  | succ j ih =>
    by_cases hjn : j < n
    · rw [hη ⟨j, hjn⟩ (by simpa using hj), vker_sum_Iic]
    · have h1 : (fun z : VPoint ι ν n => vvel es z (j + 1)) = fun z => vvel es z j := by
        funext z
        rw [vvel, vvel, vker_frame_succ_ge es z.2 hjn]
      rw [h1, ih (by omega), vker_frame_succ_ge es z.2 hjn, vker_sum_succ_ge _ hjn]

/-- The variation of a transported curve that starts at a neutral vector: the variation of the
reflection `i` acts on it as `c_i` times its action on the velocity. -/
theorem vker_transport {z : VPoint ι ν n} {k : ℕ} (h : ∀ i : Fin n, (i : ℕ) < k → z.2 i ≠ 0)
    (ζ : VPoint ι ν n) (η : Fin n → Conf ι ν)
    (hη : ∀ i : Fin n, (i : ℕ) < k → fderiv ℝ (fun z : VPoint ι ν n => vvel es z (i + 1)) z ζ =
      vframe es z.2 (i + 1) (ζ.1 + ∑ r ∈ Finset.Iic i, η r))
    {y : ℝ → Conf ι ν} {y' : Conf ι ν} (hy : HasDerivAt y y' 0) {c : Fin n → ℝ}
    (hc : ∀ i : Fin n, (i : ℕ) < k → (es i).relVel (vframe es z.2 i (y 0)) =
      c i • (es i).relVel (vvel es z i)) {j : ℕ} (hj : j ≤ k) :
    HasDerivAt (fun s : ℝ => vframe es (z + s • ζ).2 j (y s))
      (vframe es z.2 j (y' + ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < j), c r • η r)) 0 := by
  induction j with
  | zero => simpa [vframe] using hy
  | succ j ih =>
    have h1 := ih (by omega)
    by_cases hjn : j < n
    · have hz0 : (z + (0 : ℝ) • ζ) = z := by rw [zero_smul, add_zero]
      have hV : HasDerivAt (fun s : ℝ => vvel es (z + s • ζ) j)
          (vframe es z.2 j (ζ.1 + ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < j), η r)) 0 := by
        rw [← vker_vvel_deriv es ζ η hη (by omega : j ≤ k)]
        exact vker_line ((contDiffAt_vvel (N := 1) es fun i hi =>
          h i (by omega)).differentiableAt one_ne_zero) ζ
      have hV' : HasDerivAt (fun s : ℝ => vvel es (z + s • ζ) (j + 1))
          (vframe es z.2 (j + 1) (ζ.1 + ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < j + 1), η r)) 0 := by
        rw [← vker_vvel_deriv es ζ η hη hj]
        exact vker_line ((contDiffAt_vvel (N := 1) es fun i hi =>
          h i (by omega)).differentiableAt one_ne_zero) ζ
      have hf := vker_line ((vker_contDiffAt_dir (N := 1) (z := z)
        (h ⟨j, hjn⟩ (by simpa using hj))).differentiableAt one_ne_zero) ζ
      have hu := h1.sub (hV.const_smul (c ⟨j, hjn⟩))
      have h2 := vker_refl_deriv (es ⟨j, hjn⟩) hf hu (by
        change (es ⟨j, hjn⟩).relVel (vframe es (z + (0 : ℝ) • ζ).2 j (y 0) -
          c ⟨j, hjn⟩ • vvel es (z + (0 : ℝ) • ζ) j) = 0
        rw [hz0, map_sub, map_smul, hc ⟨j, hjn⟩ (by simpa using hj), sub_self])
      have h3 := h2.add (hV'.const_smul (c ⟨j, hjn⟩))
      have h4 : (fun s : ℝ => vframe es (z + s • ζ).2 (j + 1) (y s)) =
          (fun s : ℝ => (es ⟨j, hjn⟩).refl
            (‖(z + s • ζ).2 ⟨j, hjn⟩‖⁻¹ • (z + s • ζ).2 ⟨j, hjn⟩)
            (((fun s : ℝ => vframe es (z + s • ζ).2 j (y s)) -
              c ⟨j, hjn⟩ • fun s : ℝ => vvel es (z + s • ζ) j) s)) +
          c ⟨j, hjn⟩ • fun s : ℝ => vvel es (z + s • ζ) (j + 1) := by
        funext s
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
        rw [vvel, vvel, vker_frame_succ es _ hjn, LinearMap.comp_apply, LinearMap.comp_apply,
          map_sub, map_smul, sub_add_cancel]
      rw [h4]
      refine h3.congr_deriv ?_
      rw [hz0, vker_frame_succ es _ hjn, vker_sum_succ _ hjn, vker_sum_succ _ hjn]
      simp only [LinearMap.comp_apply, ← map_smul, ← map_sub, ← map_add]
      congr 2
      module
    · rw [vker_frame_succ_ge es z.2 hjn, vker_sum_succ_ge _ hjn]
      simpa only [vker_frame_succ_ge es _ hjn] using h1

/-- Two parallel curves have parallel derivatives, up to the direction of the second one. -/
theorem vker_parallel {a b : ℝ → EuclideanSpace ℝ (Fin ν)} {a' b' : EuclideanSpace ℝ (Fin ν)}
    (ha : HasDerivAt a a' 0) (hb : HasDerivAt b b' 0)
    (hs : ∀ᶠ s in 𝓝 (0 : ℝ), a s ∈ Submodule.span ℝ {b s}) {c : ℝ} (hc : a 0 = c • b 0)
    (h0 : b 0 ≠ 0) {q : EuclideanSpace ℝ (Fin ν)} (hq : inner ℝ (b 0) q = 0) :
    inner ℝ a' q = c * inner ℝ b' q := by
  have h1 : HasDerivAt (fun s => inner ℝ (a s) q * inner ℝ (b s) (b 0) -
      inner ℝ (a s) (b 0) * inner ℝ (b s) q) _ 0 :=
    ((ha.inner ℝ (hasDerivAt_const (0 : ℝ) q)).mul
      (hb.inner ℝ (hasDerivAt_const (0 : ℝ) (b 0)))).sub
    ((ha.inner ℝ (hasDerivAt_const (0 : ℝ) (b 0))).mul
      (hb.inner ℝ (hasDerivAt_const (0 : ℝ) q)))
  have h2 : (fun s => inner ℝ (a s) q * inner ℝ (b s) (b 0) -
      inner ℝ (a s) (b 0) * inner ℝ (b s) q) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hs] with s h3
    obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.1 h3
    rw [← hx, real_inner_smul_left, real_inner_smul_left]
    ring
  have h3 := h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h2)
  have hp := real_inner_self_pos.2 h0
  simp only [inner_zero_right, zero_add, hc, real_inner_smul_left, hq] at h3
  have h4 : (inner ℝ a' q - c * inner ℝ b' q) * inner ℝ (b 0) (b 0) = 0 := by
    linear_combination h3
  exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right hp.ne')

/-- The derivative of a curve in a subspace lies in the subspace. -/
theorem vker_deriv_mem (M : Model ι ν) {f : ℝ → Conf ι ν} {f' : Conf ι ν} (hf : HasDerivAt f f' 0)
    (B : Submodule ℝ (Conf ι ν)) (h : ∀ᶠ s in 𝓝 (0 : ℝ), f s ∈ B) : f' ∈ B := by
  have h1 : HasDerivAt (fun s => M.massProj B (f s)) (M.massProj B f') 0 :=
    (M.massProj B).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hf
  have h2 : (fun s => M.massProj B (f s)) =ᶠ[𝓝 0] f := by
    filter_upwards [h] with s hs
    exact vker_massProj_self B hs
  rw [← (h1.unique (hf.congr_of_eventuallyEq h2))]
  exact vker_massProj_mem B f'

/-- The derivative of a family of orthogonal projections vanishes exactly when it maps the range of
the projection into itself. -/
theorem vker_proj_deriv {B : ℝ → Submodule ℝ (Conf ι ν)} {Q : Conf ι ν →L[ℝ] Conf ι ν}
    (hQ : HasDerivAt (fun s => M.massProj (B s)) Q 0) :
    Q = 0 ↔ ∀ v ∈ B 0, Q v ∈ B 0 := by
  have hv : ∀ v, HasDerivAt (fun s => M.massProj (B s) v) (Q v) 0 := fun v => by
    simpa using hQ.clm_apply (hasDerivAt_const (0 : ℝ) v)
  have hsymm : ∀ u w, M.massInner (Q u) w = M.massInner u (Q w) := by
    intro u w
    have h1 := vker_mInner_deriv (M := M) (hv u) (hasDerivAt_const (0 : ℝ) w)
    have h2 := vker_mInner_deriv (M := M) (hasDerivAt_const (0 : ℝ) u) (hv w)
    have h3 : (fun s => M.massInner (M.massProj (B s) u) w) =
        fun s => M.massInner u (M.massProj (B s) w) :=
      funext fun s => vker_massProj_symm (B s) u w
    rw [h3] at h1
    simpa using h1.unique h2
  have hprod : ∀ u w, M.massInner (Q u) w =
      M.massInner (M.massProj (B 0) u) (Q w) + M.massInner (Q u) (M.massProj (B 0) w) := by
    intro u w
    have h1 := vker_mInner_deriv (M := M) (hv u) (hasDerivAt_const (0 : ℝ) w)
    have h2 := vker_mInner_deriv (M := M) (hv u) (hv w)
    have h3 : (fun s => M.massInner (M.massProj (B s) u) w) =
        fun s => M.massInner (M.massProj (B s) u) (M.massProj (B s) w) := by
      funext s
      rw [mInner_comm _ w, mInner_comm _ (M.massProj (B s) w),
        vker_massProj_inner (B s) w (vker_massProj_mem (B s) u)]
    rw [h3] at h1
    simpa using h1.unique h2
  constructor
  · intro h v _
    rw [h]
    exact Submodule.zero_mem _
  · intro h
    have h1 : ∀ v ∈ B 0, Q v = 0 := by
      intro v hv0
      have h2 := hprod v (Q v)
      rw [vker_massProj_self _ hv0, vker_massProj_self _ (h v hv0), ← hsymm v] at h2
      refine mInner_self_eq_zero (M := M).1 ?_
      linarith
    ext1 v
    refine mInner_self_eq_zero (M := M).1 ?_
    rw [hprod, hsymm v, h1 _ (vker_massProj_mem _ _), ← hsymm, h1 _ (vker_massProj_mem _ _)]
    simp

/-- The kernel of the derivative of `(V_k, N_k)` (the equations of the proof of Lemma 6.8): a
variation that changes the velocity after hit `i`, in the initial frame, by `V̇_0 + ∑_{r ≤ i} η_r`
lies in the kernel exactly when `V̇_0 + ∑_{r < k} η_r = 0` and for every neutral `y` with
coefficients `c_i` the sums `∑_{i < r < k} (c_r - c_i) η_r` are orthogonal to `W_i`. -/
theorem fderiv_vpair_eq_zero_iff {z : VPoint ι ν n} {k : ℕ} (h : VGood es z k)
    (hd : ∀ᶠ z' in 𝓝 z, finrank ℝ (vneutral es z' k) = finrank ℝ (vneutral es z k))
    (ζ : VPoint ι ν n) (η : Fin n → Conf ι ν)
    (hη : ∀ i : Fin n, (i : ℕ) < k →
      fderiv ℝ (fun z : VPoint ι ν n => vvel es z (i + 1)) z ζ =
        vframe es z.2 (i + 1) (ζ.1 + ∑ r ∈ Finset.Iic i, η r)) :
    fderiv ℝ (fun z : VPoint ι ν n => vpair es z k) z ζ = 0 ↔
      ζ.1 + ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < k), η r = 0 ∧
      ∀ y ∈ vneutral es z k, ∀ c : Fin n → ℝ,
        (∀ i : Fin n, (i : ℕ) < k → (es i).relVel (vframe es z.2 i y) =
          c i • (es i).relVel (vvel es z i)) →
        ∀ i : Fin n, (i : ℕ) < k → ∀ w ∈ vspace es z i,
          M.massInner (∑ r with i < r ∧ (r : ℕ) < k, (c r - c i) • η r) w = 0 := by
  have hne : ∀ i : Fin n, (i : ℕ) < k → z.2 i ≠ 0 := fun i hi => (h i hi).1
  obtain ⟨-, g2, g3, g4⟩ := vframe_props es hne
  have hz0 : (z + (0 : ℝ) • ζ) = z := by rw [zero_smul, add_zero]
  have hgood := (vker_line_tendsto z ζ).eventually (vker_good_eventually es h)
  have hPd : DifferentiableAt ℝ (fun z : VPoint ι ν n => M.massProj (vneutralEnd es z k)) z :=
    (vker_contDiffAt_proj (N := 1) es h hd).differentiableAt one_ne_zero
  have hVd : ∀ j ≤ k, DifferentiableAt ℝ (fun z : VPoint ι ν n => vvel es z j) z := fun j hj =>
    (contDiffAt_vvel (N := 1) es fun i hi => hne i (by omega)).differentiableAt one_ne_zero
  have hsplit : fderiv ℝ (fun z : VPoint ι ν n => vpair es z k) z ζ =
      (fderiv ℝ (fun z : VPoint ι ν n => vvel es z k) z ζ,
        fderiv ℝ (fun z : VPoint ι ν n => M.massProj (vneutralEnd es z k)) z ζ) := by
    have h1 := (hVd k le_rfl).fderiv_prodMk hPd
    change fderiv ℝ (fun z : VPoint ι ν n =>
      (vvel es z k, M.massProj (vneutralEnd es z k))) z ζ = _
    rw [h1]
    rfl
  rw [hsplit, Prod.mk_eq_zero, vker_vvel_deriv es ζ η hη le_rfl]
  have hA : vframe es z.2 k (ζ.1 + ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < k), η r) = 0 ↔
      ζ.1 + ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < k), η r = 0 :=
    ⟨fun h0 => by rw [← g2 (ζ.1 + _), h0, map_zero], fun h0 => by rw [h0, map_zero]⟩
  rw [hA, and_congr_right_iff]
  intro hS
  set Q := fderiv ℝ (fun z : VPoint ι ν n => M.massProj (vneutralEnd es z k)) z ζ with hQdef
  have hQ : HasDerivAt (fun s : ℝ => M.massProj (vneutralEnd es (z + s • ζ) k)) Q 0 :=
    vker_line hPd ζ
  -- the variation of the projection at a neutral vector, in the initial frame
  have key : ∀ y ∈ vneutral es z k, ∀ c : Fin n → ℝ,
      (∀ i : Fin n, (i : ℕ) < k → (es i).relVel (vframe es z.2 i y) =
        c i • (es i).relVel (vvel es z i)) →
      ∃ D ∈ M.velSpace, Q (vframe es z.2 k y) = vframe es z.2 k D ∧
        ∀ i : Fin n, (i : ℕ) < k → ∀ w ∈ vspace es z i, M.massInner D w =
          M.massInner (∑ r with i < r ∧ (r : ℕ) < k, (c r - c i) • η r) w := by
    intro y hy c hc
    set Y := vframe es z.2 k y with hY
    have hYm : Y ∈ vneutralEnd es z k := ⟨y, hy, rfl⟩
    have hPY : HasDerivAt (fun s : ℝ => M.massProj (vneutralEnd es (z + s • ζ) k) Y) (Q Y) 0 := by
      simpa using hQ.clm_apply (hasDerivAt_const (0 : ℝ) Y)
    have hI := vker_line ((vker_contDiffAt_frameInvL (N := 1) es hne).differentiableAt
      one_ne_zero) ζ
    set yc : ℝ → Conf ι ν := fun s => vframeInv es (z + s • ζ).2 k
      (M.massProj (vneutralEnd es (z + s • ζ) k) Y) with hyc
    obtain ⟨y', hy'⟩ : ∃ y', HasDerivAt yc y' 0 := ⟨_, hI.clm_apply hPY⟩
    have hyc0 : yc 0 = y := by
      simp only [hyc]
      rw [hz0, vker_massProj_self _ hYm, hY, g2]
    have hycm : ∀ᶠ s in 𝓝 (0 : ℝ), yc s ∈ vneutral es (z + s • ζ) k ∧
        vframe es (z + s • ζ).2 k (yc s) = M.massProj (vneutralEnd es (z + s • ζ) k) Y := by
      filter_upwards [hgood] with s hs
      obtain ⟨-, f2, f3, -⟩ := vframe_props es (ω := (z + s • ζ).2) (k := k)
        fun i hi => (hs i hi).1
      refine ⟨?_, f3 _⟩
      obtain ⟨x, hx, hx'⟩ := vker_massProj_mem (M := M) (vneutralEnd es (z + s • ζ) k) Y
      simp only [hyc]
      rw [← hx', f2]
      exact hx
    have hT := fun j (hj : j ≤ k) => vker_transport es hne ζ η hη hy' (c := c)
      (by rw [hyc0]; exact hc) hj
    set D := y' + ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < k), c r • η r with hD
    have hQD : Q Y = vframe es z.2 k D := by
      refine hPY.unique ((hT k le_rfl).congr_of_eventuallyEq ?_)
      filter_upwards [hycm] with s hs
      exact hs.2.symm
    refine ⟨D, ?_, hQD, fun i hi w hw => ?_⟩
    · rw [← g4, ← hQD]
      refine vker_deriv_mem M hPY _ ?_
      filter_upwards [hycm, hgood] with s hs hs'
      rw [← hs.2]
      exact ((vframe_props es (ω := (z + s • ζ).2) (k := k) fun i hi => (hs' i hi).1).2.2.2 _).2
        (vker_neutral_le es _ _ hs.1)
    · -- the parallelism at the hit `i`
      have hpar : M.massInner (y' + ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < (i : ℕ)), c r • η r) w =
          c i * M.massInner (ζ.1 + ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < (i : ℕ)), η r) w := by
        obtain ⟨f1, -, -, -⟩ := vframe_props es (ω := z.2) (k := i) fun r hr => hne r (by omega)
        rw [vker_mem_space] at hw
        obtain ⟨hw1, hw2⟩ := hw
        rw [normalSpace_eq_range] at hw1
        obtain ⟨q, hq⟩ := hw1
        have hμ := (redMass_pos' (es i)).ne'
        rw [← hq, mInner_lift] at hw2
        have h1 := vker_linear_deriv (es i).relVel (hT i hi.le)
        have h2 := vker_linear_deriv (es i).relVel (vker_line (hVd i hi.le) ζ)
        rw [vker_vvel_deriv es ζ η hη hi.le] at h2
        have h3 := vker_parallel h1 h2 (c := c i) (q := q) (by
            filter_upwards [hycm] with s hs
            exact ((vker_mem_neutral es).1 hs.1).2 i hi)
          (by simp only [hz0, hyc0]; exact hc i hi)
          (by
            simp only [hz0]
            exact fun h0 => (h i hi).2 (by rw [h0, inner_zero_right]))
          (by simp only [hz0]; exact (mul_eq_zero.1 hw2).resolve_left hμ)
        rw [← f1, ← hq, mInner_lift, h3, ← f1 (ζ.1 + _), ← hq, mInner_lift]
        ring
      have hS' := congrArg (fun x => M.massInner x w) hS
      simp only [mInner_add_left, mInner_zero_left, vker_mInner_sum'] at hS'
      rw [vker_sum_split _ i hi] at hS'
      rw [mInner_add_left, vker_mInner_sum, mInner_add_left, vker_mInner_sum'] at hpar
      rw [hD, mInner_add_left, vker_mInner_sum, vker_mInner_sum, vker_sum_split _ i hi]
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linear_combination hpar + c i * hS'
  rw [vker_proj_deriv (M := M) hQ]
  simp only [hz0]
  constructor
  · intro h1 y hy c hc i hi w hw
    obtain ⟨D, hD, hD1, hD2⟩ := key y hy c hc
    obtain ⟨x, hx, hx'⟩ := h1 _ ⟨y, hy, rfl⟩
    rw [hD1] at hx'
    have h2 : D = x := by rw [← g2 D, ← hx', g2]
    rw [← hD2 i hi w hw, h2]
    exact (vker_mem_neutral_iff es hne (vker_neutral_le es _ _ hx)).1 hx i hi w hw
  · rintro h1 _ ⟨y, hy, rfl⟩
    have h2 : ∀ i : Fin n, ∃ x : ℝ, (i : ℕ) < k → (es i).relVel (vframe es z.2 i y) =
        x • (es i).relVel (vvel es z i) := by
      intro i
      by_cases hi : (i : ℕ) < k
      · obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.1 (((vker_mem_neutral es).1 hy).2 i hi)
        exact ⟨x, fun _ => hx.symm⟩
      · exact ⟨0, fun h3 => absurd h3 hi⟩
    choose c hc using h2
    obtain ⟨D, hD, hD1, hD2⟩ := key y hy c hc
    refine ⟨D, (vker_mem_neutral_iff es hne hD).2 fun i hi w hw => ?_, hD1.symm⟩
    rw [hD2 i hi w hw]
    exact h1 y hy c hc i hi w hw

end Curves

/-! ### The last direction -/

section LastDirection

variable (es : Fin n → M.Symbol)

theorem vker_exists_lift {E E' Y : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E']
    [Module ℝ E'] [AddCommGroup Y] [Module ℝ Y] (f : E →ₗ[ℝ] Y) (f' : E' →ₗ[ℝ] Y)
    (h : LinearMap.range f ≤ LinearMap.range f') : ∃ φ : E →ₗ[ℝ] E', ∀ x, f' (φ x) = f x := by
  obtain ⟨φ, hφ⟩ := Module.projective_lifting_property f'.rangeRestrict
    (f.codRestrict (LinearMap.range f') fun x => h ⟨x, rfl⟩) f'.surjective_rangeRestrict
  exact ⟨φ, fun x => congrArg Subtype.val (LinearMap.congr_fun hφ x)⟩

/-- The linear map that acts on the direction `m` by `φ` and fixes the other coordinates. -/
@[expose] noncomputable def vkerChange (m : Fin n)
    (φ : EuclideanSpace ℝ (Fin ν) →ₗ[ℝ] EuclideanSpace ℝ (Fin ν)) :
    VPoint ι ν n →ₗ[ℝ] VPoint ι ν n :=
  LinearMap.prodMap LinearMap.id
    (LinearMap.pi fun i => if i = m then φ ∘ₗ LinearMap.proj m else LinearMap.proj i)

theorem vkerChange_same (m : Fin n)
    (φ : EuclideanSpace ℝ (Fin ν) →ₗ[ℝ] EuclideanSpace ℝ (Fin ν)) (z : VPoint ι ν n) :
    (vkerChange m φ z).2 m = φ (z.2 m) := by
  change (if m = m then φ ∘ₗ LinearMap.proj m else LinearMap.proj m) z.2 = _
  rw [ite_eq_left rfl]; rfl

theorem vkerChange_ne {m i : Fin n} (h : i ≠ m)
    (φ : EuclideanSpace ℝ (Fin ν) →ₗ[ℝ] EuclideanSpace ℝ (Fin ν)) (z : VPoint ι ν n) :
    (vkerChange m φ z).2 i = z.2 i := by
  change (if i = m then φ ∘ₗ LinearMap.proj m else LinearMap.proj i) z.2 = _
  rw [ite_eq_right h]; rfl

theorem vker_vvel_congr {z z' : VPoint ι ν n} {j : ℕ} (h0 : z.1 = z'.1)
    (hs : ∀ i : Fin n, (i : ℕ) < j → z.2 i = z'.2 i) : vvel es z j = vvel es z' j := by
  rw [vvel, vvel, h0, vker_frame_congr es hs]

/-- The derivative of the velocity `j` does not see the directions of later hits. -/
theorem vker_fderiv_vvel_congr {z z' ζ ζ' : VPoint ι ν n} {j : ℕ}
    (hz : ∀ i : Fin n, (i : ℕ) < j → z.2 i ≠ 0) (h0 : z.1 = z'.1)
    (hs : ∀ i : Fin n, (i : ℕ) < j → z.2 i = z'.2 i) (h0' : ζ.1 = ζ'.1)
    (hs' : ∀ i : Fin n, (i : ℕ) < j → ζ.2 i = ζ'.2 i) :
    fderiv ℝ (fun z : VPoint ι ν n => vvel es z j) z ζ =
      fderiv ℝ (fun z : VPoint ι ν n => vvel es z j) z' ζ' := by
  have h1 := vker_line ((contDiffAt_vvel (N := 1) es hz).differentiableAt one_ne_zero) ζ
  have h2 := vker_line ((contDiffAt_vvel (N := 1) es (z := z') fun i hi =>
    hs i hi ▸ hz i hi).differentiableAt one_ne_zero) ζ'
  have h3 : (fun s : ℝ => vvel es (z + s • ζ) j) = fun s : ℝ => vvel es (z' + s • ζ') j := by
    funext s
    refine vker_vvel_congr es ?_ fun i hi => ?_
    · change z.1 + s • ζ.1 = z'.1 + s • ζ'.1
      rw [h0, h0']
    · change z.2 i + s • ζ.2 i = z'.2 i + s • ζ'.2 i
      rw [hs i hi, hs' i hi]
  rw [h3] at h1
  exact h1.unique h2

/-- The velocity variation of the hit `i` in the initial frame. -/
@[expose] noncomputable def vkerEta (z ζ : VPoint ι ν n) (i : Fin n) : Conf ι ν :=
  vframeInv es z.2 (i + 1) (fderiv ℝ (fun z : VPoint ι ν n => vvel es z (i + 1)) z ζ) -
    vframeInv es z.2 i (fderiv ℝ (fun z : VPoint ι ν n => vvel es z i) z ζ)

theorem vkerEta_sum (z ζ : VPoint ι ν n) (j : ℕ) :
    ζ.1 + ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < j), vkerEta es z ζ r =
      vframeInv es z.2 j (fderiv ℝ (fun z : VPoint ι ν n => vvel es z j) z ζ) := by
  induction j with
  | zero =>
    have h1 : (fun z : VPoint ι ν n => vvel es z 0) = Prod.fst := rfl
    rw [h1, fderiv_fst]
    simp [vframeInv]
  | succ j ih =>
    by_cases hjn : j < n
    · rw [vker_sum_succ _ hjn, ← add_assoc, ih, vkerEta, add_sub_cancel]
    · have h1 : (fun z : VPoint ι ν n => vvel es z (j + 1)) = fun z => vvel es z j := by
        funext z
        rw [vvel, vvel, vker_frame_succ_ge es z.2 hjn]
      rw [vker_sum_succ_ge _ hjn, ih, h1, vker_frameInv_succ_ge es z.2 hjn]

theorem vkerEta_spec {z : VPoint ι ν n} {k : ℕ} (h : ∀ i : Fin n, (i : ℕ) < k → z.2 i ≠ 0)
    (ζ : VPoint ι ν n) (i : Fin n) (hi : (i : ℕ) < k) :
    fderiv ℝ (fun z : VPoint ι ν n => vvel es z (i + 1)) z ζ =
      vframe es z.2 (i + 1) (ζ.1 + ∑ r ∈ Finset.Iic i, vkerEta es z ζ r) := by
  rw [vker_sum_Iic, vkerEta_sum,
    (vframe_props es (ω := z.2) (k := i + 1) fun r hr => h r (by omega)).2.2.1]

/-! #### Words with one hit -/

theorem vker_one_vvel (e : M.Symbol) (z : VPoint ι ν 1) :
    vvel (fun _ : Fin 1 => e) z 1 = e.refl (‖z.2 0‖⁻¹ • z.2 0) z.1 := by
  rw [vvel, vker_frame_succ _ _ Nat.zero_lt_one]
  rfl

theorem vker_one_diff (e : M.Symbol) {z : VPoint ι ν 1} (h : z.2 0 ≠ 0) :
    DifferentiableAt ℝ (fun z : VPoint ι ν 1 => vvel (fun _ : Fin 1 => e) z 1) z :=
  (contDiffAt_vvel (N := 1) (fun _ : Fin 1 => e) fun i _ => by
    rwa [Subsingleton.elim i 0]).differentiableAt one_ne_zero

theorem vker_one_split (e : M.Symbol) {z : VPoint ι ν 1} (h : z.2 0 ≠ 0) (v : Conf ι ν)
    (x : Fin 1 → EuclideanSpace ℝ (Fin ν)) :
    fderiv ℝ (fun z : VPoint ι ν 1 => vvel (fun _ : Fin 1 => e) z 1) z (v, x) =
      e.refl (‖z.2 0‖⁻¹ • z.2 0) v +
        fderiv ℝ (fun z : VPoint ι ν 1 => vvel (fun _ : Fin 1 => e) z 1) z (0, x) := by
  have h1 : ((v, x) : VPoint ι ν 1) = (v, 0) + (0, x) := by simp
  rw [h1, map_add]
  congr 1
  refine (vker_line (vker_one_diff e h) (v, 0)).unique ?_
  have h2 : (fun s : ℝ => vvel (fun _ : Fin 1 => e) (z + s • ((v, 0) : VPoint ι ν 1)) 1) =
      fun s : ℝ => e.refl (‖z.2 0‖⁻¹ • z.2 0) z.1 + s • e.refl (‖z.2 0‖⁻¹ • z.2 0) v := by
    funext s
    rw [vker_one_vvel, ← map_smul, ← map_add]
    have h3 : (z + s • ((v, 0) : VPoint ι ν 1)).2 0 = z.2 0 := by
      change z.2 0 + s • (0 : EuclideanSpace ℝ (Fin ν)) = z.2 0
      rw [smul_zero, add_zero]
    rw [h3]
    rfl
  rw [h2]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
    (e.refl (‖z.2 0‖⁻¹ • z.2 0) v)).const_add (e.refl (‖z.2 0‖⁻¹ • z.2 0) z.1)

/-- The velocity variations that a reflection produces, in the frame before the hit, do not depend
on its direction. -/
theorem vker_one_range (e : M.Symbol) {z z' : VPoint ι ν 1} (h : VGood (fun _ : Fin 1 => e) z 1)
    (h' : VGood (fun _ : Fin 1 => e) z' 1) (h0 : z.1 = z'.1)
    (x : Fin 1 → EuclideanSpace ℝ (Fin ν)) :
    ∃ x' : Fin 1 → EuclideanSpace ℝ (Fin ν), e.refl (‖z'.2 0‖⁻¹ • z'.2 0)
        (fderiv ℝ (fun z : VPoint ι ν 1 => vvel (fun _ : Fin 1 => e) z 1) z' (0, x')) =
      e.refl (‖z.2 0‖⁻¹ • z.2 0)
        (fderiv ℝ (fun z : VPoint ι ν 1 => vvel (fun _ : Fin 1 => e) z 1) z (0, x)) := by
  have hu := vker_norm_unit (h 0 Nat.zero_lt_one).1
  have hu' := vker_norm_unit (h' 0 Nat.zero_lt_one).1
  set g := e.refl (‖z.2 0‖⁻¹ • z.2 0) with hg
  set g' := e.refl (‖z'.2 0‖⁻¹ • z'.2 0) with hg'
  set δ := fderiv ℝ (fun z : VPoint ι ν 1 => vvel (fun _ : Fin 1 => e) z 1) z (0, x) with hδ
  have hfr : ∀ (z : VPoint ι ν 1) (y : Conf ι ν), vframe (fun _ : Fin 1 => e) z.2 1 y =
      e.refl (‖z.2 0‖⁻¹ • z.2 0) y := fun z y => vker_one_vvel e (y, z.2)
  have h1 : δ ∈ M.massOrtho (vneutralEnd (fun _ : Fin 1 => e) z 1) := by
    rw [← SetLike.mem_coe, ← range_vvel _ h]
    exact ⟨x, rfl⟩
  have hN := (vneutral_congr (fun _ : Fin 1 => e) (k := 1) h0 fun i hi => by omega).1
  have h2 : g' (g δ) ∈ M.massOrtho (vneutralEnd (fun _ : Fin 1 => e) z' 1) := by
    refine ⟨refl_mem_velSpace _ _ (refl_mem_velSpace _ _ h1.1), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [hfr, ← hg', mInner_refl_left, hg', refl_refl e hu', hg, mInner_refl_left]
    refine h1.2 _ ⟨y, ?_, hfr z y⟩
    rw [hN]
    exact hy
  rw [← SetLike.mem_coe, ← range_vvel _ h'] at h2
  obtain ⟨x', hx'⟩ := h2
  exact ⟨x', by rw [hx', hg', refl_refl e hu']⟩

/-- The velocity after the hit `m` as the velocity of a word with one hit. -/
theorem vker_fderiv_last {z : VPoint ι ν n} (m : Fin n)
    (h : ∀ i : Fin n, (i : ℕ) < m + 1 → z.2 i ≠ 0) (ζ : VPoint ι ν n) :
    fderiv ℝ (fun z : VPoint ι ν n => vvel es z (m + 1)) z ζ =
      fderiv ℝ (fun z : VPoint ι ν 1 => vvel (fun _ : Fin 1 => es m) z 1)
        (vvel es z m, fun _ => z.2 m)
        (fderiv ℝ (fun z : VPoint ι ν n => vvel es z m) z ζ, fun _ => ζ.2 m) := by
  have h1 : (fun z : VPoint ι ν n => vvel es z (m + 1)) =
      (fun z : VPoint ι ν 1 => vvel (fun _ : Fin 1 => es m) z 1) ∘
        fun z : VPoint ι ν n => ((vvel es z m, fun _ => z.2 m) : VPoint ι ν 1) := by
    funext z
    rw [Function.comp_apply, vker_one_vvel, vvel, vker_frame_succ es z.2 m.2]
    rfl
  have h2 := ((contDiffAt_vvel (N := 1) es fun i hi =>
    h i (Nat.lt_succ_of_lt hi)).differentiableAt one_ne_zero).hasFDerivAt
  set P : VPoint ι ν n →L[ℝ] (Fin 1 → EuclideanSpace ℝ (Fin ν)) := ContinuousLinearMap.pi fun _ =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => EuclideanSpace ℝ (Fin ν)) m).comp
      (ContinuousLinearMap.snd ℝ (Conf ι ν) (Fin n → EuclideanSpace ℝ (Fin ν))) with hP
  have h3 : HasFDerivAt (fun z : VPoint ι ν n => (fun _ : Fin 1 => z.2 m)) P z := P.hasFDerivAt
  have h4 := (vker_one_diff (es m) (z := (vvel es z m, fun _ => z.2 m))
    (h m (Nat.lt_succ_self _))).hasFDerivAt
  have h5 := HasFDerivAt.comp z h4 (h2.prodMk h3)
  rw [h1, h5.fderiv]
  rfl

theorem vker_rank_le {z z' : VPoint ι ν n} (m : Fin n) (h : VGood es z (m + 1))
    (h' : VGood es z' (m + 1))
    (hd : ∀ᶠ z₁ in 𝓝 z, finrank ℝ (vneutral es z₁ (m + 1)) = finrank ℝ (vneutral es z (m + 1)))
    (hd' : ∀ᶠ z₁ in 𝓝 z', finrank ℝ (vneutral es z₁ (m + 1)) =
      finrank ℝ (vneutral es z' (m + 1)))
    (h0 : z.1 = z'.1) (hs : ∀ i : Fin n, i ≠ m → z.2 i = z'.2 i) :
    finrank ℝ (LinearMap.range
      (fderiv ℝ (fun z : VPoint ι ν n => vpair es z (m + 1)) z).toLinearMap) ≤
      finrank ℝ (LinearMap.range
        (fderiv ℝ (fun z : VPoint ι ν n => vpair es z (m + 1)) z').toLinearMap) := by
  have hne : ∀ i : Fin n, (i : ℕ) < m + 1 → z.2 i ≠ 0 := fun i hi => (h i hi).1
  have hne' : ∀ i : Fin n, (i : ℕ) < m + 1 → z'.2 i ≠ 0 := fun i hi => (h' i hi).1
  have hlt : ∀ i : Fin n, (i : ℕ) < m → z.2 i = z'.2 i := fun i hi =>
    hs i fun h1 => by rw [h1] at hi; exact lt_irrefl _ hi
  have hV : vvel es z m = vvel es z' m := vker_vvel_congr es h0 hlt
  have hu := vker_norm_unit (hne m (Nat.lt_succ_self _))
  have hu' := vker_norm_unit (hne' m (Nat.lt_succ_self _))
  set V := vvel es z m with hVdef
  set L := fderiv ℝ (fun z : VPoint ι ν 1 => vvel (fun _ : Fin 1 => es m) z 1)
    (V, fun _ => z.2 m) with hL
  set L' := fderiv ℝ (fun z : VPoint ι ν 1 => vvel (fun _ : Fin 1 => es m) z 1)
    (V, fun _ => z'.2 m) with hL'
  set g := (es m).refl (‖z.2 m‖⁻¹ • z.2 m) with hg
  set g' := (es m).refl (‖z'.2 m‖⁻¹ • z'.2 m) with hg'
  have hgood1 : VGood (fun _ : Fin 1 => es m) ((V, fun _ => z.2 m) : VPoint ι ν 1) 1 := by
    intro i _
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h m (Nat.lt_succ_self _)
  have hgood1' : VGood (fun _ : Fin 1 => es m) ((V, fun _ => z'.2 m) : VPoint ι ν 1) 1 := by
    intro i _
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [hV]
    exact h' m (Nat.lt_succ_self _)
  -- the change of the variation of the last direction
  set J : EuclideanSpace ℝ (Fin ν) →ₗ[ℝ] VPoint ι ν 1 :=
    LinearMap.inr ℝ (Conf ι ν) (Fin 1 → EuclideanSpace ℝ (Fin ν)) ∘ₗ
      LinearMap.pi fun _ => LinearMap.id with hJ
  obtain ⟨φ, hφ⟩ := vker_exists_lift (g ∘ₗ L.toLinearMap ∘ₗ J) (g' ∘ₗ L'.toLinearMap ∘ₗ J) (by
    rintro _ ⟨x, rfl⟩
    obtain ⟨x', hx'⟩ := vker_one_range (es m) hgood1 hgood1' rfl fun _ => x
    refine ⟨x' 0, ?_⟩
    have h1 : (fun _ : Fin 1 => x' 0) = x' := funext fun i => by rw [Subsingleton.elim i 0]
    change g' (L' (0, fun _ => x' 0)) = g (L (0, fun _ => x))
    rw [h1]
    exact hx')
  have hφ' : ∀ x, g' (L' (0, fun _ => φ x)) = g (L (0, fun _ => x)) := hφ
  set T := vkerChange (ι := ι) m φ with hT
  obtain ⟨hN, hW⟩ := vneutral_congr es (z := z) (z' := z') (k := m + 1) h0 fun i hi =>
    hlt i (by omega)
  have key : ∀ ζ : VPoint ι ν n,
      fderiv ℝ (fun z : VPoint ι ν n => vpair es z (m + 1)) z ζ = 0 ↔
        fderiv ℝ (fun z : VPoint ι ν n => vpair es z (m + 1)) z' (T ζ) = 0 := by
    intro ζ
    have hη := vkerEta_spec es hne ζ
    set η := vkerEta es z ζ with hηdef
    have hm : fderiv ℝ (fun z : VPoint ι ν n => vvel es z m) z ζ =
        fderiv ℝ (fun z : VPoint ι ν n => vvel es z m) z' (T ζ) :=
      vker_fderiv_vvel_congr es (fun i hi => hne i (Nat.lt_succ_of_lt hi)) h0 hlt rfl fun i hi =>
        (vkerChange_ne (fun h1 => by rw [h1] at hi; exact lt_irrefl _ hi) φ ζ).symm
    have hη' : ∀ i : Fin n, (i : ℕ) < m + 1 →
        fderiv ℝ (fun z : VPoint ι ν n => vvel es z (i + 1)) z' (T ζ) =
          vframe es z'.2 (i + 1) ((T ζ).1 + ∑ r ∈ Finset.Iic i, η r) := by
      intro i hi
      change _ = vframe es z'.2 (i + 1) (ζ.1 + ∑ r ∈ Finset.Iic i, η r)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | hi'
      · have h2 : ∀ r : Fin n, (r : ℕ) < i + 1 → r ≠ m := fun r hr h1 => by
          rw [h1] at hr; omega
        rw [← vker_frame_congr es fun r hr => hs r (h2 r hr), ← hη i hi]
        exact (vker_fderiv_vvel_congr es (ζ := ζ) (ζ' := T ζ) (fun r hr => hne r (by omega)) h0
          (fun r hr => hs r (h2 r hr)) rfl fun r hr => (vkerChange_ne (h2 r hr) φ ζ).symm).symm
      · obtain rfl : i = m := Fin.ext hi'
        have h1 := hη i hi
        rw [vker_fderiv_last es i hne, vker_one_split (es i) (hne i hi)] at h1
        rw [vker_fderiv_last es i hne', vker_one_split (es i) (hne' i hi), ← hm, ← hV,
          vkerChange_same, vker_frame_succ es z'.2 i.2, ← vker_frame_congr es hlt]
        rw [vker_frame_succ es z.2 i.2] at h1
        set X := vframe es z.2 i (ζ.1 + ∑ r ∈ Finset.Iic i, η r) with hX
        set W := fderiv ℝ (fun z : VPoint ι ν n => vvel es z i) z ζ with hWdef
        have h2 : g W + L (0, fun _ => ζ.2 i) = g X := h1
        have h3 : X = W + g (L (0, fun _ => ζ.2 i)) := by
          have h4 := congrArg g h2
          rw [map_add, hg, refl_refl _ hu, refl_refl _ hu] at h4
          exact h4.symm
        change g' W + L' (0, fun _ => φ (ζ.2 i)) = g' X
        rw [h3, ← hφ', map_add, hg', refl_refl _ hu']
    rw [fderiv_vpair_eq_zero_iff es h hd ζ η hη, fderiv_vpair_eq_zero_iff es h' hd' (T ζ) η hη',
      hN]
    refine and_congr Iff.rfl (forall₂_congr fun y _ => forall_congr' fun c => ?_)
    refine imp_congr (forall₂_congr fun i hi => ?_) (forall₂_congr fun i hi => ?_)
    · have h1 : ∀ r : Fin n, (r : ℕ) < i → z.2 r = z'.2 r := fun r hr => hlt r (by omega)
      rw [vker_frame_congr es h1, vker_vvel_congr es h0 h1]
    · rw [hW i hi]
  have hker : LinearMap.ker
      (fderiv ℝ (fun z : VPoint ι ν n => vpair es z (m + 1)) z).toLinearMap =
      LinearMap.ker ((fderiv ℝ (fun z : VPoint ι ν n => vpair es z (m + 1)) z').toLinearMap ∘ₗ
        T) := by
    ext ζ
    exact key ζ
  have h1 := LinearMap.finrank_range_add_finrank_ker
    (fderiv ℝ (fun z : VPoint ι ν n => vpair es z (m + 1)) z).toLinearMap
  have h2 := LinearMap.finrank_range_add_finrank_ker
    ((fderiv ℝ (fun z : VPoint ι ν n => vpair es z (m + 1)) z').toLinearMap ∘ₗ T)
  have h3 := Submodule.finrank_mono (LinearMap.range_comp_le_range T
    (fderiv ℝ (fun z : VPoint ι ν n => vpair es z (m + 1)) z').toLinearMap)
  rw [hker] at h1
  omega

/-- The rank of the derivative of `(V_k, N_k)` does not depend on the last direction. -/
theorem finrank_range_vpair_congr {z z' : VPoint ι ν n} {k : ℕ} (h : VGood es z k)
    (h' : VGood es z' k)
    (hd : ∀ᶠ z₁ in 𝓝 z, finrank ℝ (vneutral es z₁ k) = finrank ℝ (vneutral es z k))
    (hd' : ∀ᶠ z₁ in 𝓝 z', finrank ℝ (vneutral es z₁ k) = finrank ℝ (vneutral es z' k))
    (h0 : z.1 = z'.1) (hs : ∀ i : Fin n, (i : ℕ) + 1 ≠ k → z.2 i = z'.2 i) :
    finrank ℝ (LinearMap.range (fderiv ℝ (fun z : VPoint ι ν n => vpair es z k) z).toLinearMap) =
      finrank ℝ (LinearMap.range
        (fderiv ℝ (fun z : VPoint ι ν n => vpair es z k) z').toLinearMap) := by
  by_cases hk : ∃ m : Fin n, (m : ℕ) + 1 = k
  · obtain ⟨m, rfl⟩ := hk
    have hs' : ∀ i : Fin n, i ≠ m → z.2 i = z'.2 i := fun i hi =>
      hs i fun h1 => hi (Fin.ext (Nat.succ_injective h1))
    exact le_antisymm (vker_rank_le es m h h' hd hd' h0 hs')
      (vker_rank_le es m h' h hd' hd h0.symm fun i hi => (hs' i hi).symm)
  · have h1 : z = z' := Prod.ext h0 (funext fun i => hs i fun h2 => hk ⟨i, h2⟩)
    rw [h1]

end LastDirection





end Model

end HardBallsBox
