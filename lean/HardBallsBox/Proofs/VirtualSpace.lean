-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Virtual
public import HardBallsBox.Proofs.Neutral
public import HardBallsBox.Proofs.Mass

/-!
# The calculus of the virtual space

The frames of a virtual point are isometries of the mass metric. The velocities are analytic in the
virtual point, the variations of the last velocity at fixed initial velocity fill the orthogonal
complement of the neutral space, and the rank of the endpoint map follows. The neutral space
measured after the last hit obeys a recursion in the number of hits, so that later hits only see
the velocity and the neutral space at the present hit.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open Set Filter Topology Module
open scoped BigOperators

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν} {n : ℕ}

section Virtual

/-! ### One reflection with a direction of arbitrary length -/

theorem vs_norm_unit {ω : EuclideanSpace ℝ (Fin ν)} (hω : ω ≠ 0) : ‖‖ω‖⁻¹ • ω‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hω)]

/-- The reflection as a rational function of the direction. -/
theorem vs_refl_formula (e : M.Symbol) (ω : EuclideanSpace ℝ (Fin ν)) (V : Conf ι ν) :
    e.refl (‖ω‖⁻¹ • ω) V = V - (2 * inner ℝ ω (e.relVel V) / ‖ω‖ ^ 2) • e.lift ω := by
  rw [refl_apply, map_smul, real_inner_smul_left, smul_smul]
  congr 2
  rw [div_eq_mul_inv, ← inv_pow]
  ring

/-- The derivative of `ω ↦ ρ_ω u` in the direction `w`. -/
noncomputable def vsVar (ω u w : EuclideanSpace ℝ (Fin ν)) : EuclideanSpace ℝ (Fin ν) :=
  -((2 * inner ℝ w u / ‖ω‖ ^ 2 - 4 * inner ℝ ω u * inner ℝ ω w / (‖ω‖ ^ 2) ^ 2) • ω +
    (2 * inner ℝ ω u / ‖ω‖ ^ 2) • w)

theorem vs_inner_rho (ω u z : EuclideanSpace ℝ (Fin ν)) :
    inner ℝ (rho (‖ω‖⁻¹ • ω) u) z =
      inner ℝ u z - 2 * inner ℝ ω u * inner ℝ ω z / ‖ω‖ ^ 2 := by
  change inner ℝ (u - (2 * inner ℝ (‖ω‖⁻¹ • ω) u) • (‖ω‖⁻¹ • ω)) z = _
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    div_eq_mul_inv, ← inv_pow]
  ring

/-- The variations of `ρ_ω u` are the vectors orthogonal to `ρ_ω u`. -/
theorem vs_range_vsVar {ω u : EuclideanSpace ℝ (Fin ν)} (hω : ω ≠ 0) (hu : inner ℝ ω u ≠ 0)
    (z : EuclideanSpace ℝ (Fin ν)) :
    (∃ w, vsVar ω u w = z) ↔ inner ℝ (rho (‖ω‖⁻¹ • ω) u) z = 0 := by
  have hs : ‖ω‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hω)
  constructor
  · rintro ⟨w, rfl⟩
    rw [vs_inner_rho, vsVar]
    simp only [inner_neg_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm ω u, real_inner_comm w u]
    field_simp
    ring
  · intro h
    rw [vs_inner_rho, real_inner_comm z u] at h
    refine ⟨(-(‖ω‖ ^ 2 / (2 * inner ℝ ω u))) • z, ?_⟩
    have h1 : inner ℝ z u = 2 * inner ℝ ω u * inner ℝ ω z / ‖ω‖ ^ 2 := by linarith
    rw [vsVar, real_inner_smul_left, real_inner_smul_right, h1, smul_smul]
    have h2 : 2 * (-(‖ω‖ ^ 2 / (2 * inner ℝ ω u)) *
        (2 * inner ℝ ω u * inner ℝ ω z / ‖ω‖ ^ 2)) / ‖ω‖ ^ 2 -
        4 * inner ℝ ω u * (-(‖ω‖ ^ 2 / (2 * inner ℝ ω u)) * inner ℝ ω z) / (‖ω‖ ^ 2) ^ 2 = 0 := by
      field_simp
      ring
    have h3 : 2 * inner ℝ ω u / ‖ω‖ ^ 2 * -(‖ω‖ ^ 2 / (2 * inner ℝ ω u)) = -1 := by
      field_simp
    rw [h2, h3]
    simp

variable (es : Fin n → M.Symbol)

/-! ### Frames -/

theorem vs_vframe_succ (ω : Fin n → EuclideanSpace ℝ (Fin ν)) {k : ℕ} (h : k < n) (w : Conf ι ν) :
    vframe es ω (k + 1) w =
      (es ⟨k, h⟩).refl (‖ω ⟨k, h⟩‖⁻¹ • ω ⟨k, h⟩) (vframe es ω k w) := by
  rw [vframe, dite_eq_left h]; rfl

theorem vs_vframe_succ_ge (ω : Fin n → EuclideanSpace ℝ (Fin ν)) {k : ℕ} (h : ¬ k < n) :
    vframe es ω (k + 1) = vframe es ω k := by
  rw [vframe, dite_eq_right h]

theorem vs_vframeInv_succ (ω : Fin n → EuclideanSpace ℝ (Fin ν)) {k : ℕ} (h : k < n)
    (w : Conf ι ν) : vframeInv es ω (k + 1) w =
      vframeInv es ω k ((es ⟨k, h⟩).refl (‖ω ⟨k, h⟩‖⁻¹ • ω ⟨k, h⟩) w) := by
  rw [vframeInv, dite_eq_left h]; rfl

theorem vs_vframeInv_succ_ge (ω : Fin n → EuclideanSpace ℝ (Fin ν)) {k : ℕ} (h : ¬ k < n) :
    vframeInv es ω (k + 1) = vframeInv es ω k := by
  rw [vframeInv, dite_eq_right h]

/-- The frames are isometries of the mass metric, preserve `𝒵`, and `vframeInv` is the inverse. -/
theorem vframe_props {ω : Fin n → EuclideanSpace ℝ (Fin ν)} {k : ℕ}
    (h : ∀ i : Fin n, (i : ℕ) < k → ω i ≠ 0) :
    (∀ u w, M.massInner (vframe es ω k u) (vframe es ω k w) = M.massInner u w) ∧
    (∀ w, vframeInv es ω k (vframe es ω k w) = w) ∧ (∀ w, vframe es ω k (vframeInv es ω k w) = w) ∧
    ∀ w, vframe es ω k w ∈ M.velSpace ↔ w ∈ M.velSpace := by
  induction k with
  | zero => exact ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih fun i hi => h i (hi.trans (Nat.lt_succ_self k))
    by_cases hk : k < n
    · have hu := vs_norm_unit (h ⟨k, hk⟩ (Nat.lt_succ_self k))
      have hrr := refl_refl (es ⟨k, hk⟩) hu
      refine ⟨fun u w => ?_, fun w => ?_, fun w => ?_, fun w => ?_⟩
      · rw [vs_vframe_succ es ω hk, vs_vframe_succ es ω hk, mInner_refl_left, hrr, h1]
      · rw [vs_vframe_succ es ω hk, vs_vframeInv_succ es ω hk, hrr, h2]
      · rw [vs_vframe_succ es ω hk, vs_vframeInv_succ es ω hk, h3, hrr]
      · rw [vs_vframe_succ es ω hk, ← h4 w]
        refine ⟨fun hw => ?_, fun hw => refl_mem_velSpace _ _ hw⟩
        have := refl_mem_velSpace (es ⟨k, hk⟩) (‖ω ⟨k, hk⟩‖⁻¹ • ω ⟨k, hk⟩) hw
        rwa [hrr] at this
    · rw [vs_vframe_succ_ge es ω hk, vs_vframeInv_succ_ge es ω hk]
      exact ⟨h1, h2, h3, h4⟩

theorem vs_vframe_injective {ω : Fin n → EuclideanSpace ℝ (Fin ν)} {k : ℕ}
    (h : ∀ i : Fin n, (i : ℕ) < k → ω i ≠ 0) : Function.Injective (vframe es ω k) :=
  Function.LeftInverse.injective (vframe_props es h).2.1

/-- The frame after `k` hits depends only on the first `k` directions. -/
theorem vs_vframe_congr {ω ω' : Fin n → EuclideanSpace ℝ (Fin ν)} {k : ℕ}
    (h : ∀ i : Fin n, (i : ℕ) < k → ω i = ω' i) : vframe es ω k = vframe es ω' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih' := ih fun i hi => h i (hi.trans (Nat.lt_succ_self k))
    by_cases hk : k < n
    · refine LinearMap.ext fun w => ?_
      rw [vs_vframe_succ es ω hk, vs_vframe_succ es ω' hk, ih', h ⟨k, hk⟩ (Nat.lt_succ_self k)]
    · rw [vs_vframe_succ_ge es ω hk, vs_vframe_succ_ge es ω' hk, ih']

/-! ### Velocities -/

theorem vs_vvel_succ (z : VPoint ι ν n) {k : ℕ} (h : k < n) :
    vvel es z (k + 1) = (es ⟨k, h⟩).refl (‖z.2 ⟨k, h⟩‖⁻¹ • z.2 ⟨k, h⟩) (vvel es z k) :=
  vs_vframe_succ es z.2 h z.1

theorem vs_vvel_succ_ge (z : VPoint ι ν n) {k : ℕ} (h : ¬ k < n) :
    vvel es z (k + 1) = vvel es z k := by
  rw [vvel, vs_vframe_succ_ge es z.2 h, vvel]

/-- The velocities depend analytically on the virtual point. -/
theorem contDiffAt_vvel {N : WithTop ℕ∞} {z : VPoint ι ν n} {k : ℕ}
    (h : ∀ i : Fin n, (i : ℕ) < k → z.2 i ≠ 0) :
    ContDiffAt ℝ N (fun z : VPoint ι ν n => vvel es z k) z := by
  induction k with
  | zero => exact contDiffAt_fst
  | succ k ih =>
    have ih' := ih fun i hi => h i (hi.trans (Nat.lt_succ_self k))
    by_cases hk : k < n
    · have h0 := h ⟨k, hk⟩ (Nat.lt_succ_self k)
      have h1 : (fun z : VPoint ι ν n => vvel es z (k + 1)) = fun z => vvel es z k -
          (2 * inner ℝ (z.2 ⟨k, hk⟩) ((es ⟨k, hk⟩).relVel.toContinuousLinearMap (vvel es z k)) /
            ‖z.2 ⟨k, hk⟩‖ ^ 2) • (es ⟨k, hk⟩).lift.toContinuousLinearMap (z.2 ⟨k, hk⟩) := by
        funext z
        rw [vs_vvel_succ es z hk, vs_refl_formula]; rfl
      have h2 : ContDiffAt ℝ N (fun z : VPoint ι ν n => z.2 ⟨k, hk⟩) z :=
        contDiffAt_pi.1 (contDiffAt_snd : ContDiffAt ℝ N
          (Prod.snd : VPoint ι ν n → (Fin n → EuclideanSpace ℝ (Fin ν))) z) ⟨k, hk⟩
      rw [h1]
      have h3 : ContDiffAt ℝ N (fun z : VPoint ι ν n =>
          (es ⟨k, hk⟩).relVel.toContinuousLinearMap (vvel es z k)) z :=
        (ContinuousLinearMap.contDiff _).contDiffAt.comp z ih'
      have h4 : ContDiffAt ℝ N (fun z : VPoint ι ν n =>
          (es ⟨k, hk⟩).lift.toContinuousLinearMap (z.2 ⟨k, hk⟩)) z :=
        (ContinuousLinearMap.contDiff _).contDiffAt.comp z h2
      exact ih'.sub (((contDiffAt_const.mul (h2.inner ℝ h3)).div (h2.norm_sq ℝ)
        (pow_ne_zero _ (norm_ne_zero_iff.2 h0))).smul h4)
    · rw [show (fun z : VPoint ι ν n => vvel es z (k + 1)) = fun z => vvel es z k from
        funext fun z => vs_vvel_succ_ge es z hk]
      exact ih'

theorem vs_differentiableAt_vvel {z : VPoint ι ν n} {k : ℕ}
    (h : ∀ i : Fin n, (i : ℕ) < k → z.2 i ≠ 0) :
    DifferentiableAt ℝ (fun z : VPoint ι ν n => vvel es z k) z :=
  (contDiffAt_vvel es (N := 1) h).differentiableAt one_ne_zero

/-- Variations of the later directions do not change the velocity. -/
theorem vs_fderiv_vvel_later {z : VPoint ι ν n} {k : ℕ}
    (h : ∀ i : Fin n, (i : ℕ) < k → z.2 i ≠ 0) {ω' : Fin n → EuclideanSpace ℝ (Fin ν)}
    (h' : ∀ i : Fin n, (i : ℕ) < k → ω' i = 0) :
    fderiv ℝ (fun z : VPoint ι ν n => vvel es z k) z (0, ω') = 0 := by
  rw [← (vs_differentiableAt_vvel es h).lineDeriv_eq_fderiv, lineDeriv]
  have h1 : (fun t : ℝ => vvel es (z + t • ((0, ω') : VPoint ι ν n)) k) = fun _ => vvel es z k := by
    funext t
    have h2 : (z + t • ((0, ω') : VPoint ι ν n)).1 = z.1 := by simp
    rw [vvel, vvel, h2, vs_vframe_congr es (ω' := z.2) fun i hi => by simp [h' i hi]]
  rw [h1, deriv_const]

/-- The variation of the velocity at one hit. -/
theorem vs_fderiv_vvel_succ {z : VPoint ι ν n} {k : ℕ} (hk : k < n)
    (h : ∀ i : Fin n, (i : ℕ) < k + 1 → z.2 i ≠ 0) (ζ : VPoint ι ν n) :
    fderiv ℝ (fun z : VPoint ι ν n => vvel es z (k + 1)) z ζ =
      (es ⟨k, hk⟩).refl (‖z.2 ⟨k, hk⟩‖⁻¹ • z.2 ⟨k, hk⟩)
        (fderiv ℝ (fun z : VPoint ι ν n => vvel es z k) z ζ) +
      (es ⟨k, hk⟩).lift (vsVar (z.2 ⟨k, hk⟩) ((es ⟨k, hk⟩).relVel (vvel es z k)) (ζ.2 ⟨k, hk⟩)) := by
  have hd := vs_differentiableAt_vvel es fun i hi => h i (hi.trans (Nat.lt_succ_self k))
  have h0 := h ⟨k, hk⟩ (Nat.lt_succ_self k)
  rw [← (vs_differentiableAt_vvel es h).lineDeriv_eq_fderiv]
  have hV : HasDerivAt (fun t : ℝ => vvel es (z + t • ζ) k)
      (fderiv ℝ (fun z : VPoint ι ν n => vvel es z k) z ζ) 0 :=
    hd.hasFDerivAt.hasLineDerivAt ζ
  generalize fderiv ℝ (fun z : VPoint ι ν n => vvel es z k) z ζ = V' at hV ⊢
  have hω : HasDerivAt (fun t : ℝ => z.2 ⟨k, hk⟩ + t • ζ.2 ⟨k, hk⟩) (ζ.2 ⟨k, hk⟩) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ζ.2 ⟨k, hk⟩)).const_add (z.2 ⟨k, hk⟩)
  have hR : HasDerivAt (fun t : ℝ => (es ⟨k, hk⟩).relVel (vvel es (z + t • ζ) k))
      ((es ⟨k, hk⟩).relVel V') 0 :=
    (es ⟨k, hk⟩).relVel.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hV
  have hL : HasDerivAt (fun t : ℝ => (es ⟨k, hk⟩).lift (z.2 ⟨k, hk⟩ + t • ζ.2 ⟨k, hk⟩))
      ((es ⟨k, hk⟩).lift (ζ.2 ⟨k, hk⟩)) 0 :=
    (es ⟨k, hk⟩).lift.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hω
  have hs : ‖z.2 ⟨k, hk⟩‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 h0)
  have hs' : ‖z.2 ⟨k, hk⟩ + (0 : ℝ) • ζ.2 ⟨k, hk⟩‖ ^ 2 ≠ 0 := by simpa using hs
  have key := hV.sub ((((hω.inner ℝ hR).const_mul 2).div hω.norm_sq hs').smul hL)
  have h1 : (fun t : ℝ => vvel es (z + t • ζ) (k + 1)) = fun t => vvel es (z + t • ζ) k -
      (2 * inner ℝ (z.2 ⟨k, hk⟩ + t • ζ.2 ⟨k, hk⟩) ((es ⟨k, hk⟩).relVel (vvel es (z + t • ζ) k)) /
        ‖z.2 ⟨k, hk⟩ + t • ζ.2 ⟨k, hk⟩‖ ^ 2) •
          (es ⟨k, hk⟩).lift (z.2 ⟨k, hk⟩ + t • ζ.2 ⟨k, hk⟩) := by
    funext t
    rw [vs_vvel_succ es _ hk, vs_refl_formula]; rfl
  rw [lineDeriv, h1]
  refine key.deriv.trans ?_
  simp only [zero_smul, add_zero, Pi.div_apply]
  rw [vs_refl_formula, vsVar, map_neg, map_add, map_smul, map_smul]
  generalize (es ⟨k, hk⟩).lift (z.2 ⟨k, hk⟩) = l₁
  generalize (es ⟨k, hk⟩).lift (ζ.2 ⟨k, hk⟩) = l₂
  generalize inner ℝ (z.2 ⟨k, hk⟩) ((es ⟨k, hk⟩).relVel (vvel es z k)) = a₁
  generalize inner ℝ (z.2 ⟨k, hk⟩) ((es ⟨k, hk⟩).relVel V') = a₂
  generalize inner ℝ (ζ.2 ⟨k, hk⟩) ((es ⟨k, hk⟩).relVel (vvel es z k)) = a₃
  generalize inner ℝ (z.2 ⟨k, hk⟩) (ζ.2 ⟨k, hk⟩) = a₄
  generalize ‖z.2 ⟨k, hk⟩‖ ^ 2 = s at hs
  have h2 : (2 * (a₂ + a₃) * s - 2 * a₁ * (2 * a₄)) / s ^ 2 =
      2 * a₂ / s + (2 * a₃ / s - 4 * a₁ * a₄ / s ^ 2) := by
    field_simp
    ring
  rw [h2]
  module

/-! ### Neutral spaces -/

theorem vs_mem_vneutral {z : VPoint ι ν n} {k : ℕ} {w : Conf ι ν} :
    w ∈ vneutral es z k ↔ w ∈ M.velSpace ∧ ∀ i : Fin n, (i : ℕ) < k →
      (es i).relVel (vframe es z.2 i w) ∈ Submodule.span ℝ {(es i).relVel (vvel es z i)} := by
  simp only [vneutral, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap,
    LinearMap.comp_apply]

theorem vs_vneutral_succ_ge (z : VPoint ι ν n) {k : ℕ} (h : ¬ k < n) :
    vneutral es z (k + 1) = vneutral es z k := by
  ext w
  rw [vs_mem_vneutral, vs_mem_vneutral]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  have := i.2
  rw [show ((i : ℕ) < k + 1 ↔ (i : ℕ) < k) by omega]

theorem vs_mem_vneutral_succ {z : VPoint ι ν n} {k : ℕ} (h : k < n) {w : Conf ι ν} :
    w ∈ vneutral es z (k + 1) ↔ w ∈ vneutral es z k ∧ (es ⟨k, h⟩).relVel (vframe es z.2 k w) ∈
      Submodule.span ℝ {(es ⟨k, h⟩).relVel (vvel es z k)} := by
  rw [vs_mem_vneutral, vs_mem_vneutral, and_assoc]
  refine and_congr_right fun _ => ⟨fun H => ⟨fun i hi => H i (hi.trans (Nat.lt_succ_self k)),
    H ⟨k, h⟩ (Nat.lt_succ_self k)⟩, fun H i hi => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
  · exact H.1 i hi
  · obtain rfl : i = ⟨k, h⟩ := Fin.ext hi
    exact H.2

/-- The recursion for the neutral space measured after the last hit. -/
theorem vs_vneutralEnd_succ (z : VPoint ι ν n) {k : ℕ} (h : k < n) :
    vneutralEnd es z (k + 1) = (vneutralEnd es z k ⊓
      (Submodule.span ℝ {(es ⟨k, h⟩).relVel (vvel es z k)}).comap (es ⟨k, h⟩).relVel).map
        ((es ⟨k, h⟩).refl (‖z.2 ⟨k, h⟩‖⁻¹ • z.2 ⟨k, h⟩)) := by
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨h1, h2⟩ := (vs_mem_vneutral_succ es h).1 hw
    exact ⟨_, ⟨⟨w, h1, rfl⟩, h2⟩, (vs_vframe_succ es z.2 h w).symm⟩
  · rintro ⟨_, ⟨⟨w, h1, rfl⟩, h2⟩, rfl⟩
    exact ⟨w, (vs_mem_vneutral_succ es h).2 ⟨h1, h2⟩, vs_vframe_succ es z.2 h w⟩

theorem vs_vneutralEnd_succ_ge (z : VPoint ι ν n) {k : ℕ} (h : ¬ k < n) :
    vneutralEnd es z (k + 1) = vneutralEnd es z k := by
  rw [vneutralEnd, vs_vframe_succ_ge es z.2 h, vs_vneutral_succ_ge es z h, vneutralEnd]

theorem vs_vneutralEnd_le {z : VPoint ι ν n} {k : ℕ}
    (h : ∀ i : Fin n, (i : ℕ) < k → z.2 i ≠ 0) : vneutralEnd es z k ≤ M.velSpace := by
  rintro _ ⟨w, hw, rfl⟩
  exact ((vframe_props es h).2.2.2 w).2 ((vs_mem_vneutral es).1 hw).1

/-- The orthogonal complement of the neutral space after one more hit. -/
theorem vs_mem_massOrtho_step (e : M.Symbol) {ω : EuclideanSpace ℝ (Fin ν)} (hω : ‖ω‖ = 1)
    {B : Submodule ℝ (Conf ι ν)} (hB : B ≤ M.velSpace) (V δ : Conf ι ν) :
    δ ∈ M.massOrtho ((B ⊓ (Submodule.span ℝ {e.relVel V}).comap e.relVel).map (e.refl ω)) ↔
      ∃ b ∈ M.massOrtho B, ∃ x, inner ℝ (rho ω (e.relVel V)) x = 0 ∧
        e.refl ω b + e.lift x = δ := by
  constructor
  · intro hδ
    let P : Submodule ℝ (Conf ι ν) := (M.massOrtho B).map (e.refl ω) ⊔
      (LinearMap.ker (innerₛₗ ℝ (rho ω (e.relVel V)))).map e.lift
    have hP : P ≤ M.velSpace := by
      refine sup_le ?_ ?_
      · rintro _ ⟨b, hb, rfl⟩
        exact refl_mem_velSpace e ω hb.1
      · rintro _ ⟨x, -, rfl⟩
        exact normalSpace_le e (lift_mem e x)
    have h1 : δ ∈ P := by
      rw [← massOrtho_massOrtho hP]
      refine ⟨hδ.1, fun y hy => hδ.2 y ⟨e.refl ω y, ⟨?_, ?_⟩, refl_refl e hω y⟩⟩
      · rw [SetLike.mem_coe, ← massOrtho_massOrtho hB]
        refine ⟨refl_mem_velSpace e ω hy.1, fun b hb => ?_⟩
        rw [mInner_refl_left]
        exact hy.2 _ (Submodule.mem_sup_left ⟨b, hb, rfl⟩)
      · have h2 : e.relVel y ∈ Submodule.span ℝ {rho ω (e.relVel V)} := by
          rw [mem_span_singleton_iff_inner]
          intro x hx
          have h3 := hy.2 _ (Submodule.mem_sup_right ⟨x, hx, rfl⟩)
          rw [mInner_lift] at h3
          exact (mul_eq_zero.1 h3).resolve_left (redMass_pos' e).ne'
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h2
        change e.relVel (e.refl ω y) ∈ Submodule.span ℝ {e.relVel V}
        rw [relVel_refl, ← hc, map_smul, rho_rho hω]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    obtain ⟨_, ⟨b, hb, rfl⟩, _, ⟨x, hx, rfl⟩, h2⟩ := Submodule.mem_sup.1 h1
    exact ⟨b, hb, x, hx, h2⟩
  · rintro ⟨b, hb, x, hx, rfl⟩
    refine ⟨M.velSpace.add_mem (refl_mem_velSpace e ω hb.1) (normalSpace_le e (lift_mem e x)), ?_⟩
    rintro _ ⟨w, ⟨hw, hw'⟩, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hw'
    rw [mInner_add_left, mInner_refl_left, refl_refl e hω, hb.2 w hw, mInner_comm, mInner_lift,
      relVel_refl, ← hc, map_smul, real_inner_smul_left, hx, mul_zero, mul_zero, add_zero]

/-- The variations of the last velocity at fixed initial velocity: the orthogonal complement of the
neutral space. -/
theorem range_vvel {z : VPoint ι ν n} {k : ℕ} (h : VGood es z k) :
    {δ | ∃ ω', fderiv ℝ (fun z : VPoint ι ν n => vvel es z k) z (0, ω') = δ} =
      M.massOrtho (vneutralEnd es z k) := by
  induction k with
  | zero =>
    ext δ
    have h1 : ∀ i : Fin n, (i : ℕ) < 0 → z.2 i ≠ 0 := fun i hi => absurd hi (Nat.not_lt_zero _)
    constructor
    · rintro ⟨ω', rfl⟩
      rw [vs_fderiv_vvel_later es h1 fun i hi => absurd hi (Nat.not_lt_zero _)]
      exact Submodule.zero_mem _
    · intro hδ
      have h2 : δ ∈ vneutralEnd es z 0 :=
        ⟨δ, (vs_mem_vneutral es).2 ⟨hδ.1, fun i hi => absurd hi (Nat.not_lt_zero _)⟩, rfl⟩
      refine ⟨0, ?_⟩
      rw [mInner_self_eq_zero.1 (hδ.2 δ h2)]
      exact map_zero _
  | succ k ih =>
    have h' : VGood es z k := fun i hi => h i (hi.trans (Nat.lt_succ_self k))
    have ih' := ih h'
    by_cases hk : k < n
    · obtain ⟨h0, h1⟩ := h ⟨k, hk⟩ (Nat.lt_succ_self k)
      ext δ
      rw [SetLike.mem_coe, vs_vneutralEnd_succ es z hk, vs_mem_massOrtho_step _
        (vs_norm_unit h0) (vs_vneutralEnd_le es fun i hi => (h' i hi).1)]
      constructor
      · rintro ⟨ω', rfl⟩
        refine ⟨fderiv ℝ (fun z : VPoint ι ν n => vvel es z k) z (0, ω'), ?_, _,
          (vs_range_vsVar h0 h1 _).1 ⟨ω' ⟨k, hk⟩, rfl⟩,
          (vs_fderiv_vvel_succ es hk (fun i hi => (h i hi).1) _).symm⟩
        rw [← SetLike.mem_coe, ← ih']
        exact ⟨ω', rfl⟩
      · rintro ⟨b, hb, x, hx, rfl⟩
        rw [← SetLike.mem_coe, ← ih'] at hb
        obtain ⟨ω', rfl⟩ := hb
        obtain ⟨w, rfl⟩ := (vs_range_vsVar h0 h1 _).2 hx
        refine ⟨Function.update ω' ⟨k, hk⟩ w, ?_⟩
        rw [vs_fderiv_vvel_succ es hk (fun i hi => (h i hi).1)]
        change _ + (es ⟨k, hk⟩).lift (vsVar _ _ (Function.update ω' ⟨k, hk⟩ w ⟨k, hk⟩)) = _
        rw [Function.update_self]
        congr 2
        rw [← sub_eq_zero, ← map_sub, Prod.mk_sub_mk, sub_zero]
        refine vs_fderiv_vvel_later es (fun i hi => (h' i hi).1) fun i hi => ?_
        rw [Pi.sub_apply, Function.update_of_ne (fun hc => hi.ne (congrArg Fin.val hc)), sub_self]
    · rw [vs_vneutralEnd_succ_ge es z hk, ← ih',
        show (fun z : VPoint ι ν n => vvel es z (k + 1)) = fun z => vvel es z k from
          funext fun z => vs_vvel_succ_ge es z hk]

/-! ### Dimensions -/

theorem vs_finrank_range_prod {A B C : Type*} [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B] [AddCommGroup C] [Module ℝ C]
    (L : A × B →ₗ[ℝ] C) :
    finrank ℝ (LinearMap.range ((LinearMap.fst ℝ A B).prod L)) =
      finrank ℝ A + finrank ℝ (LinearMap.range (L ∘ₗ LinearMap.inr ℝ A B)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker ((LinearMap.fst ℝ A B).prod L)
  have h2 := LinearMap.finrank_range_add_finrank_ker (L ∘ₗ LinearMap.inr ℝ A B)
  have h3 : LinearMap.ker ((LinearMap.fst ℝ A B).prod L) =
      (LinearMap.ker (L ∘ₗ LinearMap.inr ℝ A B)).map (LinearMap.inr ℝ A B) := by
    ext ⟨a, b⟩
    constructor
    · intro h
      obtain ⟨rfl, h5⟩ : a = 0 ∧ L (a, b) = 0 := Prod.mk_eq_zero.1 h
      exact ⟨b, h5, rfl⟩
    · rintro ⟨b', h4, h5⟩
      obtain ⟨rfl, rfl⟩ : 0 = a ∧ b' = b := Prod.mk.injEq .. ▸ h5
      exact Prod.mk_eq_zero.2 ⟨rfl, h4⟩
  have h4 := (Submodule.equivMapOfInjective (LinearMap.inr ℝ A B) LinearMap.inr_injective
    (LinearMap.ker (L ∘ₗ LinearMap.inr ℝ A B))).finrank_eq
  rw [h3, ← h4, finrank_prod] at h1
  omega

theorem vs_finrank_massOrtho {B : Submodule ℝ (Conf ι ν)} (hB : B ≤ M.velSpace) :
    finrank ℝ (M.massOrtho B) + finrank ℝ B = finrank ℝ M.velSpace := by
  have h1 : M.massOrtho B ⊓ B = ⊥ := by
    rw [Submodule.eq_bot_iff]
    exact fun x hx => mInner_self_eq_zero.1 (hx.1.2 x hx.2)
  have h2 : M.massOrtho B ⊔ B = M.velSpace := by
    refine le_antisymm (sup_le (fun x hx => hx.1) hB) fun u hu => ?_
    obtain ⟨b, hb, h⟩ := M.exists_decomp B u
    exact Submodule.mem_sup.2 ⟨u - b, ⟨M.velSpace.sub_mem hu (hB hb), h⟩, b, hb,
      sub_add_cancel u b⟩
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (M.massOrtho B) B
  rw [h1, h2, finrank_bot, add_zero] at h3
  exact h3.symm

theorem finrank_vneutralEnd {z : VPoint ι ν n} {k : ℕ}
    (h : ∀ i : Fin n, (i : ℕ) < k → z.2 i ≠ 0) :
    finrank ℝ (vneutralEnd es z k) = finrank ℝ (vneutral es z k) :=
  (Submodule.equivMapOfInjective _ (vs_vframe_injective es h) _).finrank_eq.symm

theorem vs_fderiv_vend {z : VPoint ι ν n} {k : ℕ} (h : ∀ i : Fin n, (i : ℕ) < k → z.2 i ≠ 0) :
    (fderiv ℝ (fun z : VPoint ι ν n => vend es z k) z).toLinearMap =
      (LinearMap.fst ℝ (Conf ι ν) (Fin n → EuclideanSpace ℝ (Fin ν))).prod
        (fderiv ℝ (fun z : VPoint ι ν n => vvel es z k) z).toLinearMap := by
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk (vs_differentiableAt_vvel es h).hasFDerivAt
  have h2 : fderiv ℝ (fun z : VPoint ι ν n => vend es z k) z = _ := h1.fderiv
  rw [h2]
  rfl

/-- The variations of the endpoint pair at fixed initial velocity. -/
theorem vs_mem_range_vend {z : VPoint ι ν n} {k : ℕ} (h : VGood es z k) (δ : Conf ι ν) :
    ((0, δ) : Conf ι ν × Conf ι ν) ∈
        LinearMap.range (fderiv ℝ (fun z : VPoint ι ν n => vend es z k) z).toLinearMap ↔
      δ ∈ M.massOrtho (vneutralEnd es z k) := by
  rw [← SetLike.mem_coe (p := M.massOrtho _), ← range_vvel es h,
    vs_fderiv_vend es fun i hi => (h i hi).1]
  constructor
  · rintro ⟨⟨a, ω'⟩, h1⟩
    obtain ⟨rfl, h2⟩ := Prod.mk.injEq .. ▸ h1
    exact ⟨ω', h2⟩
  · rintro ⟨ω', h1⟩
    exact ⟨(0, ω'), Prod.ext rfl h1⟩

/-- The rank of the endpoint map. -/
theorem finrank_range_vend {z : VPoint ι ν n} {k : ℕ} (h : VGood es z k) :
    finrank ℝ (LinearMap.range (fderiv ℝ (fun z : VPoint ι ν n => vend es z k) z).toLinearMap) +
      finrank ℝ (vneutral es z k) = finrank ℝ (Conf ι ν) + finrank ℝ M.velSpace := by
  have hg : ∀ i : Fin n, (i : ℕ) < k → z.2 i ≠ 0 := fun i hi => (h i hi).1
  have h1 : LinearMap.range ((fderiv ℝ (fun z : VPoint ι ν n => vvel es z k) z).toLinearMap ∘ₗ
      LinearMap.inr ℝ (Conf ι ν) (Fin n → EuclideanSpace ℝ (Fin ν))) =
        M.massOrtho (vneutralEnd es z k) :=
    SetLike.coe_injective (range_vvel es h)
  rw [vs_fderiv_vend es hg, vs_finrank_range_prod, h1, ← finrank_vneutralEnd es hg, add_assoc,
    vs_finrank_massOrtho (vs_vneutralEnd_le es hg)]

/-- The space `N_k` is determined by the range of the derivative of the endpoint map. -/
theorem vneutralEnd_eq_of_range {z z' : VPoint ι ν n} {k : ℕ} (h : VGood es z k)
    (h' : VGood es z' k)
    (hr : LinearMap.range (fderiv ℝ (fun z : VPoint ι ν n => vend es z k) z).toLinearMap =
      LinearMap.range (fderiv ℝ (fun z : VPoint ι ν n => vend es z k) z').toLinearMap) :
    vneutralEnd es z k = vneutralEnd es z' k := by
  have h1 : M.massOrtho (vneutralEnd es z k) = M.massOrtho (vneutralEnd es z' k) := by
    ext δ
    rw [← vs_mem_range_vend es h, ← vs_mem_range_vend es h', hr]
  rw [← massOrtho_massOrtho (vs_vneutralEnd_le es fun i hi => (h i hi).1), h1,
    massOrtho_massOrtho (vs_vneutralEnd_le es fun i hi => (h' i hi).1)]

/-! ### Dependence on the directions -/

/-- Two virtual points with the same `(V_k, N_k)` and the same later directions have the same
velocities and neutral spaces at all later hits. -/
theorem suffix_congr {z z' : VPoint ι ν n} {k : ℕ} (hv : vvel es z k = vvel es z' k)
    (hN : vneutralEnd es z k = vneutralEnd es z' k)
    (hs : ∀ i : Fin n, k ≤ (i : ℕ) → z.2 i = z'.2 i) :
    ∀ m ≥ k, vvel es z m = vvel es z' m ∧ vneutralEnd es z m = vneutralEnd es z' m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact ⟨hv, hN⟩
  | succ m hm ih =>
    by_cases h : m < n
    · rw [vs_vvel_succ es z h, vs_vvel_succ es z' h, vs_vneutralEnd_succ es z h,
        vs_vneutralEnd_succ es z' h, ih.1, ih.2, hs ⟨m, h⟩ hm]
      exact ⟨rfl, rfl⟩
    · rw [vs_vvel_succ_ge es z h, vs_vvel_succ_ge es z' h, vs_vneutralEnd_succ_ge es z h,
        vs_vneutralEnd_succ_ge es z' h]
      exact ih

/-- The neutral space in the initial frame does not depend on the last direction. -/
theorem vneutral_congr {z z' : VPoint ι ν n} {k : ℕ} (h0 : z.1 = z'.1)
    (hs : ∀ i : Fin n, (i : ℕ) + 1 < k → z.2 i = z'.2 i) :
    vneutral es z k = vneutral es z' k ∧
      ∀ i : Fin n, (i : ℕ) < k → vspace es z i = vspace es z' i := by
  have h1 : ∀ i : Fin n, (i : ℕ) < k → vframe es z.2 i = vframe es z'.2 i := fun i hi =>
    vs_vframe_congr es fun j hj => hs j (by omega)
  have h2 : ∀ i : Fin n, (i : ℕ) < k → vvel es z i = vvel es z' i := fun i hi => by
    rw [vvel, vvel, h1 i hi, h0]
  refine ⟨?_, fun i hi => by rw [vspace, vspace, h1 i hi, h2 i hi]⟩
  ext w
  rw [vs_mem_vneutral, vs_mem_vneutral]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => ?_
  rw [h1 i hi, h2 i hi]

end Virtual

end Model

end HardBallsBox
