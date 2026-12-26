-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.TailBase
public import HardBallsBox.Proofs.DistBase
public import HardBallsBox.Proofs.Distortion
public import HardBallsBox.Proofs.GrazingHits
public import HardBallsBox.Proofs.PhaseCompare
public import HardBallsBox.Proofs.TwoPoint
public import HardBallsBox.Proofs.UniformWindow
public import HardBallsBox.Proofs.NonCoincidence
public import HardBallsBox.Proofs.FreeInterval
public import HardBallsBox.Proofs.WallReturn
public import HardBallsBox.Proofs.FlowMeasure
public import HardBallsBox.Proofs.WallTube
public import HardBallsBox.Proofs.TubeLimsup

/-!
# An integrable majorant of the distortion

The orbit of a state with an arbitrary total momentum and an arbitrary speed is, up to a common drift
and a change of the time, the orbit of the normalized state. Under this change the tangent maps and the
Jacobian of the final position are multiplied by constants, so that the distortion has to be estimated
for normalized states only. There a vector that fixes the final position is the sum of a common
translation, along which the Jacobian does not change, of a multiple of the flow direction, and of a
vector orthogonal to the velocity. The spatial part of the last one is contracted at every visit to an
open set of states with a uniformly sufficient window. So the contribution of the hits between two
times of a sequence is bounded by the grazing majorant at these times, multiplied by a power of the
contraction factor with the number of visits before, and the sum is integrable, because the times
between two visits contribute at most the integral of the grazing majorant.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

namespace Dmaj

open Final Rate

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {ν : ℕ} {M : Model ι ν}

/-! ### Rescaling and common translations of tangent maps -/

theorem dmaj_contactVar_scale (c : M.Contact) (q V p : Conf ι ν) {k k' : Conf ι ν} {μ : ℝ}
    (hμ : μ ≠ 0) (hk : NoncNull M k) (hk' : NoncNull M k') :
    c.contactVar (q + k') (μ • V + k) p = c.contactVar q V p := by
  rw [Contact.contactVar_apply, Contact.contactVar_apply, Contact.hitVar_apply,
    Contact.hitVar_apply, nonc_rel_add c q hk', nonc_relVel _ _ _ hk, real_inner_smul_right,
    smul_smul]
  congr 2
  by_cases h : inner ℝ (c.rel q) (c.e.relVel V) = 0
  · simp [h]
  · field_simp

theorem dmaj_kick_scale (c : M.Contact) (q V p : Conf ι ν) {k k' : Conf ι ν} {μ : ℝ}
    (hμ : μ ≠ 0) (hk : NoncNull M k) (hk' : NoncNull M k') :
    c.kick (q + k') (μ • V + k) p = μ • c.kick q V p := by
  rw [Contact.kick_apply, Contact.kick_apply, dmaj_contactVar_scale c q V p hμ hk hk',
    nonc_rel_add c q hk', nonc_relVel _ _ _ hk, real_inner_smul_right, real_inner_smul_left]
  module

theorem dmaj_tangent_scale {μ : ℝ} (hμ : 0 < μ) (l : List (M.Contact × ℝ)) :
    ∀ (q V : Conf ι ν) (s : ℝ) (k k' p w : Conf ι ν), NoncNull M k → NoncNull M k' →
      tangentMap (q + k') (μ • V + k) (s / μ) (noncScale μ l) (p, μ • w) =
        ((tangentMap q V s l (p, w)).1, μ • (tangentMap q V s l (p, w)).2) := by
  induction l with
  | nil =>
    intro q V s k k' p w _ _
    change (p + (s / μ) • μ • w, μ • w) = (p + s • w, μ • w)
    rw [smul_smul, div_mul_cancel₀ _ hμ.ne']
  | cons a l ih =>
    intro q V s k k' p w hk hk'
    have hk₂ : NoncNull M (k' + (s / μ) • k) := noncNull_add hk' (noncNull_smul _ hk)
    have hpos := nonc_flight q V k k' hμ.ne' s
    have hrel : a.1.rel (q + k' + (s / μ) • (μ • V + k)) = a.1.rel (q + s • V) := by
      rw [hpos, nonc_rel_add _ _ hk₂]
    have hout : ∀ x : Conf ι ν, a.1.out (q + k' + (s / μ) • (μ • V + k)) x = a.1.out (q + s • V) x := by
      intro x
      unfold Contact.out
      rw [hrel]
    have hout' : a.1.out (q + s • V) (μ • V + k) = μ • a.1.out (q + s • V) V + k := by
      unfold Contact.out
      rw [nonc_refl _ _ _ _ hk]
    have hsm : a.1.out (q + s • V) (μ • w) = μ • a.1.out (q + s • V) w := map_smul _ _ _
    change tangentMap (q + k' + (s / μ) • (μ • V + k))
        (a.1.out (q + k' + (s / μ) • (μ • V + k)) (μ • V + k)) (a.2 / μ) (noncScale μ l)
        (a.1.out (q + k' + (s / μ) • (μ • V + k)) (p + (s / μ) • μ • w),
          a.1.out (q + k' + (s / μ) • (μ • V + k)) (μ • w) +
            a.1.kick (q + k' + (s / μ) • (μ • V + k)) (μ • V + k) (p + (s / μ) • μ • w)) = _
    rw [hout, hout, hout, hout', hpos, smul_smul, div_mul_cancel₀ _ hμ.ne',
      dmaj_kick_scale _ _ _ _ hμ.ne' hk hk₂, hsm, ← smul_add, ih _ _ _ _ _ _ _ hk hk₂]
    rfl

theorem dmaj_scale_totalTime (μ s : ℝ) (l : List (M.Contact × ℝ)) :
    totalTime (s / μ) (noncScale μ l) = totalTime s l / μ := by
  induction l generalizing s with
  | nil => simp [noncScale, totalTime]
  | cons a l ih =>
    have h := ih a.2
    change totalTime (s / μ) ((a.1, a.2 / μ) :: noncScale μ l) = _
    rw [totalTime_cons, totalTime_cons, h, add_div]

/-- The variation of a state by common translations is carried along without a change. -/
theorem dmaj_tangent_null {b : Conf ι ν} (hb : NoncNull M b) (l : List (M.Contact × ℝ)) :
    ∀ (q V : Conf ι ν) (s x : ℝ), tangentMap q V s l (x • b, b) = ((x + totalTime s l) • b, b) := by
  induction l with
  | nil =>
    intro q V s x
    rw [tangentMap_nil, freeMap_apply, stab_totalTime_nil, ← add_smul]
  | cons a l ih =>
    intro q V s x
    have h1 : ∀ y : ℝ, a.1.out (q + s • V) (y • b) = y • b := fun y => by
      have := nonc_refl a.1.e ((2 * M.radius)⁻¹ • a.1.rel (q + s • V)) 0 0 (noncNull_smul y hb)
      simpa [Contact.out] using this
    have h2 : a.1.kick (q + s • V) V ((x + s) • b) = 0 := by
      refine kick_eq_zero _ _ _ _ ?_
      rw [Contact.contactVar_apply, Contact.hitVar_apply, (noncNull_smul (x + s) hb) a.1.e]
      simp
    have h3 := h1 1
    rw [one_smul] at h3
    rw [tangentMap_cons, ← add_smul, h1, h2, h3, add_zero, ih, totalTime_cons, add_assoc]

/-! ### The Jacobian of the final position under these changes -/

theorem dmaj_posJac_scale {μ : ℝ} (hμ : 0 < μ) {x : Conf ι ν × Conf ι ν} {t : ℝ}
    (hx : x ∈ M.regularTo t) {k k' : Conf ι ν} (hk : NoncNull M k) (hk' : NoncNull M k') :
    (x.1 + k', μ • x.2 + k) ∈ M.regularTo (t / μ) ∧
      posJac M (t / μ) (x.1 + k', μ • x.2 + k) =
        (μ ^ Module.finrank ℝ (Conf ι ν))⁻¹ * posJac M t x := by
  obtain ⟨h0, s, l, hF, rfl⟩ := hx
  have hF' := (nonc_follows hμ l _ _ _ k k' hk hk' hF).1
  have hT := dmaj_scale_totalTime μ s l
  refine ⟨⟨(nonc_ustrict_add _ hk').2 h0, _, _, hF', hT⟩, ?_⟩
  rw [← hT, Twop.posJac_eq (x := (x.1 + k', μ • x.2 + k)) hF', Twop.posJac_eq hF]
  have h1 : posBlock (tangentMap (x.1 + k') (μ • x.2 + k) (s / μ) (noncScale μ l)) =
      μ⁻¹ • posBlock (tangentMap x.1 x.2 s l) := by
    refine LinearMap.ext fun w => ?_
    have h2 := dmaj_tangent_scale hμ l x.1 x.2 s k k' 0 (μ⁻¹ • w) hk hk'
    rw [smul_inv_smul₀ hμ.ne'] at h2
    have h3 : tangentMap x.1 x.2 s l (0, μ⁻¹ • w) = μ⁻¹ • tangentMap x.1 x.2 s l (0, w) := by
      rw [← map_smul, Prod.smul_mk, smul_zero]
    change (tangentMap (x.1 + k') (μ • x.2 + k) (s / μ) (noncScale μ l) (0, w)).1 =
      μ⁻¹ • (tangentMap x.1 x.2 s l (0, w)).1
    rw [h2, h3]
    rfl
  rw [h1, LinearMap.det_smul, abs_mul, abs_of_pos (by positivity), inv_pow]

/-- The derivative of the logarithm of the Jacobian for the rescaled velocity. -/
theorem dmaj_fderiv_scale {μ : ℝ} (hμ : 0 < μ) {x : Conf ι ν × Conf ι ν} {t : ℝ} (ht : 0 < t)
    (hx : x ∈ M.regularTo t) {k : Conf ι ν} (hk : NoncNull M k)
    (hd : DifferentiableAt ℝ (fun y => Real.log (posJac M (t / μ) y)) (x.1, μ • x.2 + k))
    (ξ : Conf ι ν × Conf ι ν) :
    fderiv ℝ (fun y => Real.log (posJac M t y)) x ξ =
      fderiv ℝ (fun y => Real.log (posJac M (t / μ) y)) (x.1, μ • x.2 + k) (ξ.1, μ • ξ.2) := by
  have hopen := (Twop.twoPoint_props (M := M) ht).1
  have hjac := (Twop.twoPoint_props (M := M) ht).2.2.1
  let Λ : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν) :=
    (ContinuousLinearMap.fst ℝ _ _).prod (μ • ContinuousLinearMap.snd ℝ _ _)
  have hΛ : HasFDerivAt (fun y : Conf ι ν × Conf ι ν => (y.1, μ • y.2 + k)) Λ x := by
    have h1 := (Λ.hasFDerivAt (x := x)).add_const ((0 : Conf ι ν), k)
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    exact Prod.ext (add_zero _).symm rfl
  have h2 := hd.hasFDerivAt.comp x hΛ
  have h3 := h2.add_const (Module.finrank ℝ (Conf ι ν) * Real.log μ)
  have h4 : (fun y => Real.log (posJac M t y)) =ᶠ[𝓝 x] fun y =>
      ((fun y => Real.log (posJac M (t / μ) y)) ∘ fun y : Conf ι ν × Conf ι ν =>
        (y.1, μ • y.2 + k)) y + Module.finrank ℝ (Conf ι ν) * Real.log μ := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    have h5 := (dmaj_posJac_scale hμ hy hk (k' := 0) (fun e => map_zero _)).2
    rw [add_zero] at h5
    have h6 := (hjac y hy).1
    simp only [Function.comp]
    rw [h5, Real.log_mul (by positivity) h6.ne', Real.log_inv, Real.log_pow]
    ring
  rw [(h3.congr_of_eventuallyEq h4).fderiv]
  rfl

/-- The Jacobian does not change along common translations. -/
theorem dmaj_fderiv_null {x : Conf ι ν × Conf ι ν} {t : ℝ} (hx : x ∈ M.regularTo t)
    (hd : DifferentiableAt ℝ (fun y => Real.log (posJac M t y)) x) {b b' : Conf ι ν}
    (hb : NoncNull M b) (hb' : NoncNull M b') :
    fderiv ℝ (fun y => Real.log (posJac M t y)) x (b, b') = 0 := by
  have h1 : HasDerivAt (fun r : ℝ => x + r • (b, b')) (b, b') 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b, b')).const_add x
  have h2 : HasFDerivAt (fun y => Real.log (posJac M t y))
      (fderiv ℝ (fun y => Real.log (posJac M t y)) x) (x + (0 : ℝ) • (b, b')) := by
    rw [zero_smul, add_zero]
    exact hd.hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
  have h4 : ((fun y => Real.log (posJac M t y)) ∘ fun r : ℝ => x + r • (b, b')) =
      fun _ => Real.log (posJac M t x) := by
    funext r
    have h5 := (dmaj_posJac_scale one_pos hx (noncNull_smul r hb') (noncNull_smul r hb)).2
    rw [one_pow, inv_one, one_mul, one_smul, div_one] at h5
    exact congrArg Real.log h5
  rw [h4] at h3
  exact h3.unique (hasDerivAt_const _ _)

/-! ### Focusing vectors -/

/-- Vectors orthogonal to the velocity stay orthogonal to it. -/
theorem dmaj_perp {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows q V s l)
    {ξ : Conf ι ν × Conf ι ν} (h1 : M.massInner ξ.1 V = 0) (h2 : M.massInner ξ.2 V = 0) :
    M.massInner (tangentMap q V s l ξ).1 (endState q V s l).2 = 0 ∧
      M.massInner (tangentMap q V s l ξ).2 (endState q V s l).2 = 0 := by
  have h3 := tangentMap_symplectic l q V s hF ξ (V, 0)
  have h4 := tangentMap_symplectic l q V s hF ξ ((0 : ℝ) • V, V)
  rw [tangentMap_flow l q V s hF] at h3
  rw [Letr.letr_tangentMap_speed l q V s 0 hF] at h4
  simp only [mInner_zero_right, h1, h2, zero_smul, mInner_smul_right] at h3 h4
  have h5 : M.massInner (tangentMap q V s l ξ).2 (endState q V s l).2 = 0 := by linarith
  rw [h5] at h4
  exact ⟨by linarith, h5⟩

/-- A focusing vector with a spatial part in `𝒵` orthogonal to the velocity has a velocity part with
the same properties. -/
theorem dmaj_focus_perp {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows q V s l)
    {ξ : Conf ι ν × Conf ι ν} (hp : ξ.1 ∈ M.velSpace) (h1 : M.massInner ξ.1 V = 0)
    (hfoc : (tangentMap q V s l ξ).1 = 0) : ξ.2 ∈ M.velSpace ∧ M.massInner ξ.2 V = 0 := by
  have ht := hF.totalTime_pos
  constructor
  · set b := noncShift M ξ.2 with hb
    have hb0 : NoncNull M b := noncNull_shift _
    have h2 : ξ = (ξ.1, ξ.2 - b) + (0, b) := by simp
    have h3 := dmaj_tangent_null hb0 l q V s 0
    rw [zero_smul, zero_add] at h3
    have h4 := (tangentMap_mem l q V s (ξ.1, ξ.2 - b) hp (nonc_sub_shift_mem _)).1
    rw [h2, map_add, h3] at hfoc
    simp only [Prod.fst_add] at hfoc
    have h5 : totalTime s l • b ∈ M.velSpace := by
      rw [add_comm] at hfoc
      rw [eq_neg_of_add_eq_zero_left hfoc]
      exact neg_mem h4
    have h6 : b ∈ M.velSpace := by
      have := M.velSpace.smul_mem (totalTime s l)⁻¹ h5
      rwa [inv_smul_smul₀ ht.ne'] at this
    have h7 := add_mem (nonc_sub_shift_mem (M := M) ξ.2) h6
    rwa [← hb, sub_add_cancel] at h7
  · have h3 := tangentMap_symplectic l q V s hF ξ (V, 0)
    have h4 := tangentMap_symplectic l q V s hF ξ ((0 : ℝ) • V, V)
    rw [tangentMap_flow l q V s hF] at h3
    rw [Letr.letr_tangentMap_speed l q V s 0 hF] at h4
    simp only [mInner_zero_right, mInner_zero_left, h1, hfoc, zero_smul, mInner_smul_right,
      zero_add] at h3 h4
    have h5 : M.massInner (tangentMap q V s l ξ).2 (endState q V s l).2 = 0 := by
      have : totalTime s l * M.massInner (tangentMap q V s l ξ).2 (endState q V s l).2 = 0 := by
        linarith
      exact (mul_eq_zero.1 this).resolve_left ht.ne'
    rw [h5] at h3
    linarith

/-- A vector that fixes the final position is the sum of a common translation, a multiple of the
flow direction and a focusing vector orthogonal to the velocity. -/
theorem dmaj_focus_split {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows q V s l)
    (hV : V ∈ M.velSpace) (hV1 : M.massInner V V = 1) {ξ : Conf ι ν × Conf ι ν}
    (hfoc : (tangentMap q V s l ξ).1 = 0) :
    ∃ (b : Conf ι ν) (α : ℝ) (ξ' : Conf ι ν × Conf ι ν), NoncNull M b ∧
      ξ = (b, -((totalTime s l)⁻¹ • b)) + α • (V, -((totalTime s l)⁻¹ • V)) + ξ' ∧
      |α| ≤ M.massNorm (ξ.1 - noncShift M ξ.1) ∧
      M.massNorm ξ'.1 ≤ 2 * M.massNorm (ξ.1 - noncShift M ξ.1) ∧ ξ'.1 ∈ M.velSpace ∧
      M.massInner ξ'.1 V = 0 ∧ (tangentMap q V s l ξ').1 = 0 := by
  have ht := hF.totalTime_pos
  set t := totalTime s l with htdef
  set b := noncShift M ξ.1 with hb
  set p := ξ.1 - b with hp
  have hpZ : p ∈ M.velSpace := nonc_sub_shift_mem _
  set α := M.massInner p V with hα
  have hVn : M.massNorm V = 1 := by rw [massNorm, hV1, Real.sqrt_one]
  have hα1 : |α| ≤ M.massNorm p := by
    have h1 := rate_mInner_le (M := M) p V
    have h2 := rate_mInner_le (M := M) ((-1 : ℝ) • p) V
    rw [mInner_smul_left, rate_massNorm_smul] at h2
    rw [hVn, mul_one] at h1 h2
    simp only [abs_neg, abs_one, one_mul, neg_mul] at h2
    exact abs_le.2 ⟨by linarith, h1⟩
  refine ⟨b, α, ξ - ((b, -(t⁻¹ • b)) + α • (V, -(t⁻¹ • V))), noncNull_shift _, by abel, hα1, ?_, ?_,
    ?_, ?_⟩
  · have h1 : (ξ - ((b, -(t⁻¹ • b)) + α • (V, -(t⁻¹ • V)))).1 = p + (-α) • V := by
      simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, hp]
      module
    rw [h1]
    refine (rate_massNorm_add_le _ _).trans ?_
    rw [rate_massNorm_smul, hVn, abs_neg]
    linarith
  · have h1 : (ξ - ((b, -(t⁻¹ • b)) + α • (V, -(t⁻¹ • V)))).1 = p - α • V := by
      simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, hp]
      module
    rw [h1]
    exact sub_mem hpZ (M.velSpace.smul_mem _ hV)
  · have h1 : (ξ - ((b, -(t⁻¹ • b)) + α • (V, -(t⁻¹ • V)))).1 = p - α • V := by
      simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, hp]
      module
    rw [h1, mInner_sub_left, mInner_smul_left, hV1, ← hα]
    ring
  · have h1 : ((b, -(t⁻¹ • b)) : Conf ι ν × Conf ι ν) = (-t⁻¹) • ((-t) • b, b) := by
      rw [Prod.smul_mk, smul_smul, neg_mul_neg, inv_mul_cancel₀ ht.ne', one_smul, neg_smul]
    have h2 : ((V, -(t⁻¹ • V)) : Conf ι ν × Conf ι ν) = (-t⁻¹) • ((-t) • V, V) := by
      rw [Prod.smul_mk, smul_smul, neg_mul_neg, inv_mul_cancel₀ ht.ne', one_smul, neg_smul]
    have h3 := dmaj_tangent_null (noncNull_shift (M := M) ξ.1) l q V s (-t)
    have h4 := Letr.letr_tangentMap_speed l q V s (-t) hF
    rw [← htdef, neg_add_cancel, zero_smul] at h3 h4
    rw [map_sub, map_add, map_smul, h1, h2, map_smul, map_smul, h3, h4]
    simp [hfoc]

/-! ### The decrease of the spatial norm -/

theorem dmaj_pair_nonpos {q V : Conf ι ν} {s s' : ℝ} {l l' : List (M.Contact × ℝ)}
    (hF : Follows q V s l) (hF' : Follows q V s' l') (h : totalTime s l < totalTime s' l')
    {ξ : Conf ι ν × Conf ι ν} (hfoc : (tangentMap q V s' l' ξ).1 = 0) :
    M.massInner (tangentMap q V s l ξ).1 (tangentMap q V s l ξ).2 ≤ 0 := by
  obtain ⟨r, k, hk, hcomp⟩ := exists_rest l _ _ _ _ _ hF hF' h
  have h1 := tangentMap_monotone k _ _ _ hk (tangentMap q V s l ξ)
  rw [← hcomp, hfoc, mInner_zero_left] at h1
  have h2 := mul_nonneg hk.pos.le (mInner_self_nonneg (M := M) (tangentMap q V s l ξ).2)
  linarith

/-- The spatial norm of a focusing vector does not increase before the horizon. -/
theorem dmaj_norm_mono {q v : ℝ → Conf ι ν} {t₁ t₂ t : ℝ}
    {A₁ A₂ A : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)} (h₁ : M.IsTangent q v t₁ A₁)
    (h₂ : M.IsTangent q v t₂ A₂) (h : M.IsTangent q v t A) (h12 : t₁ ≤ t₂) (h2t : t₂ < t)
    {ξ : Conf ι ν × Conf ι ν} (hfoc : (A ξ).1 = 0) :
    M.massNorm (A₂ ξ).1 ≤ M.massNorm (A₁ ξ).1 := by
  rcases h12.eq_or_lt with rfl | h12
  · rw [h₁.stab_unique h₂]
  obtain ⟨s₁, l₁, hF₁, rfl, rfl⟩ := h₁
  obtain ⟨s₂, l₂, hF₂, rfl, rfl⟩ := h₂
  obtain ⟨s, l, hF, rfl, rfl⟩ := h
  have h1 := dmaj_pair_nonpos hF₂ hF h2t hfoc
  obtain ⟨r, k, hk, hcomp⟩ := exists_rest l₁ _ _ _ _ _ hF₁ hF₂ h12
  rw [hcomp] at h1 ⊢
  exact Real.sqrt_le_sqrt (norm_fst_le k _ _ _ hk _ _ h1)

/-- Along a completed window the spatial norm of a focusing vector is contracted. -/
theorem dmaj_window {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn univ q v)
    (h0 : M.IsFree q 0) {κ θ L r t : ℝ} (hL : 0 < L) (hw : M.WindowBound κ θ L q v r) (hr : 0 < r)
    (hrt : r + L < t) {A : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)}
    (hA : M.IsTangent q v t A) {ξ : Conf ι ν × Conf ι ν} (hfoc : (A ξ).1 = 0)
    (hZ1 : ξ.1 ∈ M.velSpace) (hZ2 : ξ.2 ∈ M.velSpace) (hp1 : M.massInner ξ.1 (v 0) = 0)
    (hp2 : M.massInner ξ.2 (v 0) = 0) :
    ∃ A₁ A₂, M.IsTangent q v r A₁ ∧ M.IsTangent q v (r + L) A₂ ∧
      M.massNorm (A₂ ξ).1 ≤ θ * M.massNorm (A₁ ξ).1 := by
  obtain ⟨hf1, hf2, hw⟩ := hw
  have hreg' : M.IsURegularTrajectoryOn (Ici 0) q v := fun u _ => hreg u trivial
  obtain ⟨A₁, h1⟩ := IsTangent.stab_exists hreg' h0 hr hf1
  have hs : M.IsFree (shift q r) 0 := hf1.stab_shift
  obtain ⟨B, hB⟩ := IsTangent.stab_exists (hreg'.stab_shift hr.le) hs hL (t := L) hf2
  have h2 := h1.stab_comp hreg' h0 hB
  refine ⟨A₁, B ∘ₗ A₁, h1, h2, ?_⟩
  obtain ⟨s₁, l₁, hF₁, hT₁, hA₁⟩ := id h1
  obtain ⟨g1, g2⟩ := h1.stab_mem hZ1 hZ2
  have hstr : M.UStrict (q 0) := IsFree.stab_strict hreg' le_rfl h0
  have hend := Follows.stab_endState_eq (fun u _ => hreg u trivial) hstr hF₁
  obtain ⟨g3, g4⟩ := dmaj_perp hF₁ hp1 hp2
  rw [hend, hT₁, ← hA₁] at g3 g4
  refine (hw B hB _ g1 _ g2 g3 g4).2 ?_
  obtain ⟨s₂, l₂, hF₂, hT₂, hA₂⟩ := h2
  obtain ⟨s, l, hF, hT, hA'⟩ := hA
  have := dmaj_pair_nonpos hF₂ hF (by rw [hT₂, hT]; exact hrt) (ξ := ξ) (by rw [← hA', hfoc])
  rwa [← hA₂] at this

/-! ### The number of the visits -/

theorem dmaj_visit_zero {X : Type*} (f : X → X) (U : Set X) (x : X) : visitCount f U 0 x = 0 := by
  have h : {i : ℕ | 1 ≤ i ∧ i ≤ 0 ∧ f^[i] x ∈ U} = ∅ :=
    eq_empty_of_forall_notMem fun i hi => by
      have h1 := hi.1
      have h2 := hi.2.1
      omega
  unfold visitCount
  rw [h, ncard_empty]

theorem dmaj_visit_succ {X : Type*} (f : X → X) (U : Set X) (n : ℕ) (x : X) :
    (f^[n + 1] x ∈ U ∧ visitCount f U (n + 1) x = visitCount f U n x + 1) ∨
      (f^[n + 1] x ∉ U ∧ visitCount f U (n + 1) x = visitCount f U n x) := by
  by_cases h : f^[n + 1] x ∈ U
  · refine Or.inl ⟨h, ?_⟩
    have hfin : {i : ℕ | 1 ≤ i ∧ i ≤ n ∧ f^[i] x ∈ U}.Finite :=
      (finite_Icc 1 n).subset fun i hi => ⟨hi.1, hi.2.1⟩
    have hnot : n + 1 ∉ {i : ℕ | 1 ≤ i ∧ i ≤ n ∧ f^[i] x ∈ U} := fun hi => by
      have h1 := hi.2.1
      omega
    unfold visitCount
    rw [← ncard_insert_of_notMem hnot hfin]
    congr 1
    ext i
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases Nat.lt_or_ge n i with h4 | h4
      · exact Or.inl (by omega)
      · exact Or.inr ⟨h1, h4, h3⟩
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · exact ⟨by omega, le_rfl, h⟩
      · exact ⟨h1, by omega, h3⟩
  · refine Or.inr ⟨h, ?_⟩
    unfold visitCount
    congr 1
    ext i
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases Nat.lt_or_ge n i with h4 | h4
      · obtain rfl : i = n + 1 := by omega
        exact absurd h3 h
      · exact ⟨h1, h4, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by omega, h3⟩

theorem dmaj_measurable_visit {X : Type*} [MeasurableSpace X] {f : X → X} (hf : Measurable f)
    {U : Set X} (hU : MeasurableSet U) (n : ℕ) : Measurable (visitCount f U n) := by
  classical
  induction n with
  | zero =>
    have : visitCount f U 0 = fun _ => 0 := funext fun x => dmaj_visit_zero f U x
    rw [this]
    exact measurable_const
  | succ n ih =>
    have : visitCount f U (n + 1) = fun x => visitCount f U n x +
        if f^[n + 1] x ∈ U then 1 else 0 := by
      funext x
      rcases dmaj_visit_succ f U n x with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h2, ite_eq_left h1]
      · rw [h2, ite_eq_right h1, add_zero]
    rw [this]
    exact ih.add (Measurable.ite ((hf.iterate (n + 1)) hU) measurable_const measurable_const)

/-! ### The contraction at the visits -/

section Contraction

variable {q v : ℝ → Conf ι ν} {κ θ L h₀ t : ℝ} {Vis : ℕ → Prop} {c : ℕ → ℕ}

theorem dmaj_contract (hreg : M.IsURegularTrajectoryOn univ q v) (h0 : M.IsFree q 0) (hθ : 0 < θ)
    (hL : 0 < L) (hLh : L ≤ h₀) {A : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)}
    (hA : M.IsTangent q v t A) {ξ : Conf ι ν × Conf ι ν} (hfoc : (A ξ).1 = 0)
    (hZ1 : ξ.1 ∈ M.velSpace) (hZ2 : ξ.2 ∈ M.velSpace) (hp1 : M.massInner ξ.1 (v 0) = 0)
    (hp2 : M.massInner ξ.2 (v 0) = 0)
    (hVis : ∀ i : ℕ, 1 ≤ i → Vis i → M.WindowBound κ θ L q v (i * h₀)) (hc0 : c 0 = 0)
    (hc : ∀ n, (Vis (n + 1) ∧ c (n + 1) = c n + 1) ∨ (¬ Vis (n + 1) ∧ c (n + 1) = c n)) (n : ℕ) :
    ∀ s, ((n : ℝ) + 1) * h₀ ≤ s → s < t → ∀ B, M.IsTangent q v s B →
      M.massNorm (B ξ).1 ≤ θ ^ c n * M.massNorm ξ.1 := by
  have hh : 0 < h₀ := hL.trans_le hLh
  induction n with
  | zero =>
    intro s _ hst B hB
    obtain ⟨s', l', hF, rfl, rfl⟩ := id hA
    rw [hc0, pow_zero, one_mul]
    exact Twop.focusing_before (p := ξ.1) (u := ξ.2) hF hfoc hst hB
  | succ n ih =>
    intro s hs hst B hB
    push_cast at hs
    rcases hc n with ⟨h1, h2⟩ | ⟨-, h2⟩
    · have hw := hVis (n + 1) (by omega) h1
      push_cast at hw
      have hr : 0 < ((n : ℝ) + 1) * h₀ := by positivity
      have hrs : ((n : ℝ) + 1) * h₀ + L ≤ s := by linarith
      obtain ⟨A₁, A₂, g1, g2, g3⟩ := dmaj_window hreg h0 hL hw hr (hrs.trans_lt hst) hA hfoc hZ1 hZ2
        hp1 hp2
      have g4 := ih _ le_rfl (by linarith) A₁ g1
      have g5 := dmaj_norm_mono g2 hB hA hrs hst hfoc
      calc M.massNorm (B ξ).1 ≤ θ * M.massNorm (A₁ ξ).1 := g5.trans g3
        _ ≤ θ * (θ ^ c n * M.massNorm ξ.1) := mul_le_mul_of_nonneg_left g4 hθ.le
        _ = θ ^ c (n + 1) * M.massNorm ξ.1 := by rw [h2, pow_succ]; ring
    · rw [h2]
      exact ih s (by linarith) hst B hB

theorem dmaj_last (hc0 : c 0 = 0)
    (hc : ∀ n, (Vis (n + 1) ∧ c (n + 1) = c n + 1) ∨ (¬ Vis (n + 1) ∧ c (n + 1) = c n)) (m : ℕ) :
    c m = 0 ∨ ∃ i, 1 ≤ i ∧ i ≤ m ∧ Vis i ∧ c m = c (i - 1) + 1 := by
  induction m with
  | zero => exact Or.inl hc0
  | succ m ih =>
    rcases hc m with ⟨h1, h2⟩ | ⟨-, h2⟩
    · exact Or.inr ⟨m + 1, by omega, le_rfl, h1, h2⟩
    · rcases ih with h3 | ⟨i, h3, h4, h5, h6⟩
      · exact Or.inl (h2.trans h3)
      · exact Or.inr ⟨i, h3, by omega, h5, h2.trans h6⟩

/-- The size of the spatial part at the beginning of a completed window before a given time. -/
theorem dmaj_size (hreg : M.IsURegularTrajectoryOn univ q v) (h0 : M.IsFree q 0)
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hL : 0 < L) (hLh : L ≤ h₀) {δ : ℝ} (hδh : δ ≤ h₀)
    {A : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)}
    (hA : M.IsTangent q v t A) {ξ : Conf ι ν × Conf ι ν} (hfoc : (A ξ).1 = 0)
    (hZ1 : ξ.1 ∈ M.velSpace) (hZ2 : ξ.2 ∈ M.velSpace) (hp1 : M.massInner ξ.1 (v 0) = 0)
    (hp2 : M.massInner ξ.2 (v 0) = 0)
    (hVis : ∀ i : ℕ, 1 ≤ i → Vis i → M.WindowBound κ θ L q v (i * h₀)) (hc0 : c 0 = 0)
    (hc : ∀ n, (Vis (n + 1) ∧ c (n + 1) = c n + 1) ∨ (¬ Vis (n + 1) ∧ c (n + 1) = c n)) {a : ℝ}
    (ha : 0 ≤ a) (hat : a < t) :
    M.massNorm ξ.1 ≤ (θ ^ 2)⁻¹ * M.massNorm ξ.1 * θ ^ c ⌊a / h₀⌋₊ ∨
      ∃ s > (0 : ℝ), s + δ ≤ a ∧ s + L ≤ a ∧ M.WindowBound κ θ L q v s ∧
        ∀ B, M.IsTangent q v s B →
          M.massNorm (B ξ).1 ≤ (θ ^ 2)⁻¹ * M.massNorm ξ.1 * θ ^ c ⌊a / h₀⌋₊ := by
  have hh : 0 < h₀ := hL.trans_le hLh
  have hθ0 := hθ.1
  have hn := rate_massNorm_nonneg (M := M) ξ.1
  have key : ∀ i j : ℕ, j ≤ i + 2 →
      θ ^ i * M.massNorm ξ.1 ≤ (θ ^ 2)⁻¹ * M.massNorm ξ.1 * θ ^ j := by
    intro i j hij
    have h1 : θ ^ (i + 2) ≤ θ ^ j := pow_le_pow_of_le_one hθ0.le hθ.2.le hij
    calc θ ^ i * M.massNorm ξ.1 = (θ ^ 2)⁻¹ * M.massNorm ξ.1 * θ ^ (i + 2) := by
          rw [pow_add]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hfl : (⌊a / h₀⌋₊ : ℝ) * h₀ ≤ a := by
    rw [← le_div_iff₀ hh]
    exact Nat.floor_le (by positivity)
  generalize ⌊a / h₀⌋₊ = k at hfl ⊢
  cases k with
  | zero =>
    refine Or.inl ?_
    have := key 0 (c 0) (by omega)
    rwa [pow_zero, one_mul] at this
  | succ m =>
    have hstep : c (m + 1) ≤ c m + 1 := by rcases hc m with ⟨-, h2⟩ | ⟨-, h2⟩ <;> omega
    rcases dmaj_last hc0 hc m with h1 | ⟨i, h1, h2, h3, h4⟩
    · refine Or.inl ?_
      have := key 0 (c (m + 1)) (by omega)
      rwa [pow_zero, one_mul] at this
    · refine Or.inr ⟨i * h₀, by positivity, ?_, ?_, hVis i h1 h3, fun B hB => ?_⟩
      · have h5 : (i : ℝ) * h₀ ≤ m * h₀ := by gcongr
        push_cast at hfl
        linarith
      · have h5 : (i : ℝ) * h₀ ≤ m * h₀ := by gcongr
        push_cast at hfl
        linarith
      · have h5 : (i : ℝ) * h₀ ≤ m * h₀ := by gcongr
        push_cast at hfl
        refine (dmaj_contract hreg h0 hθ0 hL hLh hA hfoc hZ1 hZ2 hp1 hp2 hVis hc0 hc (i - 1) _ ?_
          (by linarith) B hB).trans (key _ _ (by omega))
        rw [Nat.cast_sub h1]
        push_cast
        linarith

end Contraction

/-! ### The hits of a regular orbit -/

section Hits

variable {q v : ℝ → Conf ι ν}

theorem dmaj_reg (hreg : M.IsURegularTrajectoryOn univ q v) (a : ℝ) : M.RegularAt q v a :=
  (regularOn_iff _ _ _).1 hreg a trivial

theorem dmaj_only_unique {c c' : M.Contact} {x : Conf ι ν} (h : c.Only x) (h' : c'.Only x) :
    c = c' := by
  by_contra hne
  exact (h'.2 c hne).ne' h.1

/-- The normal speeds after the hits are positive and bounded. -/
theorem dmaj_exists_hitSpeed (hreg : M.IsURegularTrajectoryOn univ q v) :
    ∃ σ : ℝ → ℝ, IsHitSpeed M q v σ ∧ ∀ a, M.IsHit q a →
      0 < σ a ∧ σ a ≤ 2 * M.radius * (2 * ‖v a‖) := by
  classical
  refine ⟨fun a => if h : ∃ c : M.Contact, c.Only (q a) then
    inner ℝ (h.choose.rel (q a)) (h.choose.e.relVel (v a)) else 0, fun a c hc => ?_, fun a ha => ?_⟩
  · have h : ∃ c : M.Contact, c.Only (q a) := ⟨c, hc⟩
    simp only [dite_eq_left h]
    rw [dmaj_only_unique h.choose_spec hc]
  · obtain ⟨vm, ε, -, -, -, h | ⟨c, h1, h2, h3⟩⟩ := dmaj_reg hreg a
    · exact absurd ha (Comi.comi_not_hit_of_strict h.2)
    have h : ∃ c : M.Contact, c.Only (q a) := ⟨c, h1⟩
    simp only [dite_eq_left h]
    rw [dmaj_only_unique h.choose_spec h1]
    constructor
    · rw [h3, c.inner_rel_out _ _ h1.1]
      linarith
    · refine (real_inner_le_norm _ _).trans ?_
      rw [h1.1]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith [M.radius_pos])
      rw [EuclideanSpace.norm_eq]
      have h4 : ‖v a c.e.i‖ ≤ ‖v a‖ := norm_le_pi_norm _ _
      have h5 : ‖v a c.e.j‖ ≤ ‖v a‖ := norm_le_pi_norm _ _
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have h6 : ∀ s, ‖c.e.relVel (v a) s‖ ^ 2 ≤ 2 * ‖v a c.e.i s‖ ^ 2 + 2 * ‖v a c.e.j s‖ ^ 2 := by
        intro s
        have h7 := sign_sq c.e s
        rw [relVel_apply]
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (v a c.e.i s + ((c.e.ε s : ℤ) : ℝ) * v a c.e.j s)]
      have h8 := EuclideanSpace.norm_sq_eq (v a c.e.i)
      have h9 := EuclideanSpace.norm_sq_eq (v a c.e.j)
      calc ∑ s, ‖c.e.relVel (v a) s‖ ^ 2
          ≤ ∑ s, (2 * ‖v a c.e.i s‖ ^ 2 + 2 * ‖v a c.e.j s‖ ^ 2) := Finset.sum_le_sum fun s _ => h6 s
        _ = 2 * ‖v a c.e.i‖ ^ 2 + 2 * ‖v a c.e.j‖ ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h8, h9]
        _ ≤ (2 * ‖v a‖) ^ 2 := by
            have h10 := pow_le_pow_left₀ (norm_nonneg _) h4 2
            have h11 := pow_le_pow_left₀ (norm_nonneg _) h5 2
            linarith

/-- The speed is constant, also at the hits. -/
theorem dmaj_speed (hreg : M.IsURegularTrajectoryOn univ q v) (hv : v 0 ∈ M.velSpace) {a : ℝ}
    (ha : 0 < a) : M.massNorm (v a) = M.massNorm (v 0) := by
  obtain ⟨ε, hε, -, h1⟩ := Comi.comi_right_free (lt_add_one a) fun u _ => dmaj_reg hreg u
  have hu : a + ε / 2 ∈ Ioo a (a + ε) := ⟨by linarith, by linarith⟩
  have h2 := (Comi.comi_flight (fun u _ => dmaj_reg hreg u) h1 _ ⟨hu.1.le, hu.2⟩).1
  rw [← h2]
  exact (Comi.comi_speed (by linarith) (fun u _ => dmaj_reg hreg u) hv (h1 _ hu)).2

theorem dmaj_hits_finite (hreg : M.IsURegularTrajectoryOn univ q v) (hv : v 0 ∈ M.velSpace)
    (hv1 : M.massNorm (v 0) = 1) {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀)
    (T : ℝ) : {a ∈ Ioo 0 T | M.IsHit q a}.Finite := by
  have h1 : ∀ n : ℕ, {a ∈ Ioo 0 (n * (ε₀ / 2)) | M.IsHit q a}.Finite := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨F, -, hF⟩ := Comi.comi_few_hits hε₀ hcoll one_pos (c := n * (ε₀ / 2))
        (d := (n + 1 : ℕ) * (ε₀ / 2)) (fun u _ => dmaj_reg hreg u) hv (by rw [hv1]; norm_num)
        (by rw [hv1]; norm_num) (by positivity) (by push_cast; linarith)
        (by push_cast; apply le_of_eq; ring)
      refine ((ih.union (finite_singleton (n * (ε₀ / 2)))).union F.finite_toSet).subset ?_
      rintro a ⟨⟨h2, h3⟩, h4⟩
      rcases lt_trichotomy a (n * (ε₀ / 2)) with h5 | h5 | h5
      · exact Or.inl (Or.inl ⟨⟨h2, h5⟩, h4⟩)
      · exact Or.inl (Or.inr h5)
      · exact Or.inr (hF a h4 h5 h3)
  obtain ⟨n, hn⟩ := exists_nat_gt (T / (ε₀ / 2))
  rw [div_lt_iff₀ (by positivity)] at hn
  exact (h1 n).subset fun a ha => ⟨⟨ha.1.1, ha.1.2.trans hn⟩, ha.2⟩

/-- There are few hits near a given time. -/
theorem dmaj_hits_card (hreg : M.IsURegularTrajectoryOn univ q v) (hv : v 0 ∈ M.velSpace)
    (hv1 : M.massNorm (v 0) = 1) {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀)
    {δ : ℝ} (hδ : 0 < δ) (hδε : 4 * δ ≤ ε₀ / 2) {S : Finset ℝ} {b : ℝ} (hb : 0 < b)
    (hS : ∀ a ∈ S, 0 < a ∧ M.IsHit q a ∧ |b - a| ≤ δ) : S.card ≤ N₀ := by
  obtain ⟨F, hF, hF'⟩ := Comi.comi_few_hits hε₀ hcoll one_pos (c := max 0 (b - 2 * δ))
    (d := b + 2 * δ) (fun u _ => dmaj_reg hreg u) hv (by rw [hv1]; norm_num)
    (by rw [hv1]; norm_num) (le_max_left _ _) (max_lt (by linarith) (by linarith))
    (by have := le_max_right 0 (b - 2 * δ); linarith)
  refine (Finset.card_le_card fun a ha => ?_).trans hF
  obtain ⟨h1, h2, h3⟩ := hS a ha
  rw [abs_le] at h3
  exact hF' a h2 (max_lt h1 (by linarith)) (by linarith)

end Hits

/-! ### Sums over finite sets of hits -/

section Sums

/-- The smallest normal speed near a hit, cut at one. -/
theorem dmaj_exists_min {H : Finset ℝ} {σ : ℝ → ℝ} {K δ : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ)
    (hσ : ∀ a ∈ H, 0 < σ a ∧ σ a ≤ K) :
    ∃ g : ℝ → ℝ, ∀ a ∈ H, 0 < g a ∧ g a ≤ 1 ∧ (∀ a' ∈ H, |a' - a| ≤ δ → g a ≤ σ a') ∧
      g a ^ (-(3 / 2) : ℝ) ≤ K ^ (3 / 2 : ℝ) *
        ∑ a' ∈ H.filter (fun a' => |a' - a| ≤ δ), σ a' ^ (-(3 / 2) : ℝ) := by
  have key : ∀ a : ℝ, ∃ x : ℝ, a ∈ H → 0 < x ∧ x ≤ 1 ∧ (∀ a' ∈ H, |a' - a| ≤ δ → x ≤ σ a') ∧
      x ^ (-(3 / 2) : ℝ) ≤ K ^ (3 / 2 : ℝ) *
        ∑ a' ∈ H.filter (fun a' => |a' - a| ≤ δ), σ a' ^ (-(3 / 2) : ℝ) := by
    intro a
    by_cases ha : a ∈ H
    · have hK0 : 0 < K := by linarith
      obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (H.filter fun a' => |a' - a| ≤ δ) σ
        ⟨a, Finset.mem_filter.2 ⟨ha, by simpa using hδ.le⟩⟩
      obtain ⟨h1, h2⟩ := hσ m (Finset.mem_filter.1 hm).1
      refine ⟨min 1 (σ m), fun _ => ⟨lt_min one_pos h1, min_le_left _ _, fun a' ha' h =>
        (min_le_right _ _).trans (hmin a' (Finset.mem_filter.2 ⟨ha', h⟩)), ?_⟩⟩
      have h3 : σ m / K ≤ min 1 (σ m) := le_min ((div_le_one hK0).2 h2) (div_le_self h1.le hK)
      calc min 1 (σ m) ^ (-(3 / 2) : ℝ) ≤ (σ m / K) ^ (-(3 / 2) : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by norm_num)
        _ = K ^ (3 / 2 : ℝ) * σ m ^ (-(3 / 2) : ℝ) := by
            rw [Real.div_rpow h1.le hK0.le, Real.rpow_neg hK0.le, div_inv_eq_mul, mul_comm]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.single_le_sum (f := fun a' => σ a' ^ (-(3 / 2) : ℝ))
              (fun a' ha' => (Real.rpow_pos_of_pos (hσ a' (Finset.mem_filter.1 ha').1).1 _).le) hm
    · exact ⟨0, fun h => absurd h ha⟩
  choose g hg using key
  exact ⟨g, hg⟩

/-- Every hit is counted a bounded number of times, and the weights at near hits are comparable. -/
theorem dmaj_sum_swap {H : Finset ℝ} {σ g w : ℝ → ℝ} {K δ B : ℝ} {N₀ : ℕ} (hK : 0 ≤ K)
    (hB : 0 ≤ B) (hσ : ∀ a ∈ H, 0 < σ a) (hw : ∀ a, 0 ≤ w a)
    (hg : ∀ a ∈ H, g a ^ (-(3 / 2) : ℝ) ≤ K *
      ∑ a' ∈ H.filter (fun a' => |a' - a| ≤ δ), σ a' ^ (-(3 / 2) : ℝ))
    (hcard : ∀ a' ∈ H, (H.filter fun a => |a' - a| ≤ δ).card ≤ N₀)
    (hnear : ∀ a ∈ H, ∀ a' ∈ H, |a' - a| ≤ δ → w a ≤ B * w a') :
    ∑ a ∈ H, w a * g a ^ (-(3 / 2) : ℝ) ≤
      N₀ * (K * B) * ∑ a ∈ H, w a * σ a ^ (-(3 / 2) : ℝ) := by
  have hσ' : ∀ a ∈ H, 0 ≤ σ a ^ (-(3 / 2) : ℝ) := fun a ha => (Real.rpow_pos_of_pos (hσ a ha) _).le
  calc ∑ a ∈ H, w a * g a ^ (-(3 / 2) : ℝ)
      ≤ ∑ a ∈ H, ∑ a' ∈ H, if |a' - a| ≤ δ then K * w a * σ a' ^ (-(3 / 2) : ℝ) else 0 := by
        refine Finset.sum_le_sum fun a ha => ?_
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        calc w a * g a ^ (-(3 / 2) : ℝ) ≤ w a * (K * _) :=
              mul_le_mul_of_nonneg_left (hg a ha) (hw a)
          _ = _ := by ring
    _ = ∑ a' ∈ H, ∑ a ∈ H.filter (fun a => |a' - a| ≤ δ), K * w a * σ a' ^ (-(3 / 2) : ℝ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a' _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ a' ∈ H, N₀ * (K * B) * (w a' * σ a' ^ (-(3 / 2) : ℝ)) := by
        refine Finset.sum_le_sum fun a' ha' => ?_
        have h1 : ∀ a ∈ H.filter (fun a => |a' - a| ≤ δ), K * w a * σ a' ^ (-(3 / 2) : ℝ) ≤
            K * B * (w a' * σ a' ^ (-(3 / 2) : ℝ)) := by
          intro a ha
          rw [Finset.mem_filter] at ha
          have h2 := hnear a ha.1 a' ha' ha.2
          calc K * w a * σ a' ^ (-(3 / 2) : ℝ) ≤ K * (B * w a') * σ a' ^ (-(3 / 2) : ℝ) := by
                have := hσ' a' ha'
                gcongr
            _ = _ := by ring
        refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
        rw [nsmul_eq_mul]
        have h3 : 0 ≤ K * B * (w a' * σ a' ^ (-(3 / 2) : ℝ)) :=
          mul_nonneg (mul_nonneg hK hB) (mul_nonneg (hw a') (hσ' a' ha'))
        have h4 : ((H.filter fun a => |a' - a| ≤ δ).card : ℝ) ≤ N₀ := by exact_mod_cast hcard a' ha'
        calc _ ≤ (N₀ : ℝ) * (K * B * (w a' * σ a' ^ (-(3 / 2) : ℝ))) :=
              mul_le_mul_of_nonneg_right h4 h3
          _ = N₀ * (K * B) * (w a' * σ a' ^ (-(3 / 2) : ℝ)) := by ring
    _ = _ := by rw [Finset.mul_sum]

/-- A sum over the hits, sorted by the steps of a sequence of times. -/
theorem dmaj_sum_steps {H : Finset ℝ} {Hit : ℝ → Prop} {σ : ℝ → ℝ} {h₀ θ : ℝ} {c : ℕ → ℕ}
    {G : ℕ → ℝ≥0∞} (hh : 0 < h₀) (hθ : 0 < θ) (hH : ∀ a ∈ H, 0 ≤ a ∧ Hit a)
    (hσ : ∀ a, 0 ≤ a → Hit a → 0 < σ a)
    (hfin : ∀ k : ℕ, {a ∈ Ico 0 h₀ | Hit (k * h₀ + a)}.Finite)
    (hG : ∀ k : ℕ, ENNReal.ofReal
      (∑ᶠ a ∈ {a ∈ Ico 0 h₀ | Hit (k * h₀ + a)}, σ (k * h₀ + a) ^ (-(3 / 2) : ℝ)) ≤ G k) :
    ENNReal.ofReal (∑ a ∈ H, θ ^ c ⌊a / h₀⌋₊ * σ a ^ (-(3 / 2) : ℝ)) ≤
      ∑' k : ℕ, ENNReal.ofReal θ ^ c k * G k := by
  classical
  have hpos : ∀ a, 0 ≤ a → Hit a → 0 ≤ σ a ^ (-(3 / 2) : ℝ) := fun a h h' =>
    (Real.rpow_pos_of_pos (hσ a h h') _).le
  rw [← Finset.sum_fiberwise_of_maps_to (t := H.image fun a => ⌊a / h₀⌋₊)
    (g := fun a => ⌊a / h₀⌋₊) (fun a ha => Finset.mem_image_of_mem _ ha),
    ENNReal.ofReal_sum_of_nonneg fun k _ => Finset.sum_nonneg fun a ha =>
      mul_nonneg (by positivity) (hpos a (hH a (Finset.mem_filter.1 ha).1).1
        (hH a (Finset.mem_filter.1 ha).1).2)]
  refine (Finset.sum_le_sum fun k _ => ?_).trans (sum_le_tsum _)
  have h1 : ∑ a ∈ H.filter (fun a => ⌊a / h₀⌋₊ = k), θ ^ c ⌊a / h₀⌋₊ * σ a ^ (-(3 / 2) : ℝ) =
      θ ^ c k * ∑ a ∈ H.filter (fun a => ⌊a / h₀⌋₊ = k), σ a ^ (-(3 / 2) : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2]
  rw [h1, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hθ.le]
  refine mul_le_mul_right ?_ _
  refine (ENNReal.ofReal_le_ofReal ?_).trans (hG k)
  rw [finsum_mem_eq_finite_toFinset_sum _ (hfin k)]
  have hkh : (0 : ℝ) ≤ k * h₀ := by positivity
  rw [← Finset.sum_image (f := fun a => σ a ^ (-(3 / 2) : ℝ)) (g := fun a => k * h₀ + a)
    fun a _ b _ h => add_left_cancel h]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun a ha _ => ?_
  · obtain ⟨h2, h3⟩ := Finset.mem_filter.1 ha
    obtain ⟨h4, h5⟩ := hH a h2
    have h6 : 0 ≤ a / h₀ := by positivity
    have h7 := Nat.floor_le h6
    have h8 := Nat.lt_floor_add_one (a / h₀)
    rw [h3] at h7 h8
    rw [le_div_iff₀ hh] at h7
    rw [div_lt_iff₀ hh] at h8
    rw [Finset.mem_image]
    refine ⟨a - k * h₀, ?_, by ring⟩
    rw [Set.Finite.mem_toFinset]
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rwa [add_sub_cancel]
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    rw [Set.Finite.mem_toFinset] at hb
    exact hpos _ (by linarith [hb.1.1]) hb.2

end Sums

/-! ### The distortion along a normalized orbit -/

theorem dmaj_near {c : ℕ → ℕ} (hc : ∀ n, c n ≤ c (n + 1) ∧ c (n + 1) ≤ c n + 1) {h₀ δ a a' : ℝ}
    (hh : 0 < h₀) (hδh : δ ≤ h₀) (ha : 0 < a) (h : |a' - a| ≤ δ) :
    c ⌊a' / h₀⌋₊ ≤ c ⌊a / h₀⌋₊ + 1 := by
  have hmono : Monotone c := monotone_nat_of_le_succ fun n => (hc n).1
  have h1 : a' / h₀ ≤ a / h₀ + 1 := by
    rw [div_add_one hh.ne', div_le_div_iff_of_pos_right hh]
    linarith [(abs_le.1 h).2]
  have h2 := Nat.floor_le_floor h1
  rw [Nat.floor_add_one (by positivity)] at h2
  exact (hmono h2).trans (hc _).2

/-- The distortion along the orbit of a normalized state, with the number of visits `c` to the states
with a sufficient window and a bound `G` for the sums over the hits during the steps. -/
theorem dmaj_orbit_bound (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) {N₀ : ℕ} {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀) {κ θ L δ h₀ : ℝ} (hκ : 0 < κ)
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hL : 0 < L) (hδ : 0 < δ) (hδε : 4 * δ ≤ ε₀ / 2) (hLh : L ≤ h₀)
    (hδh : δ ≤ h₀) :
    ∃ C₁ ≥ (0 : ℝ), ∃ C₂ ≥ (0 : ℝ), ∀ (q v : ℝ → Conf ι ν) (t : ℝ) (ξ : Conf ι ν × Conf ι ν)
      (Vis : ℕ → Prop) (c : ℕ → ℕ) (G : ℕ → ℝ≥0∞), M.IsURegularTrajectoryOn univ q v →
      v 0 ∈ M.velSpace → M.kinetic (v 0) = 1 / 2 → δ ≤ t → (q 0, v 0) ∈ M.regularTo t →
      (∀ u ∈ Icc 0 δ, M.UStrict (q 0 + u • v 0)) → (∀ A, M.IsTangent q v t A → (A ξ).1 = 0) →
      (∀ i : ℕ, 1 ≤ i → Vis i → M.WindowBound κ θ L q v (i * h₀)) → c 0 = 0 →
      (∀ n, (Vis (n + 1) ∧ c (n + 1) = c n + 1) ∨ (¬ Vis (n + 1) ∧ c (n + 1) = c n)) →
      (∀ σ, IsHitSpeed M q v σ → ∀ k : ℕ, ENNReal.ofReal
        (∑ᶠ a ∈ {a ∈ Ico 0 h₀ | M.IsHit q (k * h₀ + a)}, σ (k * h₀ + a) ^ (-(3 / 2) : ℝ)) ≤ G k) →
      ENNReal.ofReal |fderiv ℝ (fun y => Real.log (posJac M t y)) (q 0, v 0) ξ| ≤
        ENNReal.ofReal (C₁ * M.massNorm (ξ.1 - noncShift M ξ.1)) +
          ENNReal.ofReal (C₂ * M.massNorm (ξ.1 - noncShift M ξ.1)) *
            ∑' k : ℕ, ENNReal.ofReal θ ^ c k * G k := by
  obtain ⟨C, hC, hmain⟩ := log_posJac_deriv_le (M := M) hν hN hε₀ hcoll (κ := κ) (θ := θ) hκ hL hδ
  obtain ⟨C', hC', hnorm⟩ := stab_norm_sq_le (M := M)
  set K : ℝ := max 1 (2 * M.radius * (2 * √C')) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hθ0 := hθ.1
  have hh : 0 < h₀ := hL.trans_le hLh
  refine ⟨Module.finrank ℝ (Conf ι ν) / δ, by positivity,
    C * ((θ ^ 2)⁻¹ * 2 * (N₀ * (K ^ (3 / 2 : ℝ) * θ⁻¹))), by positivity, ?_⟩
  intro q v t ξ Vis c G hreg hZ hkin hδt hx hfree hfoc hVis hc0 hc hG
  have ht : 0 < t := hδ.trans_le hδt
  have hV1 : M.massInner (v 0) (v 0) = 1 := by unfold kinetic at hkin; linarith
  have hVn : M.massNorm (v 0) = 1 := by rw [massNorm, hV1, Real.sqrt_one]
  have hc' : ∀ n, c n ≤ c (n + 1) ∧ c (n + 1) ≤ c n + 1 := fun n => by
    rcases hc n with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  -- the decomposition of the vector
  obtain ⟨hs0, s, l, hF, hT⟩ := id hx
  have hA : M.IsTangent q v t (tangentMap (q 0) (v 0) s l) := ⟨s, l, hF, hT, rfl⟩
  obtain ⟨b, α, ξ', hb, hξ, hα, hξn, hξZ, hξV, hξf⟩ := dmaj_focus_split hF hZ hV1 (hfoc _ hA)
  rw [hT] at hξ
  set m := M.massNorm (ξ.1 - noncShift M ξ.1) with hm
  have hm0 : 0 ≤ m := rate_massNorm_nonneg _
  obtain ⟨hξZ2, hξV2⟩ := dmaj_focus_perp hF hξZ hξV hξf
  obtain ⟨hdiff, hflow⟩ := log_posJac_flow_deriv_le hδ hδt hx hfree
  have hnull := dmaj_fderiv_null hx hdiff hb
    (b' := -(t⁻¹ • b)) (by rw [← neg_smul]; exact noncNull_smul _ hb)
  -- the hits
  have hfree0 : M.IsFree q 0 := fun e n h => Comi.comi_not_hit_of_strict hs0 ⟨e, n, h⟩
  have hfreet : M.IsFree q t := by
    have h1 := Follows.stab_strict_end l _ _ _ hF
    rw [Follows.stab_endState_eq (fun u _ => hreg u trivial) hs0 hF, hT] at h1
    exact fun e n h => Comi.comi_not_hit_of_strict h1 ⟨e, n, h⟩
  obtain ⟨σ, hσ, hσ'⟩ := dmaj_exists_hitSpeed hreg
  have hσK : ∀ a, 0 < a → M.IsHit q a → 0 < σ a ∧ σ a ≤ K := fun a ha hH => by
    obtain ⟨h1, h2⟩ := hσ' a hH
    refine ⟨h1, h2.trans (le_trans ?_ (le_max_right _ _))⟩
    have h3 : ‖v a‖ ≤ √C' := by
      refine Real.le_sqrt_of_sq_le ((hnorm (v a)).trans ?_)
      rw [← rate_massNorm_sq, dmaj_speed hreg hZ ha, hVn]
      simp
    have := M.radius_pos
    gcongr
  have hfin := dmaj_hits_finite hreg hZ hVn hε₀ hcoll t
  set H := hfin.toFinset with hH
  have hmem : ∀ a, a ∈ H ↔ a ∈ Ioo 0 t ∧ M.IsHit q a := fun a => hfin.mem_toFinset
  obtain ⟨g, hg⟩ := dmaj_exists_min (H := H) (σ := σ) hK1 hδ fun a ha =>
    hσK a ((hmem a).1 ha).1.1 ((hmem a).1 ha).2
  set w : ℝ → ℝ := fun a => θ ^ c ⌊a / h₀⌋₊ with hw
  have hw0 : ∀ a, 0 ≤ w a := fun a => by positivity
  -- the derivative along the focusing vector
  have h1 := hmain (q 0, ⟨v 0, hZ⟩) q v t σ g (fun a => (θ ^ 2)⁻¹ * M.massNorm ξ'.1 * w a) ξ' hkin ht
    ⟨fun u _ => hreg u trivial, rfl, rfl⟩ hfreet hfree hξZ hξV
    (fun A hA' => by rw [hA'.stab_unique hA]; exact hξf) hσ
    (fun a ha hHa => by
      obtain ⟨g1, g2, g3, -⟩ := hg a ((hmem a).2 ⟨ha, hHa⟩)
      exact ⟨g1, g2, fun a' ha' hHa' h => g3 a' ((hmem a').2 ⟨ha', hHa'⟩) h⟩)
    (fun a ha _ => dmaj_size hreg hfree0 hθ hL hLh hδh hA hξf hξZ hξZ2 hξV hξV2 hVis hc0 hc
      ha.1.le ha.2)
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← hH] at h1
  have h2 := dmaj_sum_swap (H := H) (σ := σ) (g := g) (w := w) (K := K ^ (3 / 2 : ℝ)) (δ := δ)
    (B := θ⁻¹) (N₀ := N₀) (by positivity) (by positivity)
    (fun a ha => (hσK a ((hmem a).1 ha).1.1 ((hmem a).1 ha).2).1) hw0
    (fun a ha => (hg a ha).2.2.2)
    (fun a' ha' => dmaj_hits_card hreg hZ hVn hε₀ hcoll hδ hδε ((hmem a').1 ha').1.1 fun a ha => by
      obtain ⟨g1, g2⟩ := Finset.mem_filter.1 ha
      exact ⟨((hmem a).1 g1).1.1, ((hmem a).1 g1).2, g2⟩)
    (fun a ha a' ha' h => by
      have h3 := dmaj_near hc' hh hδh ((hmem a).1 ha).1.1 h
      have h4 := pow_le_pow_of_le_one hθ0.le hθ.2.le h3
      rw [pow_succ] at h4
      rw [hw, inv_mul_eq_div, le_div_iff₀ hθ0]
      exact h4)
  have h3 := dmaj_sum_steps (H := H) (Hit := M.IsHit q) (σ := σ) (c := c) (G := G) hh hθ0
    (fun a ha => ⟨((hmem a).1 ha).1.1.le, ((hmem a).1 ha).2⟩) (fun a _ ha => (hσ' a ha).1)
    (fun k => by
      refine ((dmaj_hits_finite hreg hZ hVn hε₀ hcoll (k * h₀ + h₀)).preimage
        ((add_right_injective (k * h₀)).injOn)).subset ?_
      rintro a ⟨⟨g1, g2⟩, g3⟩
      have g4 : 0 ≤ (k : ℝ) * h₀ := by positivity
      refine ⟨⟨lt_of_le_of_ne (by linarith) fun g5 => ?_, by linarith⟩, g3⟩
      have g6 : (k : ℝ) * h₀ + a = 0 := g5.symm
      rw [g6] at g3
      exact Comi.comi_not_hit_of_strict hs0 g3) (hG σ hσ)
  set S := ∑ a ∈ H, w a * σ a ^ (-(3 / 2) : ℝ) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a ha => mul_nonneg (hw0 a)
    (Real.rpow_pos_of_pos (hσK a ((hmem a).1 ha).1.1 ((hmem a).1 ha).2).1 _).le
  -- the conclusion
  have h4 : |fderiv ℝ (fun y => Real.log (posJac M t y)) (q 0, v 0) ξ| ≤
      Module.finrank ℝ (Conf ι ν) / δ * m +
        C * ((θ ^ 2)⁻¹ * 2 * (N₀ * (K ^ (3 / 2 : ℝ) * θ⁻¹))) * m * S := by
    rw [hξ, map_add, map_add, map_smul, hnull, zero_add, smul_eq_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ (h1.trans ?_))
    · rw [abs_mul, mul_comm (_ / δ)]
      exact mul_le_mul hα hflow (abs_nonneg _) hm0
    · have h5 : ∑ a ∈ H, (θ ^ 2)⁻¹ * M.massNorm ξ'.1 * w a * g a ^ (-(3 / 2) : ℝ) =
          (θ ^ 2)⁻¹ * M.massNorm ξ'.1 * ∑ a ∈ H, w a * g a ^ (-(3 / 2) : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [h5]
      calc C * ((θ ^ 2)⁻¹ * M.massNorm ξ'.1 * ∑ a ∈ H, w a * g a ^ (-(3 / 2) : ℝ))
          ≤ C * ((θ ^ 2)⁻¹ * M.massNorm ξ'.1 * (N₀ * (K ^ (3 / 2 : ℝ) * θ⁻¹) * S)) := by
            have := rate_massNorm_nonneg (M := M) ξ'.1
            gcongr
        _ ≤ C * ((θ ^ 2)⁻¹ * (2 * m) * (N₀ * (K ^ (3 / 2 : ℝ) * θ⁻¹) * S)) := by gcongr
        _ = _ := by ring
  refine (ENNReal.ofReal_le_ofReal h4).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add le_rfl ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right h3 _

/-! ### Windows at the visits -/

/-- The tangent maps do not change under the translations of the unfolded torus. -/
theorem dmaj_tangent_translate {h : Conf ι ν} (hh : h ∈ M.utranslations) (l : List (M.Contact × ℝ)) :
    ∀ (q V : Conf ι ν) (s : ℝ), Follows q V s l → ∃ l' : List (M.Contact × ℝ),
      Follows (q + h) V s l' ∧ totalTime s l' = totalTime s l ∧
        tangentMap (q + h) V s l' = tangentMap q V s l := by
  obtain ⟨f, hf⟩ := Letr.letr_contact_perm (M := M) hh
  have hpos : ∀ (q V : Conf ι ν) (u : ℝ), q + h + u • V = q + u • V + h := fun q V u => by abel
  induction l with
  | nil =>
    rintro q V s ⟨h1, h2⟩
    refine ⟨[], ⟨h1, fun u hu => ?_⟩, rfl, rfl⟩
    rw [hpos]
    exact Letr.letr_ustrict_translation hh (h2 u hu)
  | cons a l ih =>
    rintro q V s ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨l', g1, g2, g3⟩ := ih _ _ _ h5
    have he : (f.symm a.1).e = a.1.e := by
      have := (hf (f.symm a.1) 0).1
      rwa [Equiv.apply_symm_apply, eq_comm] at this
    have hr : ∀ x : Conf ι ν, (f.symm a.1).rel (x + h) = a.1.rel x := fun x => by
      rw [(hf _ _).2, Equiv.apply_symm_apply]
    have hout : ∀ x W : Conf ι ν, (f.symm a.1).out (x + h) W = a.1.out x W := fun x W => by
      rw [Contact.out, Contact.out, hr, he]
    have htan : ∀ x W : Conf ι ν, (f.symm a.1).tangent (x + h) W = a.1.tangent x W := fun x W => by
      unfold Contact.tangent Contact.kick Contact.contactVar Contact.hitVar
      rw [hr, he]
    refine ⟨(f.symm a.1, a.2) :: l', ⟨h1, fun u hu => ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [hpos]
      exact Letr.letr_ustrict_translation hh (h2 u hu)
    · change (f.symm a.1).Only (q + h + s • V)
      rw [hpos]
      refine ⟨by rw [hr]; exact h3.1, fun c' hc' => ?_⟩
      rw [(hf c' _).2]
      exact h3.2 _ fun h0 => hc' (by rw [← h0, Equiv.symm_apply_apply])
    · change inner ℝ ((f.symm a.1).rel (q + h + s • V)) ((f.symm a.1).e.relVel V) < 0
      rw [hpos, hr, he]
      exact h4
    · change Follows (q + h + s • V) ((f.symm a.1).out (q + h + s • V) V) a.2 l'
      rw [hpos, hout]
      exact g1
    · rw [totalTime_cons, totalTime_cons, g2]
    · change (tangentMap (q + h + s • V) ((f.symm a.1).out (q + h + s • V) V) a.2 l').comp
        (((f.symm a.1).tangent (q + h + s • V) V).comp (freeMap ι ν s)) = _
      rw [hpos, hout, htan, g3]
      rfl

/-- When the orbit is at some time at a lattice translate of a state with a sufficient window, it has
this window at that time. -/
theorem dmaj_window_visit {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn univ q v)
    {κ θ L : ℝ} {y : M.LState}
    (hy : ∀ q v, M.Through (Icc 0 L) q v y → M.WindowBound κ θ L q v 0) {r : ℝ}
    (h1 : M.uproj y.1 = M.uproj (q r)) (h2 : y.2.1 = v r) : M.WindowBound κ θ L q v r := by
  have hh : -(q r) + y.1 ∈ M.utranslations := QuotientAddGroup.eq.1 h1.symm
  set h := -(q r) + y.1 with hdef
  have hreg' : ∀ u, M.RegularAt (fun w => shift q r w + h) (shift v r) u := fun u =>
    Letr.letr_regularAt_translation hh (Comi.comi_regularAt_shift (dmaj_reg hreg _))
  have hfree : ∀ u, M.IsFree (fun w => shift q r w + h) u → M.IsFree q (r + u) := by
    intro u hu e n hen
    have h3 := Comi.comi_strict_of_not_hit (hreg' u) fun ⟨e, n, h⟩ => hu e n h
    have h4 := (Comp.comp_strict_congr (Comp.comp_uproj_add (q := shift q r u) hh)).1 h3
    exact Comi.comi_not_hit_of_strict (q := q) (t := r + u) h4 ⟨e, n, hen⟩
  obtain ⟨g1, g2, g3⟩ := hy (fun w => shift q r w + h) (shift v r)
    ⟨(regularOn_iff _ _ _).2 fun u _ => hreg' u, by simp [shift, hdef], by simp [shift, h2]⟩
  have g1' := hfree _ g1
  have g2' := hfree _ g2
  rw [add_zero] at g1'
  rw [zero_add] at g2'
  refine ⟨g1', g2', fun A hA => ?_⟩
  have h0 : shift v r 0 = v r := by simp [shift]
  rw [← h0]
  refine g3 A ?_
  obtain ⟨s, l, hF, hT, hA⟩ := hA
  obtain ⟨l', k1, k2, k3⟩ := dmaj_tangent_translate hh l _ _ _ hF
  have e1 : shift (fun w => shift q r w + h) 0 0 = shift q r 0 + h := by simp [shift]
  have e2 : shift (shift v r) 0 0 = shift v r 0 := by simp [shift]
  refine ⟨s, l', ?_, k2.trans hT, ?_⟩
  · rw [e1, e2]
    exact k1
  · rw [e1, e2, hA]
    exact k3.symm

/-! ### Almost all states -/

variable (M) in
/-- The bound `G` for the sum over the hits of the orbit of a state during the time `h`. -/
@[expose] def DmajGraz (h : ℝ) (G : M.UPhase → ℝ≥0∞) (z : M.UPhase) : Prop :=
  ∀ (q v : ℝ → Conf ι ν) (σ : ℝ → ℝ), M.IsURegularTrajectoryOn univ q v →
    M.uproj (q 0) = z.1 → v 0 = z.2.1 → IsHitSpeed M q v σ →
    ENNReal.ofReal (∑ᶠ a ∈ {a ∈ Ico 0 h | M.IsHit q a}, σ a ^ (-(3 / 2) : ℝ)) ≤ G z

theorem dmaj_ae_good (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {T : ℝ → M.UPhase → M.UPhase}
    (hT : M.IsUBilliardFlow T) {h : ℝ} {G : M.UPhase → ℝ≥0∞}
    (hG : ∀ᵐ z ∂M.uliouville, DmajGraz M h G z) :
    ∀ᵐ z ∂M.uliouville, Letr.LetrGood T z ∧ ∀ k : ℕ, (T h)^[k] z = T (k * h) z ∧
      DmajGraz M h G ((T h)^[k] z) := by
  have hf := fun t => flow_measurePreserving hν hN hT t
  have hgood : ∀ᵐ z ∂M.uliouville, Letr.LetrGood T z := hT.trajectory
  refine hgood.and (ae_all_iff.2 fun k => Filter.Eventually.and ?_ ?_)
  · induction k with
    | zero =>
      filter_upwards [hgood] with z hz
      rw [Function.iterate_zero, Nat.cast_zero, zero_mul, hz.1]
      rfl
    | succ k ih =>
      filter_upwards [ih, Liou.flo_ae_add hT (hf (k * h)) h] with z h1 h2
      rw [Function.iterate_succ_apply', h1, h2]
      congr 1
      push_cast
      ring
  · exact ((hf h).iterate k).quasiMeasurePreserving.ae hG

theorem dmaj_measurable_tsum {X : Type*} [MeasurableSpace X] {F : ℕ → X → ℝ≥0∞}
    (h : ∀ k, Measurable (F k)) : Measurable fun x => ∑' k, F k x := by
  simp_rw [ENNReal.tsum_eq_iSup_nat]
  exact Measurable.iSup fun n => Finset.measurable_sum _ fun k _ => h k

/-- The sum over all steps, weighted with a power of the contraction factor, is integrable. -/
theorem dmaj_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → X} (hf : MeasurePreserving f μ μ) {U : Set X} (hU : MeasurableSet U) {G : X → ℝ≥0∞}
    (hG : Measurable G) (hGi : ∫⁻ x, G x ∂μ ≠ ⊤) {θ : ℝ≥0∞} (hθ : θ < 1) :
    ∫⁻ x in U, ∑' k : ℕ, θ ^ visitCount f U k x * G (f^[k] x) ∂μ ≠ ⊤ := by
  classical
  have hvis := fun k => dmaj_measurable_visit hf.measurable hU k
  have hterm : ∀ l k : ℕ, Measurable fun x => if visitCount f U k x = l then G (f^[k] x) else 0 :=
    fun l k => Measurable.ite (hvis k (measurableSet_singleton l))
      (hG.comp (hf.measurable.iterate k)) measurable_const
  have h1 : ∀ x, ∑' k : ℕ, θ ^ visitCount f U k x * G (f^[k] x) =
      ∑' l : ℕ, θ ^ l * ∑' k : ℕ, if visitCount f U k x = l then G (f^[k] x) else 0 := by
    intro x
    simp_rw [← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun k => ?_
    rw [tsum_eq_single (visitCount f U k x) fun l hl => by rw [ite_eq_right hl.symm, mul_zero]]
    rw [ite_eq_left rfl]
  simp_rw [h1]
  rw [lintegral_tsum fun l => ((dmaj_measurable_tsum (hterm l)).const_mul _).aemeasurable]
  have h2 : ∀ l : ℕ, ∫⁻ x in U, θ ^ l * ∑' k : ℕ,
      (if visitCount f U k x = l then G (f^[k] x) else 0) ∂μ ≤ θ ^ l * ∫⁻ x, G x ∂μ := by
    intro l
    rw [lintegral_const_mul _ (dmaj_measurable_tsum (hterm l))]
    exact mul_le_mul_right (lintegral_epoch_le hf hU hG l) _
  refine ((tsum_le_tsum h2).trans_lt ?_).ne
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (tsub_pos_of_lt hθ)) hGi.lt_top

/-! ### States with an arbitrary total momentum -/

theorem dmaj_internalFun (V : Conf ι ν) : M.internalFun V = V - noncShift M V := by
  funext i
  ext s
  rfl

theorem dmaj_internal_coe (V : Conf ι ν) : (M.internal V : Conf ι ν) = V - noncShift M V :=
  dmaj_internalFun V

theorem dmaj_continuous_internal : Continuous (M.internal : Conf ι ν → M.velSpace) := by
  refine Continuous.subtype_mk ?_ _
  have h : (M.internalFun : Conf ι ν → Conf ι ν) = fun V => V - noncShift M V :=
    funext dmaj_internalFun
  rw [h]
  exact continuous_id.sub continuous_noncShift

variable (M) in
/-- The state without the common drift as a linear function. -/
noncomputable def dmajRest : (Conf ι ν × Conf ι ν) →ₗ[ℝ] M.LState where
  toFun := M.restState
  map_add' x y := by
    refine Prod.ext rfl (Subtype.ext ?_)
    have h := noncShift_add_smul (M := M) 1 x.2 y.2
    rw [one_smul, one_smul] at h
    change (M.internal (x.2 + y.2) : Conf ι ν) = (M.internal x.2 : Conf ι ν) + M.internal y.2
    rw [dmaj_internal_coe, dmaj_internal_coe, dmaj_internal_coe, h]
    abel
  map_smul' r x := by
    refine Prod.ext rfl (Subtype.ext ?_)
    have h := noncShift_add_smul (M := M) r x.2 0
    rw [add_zero, noncShift_eq_zero (V := (0 : Conf ι ν)) M.velSpace.zero_mem, add_zero] at h
    change (M.internal (r • x.2) : Conf ι ν) = r • (M.internal x.2 : Conf ι ν)
    rw [dmaj_internal_coe, dmaj_internal_coe, h, smul_sub]

theorem dmaj_ae_rest {Q : M.LState → Prop}
    (h : ∀ᵐ y ∂(Measure.addHaar : Measure M.LState), Q y) :
    ∀ᵐ x ∂(Measure.addHaar : Measure (Conf ι ν × Conf ι ν)), Q (M.restState x) := by
  obtain ⟨s, hs, hsm, hsQ⟩ := h.exists_measurable_mem
  have hsurj : Function.Surjective (dmajRest M) := by
    rintro ⟨a, V⟩
    refine ⟨(a, V), Prod.ext rfl (Subtype.ext ?_)⟩
    change (M.internal V.1 : Conf ι ν) = V.1
    rw [dmaj_internal_coe, noncShift_eq_zero V.2, sub_zero]
  have h1 := (ae_comp_linearMap_mem_iff (dmajRest M)
    (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) (Measure.addHaar : Measure M.LState) hsurj
    hsm).2 hs
  filter_upwards [h1] with x hx
  exact hsQ _ hx

/-- The estimate for one state, whose orbit without the common drift and with the speed one is known at
all times. -/
theorem dmaj_state_bound {κ θ L δ h₀ C₁ C₂ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hbound : ∀ (q v : ℝ → Conf ι ν) (t : ℝ) (ξ : Conf ι ν × Conf ι ν)
      (Vis : ℕ → Prop) (c : ℕ → ℕ) (G : ℕ → ℝ≥0∞), M.IsURegularTrajectoryOn univ q v →
      v 0 ∈ M.velSpace → M.kinetic (v 0) = 1 / 2 → δ ≤ t → (q 0, v 0) ∈ M.regularTo t →
      (∀ u ∈ Icc 0 δ, M.UStrict (q 0 + u • v 0)) → (∀ A, M.IsTangent q v t A → (A ξ).1 = 0) →
      (∀ i : ℕ, 1 ≤ i → Vis i → M.WindowBound κ θ L q v (i * h₀)) → c 0 = 0 →
      (∀ n, (Vis (n + 1) ∧ c (n + 1) = c n + 1) ∨ (¬ Vis (n + 1) ∧ c (n + 1) = c n)) →
      (∀ σ, IsHitSpeed M q v σ → ∀ k : ℕ, ENNReal.ofReal
        (∑ᶠ a ∈ {a ∈ Ico 0 h₀ | M.IsHit q (k * h₀ + a)}, σ (k * h₀ + a) ^ (-(3 / 2) : ℝ)) ≤ G k) →
      ENNReal.ofReal |fderiv ℝ (fun y => Real.log (posJac M t y)) (q 0, v 0) ξ| ≤
        ENNReal.ofReal (C₁ * M.massNorm (ξ.1 - noncShift M ξ.1)) +
          ENNReal.ofReal (C₂ * M.massNorm (ξ.1 - noncShift M ξ.1)) *
            ∑' k : ℕ, ENNReal.ofReal θ ^ c k * G k)
    {T : ℝ → M.UPhase → M.UPhase} {O : Set M.LState}
    (hO : ∀ y ∈ O, ∀ q v, M.Through (Icc 0 L) q v y → M.WindowBound κ θ L q v 0)
    {G : M.UPhase → ℝ≥0∞} {x : Conf ι ν × Conf ι ν} (hc : 1 / 2 ≤ M.speed x)
    (hgood : Letr.LetrGood T (M.toPhase (M.restState x)))
    (hgood' : ∀ k : ℕ, (T h₀)^[k] (M.toPhase (M.restState x)) =
      T (k * h₀) (M.toPhase (M.restState x)) ∧
        DmajGraz M h₀ G ((T h₀)^[k] (M.toPhase (M.restState x))))
    (hfree : ∀ u ∈ Icc 0 δ, M.UStrict (x.1 + u • (M.toUnitSpeed (M.internal x.2)).1)) {t : ℝ}
    (ht : 1 ≤ t) (hx : x ∈ M.regularTo t) {p : Conf ι ν} {ξ : Conf ι ν × Conf ι ν}
    (hξ : fderiv ℝ (twoPoint M t) x ξ = (p, -p)) :
    ENNReal.ofReal |fderiv ℝ (fun y => Real.log (posJac M t y)) x ξ| ≤
      ENNReal.ofReal (C₁ * M.massNorm (p - noncShift M p)) +
        ENNReal.ofReal (C₂ * M.massNorm (p - noncShift M p)) *
          ∑' k : ℕ, ENNReal.ofReal θ ^ visitCount (T h₀) (Prod.map M.uproj id '' O) k
            (M.toPhase (M.restState x)) * G ((T h₀)^[k] (M.toPhase (M.restState x))) := by
  set z := M.toPhase (M.restState x) with hz
  have hc0 : 0 < M.speed x := by linarith
  set μ : ℝ := (M.speed x)⁻¹ with hμ
  have hμ0 : 0 < μ := inv_pos.2 hc0
  -- the normalized state
  set y : M.LState := (x.1, M.toUnitSpeed (M.internal x.2)) with hy
  set k : Conf ι ν := -(μ • noncShift M x.2) with hk
  have hkn : NoncNull M k := by
    rw [hk, ← neg_smul]
    exact noncNull_smul _ (noncNull_shift _)
  have hy2 : y.2.1 = μ • x.2 + k := by
    change (M.massNorm (M.internal x.2).1)⁻¹ • (M.internal x.2 : Conf ι ν) = _
    rw [hk, ← sub_eq_add_neg, ← smul_sub, ← dmaj_internal_coe]
    rfl
  have hin : (M.internal x.2 : Conf ι ν) ≠ 0 := fun h => by
    have h1 : M.speed x = 0 := by
      change M.massNorm (M.internal x.2 : Conf ι ν) = 0
      rw [h, rate_massNorm_zero]
    linarith
  have hkin : M.kinetic y.2.1 = 1 / 2 := nonc_kinetic_unit hin
  have hyn : M.massNorm y.2.1 = 1 := nonc_massNorm_of_kinetic hkin
  have hy0 : y.2 ≠ 0 := fun h => by
    rw [h] at hyn
    change M.massNorm (0 : Conf ι ν) = 1 at hyn
    rw [rate_massNorm_zero] at hyn
    exact zero_ne_one hyn
  have hyz : M.toPhase y = z := by
    refine Prod.ext rfl ?_
    exact Comp.comp_toUnitSpeed_smul (inv_pos.2 (nonc_massNorm_pos hin)) _
  obtain ⟨q, v, hreg, hq0, hv0, hqv⟩ := Letr.letr_exists_lifted hy0 (by rw [hyz]; exact hgood)
  rw [hyn, hyz] at hqv
  simp only [one_mul, one_smul] at hqv
  have hreg' : M.IsURegularTrajectoryOn univ q v := (regularOn_iff _ _ _).2 fun u _ => hreg u
  have hqx : q 0 = x.1 := hq0
  have hvx : v 0 = μ • x.2 + k := hv0.trans hy2
  have hstate : (q 0, v 0) = (x.1, μ • x.2 + k) := by rw [hqx, hvx]
  -- the rescaled horizon
  have ht' : t / μ = M.speed x * t := by rw [hμ, div_inv_eq_mul, mul_comm]
  have hδt : δ ≤ t / μ := by rw [ht']; nlinarith
  have hx' : (x.1, μ • x.2 + k) ∈ M.regularTo (t / μ) := by
    have := (dmaj_posJac_scale hμ0 hx hkn (k' := 0) (fun e => map_zero _)).1
    rwa [add_zero] at this
  have hfree' : ∀ u ∈ Icc 0 δ, M.UStrict (x.1 + u • (μ • x.2 + k)) := by
    rw [← hy2]
    exact hfree
  have hdiff := (log_posJac_flow_deriv_le hδ hδt hx' hfree').1
  -- the vector
  obtain ⟨hs0, s, l, hF, rfl⟩ := id hx
  obtain ⟨Λ, hΛ, hΛ'⟩ := Twop.hasFDerivAt_twoPoint hs0 hF
  rw [hΛ.fderiv, hΛ', Prod.mk.injEq] at hξ
  obtain ⟨hξ1, hξ2⟩ := hξ
  have hfoc : (tangentMap x.1 x.2 s l ξ).1 = 0 := by
    rw [sub_eq_iff_eq_add] at hξ2
    rw [hξ2, hξ1, neg_add_cancel]
  have hF' := (nonc_follows hμ0 l _ _ _ k 0 hkn (fun e => map_zero _) hF).1
  have hfoc' := dmaj_tangent_scale hμ0 l x.1 x.2 s k 0 ξ.1 ξ.2 hkn (fun e => map_zero _)
  rw [add_zero] at hF' hfoc'
  have hA : M.IsTangent q v (totalTime s l / μ)
      (tangentMap x.1 (μ • x.2 + k) (s / μ) (noncScale μ l)) :=
    ⟨s / μ, noncScale μ l, by rw [hqx, hvx]; exact hF', dmaj_scale_totalTime μ s l,
      by rw [hqx, hvx]⟩
  rw [dmaj_fderiv_scale hμ0 (by linarith) hx hkn hdiff, ← hstate, ← hξ1]
  refine hbound q v (totalTime s l / μ) (ξ.1, μ • ξ.2)
    (fun i => (T h₀)^[i] z ∈ Prod.map M.uproj id '' O)
    (fun i => visitCount (T h₀) (Prod.map M.uproj id '' O) i z) (fun i => G ((T h₀)^[i] z)) hreg'
    (by rw [hv0]; exact y.2.2) (by rw [hv0]; exact hkin) hδt (by rw [hstate]; exact hx')
    (by rw [hqx, hvx]; exact hfree') (fun B hB => ?_) (fun i _ hi => ?_) (dmaj_visit_zero _ _ _)
    (fun n => dmaj_visit_succ _ _ n z) fun σ hσ i => ?_
  · rw [hB.stab_unique hA, hfoc']
    exact hfoc
  · obtain ⟨y', hy', hyi⟩ := hi
    rw [(hgood' i).1] at hyi
    refine dmaj_window_visit hreg' (hO y' hy') ?_ ?_
    · rw [(hqv _).1, ← hyi]
      rfl
    · rw [(hqv _).2, ← hyi]
      rfl
  · have h1 := (hgood' i).2 (shift q (i * h₀)) (shift v (i * h₀)) (fun a => σ (i * h₀ + a))
      ((regularOn_iff _ _ _).2 fun u _ => Comi.comi_regularAt_shift (hreg _))
      (by rw [(hgood' i).1, ← (hqv _).1]; simp [shift])
      (by rw [(hgood' i).1, ← (hqv _).2]; simp [shift])
      (fun a e he => hσ (i * h₀ + a) e he)
    exact h1

/-- Near a state with a sufficient window the distortion along the vectors with a fixed spatial part
that fix the final position has an integrable majorant that does not depend on the horizon. -/
theorem exists_distortion_majorant (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) {N₀ : ℕ} {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀) {T : ℝ → M.UPhase → M.UPhase}
    (hT : M.IsUBilliardFlow T) {x₀ : Conf ι ν × Conf ι ν} (hx : M.UStrict x₀.1)
    (hE : M.speed x₀ = 1) (hw : M.HasWindow x₀) (p : Conf ι ν) :
    ∃ ρ > (0 : ℝ), ∃ D : M.UPhase → ℝ≥0∞, Measurable D ∧ ∫⁻ x, D x ∂M.uliouville ≠ ⊤ ∧
      ∀ t ≥ (1 : ℝ), ∀ᵐ x ∂(Measure.addHaar : Measure (Conf ι ν × Conf ι ν)),
        x ∈ Metric.ball x₀ ρ → x ∈ M.regularTo t → ∀ ξ : Conf ι ν × Conf ι ν,
          fderiv ℝ (twoPoint M t) x ξ = (p, -p) →
          ENNReal.ofReal |fderiv ℝ (fun y => Real.log (posJac M t y)) x ξ| ≤
            D (M.toPhase (M.restState x)) := by
  have hfinite := Retu.retu_isFinite M
  have hν1 : 1 ≤ ν := by omega
  -- the state without the drift
  have hW1 : M.massNorm (M.internal x₀.2 : Conf ι ν) = 1 := hE
  have hW0 : M.internal x₀.2 ≠ 0 := fun h => by
    rw [h] at hW1
    change M.massNorm (0 : Conf ι ν) = 1 at hW1
    rw [rate_massNorm_zero] at hW1
    exact zero_ne_one hW1
  set y₀ : M.LState := (x₀.1, M.internal x₀.2) with hy₀
  have hy₀i : y₀ ∈ M.interiorStates := ⟨hx, hW0⟩
  obtain ⟨s₁, l₁, hF₁, hsuff₁⟩ := hw
  have hkn : NoncNull M (-(noncShift M x₀.2)) := by
    rw [← neg_one_smul ℝ]
    exact noncNull_smul _ (noncNull_shift _)
  have hW : (1 : ℝ) • x₀.2 + -(noncShift M x₀.2) = y₀.2.1 := by
    rw [one_smul, ← sub_eq_add_neg, ← dmaj_internal_coe]
  obtain ⟨hF₂, hword⟩ := nonc_follows one_pos l₁ _ _ _ _ 0 hkn (fun e => map_zero _) hF₁
  rw [add_zero, hW] at hF₂ hword
  have hsuff₂ : Word.neutral (wordOf y₀.1 y₀.2.1 (s₁ / 1) (noncScale 1 l₁)) y₀.2.1 =
      Submodule.span ℝ {y₀.2.1} := by
    change Word.neutral (wordOf x₀.1 y₀.2.1 (s₁ / 1) (noncScale 1 l₁)) y₀.2.1 = _
    rw [hword, ← hW, nonc_neutral one_ne_zero hkn, hsuff₁, hW]
    rfl
  set L := totalTime (s₁ / 1) (noncScale 1 l₁) with hLdef
  have hL : 0 < L := hF₂.totalTime_pos
  -- the window, the free start and the constants
  obtain ⟨κ, hκ, θ, hθ, hev⟩ := eventually_windowBound hy₀i hF₂ hLdef.symm hsuff₂
  obtain ⟨O, hO, hOo, hy₀O⟩ := eventually_nhds_iff.1 hev
  obtain ⟨s₀, hs₀, -, hfree⟩ := rate_free_start (V₀ := y₀.2.1) hx
  set δ : ℝ := min (min s₀ (1 / 2)) (ε₀ / 8) with hδdef
  have hδ : 0 < δ := by positivity
  have hδs : δ ≤ s₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδε : 4 * δ ≤ ε₀ / 2 := by linarith [min_le_right (min s₀ (1 / 2)) (ε₀ / 8)]
  obtain ⟨C₁, hC₁, C₂, hC₂, hbound⟩ := dmaj_orbit_bound (M := M) hν hN hε₀ hcoll hκ hθ hL hδ hδε
    (h₀ := L + δ) (by linarith) (by linarith)
  obtain ⟨G, hGm, hGi, hGae⟩ := exists_grazing_majorant hν hN hε₀ hcoll hT (L + δ)
  have hf := flow_measurePreserving hν1 hN hT (L + δ)
  have hgood := dmaj_ae_good hν1 hN hT (h := L + δ) (G := G) hGae
  set U : Set M.UPhase := Prod.map M.uproj id '' O with hU
  have hUo : IsOpen U := (QuotientAddGroup.isOpenMap_coe.prodMap IsOpenMap.id) O hOo
  set m := M.massNorm (p - noncShift M p) with hm
  -- the neighbourhood
  have hspeed : Continuous (M.speed : Conf ι ν × Conf ι ν → ℝ) :=
    rate_continuous_massNorm.comp (continuous_subtypeVal.comp
      ((dmaj_continuous_internal (M := M)).comp continuous_snd))
  have hnorm : ContinuousAt (fun x : Conf ι ν × Conf ι ν =>
      ((x.1, M.toUnitSpeed (M.internal x.2)) : M.LState)) x₀ := by
    refine continuousAt_fst.prodMk ?_
    refine (hspeed.continuousAt.inv₀ (by rw [hE]; exact one_ne_zero)).smul ?_
    exact ((dmaj_continuous_internal (M := M)).comp continuous_snd).continuousAt
  have hnorm₀ : ((x₀.1, M.toUnitSpeed (M.internal x₀.2)) : M.LState) = y₀ := by
    refine Prod.ext rfl ?_
    change (M.massNorm (M.internal x₀.2 : Conf ι ν))⁻¹ • M.internal x₀.2 = M.internal x₀.2
    rw [hW1, inv_one, one_smul]
  have hN1 : ∀ᶠ x in 𝓝 x₀, ((x.1, M.toUnitSpeed (M.internal x.2)) : M.LState) ∈ O := by
    refine hnorm.eventually_mem ?_
    rw [hnorm₀]
    exact hOo.mem_nhds hy₀O
  have hN2 : ∀ᶠ x in 𝓝 x₀, ∀ u ∈ Icc 0 s₀,
      M.UStrict (x.1 + u • (M.toUnitSpeed (M.internal x.2)).1) := by
    have h1 : ContinuousAt (fun x : Conf ι ν × Conf ι ν =>
        (x.1, (M.toUnitSpeed (M.internal x.2) : Conf ι ν))) x₀ :=
      ContinuousAt.comp (g := fun y : M.LState => (y.1, (y.2 : Conf ι ν)))
        (by fun_prop) hnorm
    have h2 : (x₀.1, (M.toUnitSpeed (M.internal x₀.2) : Conf ι ν)) = (x₀.1, y₀.2.1) :=
      congrArg (fun y : M.LState => (y.1, (y.2 : Conf ι ν))) hnorm₀
    refine h1.eventually (p := fun y : Conf ι ν × Conf ι ν =>
      ∀ u ∈ Icc 0 s₀, M.UStrict (y.1 + u • y.2)) ?_
    beta_reduce
    rw [h2]
    exact hfree
  have hN3 : ∀ᶠ x in 𝓝 x₀, 1 / 2 < M.speed x :=
    hspeed.continuousAt.eventually_const_lt (by rw [hE]; norm_num)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hN1.and (hN2.and hN3))
  -- the majorant
  have hGk : ∀ k : ℕ, Measurable fun z => ENNReal.ofReal θ ^ visitCount (T (L + δ)) U k z *
      G ((T (L + δ))^[k] z) := fun k =>
    ((measurable_from_top (f := fun n : ℕ => ENNReal.ofReal θ ^ n)).comp
      (dmaj_measurable_visit hf.measurable hUo.measurableSet k)).mul
        (hGm.comp (hf.measurable.iterate k))
  have hsum := dmaj_measurable_tsum hGk
  refine ⟨ρ, hρ, fun z => ENNReal.ofReal (C₁ * m) + U.indicator (fun z => ENNReal.ofReal (C₂ * m) *
    ∑' k : ℕ, ENNReal.ofReal θ ^ visitCount (T (L + δ)) U k z * G ((T (L + δ))^[k] z)) z,
    measurable_const.add ((hsum.const_mul _).indicator hUo.measurableSet), ?_, ?_⟩
  · rw [lintegral_add_left measurable_const, lintegral_const, lintegral_indicator hUo.measurableSet,
      lintegral_const_mul _ hsum]
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_⟩
    exact dmaj_integral hf hUo.measurableSet hGm hGi
      (by rw [ENNReal.ofReal_lt_one]; exact hθ.2)
  · intro t ht
    filter_upwards [dmaj_ae_rest (Comp.comp_ae_lift hν1 hN hgood)] with x hgx hxb hxt ξ hξ
    obtain ⟨h1, h2, h3⟩ := hball x hxb
    have hint : M.restState x ∈ M.interiorStates := by
      refine ⟨hxt.1, fun h => ?_⟩
      have h4 : M.speed x = 0 := by
        change M.massNorm (M.restState x).2.1 = 0
        rw [h]
        exact rate_massNorm_zero
      linarith
    obtain ⟨g1, g2⟩ := hgx hint
    have hzU : M.toPhase (M.restState x) ∈ U := ⟨_, h1, rfl⟩
    rw [indicator_of_mem hzU]
    exact dmaj_state_bound hδ hδ1 hbound hO h3.le g1 g2 (fun u hu => h2 u ⟨hu.1, hu.2.trans hδs⟩) ht
      hxt hξ

end Dmaj

alias exists_distortion_majorant := Dmaj.exists_distortion_majorant

end Model

end HardBallsBox
