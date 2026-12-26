-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.DistBase
public import HardBallsBox.Proofs.TwoPoint

/-!
# Uniformly sufficient windows

Near a state with a sufficient segment the tangent maps of the segment depend continuously on the
state. The gain of the pairing of a tangent vector over the segment is a quadratic form that is
positive on the vectors orthogonal to the velocity, hence uniformly positive near the state.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

namespace Wind

open Rate

/-- The pairing of a tangent vector of the special form `(p, 0)` grows, unless its velocity part stays
zero. -/
theorem snd_eq_zero_of_pairing (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → ∀ p : Conf ι ν,
      M.massInner (tangentMap q V s l (p, 0)).1 (tangentMap q V s l (p, 0)).2 ≤ 0 →
        (tangentMap q V s l (p, 0)).2 = 0 := by
  induction l with
  | nil =>
    intro q V s _ p _
    rw [tangentMap_nil, freeMap_apply]
  | cons a l ih =>
    intro q V s hF p h
    obtain ⟨-, -, h1, h2, h3⟩ := hF
    rw [tangentMap_cons_zero] at h ⊢
    have h4 := tangentMap_monotone l _ _ _ h3
      (a.1.out (q + s • V) p, a.1.kick (q + s • V) V p)
    have h5 := mul_nonneg h3.pos.le (mInner_self_nonneg (M := M) (a.1.kick (q + s • V) V p))
    simp only at h4
    have h6 : M.massInner (a.1.out (q + s • V) p) (a.1.kick (q + s • V) V p) ≤ 0 := by linarith
    have h7 := kick_eq_zero a.1 _ _ _ (contactVar_eq_zero_of_kick a.1 _ _ _ h1.1 h2 h6)
    rw [h7] at h ⊢
    exact ih _ _ _ h3 _ h

/-- A free start can be split off from a segment. -/
theorem split_start {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows q V s l) {h : ℝ}
    (h0 : 0 < h) (hs : h < s) :
    Follows (q + h • V) V (s - h) l ∧
      ∀ ξ, tangentMap q V s l ξ = tangentMap (q + h • V) V (s - h) l (freeMap ι ν h ξ) := by
  have hq : ∀ u : ℝ, q + h • V + (u - h) • V = q + u • V := fun u => by
    rw [add_assoc, ← add_smul, add_sub_cancel]
  have hq' : ∀ u : ℝ, q + h • V + u • V = q + (h + u) • V := fun u => by
    rw [add_assoc, ← add_smul]
  have hfree : ∀ ξ, freeMap ι ν s ξ = freeMap ι ν (s - h) (freeMap ι ν h ξ) := fun ξ => by
    rw [← stab_freeMap_add, add_sub_cancel]
  cases l with
  | nil =>
    refine ⟨⟨by linarith, fun u hu => ?_⟩, fun ξ => ?_⟩
    · rw [hq']
      exact hF.2 _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · rw [tangentMap_nil, tangentMap_nil, hfree]
  | cons a l =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hF
    refine ⟨⟨by linarith, fun u hu => ?_, ?_, ?_, ?_⟩, fun ξ => ?_⟩
    · rw [hq']
      exact h2 _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · rw [hq]; exact h3
    · rw [hq]; exact h4
    · rw [hq]; exact h5
    · simp only [tangentMap, LinearMap.comp_apply, hq, ← hfree]

/-- The pairing of a tangent vector is a continuous function of the vector. -/
theorem continuous_pairing : Continuous fun ξ : Conf ι ν × Conf ι ν => M.massInner ξ.1 ξ.2 := by
  simp_rw [rate_mInner_eq]
  exact (M.massIso.continuous.comp continuous_fst).inner (M.massIso.continuous.comp continuous_snd)

theorem pairing_smul (c : ℝ) (ξ : Conf ι ν × Conf ι ν) :
    M.massInner (c • ξ).1 (c • ξ).2 = c ^ 2 * M.massInner ξ.1 ξ.2 := by
  rw [Prod.smul_fst, Prod.smul_snd, mInner_smul_left, mInner_smul_right]
  ring

/-- The loss of the spatial norm of a tangent vector whose pairing is nonpositive at the end. -/
theorem norm_loss {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows q V s l) {h : ℝ}
    (h0 : 0 < h) (hs : h < s) {p u : Conf ι ν}
    (hneg : M.massInner (tangentMap q V s l (p, u)).1 (tangentMap q V s l (p, u)).2 ≤ 0) :
    M.massInner (tangentMap q V s l (p, u)).1 (tangentMap q V s l (p, u)).1 ≤
      M.massInner p p + h * M.massInner p u := by
  obtain ⟨hF', hT⟩ := split_start hF h0 hs
  rw [hT, freeMap_apply] at hneg ⊢
  have h1 := norm_fst_le l _ _ _ hF' _ _ hneg
  have h2 := tangentMap_monotone l _ _ _ hF' (p + h • u, u)
  have h3 := mul_nonneg hF'.pos.le (mInner_self_nonneg (M := M) u)
  simp only at h2
  have h4 : M.massInner (p + h • u) u = M.massInner p u + h * M.massInner u u := by
    rw [mInner_add_left, mInner_smul_left]
  have h5 : M.massInner (p + h • u) (p + h • u) =
      M.massInner p p + 2 * h * M.massInner p u + h ^ 2 * M.massInner u u := by
    rw [mInner_add_left, mInner_add_right, mInner_add_right, mInner_smul_left, mInner_smul_right,
      mInner_smul_left, mInner_smul_right, mInner_comm u p]
    ring
  have h6 : h * M.massInner u u ≤ -M.massInner p u := by linarith
  have h7 : h * (h * M.massInner u u) ≤ h * -M.massInner p u := by gcongr
  rw [h5] at h1
  nlinarith

theorem eventually_windowBound {x₀ : M.LState} (hx : x₀ ∈ M.interiorStates) {L : ℝ} {s : ℝ}
    {l : List (M.Contact × ℝ)} (hF : Follows x₀.1 x₀.2.1 s l) (hL : totalTime s l = L)
    (hsuff : Word.neutral (wordOf x₀.1 x₀.2.1 s l) x₀.2.1 = Submodule.span ℝ {x₀.2.1}) :
    ∃ κ > (0 : ℝ), ∃ θ ∈ Ioo (0 : ℝ) 1, ∀ᶠ x in 𝓝 x₀, ∀ q v, M.Through (Icc 0 L) q v x →
      M.WindowBound κ θ L q v 0 := by
  subst hL
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hx.2 (Subtype.ext (Subsingleton.elim _ _))
  have hLpos : 0 < totalTime s l := hF.totalTime_pos
  set z₀ : Conf ι ν × Conf ι ν := (x₀.1, x₀.2.1) with hz₀
  -- the state at the end of the window as a smooth function, and its derivative
  set E : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν :=
    fun y => Twop.endFun (l.map Prod.fst) (y, totalTime s l) with hE
  have hEsmooth : ContDiffAt ℝ 2 E z₀ :=
    ContDiffAt.comp z₀ (g := Twop.endFun (l.map Prod.fst))
      (f := fun y : Conf ι ν × Conf ι ν => (y, totalTime s l))
      (Twop.contDiffAt_endFun l _ _ _ hF _) (contDiffAt_id.prodMk contDiffAt_const)
  have hB : ContinuousAt (fderiv ℝ E) z₀ := hEsmooth.continuousAt_fderiv two_ne_zero
  -- the words of the nearby states
  have hnear : ∀ᶠ y in 𝓝 z₀, M.UStrict y.1 ∧ ∃ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows y.1 y.2 s' l' ∧
      totalTime s' l' = totalTime s l ∧ ∀ ξ, tangentMap y.1 y.2 s' l' ξ = fderiv ℝ E y ξ := by
    obtain ⟨F, -, -, hev⟩ := follows_persist_strict (q₀ := x₀.1) (V₀ := x₀.2.1) hF hx.1
    filter_upwards [hev] with y ⟨hy, s', l', hl, hF', hT, _⟩
    refine ⟨hy, s', l', hF', hT, fun ξ => ?_⟩
    obtain ⟨F', hd', -, hev'⟩ := follows_persist_strict (q₀ := y.1) (V₀ := y.2) hF' hy
    have h1 : F' =ᶠ[𝓝 (y.1, y.2)] E := by
      filter_upwards [hev'] with y' ⟨_, s'', l'', hl', hF'', hT', hE'⟩
      rw [← hE', ← Twop.endFun_eq l'' _ _ _ hF'', hl', hT', hl, hT]
    have h2 : HasFDerivAt E (LinearMap.toContinuousLinearMap (tangentMap y.1 y.2 s' l')) y :=
      hd'.congr_of_eventuallyEq h1.symm
    rw [h2.fderiv]
    rfl
  obtain ⟨hz₀s, s₀', l₀', hF₀, hT₀, hD₀⟩ := hnear.self_of_nhds
  obtain ⟨rfl, rfl⟩ := hF₀.stab_unique _ _ _ _ _ _ hF hT₀
  -- the gain of the pairing
  set G : (Conf ι ν × Conf ι ν) × (Conf ι ν × Conf ι ν) → ℝ := fun w =>
    M.massInner (fderiv ℝ E w.1 w.2).1 (fderiv ℝ E w.1 w.2).2 - M.massInner w.2.1 w.2.2 with hG
  have hGc : ∀ ξ, ContinuousAt G (z₀, ξ) := by
    intro ξ
    have h1 : ContinuousAt (fun w : (Conf ι ν × Conf ι ν) × (Conf ι ν × Conf ι ν) =>
        fderiv ℝ E w.1 w.2) (z₀, ξ) :=
      (ContinuousAt.comp (f := Prod.fst) (x := (z₀, ξ)) hB continuousAt_fst).clm_apply
        continuousAt_snd
    exact (continuous_pairing.continuousAt.comp h1).sub
      (continuous_pairing.continuousAt.comp continuousAt_snd)
  -- the vectors orthogonal to the velocity
  set Tan : Set ((Conf ι ν × Conf ι ν) × (Conf ι ν × Conf ι ν)) := {w | w.2.1 ∈ M.velSpace ∧
    w.2.2 ∈ M.velSpace ∧ M.massInner w.2.1 w.1.2 = 0 ∧ M.massInner w.2.2 w.1.2 = 0} with hTan
  have hZcl : IsClosed (M.velSpace : Set (Conf ι ν)) := M.velSpace.closed_of_finiteDimensional
  have hTcl : IsClosed Tan := by
    have hp1 : Continuous fun w : (Conf ι ν × Conf ι ν) × (Conf ι ν × Conf ι ν) =>
        M.massInner w.2.1 w.1.2 := continuous_pairing.comp (by fun_prop :
          Continuous fun w : (Conf ι ν × Conf ι ν) × (Conf ι ν × Conf ι ν) => (w.2.1, w.1.2))
    have hp2 : Continuous fun w : (Conf ι ν × Conf ι ν) × (Conf ι ν × Conf ι ν) =>
        M.massInner w.2.2 w.1.2 := continuous_pairing.comp (by fun_prop :
          Continuous fun w : (Conf ι ν × Conf ι ν) × (Conf ι ν × Conf ι ν) => (w.2.2, w.1.2))
    exact (hZcl.preimage (by fun_prop)).inter ((hZcl.preimage (by fun_prop)).inter
      ((isClosed_eq hp1 continuous_const).inter (isClosed_eq hp2 continuous_const)))
  -- the gain is positive at the state itself
  have hpos : ∀ ξ, (z₀, ξ) ∈ Tan → ξ ≠ 0 → 0 < G (z₀, ξ) := by
    rintro ⟨p, u⟩ ⟨hp, hu, hpV, huV⟩ hne
    by_contra hcon
    push Not at hcon
    have h1 : G (z₀, (p, u)) = M.massInner (tangentMap x₀.1 x₀.2.1 s₀' l₀' (p, u)).1
        (tangentMap x₀.1 x₀.2.1 s₀' l₀' (p, u)).2 - M.massInner p u := by
      have h0 := hD₀ (p, u)
      simp only [hz₀] at h0
      simp only [hG, hz₀, h0]
    rw [h1] at hcon
    have h2 := tangentMap_monotone l₀' _ _ _ hF (p, u)
    simp only at h2
    have hu0 : u = 0 := by
      by_contra hu0
      have := mul_pos hF.pos (mInner_self_pos (M := M) hu0)
      linarith
    subst hu0
    rw [mInner_zero_right] at hcon
    have h3 := snd_eq_zero_of_pairing l₀' _ _ _ hF p (by linarith)
    have h4 := neutral_of_tangentMap l₀' _ _ _ hF p hp h3
    rw [hsuff, Submodule.mem_span_singleton] at h4
    obtain ⟨a, rfl⟩ := h4
    refine hne ?_
    have h5 : a * M.massInner x₀.2.1 x₀.2.1 = 0 := by
      have : M.massInner (a • x₀.2.1) x₀.2.1 = 0 := hpV
      rwa [mInner_smul_left] at this
    have h6 : M.massInner x₀.2.1 x₀.2.1 ≠ 0 := fun h => hx.2 (Subtype.ext (mInner_self_eq_zero.1 h))
    rw [(mul_eq_zero.1 h5).resolve_right h6, zero_smul]
    rfl
  -- a uniform positive lower bound
  have hsph : IsCompact (Metric.sphere (0 : Conf ι ν × Conf ι ν) 1) := isCompact_sphere _ _
  obtain ⟨m, hm, hmin⟩ : ∃ m > (0 : ℝ), ∀ ξ ∈ Metric.sphere (0 : Conf ι ν × Conf ι ν) 1,
      (z₀, ξ) ∈ Tan → m ≤ G (z₀, ξ) := by
    set S := Metric.sphere (0 : Conf ι ν × Conf ι ν) 1 ∩ {ξ | (z₀, ξ) ∈ Tan} with hS
    have hSc : IsCompact S := hsph.inter_right (hTcl.preimage (by fun_prop))
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun ξ h1 h2 => absurd (show ξ ∈ S from ⟨h1, h2⟩) (by rw [h]; simp)⟩
    · obtain ⟨ξ₀, hξ₀, hle⟩ := hSc.exists_isMinOn h
        (f := fun ξ => G (z₀, ξ)) (fun ξ _ => (ContinuousAt.comp (g := G) (f := fun ξ => (z₀, ξ))
          (hGc ξ) (by fun_prop)).continuousWithinAt)
      refine ⟨G (z₀, ξ₀), hpos ξ₀ hξ₀.2 fun h0 => ?_, fun ξ h1 h2 => hle ⟨h1, h2⟩⟩
      have := hξ₀.1
      rw [h0] at this
      simp at this
  have hunif : ∀ᶠ y in 𝓝 z₀, ∀ ξ ∈ Metric.sphere (0 : Conf ι ν × Conf ι ν) 1,
      (y, ξ) ∈ Tan → m / 2 < G (y, ξ) := by
    refine hsph.eventually_forall_of_forall_eventually fun ξ hξ => ?_
    by_cases h : (z₀, ξ) ∈ Tan
    · have h1 : m / 2 < G (z₀, ξ) := by linarith [hmin ξ hξ h]
      filter_upwards [(hGc ξ).eventually (lt_mem_nhds h1)] with w hw _ using hw
    · filter_upwards [hTcl.isOpen_compl.mem_nhds h] with w hw hw' using absurd hw' hw
  have hgain : ∀ᶠ y in 𝓝 z₀, ∀ ξ, (y, ξ) ∈ Tan → m / 2 * ‖ξ‖ ^ 2 ≤ G (y, ξ) := by
    filter_upwards [hunif] with y hy ξ hξ
    rcases eq_or_ne ξ 0 with rfl | hne
    · simp [hG]
    · have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hne
      have h1 : ‖ξ‖⁻¹ • ξ ∈ Metric.sphere (0 : Conf ι ν × Conf ι ν) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have h2 : (y, ‖ξ‖⁻¹ • ξ) ∈ Tan := by
        obtain ⟨a1, a2, a3, a4⟩ := hξ
        refine ⟨M.velSpace.smul_mem _ a1, M.velSpace.smul_mem _ a2, ?_, ?_⟩
        · simp only [Prod.smul_fst]
          rw [mInner_smul_left, a3, mul_zero]
        · simp only [Prod.smul_snd]
          rw [mInner_smul_left, a4, mul_zero]
      have h3 := hy _ h1 h2
      have h4 : G (y, ‖ξ‖⁻¹ • ξ) = (‖ξ‖⁻¹) ^ 2 * G (y, ξ) := by
        simp only [hG]
        rw [map_smul, pairing_smul, pairing_smul]
        ring
      rw [h4] at h3
      have h5 : ‖ξ‖ ^ 2 * (m / 2) ≤ ‖ξ‖ ^ 2 * ((‖ξ‖⁻¹) ^ 2 * G (y, ξ)) := by gcongr
      have h6 : ‖ξ‖ ^ 2 * ((‖ξ‖⁻¹) ^ 2 * G (y, ξ)) = G (y, ξ) := by field_simp
      linarith
  -- comparison of norms
  obtain ⟨C, hC, hCn⟩ : ∃ C > (0 : ℝ), ∀ x : Conf ι ν, M.massInner x x ≤ C * ‖x‖ ^ 2 := by
    refine ⟨(‖M.massIso.toContinuousLinearMap‖ + 1) ^ 2, by positivity, fun x => ?_⟩
    rw [← rate_massNorm_sq, rate_massNorm_eq, ← mul_pow]
    have h1 : ‖M.massIso x‖ ≤ ‖M.massIso.toContinuousLinearMap‖ * ‖x‖ :=
      ContinuousLinearMap.le_opNorm M.massIso.toContinuousLinearMap x
    gcongr
    nlinarith [norm_nonneg x]
  set b : ℝ := ‖fderiv ℝ E z₀‖ + 1 with hb
  have hb0 : 0 < b := by positivity
  have hbound : ∀ᶠ y in 𝓝 z₀, ‖fderiv ℝ E y‖ ≤ b :=
    (hB.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun y hy => hy.le
  obtain ⟨δ, hδ, -, hfree⟩ := rate_free_start (q₀ := x₀.1) (V₀ := x₀.2.1) hx.1
  set h : ℝ := min δ (totalTime s₀' l₀') / 2 with hh
  have hh0 : 0 < h := by positivity
  set κ : ℝ := m / 2 / (2 * C * b ^ 2) with hκ
  set e : ℝ := min (1 / 2) (h * (m / 2) / C) with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 / 2 := min_le_left _ _
  refine ⟨κ, by positivity, √(1 - e), ⟨Real.sqrt_pos.2 (by linarith), ?_⟩, ?_⟩
  · rw [Real.sqrt_lt' one_pos]
    linarith
  have hcoe : Tendsto (fun x : M.LState => ((x.1, x.2.1) : Conf ι ν × Conf ι ν)) (𝓝 x₀) (𝓝 z₀) :=
    (by fun_prop : Continuous fun x : M.LState => ((x.1, x.2.1) : Conf ι ν × Conf ι ν)).tendsto x₀
  filter_upwards [hcoe.eventually (hnear.and (hgain.and (hbound.and hfree)))] with x
    ⟨⟨hxs, s', l', hF', hT', hD⟩, hg, hbx, hfx⟩ q v ⟨hreg, hq0, hv0⟩
  rw [← hT'] at hreg
  have hFq : Follows (q 0) (v 0) s' l' := by rw [hq0, hv0]; exact hF'
  have hend := hFq.stab_endState_eq hreg (by rw [hq0]; exact hxs)
  have hsh : ∀ f : ℝ → Conf ι ν, shift f 0 = f := fun f => by
    funext u
    simp [shift]
  refine ⟨?_, ?_, ?_⟩
  · intro c n
    exact ((ustrict_iff _).1 (by rw [hq0]; exact hxs)).2 c n
  · have h1 := hFq.stab_strict_end
    rw [hend] at h1
    rw [zero_add, ← hT']
    exact ((ustrict_iff _).1 h1).2
  · intro A hA p hp u hu hpV huV
    rw [hsh, hsh] at hA
    have hA' : A = tangentMap x.1 x.2.1 s' l' := by
      rw [hA.stab_unique (⟨s', l', hFq, hT', rfl⟩ : M.IsTangent q v _ _), hq0, hv0]
    rw [hv0] at hpV huV
    have hAE : ∀ ξ, A ξ = fderiv ℝ E (x.1, x.2.1) ξ := fun ξ => by rw [hA']; exact hD ξ
    have hξ : (((x.1, x.2.1), (p, u)) : (Conf ι ν × Conf ι ν) × (Conf ι ν × Conf ι ν)) ∈ Tan :=
      ⟨hp, hu, hpV, huV⟩
    have h1 := hg _ hξ
    have h2 : G ((x.1, x.2.1), (p, u)) =
        M.massInner (A (p, u)).1 (A (p, u)).2 - M.massInner p u := by
      simp only [hG, ← hAE]
    rw [h2] at h1
    have hAn : ‖A (p, u)‖ ≤ b * ‖(p, u)‖ := by
      rw [hAE]
      exact ((fderiv ℝ E (x.1, x.2.1)).le_opNorm _).trans (by gcongr)
    constructor
    · intro h3
      have h4 : M.massInner (A (p, u)).1 (A (p, u)).1 + M.massInner (A (p, u)).2 (A (p, u)).2 ≤
          2 * C * b ^ 2 * ‖(p, u)‖ ^ 2 := by
        have h5 : ‖(A (p, u)).1‖ ^ 2 ≤ (b * ‖(p, u)‖) ^ 2 := by
          gcongr
          exact (_root_.norm_fst_le _).trans hAn
        have h6 : ‖(A (p, u)).2‖ ^ 2 ≤ (b * ‖(p, u)‖) ^ 2 := by
          gcongr
          exact (_root_.norm_snd_le _).trans hAn
        have h7 := hCn (A (p, u)).1
        have h8 := hCn (A (p, u)).2
        have h9 := mul_le_mul_of_nonneg_left h5 hC.le
        have h10 := mul_le_mul_of_nonneg_left h6 hC.le
        calc _ ≤ C * (b * ‖(p, u)‖) ^ 2 + C * (b * ‖(p, u)‖) ^ 2 := by linarith
          _ = _ := by ring
      calc κ * (M.massInner (A (p, u)).1 (A (p, u)).1 + M.massInner (A (p, u)).2 (A (p, u)).2)
          ≤ κ * (2 * C * b ^ 2 * ‖(p, u)‖ ^ 2) := by gcongr
        _ = m / 2 * ‖(p, u)‖ ^ 2 := by
            rw [hκ]
            field_simp
        _ ≤ M.massInner (A (p, u)).1 (A (p, u)).2 := by linarith
    · intro h3
      have hhs : h < s' := by
        have h4 : h < δ := by
          have := min_le_left δ (totalTime s₀' l₀')
          rw [hh]
          linarith
        have h5 : h < totalTime s₀' l₀' := by
          have := min_le_right δ (totalTime s₀' l₀')
          rw [hh]
          linarith
        cases l' with
        | nil =>
          rw [stab_totalTime_nil] at hT'
          rw [hT']
          exact h5
        | cons a l' =>
          refine h4.trans_le ?_
          by_contra hcon
          push Not at hcon
          exact stab_not_strict hF'.2.2.1 (hfx s' ⟨hF'.1.le, hcon.le⟩)
      have h4 : M.massInner (A (p, u)).1 (A (p, u)).1 ≤ M.massInner p p + h * M.massInner p u := by
        rw [hA'] at h3 ⊢
        exact norm_loss hF' hh0 hhs h3
      have h5 : M.massInner p p ≤ C * ‖(p, u)‖ ^ 2 := by
        refine (hCn p).trans ?_
        gcongr
        exact _root_.norm_fst_le (p, u)
      have h6 : e * M.massInner p p ≤ -(h * M.massInner p u) := by
        have h7 : m / 2 * ‖(p, u)‖ ^ 2 ≤ -M.massInner p u := by linarith
        calc e * M.massInner p p ≤ h * (m / 2) / C * (C * ‖(p, u)‖ ^ 2) := by
              refine mul_le_mul (min_le_right _ _) h5 (mInner_self_nonneg _) (by positivity)
          _ = h * (m / 2 * ‖(p, u)‖ ^ 2) := by field_simp
          _ ≤ h * -M.massInner p u := by gcongr
          _ = _ := by ring
      have h8 : M.massInner (A (p, u)).1 (A (p, u)).1 ≤ (1 - e) * M.massInner p p := by linarith
      have h9 := Real.sqrt_le_sqrt h8
      rw [Real.sqrt_mul (by linarith)] at h9
      exact h9

end Wind

alias eventually_windowBound := Wind.eventually_windowBound

end Model

end HardBallsBox
