-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.ReductionBase
public import HardBallsBox.Proofs.AvoidingNull
public import HardBallsBox.Proofs.CutVolume
public import HardBallsBox.Proofs.EarlyExit

/-!
# Orbits from a hypersurface visit an open set after multiples of a path length

The hypersurface is swept along the states with a fixed final position. When a state of the swept set
is in a small open set `U'` after a given path length, the state on the hypersurface is in the larger
open set `U` after the same path length: the positions of the two orbits are near each other, and the
times that belong to the path length differ by a small amount, because the variation of the speed is
inverse to the horizon. For almost every state the visits to `U'` occur after arbitrarily large multiples
of the path length, since the flow is mixing.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν} [Nonempty ι]

namespace Vnul

open Rate Flux Exit

/-! ### States after a given path length -/

theorem vnul_ap_orbit {x : Conf ι ν × Conf ι ν} {q v : ℝ → Conf ι ν} {t u : ℝ}
    (h : M.OrbitOf (Icc 0 t) q v x) (hx : M.UStrict x.1) (hu : 0 < u) (hut : u ≤ t)
    (hs : M.UStrict (q u)) : M.AfterPath (u * M.speed x) x (q u, v u) := by
  obtain ⟨h1, rfl⟩ := h
  obtain ⟨s, l, -, hF, hT, hE, -⟩ := exists_follows_of_regular hu
    (fun r hr => h1 r ⟨hr.1, hr.2.trans hut⟩) ((ustrict_iff _).1 hx).2 ((ustrict_iff _).1 hs).2
  exact ⟨s, l, hF, by rw [hT], hE⟩

theorem vnul_ap_orbit_eq {x z : Conf ι ν × Conf ι ν} {q v : ℝ → Conf ι ν} {t u : ℝ}
    (h : M.OrbitOf (Icc 0 t) q v x) (hx : M.UStrict x.1) (hσ : 0 < M.speed x) (hut : u ≤ t)
    (hz : M.AfterPath (u * M.speed x) x z) : z = (q u, v u) ∧ 0 < u := by
  obtain ⟨h1, rfl⟩ := h
  obtain ⟨s, l, hF, hT, hE⟩ := hz
  have hT' : totalTime s l = u := mul_right_cancel₀ hσ.ne' hT
  have h3 := hF.stab_endState_eq (fun r hr => h1 r ⟨hr.1, hr.2.trans (hT'.le.trans hut)⟩) hx
  rw [← hE, ← hT']
  exact ⟨h3, hF.totalTime_pos⟩

theorem vnul_ap_free {Q W : Conf ι ν} {s : ℝ} (hs : 0 < s)
    (hfree : ∀ u ∈ Icc 0 s, M.UStrict (Q + u • W)) :
    M.AfterPath (s * M.speed (Q, W)) (Q, W) (Q + s • W, W) :=
  ⟨s, [], ⟨hs, fun u hu => hfree u ⟨hu.1.le, hu.2⟩⟩, by rw [stab_totalTime_nil], rfl⟩

theorem vnul_ap_unrev {x z : Conf ι ν × Conf ι ν} {r : ℝ} (hz : M.UStrict z.1)
    (h : M.AfterPath r (Cuts.cutRev z) (Cuts.cutRev x)) : M.AfterPath r x z := by
  have h4 := Cuts.cut_ap_rev (y := Cuts.cutRev z) (z := Cuts.cutRev x) hz h
  rwa [Cuts.cutRev_cutRev x, Cuts.cutRev_cutRev z] at h4

/-- A state that reaches `z` after a longer time passes a state from which `z` is reached. -/
theorem vnul_ap_back {x z z₀ : Conf ι ν × Conf ι ν} {a s σ : ℝ} (hx : M.UStrict x.1)
    (hσ : 0 < σ) (hs : 0 < s) (hsa : s < a) (hz : M.AfterPath (a * σ) x z)
    (h₀ : M.UStrict z₀.1) (h2 : M.AfterPath (s * σ) (Cuts.cutRev z) (Cuts.cutRev z₀)) :
    M.AfterPath ((a - s) * σ) x z₀ := by
  have h1 := Cuts.cut_ap_rev hx hz
  have hzs' : M.UStrict z.1 := Cuts.cut_ap_strict hz
  have hzs : M.UStrict (Cuts.cutRev z).1 := hzs'
  have h3 := Cuts.cut_ap_rest (mul_pos hs hσ) (mul_lt_mul_of_pos_right hsa hσ) hzs h2 h1
  rw [← sub_mul] at h3
  exact vnul_ap_unrev h₀ h3

theorem vnul_ap_free_rev {Q W : Conf ι ν} {s σ : ℝ} (hs : 0 < s) (hσ : M.speed (Q, W) = σ)
    (hfree : ∀ u ∈ Icc 0 s, M.UStrict (Q + u • -W)) :
    M.AfterPath (s * σ) (Cuts.cutRev (Q, W)) (Cuts.cutRev (Q + s • -W, W)) := by
  have h1 := vnul_ap_free hs hfree
  have h2 : M.speed (Q, -W) = σ := (Cuts.cut_speed_rev (Q, W)).trans hσ
  rw [h2] at h1
  exact h1

/-- An orbit that is on a free segment at a time was on it before: the state at the earlier time. -/
theorem vnul_back_state {x : Conf ι ν × Conf ι ν} {q v : ℝ → Conf ι ν} {t a s₁ : ℝ}
    (h : M.OrbitOf (Icc 0 t) q v x) (hx : M.UStrict x.1) (hσ : 0 < M.speed x) (hs₁ : 0 < s₁)
    (hsa : s₁ < a) (hat : a ≤ t) (hfree : ∀ u ∈ Icc 0 s₁, M.UStrict (q a + u • -v a)) :
    q (a - s₁) = q a + s₁ • -v a ∧ v (a - s₁) = v a := by
  have hqa : M.UStrict (q a) := by
    have := hfree 0 ⟨le_rfl, hs₁.le⟩
    rwa [zero_smul, add_zero] at this
  have hz := vnul_ap_orbit h hx (hs₁.trans hsa) hat hqa
  have h2 := vnul_ap_free_rev hs₁ (Cuts.cut_speed_after hz) hfree
  have h3 := vnul_ap_back (z₀ := (q a + s₁ • -v a, v a)) hx hσ hs₁ hsa hz
    (hfree s₁ ⟨hs₁.le, le_rfl⟩) h2
  have h5 := (vnul_ap_orbit_eq h hx hσ (by linarith) h3).1
  exact ⟨(congrArg Prod.fst h5).symm, (congrArg Prod.snd h5).symm⟩

/-- An orbit that is on a free segment at a time flies along it before and after. -/
theorem vnul_back_flight {x : Conf ι ν × Conf ι ν} {q v : ℝ → Conf ι ν} {t a s₁ : ℝ}
    (h : M.OrbitOf (Icc 0 t) q v x) (hx : M.UStrict x.1) (hσ : 0 < M.speed x) (hs₁ : 0 < s₁)
    (hsa : s₁ < a) (hat : a + s₁ ≤ t)
    (hfree : ∀ u ∈ Icc (-s₁) s₁, M.UStrict (q a + u • v a)) :
    ∀ u ∈ Icc (-s₁) s₁, q (a + u) = q a + u • v a := by
  have hfree' : ∀ u ∈ Icc 0 s₁, M.UStrict (q a + u • -v a) := by
    intro u hu
    have h1 := hfree (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rwa [neg_smul, ← smul_neg] at h1
  obtain ⟨h6, h7⟩ := vnul_back_state h hx hσ hs₁ hsa (by linarith) hfree'
  have hline : ∀ w : ℝ, q a + s₁ • -v a + w • v a = q a + (w - s₁) • v a := by
    intro w
    rw [sub_smul, smul_neg]
    abel
  intro u hu
  have h8 := rate_flight (S := 2 * s₁) h.1 (sub_nonneg.2 hsa.le)
    (by rw [h6]; exact hfree' s₁ ⟨hs₁.le, le_rfl⟩) (fun w hw => by
      rw [h6, h7, hline]
      exact hfree (w - s₁) ⟨by linarith [hw.1], by linarith [hw.2]⟩)
    (by linarith) (u + s₁) ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [h6, h7, hline, add_sub_cancel_right, show a - s₁ + (u + s₁) = a + u by ring] at h8
  exact h8

theorem vnul_massNorm_sub_comm (x y : Conf ι ν) : M.massNorm (x - y) = M.massNorm (y - x) := by
  rw [← neg_sub, Tran.massNorm_neg]

/-- An orbit near a free segment of another orbit is free there, and its velocity is near, too. -/
theorem vnul_shadow_state {x y : Conf ι ν × Conf ι ν} {q v q' v' : ℝ → Conf ι ν}
    {t a b s₁ η : ℝ} (hx : M.OrbitOf (Icc 0 t) q v x) (hy : M.OrbitOf (Icc 0 t) q' v' y)
    (hys : M.UStrict y.1) (hσ : 0 < M.speed y) (hs₁ : 0 < s₁) (hsa : s₁ < a) (hat : a + s₁ ≤ t)
    (hη : 0 ≤ η) (hfree : ∀ e, M.massNorm e ≤ η → ∀ u ∈ Icc (-s₁) s₁,
      M.UStrict (q' a + u • v' a + e))
    (hnear : ∀ u ∈ Icc 0 t, M.massNorm (q' u - q u) ≤ η) (hb : |b - a| < s₁) :
    M.UStrict (q b) ∧ M.massNorm (q b - (q' a + (b - a) • v' a)) ≤ η ∧
      M.massNorm (v b - v' a) ≤ s₁⁻¹ * η := by
  obtain ⟨hb1, hb2⟩ := abs_lt.1 hb
  have hfl := vnul_back_flight hy hys hσ hs₁ hsa hat fun u hu => by
    have := hfree 0 (by rw [rate_massNorm_zero]; exact hη) u hu
    rwa [add_zero] at this
  have hd : ∀ u ∈ Icc (-s₁) s₁, M.massNorm (q (a + u) - (q' a + u • v' a)) ≤ η := by
    intro u hu
    rw [← hfl u hu, vnul_massNorm_sub_comm]
    exact hnear _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hstr : ∀ u ∈ Icc (a - s₁) (a + s₁), M.UStrict (q u) := by
    intro u hu
    have hu' : u - a ∈ Icc (-s₁) s₁ := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h1 := hfree _ (hd _ hu') _ hu'
    rwa [add_sub_cancel, add_sub_cancel] at h1
  have hreg := (regularOn_iff _ _ _).1 hx.1
  have hreg' : ∀ u ∈ Icc (a - s₁) (a + s₁), M.RegularAt q v u := fun u hu =>
    hreg u ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hnh : ∀ u ∈ Ioo (a - s₁) (a + s₁), ¬ M.IsHit q u := fun u hu =>
    Comi.comi_not_hit_of_strict (hstr u ⟨hu.1.le, hu.2.le⟩)
  have h1 := (Comi.comi_flight_end (by linarith) hreg' hnh).1
  have h2 := Comi.comi_flight (fun u hu => hreg' u ⟨hu.1, hu.2.le⟩) hnh b
    ⟨by linarith, by linarith⟩
  refine ⟨hstr b ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · have := hd (b - a) ⟨by linarith, by linarith⟩
    rwa [add_sub_cancel] at this
  · have h3 := hd (-s₁) ⟨le_rfl, by linarith⟩
    have h4 := hd s₁ ⟨by linarith, le_rfl⟩
    rw [← sub_eq_add_neg] at h3
    have h5 := Comi.comi_affine (M := M) (x := q (a - s₁)) (x' := q' a + (-s₁) • v' a)
      (V := v (a - s₁)) (V' := v' a) (Δ := 2 * s₁) (by positivity) h3 (by
        rw [h1] at h4
        convert h4 using 2
        module)
    rw [h2.1]
    refine h5.trans_eq ?_
    field_simp

/-! ### The time that belongs to a path length -/

/-- Along the lifts the time after which a given path length is reached changes slowly. -/
theorem vnul_time {t : ℝ} (ht : 0 < t) {p : Conf ι ν} {x y : Conf ι ν × Conf ι ν} {τ r : ℝ}
    (hτ : 0 ≤ τ) {Ω : Set (Conf ι ν × Conf ι ν)} (hΩ : Ω ⊆ M.regularTo t)
    (hsp : ∀ x ∈ Ω, 1 / 2 < M.speed x) (h : LiftsTo (twoPoint M t) Ω (p, -p) x y τ) (hr : 0 < r)
    (hrt : r ≤ t / 4) : |r / M.speed x - r / M.speed y| ≤ M.massNorm p * τ := by
  obtain ⟨hopen, hsmooth, hjac, -⟩ := twoPoint_props (M := M) ht
  have hdet : ∀ x ∈ M.regularTo t, (fderiv ℝ (twoPoint M t) x).det ≠ 0 := by
    intro x hxt h1
    have h2 := hjac x hxt
    rw [h1, abs_zero] at h2
    exact h2.1.ne h2.2
  obtain ⟨c, hc, hc0, hcτ, hl⟩ := h
  have hm0 : 0 ≤ M.massNorm p := rate_massNorm_nonneg _
  have key : ∀ s ∈ Icc 0 τ, ∃ f' : ℝ, HasDerivWithinAt (fun s => r / M.speed (c s)) f' (Icc 0 τ) s ∧
      ‖f'‖ ≤ M.massNorm p := by
    intro s hs
    obtain ⟨ξ, hξ, hd⟩ := Twop.lift_hasDerivWithinAt hopen hsmooth hdet hc
      (fun s hs => ⟨hΩ (hl s hs).1, (hl s hs).2⟩) hs
    obtain ⟨h1, h2⟩ := exit_focus_pair (hΩ (hl s hs).1) hξ
    have hn := hsp _ (hl s hs).1
    set n := M.speed (c s) with hndef
    have hn0 : 0 < n := by linarith
    obtain ⟨G', h3, -, h4, -⟩ := exit_rest_deriv ht hr hd (n := n) rfl hn0 h2
    refine ⟨_, h4, ?_⟩
    rw [norm_neg, Real.norm_eq_abs, abs_div, abs_of_pos ht, div_le_iff₀ ht]
    refine h3.trans ?_
    rw [h1, div_le_iff₀ (by positivity)]
    have h5 : 1 / 4 ≤ n ^ 2 := by nlinarith
    have h6 : r ≤ t * n ^ 2 := by nlinarith
    calc r * M.massNorm p ≤ (t * n ^ 2) * M.massNorm p := by gcongr
      _ = M.massNorm p * t * n ^ 2 := by ring
  choose! f' hf' hb using key
  have h1 := (convex_Icc (0 : ℝ) τ).norm_image_sub_le_of_norm_hasDerivWithin_le hf' hb
    (⟨hτ, le_rfl⟩ : τ ∈ Icc 0 τ) (⟨le_rfl, hτ⟩ : (0 : ℝ) ∈ Icc 0 τ)
  simp only [hc0, hcτ] at h1
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, zero_sub, abs_neg, abs_of_nonneg hτ] at h1

/-! ### Visits after a path length -/

variable (M) in
/-- The interior states that are in `U` after the path length `r`, when the clock starts at the
time `-β`. -/
@[expose] def vnulVis (U : Set M.UPhase) (β r : ℝ) : Set (Conf ι ν × Conf ι ν) :=
  {x | M.UStrict x.1 ∧ ∃ z, M.AfterPath (r - β * M.speed x) x z ∧ M.toPhase (M.restState z) ∈ U}

theorem vnul_vis_speed {U : Set M.UPhase} {β r : ℝ} (hr : 0 < r) {x : Conf ι ν × Conf ι ν}
    (hx : x ∈ vnulVis M U β r) : 0 < M.speed x := by
  obtain ⟨-, z, ⟨s, l, -, h2, -⟩, -⟩ := hx
  refine lt_of_le_of_ne (Cuts.cut_speed_nonneg x) fun h0 => ?_
  rw [← h0] at h2
  linarith

theorem vnul_isOpen_vis {U : Set M.UPhase} (hU : IsOpen U) {β r : ℝ} (hr : 0 < r) :
    IsOpen (vnulVis M U β r) := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  have hpos := vnul_vis_speed hr hx
  obtain ⟨hxs, z₀, hz₀, hzU⟩ := hx
  have hsz : M.speed z₀ = M.speed x := Cuts.cut_speed_after hz₀
  have hzs := Cuts.cut_ap_strict hz₀
  obtain ⟨s, l, hF, hT, hE⟩ := hz₀
  obtain ⟨G, L, hG, hG0, -, hev⟩ := follows_persist l ∅ x.1 x.2 s Set.finite_empty hF
    (fun c _ => hxs c) (by simp)
  set κ : Conf ι ν × Conf ι ν → (Conf ι ν × Conf ι ν) × ℝ := fun z => (z, r / M.speed z - β) with hκ
  have hκx : κ x = ((x.1, x.2), totalTime s l) := by
    refine Prod.ext rfl ?_
    change r / M.speed x - β = totalTime s l
    rw [sub_eq_iff_eq_add, div_eq_iff hpos.ne']
    linarith
  have hsc : ContinuousAt M.speed x := Cuts.cut_continuous_speed.continuousAt
  have hκc : ContinuousAt κ x :=
    continuousAt_id.prodMk ((continuousAt_const.div hsc hpos.ne').sub continuousAt_const)
  have hκt : Tendsto κ (𝓝 x) (𝓝 ((x.1, x.2), totalTime s l)) := by
    have := hκc.tendsto
    rwa [hκx] at this
  have hc : ContinuousAt (fun y => M.toPhase (M.restState (G (κ y)))) x := by
    have h1 : ContinuousAt (fun y => G (κ y)) x := by
      refine ContinuousAt.comp (g := G) ?_ hκc
      rw [hκx]
      exact hG.continuousAt
    refine ContinuousAt.comp (g := M.toPhase) (Cuts.cut_continuousAt_toPhase ?_)
      (Cuts.cut_continuous_restState.continuousAt.comp h1)
    rw [hκx, hG0, hE]
    exact (Cuts.cut_interior_of_speed hzs (by rw [hsz]; exact hpos)).2
  have h2 := hc.eventually (hU.mem_nhds (by
    change M.toPhase (M.restState (G (κ x))) ∈ U
    rw [hκx, hG0, hE]; exact hzU))
  have ho : IsOpen {z : Conf ι ν × Conf ι ν | M.UStrict z.1} :=
    Comp.comp_isOpen_strict.preimage continuous_fst
  filter_upwards [h2, hκt.eventually hev, ho.mem_nhds hxs, hsc.eventually_const_lt hpos]
    with y h3 h4 h5 h6
  obtain ⟨s', l', -, h7, h8, h9⟩ := h4 (by simp)
  refine ⟨h5, _, ⟨s', l', h7, ?_, h9⟩, h3⟩
  rw [h8]
  change (r / M.speed y - β) * M.speed y = _
  rw [sub_mul, div_mul_cancel₀ _ h6.ne']

theorem vnul_phase_eq (p W : Conf ι ν) {g : Conf ι ν} (hg : g ∈ M.utranslations) {c : ℝ}
    (hc : 0 < c) : M.toPhase (M.restState (p, W)) = M.toPhase (p + g, c • M.internal W) := by
  refine Prod.ext ?_ (Tran.toUnitSpeed_smul hc _).symm
  change M.uproj p = M.uproj (p + g)
  exact QuotientAddGroup.eq.2 (by rwa [neg_add_cancel_left])

theorem vnul_norm_le : ∃ C > (0 : ℝ), ∀ x : Conf ι ν, ‖x‖ ≤ C * M.massNorm x := by
  obtain ⟨C, hC, h⟩ := stab_norm_sq_le (M := M)
  refine ⟨√C, Real.sqrt_pos.2 hC, fun x => ?_⟩
  have h2 := h x
  rw [← rate_massNorm_sq] at h2
  have h3 := Real.sqrt_le_sqrt h2
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hC.le, Real.sqrt_sq (rate_massNorm_nonneg _)] at h3

/-! ### Visits of nearby orbits -/

/-- An open set of the phase space with an interior state contains a smaller one with this property: when
an orbit is in the smaller set after a given path length, all orbits that stay near it are in the larger
set after the same path length, if the times that belong to the path length are near each other. -/
theorem vnul_shadow {U : Set M.UPhase} (hU : IsOpen U)
    (hne : ∃ x : Conf ι ν × Conf ι ν, M.UStrict x.1 ∧ 0 < M.speed x ∧
      M.toPhase (M.restState x) ∈ U) :
    ∃ U' : Set M.UPhase, IsOpen U' ∧ (∃ z ∈ M.interiorStates, M.toPhase z ∈ U') ∧
      (∀ z ∈ U', ∀ q, M.uproj q = z.1 → M.UStrict q) ∧ ∃ η > (0 : ℝ), ∀ (t r β : ℝ)
        (x y : Conf ι ν × Conf ι ν) (q v q' v' : ℝ → Conf ι ν), 1 ≤ t → 0 ≤ β → 2 * β + 2 ≤ r →
        r ≤ t / 4 → M.OrbitOf (Icc 0 t) q v x → M.OrbitOf (Icc 0 t) q' v' y → M.UStrict x.1 →
        M.speed x ∈ Ioo (1 / 2 : ℝ) 2 → M.speed y ∈ Ioo (1 / 2 : ℝ) 2 →
        (∀ u ∈ Icc 0 t, M.massNorm (q' u - q u) ≤ η) → |r / M.speed x - r / M.speed y| ≤ η →
        y ∈ vnulVis M U' β r → x ∈ vnulVis M U β r := by
  obtain ⟨x₁, hx₁, hσ₁, hx₁U⟩ := hne
  -- the state with the speed one
  have hc₁ : 0 < (M.massNorm (M.internal x₁.2).1)⁻¹ := inv_pos.2 hσ₁
  set z₁ : M.LState := (x₁.1, M.toUnitSpeed (M.internal x₁.2)) with hz₁
  have hz₁P : M.toPhase z₁ = M.toPhase (M.restState x₁) :=
    Prod.ext rfl (Tran.toUnitSpeed_smul hc₁ _)
  have hz₁0 : z₁.2 ≠ 0 := by
    have h1 := (Cuts.cut_interior_of_speed hx₁ hσ₁).2
    exact smul_ne_zero hc₁.ne' h1
  -- near this state the states are in the open set and fly freely
  have h1 : ∀ᶠ w in 𝓝 z₁, M.toPhase w ∈ U :=
    (Cuts.cut_continuousAt_toPhase hz₁0).eventually (hU.mem_nhds (by rw [hz₁P]; exact hx₁U))
  obtain ⟨s₀, hs₀, h2⟩ := exit_free_start (M := M) (x₀ := (z₁.1, (z₁.2 : Conf ι ν))) hx₁
  have h3 : Tendsto (fun w : M.LState => (w.1, (w.2 : Conf ι ν))) (𝓝 z₁)
      (𝓝 (z₁.1, (z₁.2 : Conf ι ν))) :=
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).tendsto z₁
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (h3.eventually h2))
  obtain ⟨C, hC, hCn⟩ := vnul_norm_le (M := M)
  set s₁ : ℝ := s₀ / 2 with hs₁
  have hs₁0 : 0 < s₁ := half_pos hs₀.1
  have hs₁1 : s₁ ≤ 1 / 2 := by have := hs₀.2; linarith
  set B : ℝ := ‖(z₁.2 : Conf ι ν)‖ + R with hB
  have hB0 : 0 < B := by positivity
  set D : ℝ := C * (1 + 2 * s₁⁻¹) + 2 * B with hD
  have hD0 : 0 < D := by positivity
  set η : ℝ := min (s₁ / 2) (R / (4 * D)) with hη
  have hη0 : 0 < η := by positivity
  have hηs : η < s₁ := (min_le_left _ _).trans_lt (by linarith)
  have hηD : D * η ≤ R / 4 := by
    calc D * η ≤ D * (R / (4 * D)) := by gcongr; exact min_le_right _ _
      _ = R / 4 := by field_simp
  have hηC : C * η ≤ R / 4 := by
    refine le_trans ?_ hηD
    gcongr
    have h4 : C * 1 ≤ C * (1 + 2 * s₁⁻¹) := by gcongr; linarith [inv_pos.2 hs₁0]
    linarith
  have hηP : C * η + η * (2 * B) ≤ R / 4 := by
    refine le_trans ?_ hηD
    have h4 : C * 1 ≤ C * (1 + 2 * s₁⁻¹) := by gcongr; linarith [inv_pos.2 hs₁0]
    have h5 : C * η + η * (2 * B) = (C * 1 + 2 * B) * η := by ring
    rw [h5]
    gcongr
    linarith
  have hηV : 2 * (C * (s₁⁻¹ * η)) ≤ R / 4 := by
    refine le_trans ?_ hηD
    have h5 : 2 * (C * (s₁⁻¹ * η)) = (C * (2 * s₁⁻¹)) * η := by ring
    rw [h5]
    gcongr
    have h4 : C * (2 * s₁⁻¹) ≤ C * (1 + 2 * s₁⁻¹) := by gcongr; linarith
    linarith
  have hstrict : ∀ g ∈ M.utranslations, ∀ p : Conf ι ν, M.UStrict (p + g) → M.UStrict p := by
    intro g hg p hp
    have := Tran.ustrict_translation (M.utranslations.neg_mem hg) hp
    rwa [add_neg_cancel_right] at this
  refine ⟨{z : M.UPhase | ∃ q : Conf ι ν, M.uproj q = z.1 ∧ ((q, z.2) : M.LState) ∈
    Metric.ball z₁ (R / 2)}, exit_isOpen_nbhd z₁ (R / 2), ⟨z₁, ⟨hx₁, hz₁0⟩, z₁.1, rfl, ?_⟩,
    ?_, η, hη0, ?_⟩
  · have h4 : ((z₁.1, (M.toPhase z₁).2) : M.LState) = z₁ :=
      Prod.ext rfl (Tran.toUnitSpeed_smul hc₁ _)
    rw [h4]
    exact Metric.mem_ball_self (half_pos hR)
  · rintro z ⟨p, hp, hpz⟩ q hq
    have h4 := (hball _ (Metric.ball_subset_ball (by linarith) hpz)).2 0
      ⟨by linarith [hs₀.1], hs₀.1.le⟩
    simp only [zero_smul, add_zero] at h4
    have h5 : -q + p ∈ M.utranslations := QuotientAddGroup.eq.1 (hq.trans hp.symm)
    refine hstrict _ h5 q ?_
    rwa [add_neg_cancel_left]
  intro t r β x y q v q' v' ht hβ hr hrt hqx hqy hxs hσx hσy hnear htime hvis
  obtain ⟨hys, z, hz, p, hp, hpz⟩ := hvis
  have hσx0 : 0 < M.speed x := by linarith [hσx.1]
  have hσy0 : 0 < M.speed y := by linarith [hσy.1]
  have hr0 : 0 < r := by linarith
  -- the two times
  have hrange : ∀ σ ∈ Ioo (1 / 2 : ℝ) 2, r / 2 ≤ r / σ ∧ r / σ ≤ 2 * r := by
    intro σ hσ
    have hσ0 : 0 < σ := by linarith [hσ.1]
    constructor
    · exact div_le_div_of_nonneg_left hr0.le hσ0 hσ.2.le
    · rw [div_le_iff₀ hσ0]
      nlinarith [hσ.1]
  obtain ⟨hx1, hx2⟩ := hrange _ hσx
  obtain ⟨hy1, hy2⟩ := hrange _ hσy
  set a : ℝ := r / M.speed y - β with ha
  set b : ℝ := r / M.speed x - β with hb
  have haσ : r - β * M.speed y = a * M.speed y := by
    rw [ha, sub_mul, div_mul_cancel₀ _ hσy0.ne']
  have hbσ : r - β * M.speed x = b * M.speed x := by
    rw [hb, sub_mul, div_mul_cancel₀ _ hσx0.ne']
  have hab : |b - a| ≤ η := by
    rw [ha, hb, sub_sub_sub_cancel_right]
    exact htime
  rw [haσ] at hz
  have hsz : M.speed z = M.speed y := Cuts.cut_speed_after hz
  obtain ⟨rfl, -⟩ := vnul_ap_orbit_eq hqy hys hσy0 (by linarith) hz
  -- the state of the second orbit in the coordinates near the given state
  set I : Conf ι ν := (M.internal (v' a) : Conf ι ν) with hI
  have hIn : M.massNorm I = M.speed y := hsz
  set w : M.velSpace := (M.speed y)⁻¹ • M.internal (v' a) with hw
  have hwP : (M.toPhase (M.restState (q' a, v' a))).2 = w := by
    change (M.massNorm I)⁻¹ • M.internal (v' a) = w
    rw [hIn]
  rw [hwP] at hpz
  have hpz1 : ‖p - z₁.1‖ < R / 2 ∧ ‖w - z₁.2‖ < R / 2 := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hpz
    exact hpz
  have hwI : M.speed y • (w : Conf ι ν) = I := by
    rw [hw, Submodule.coe_smul, smul_smul, mul_inv_cancel₀ hσy0.ne', one_smul]
  have hVI : v' a = I + nul M (v' a) := by
    rw [hI, internal_eq]
    abel
  set g : Conf ι ν := -q' a + p with hg
  have hgT : g ∈ M.utranslations := QuotientAddGroup.eq.1 hp.symm
  have hnulT : ∀ u : ℝ, u • nul M (v' a) ∈ M.utranslations := fun u => by
    rw [← map_smul]
    exact nul_mem_utranslations _
  have hfree : ∀ e, M.massNorm e ≤ η → ∀ u ∈ Icc (-s₁) s₁, M.UStrict (q' a + u • v' a + e) := by
    intro e he u hu
    have h4 : ((p + e, w) : M.LState) ∈ Metric.ball z₁ R := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
      refine ⟨?_, by linarith [hpz1.2]⟩
      have h5 : ‖e‖ ≤ C * η := (hCn e).trans (by gcongr)
      have h6 : p + e - z₁.1 = (p - z₁.1) + e := by abel
      rw [h6]
      linarith [norm_add_le (p - z₁.1) e, hpz1.1]
    have h5 := (hball _ h4).2 (u * M.speed y) (by
      have h6 : |u * M.speed y| ≤ s₀ := by
        rw [abs_mul, abs_of_pos hσy0]
        have h7 : |u| ≤ s₁ := abs_le.2 hu
        calc |u| * M.speed y ≤ s₁ * 2 := by gcongr; exact hσy.2.le
          _ = s₀ := by rw [hs₁]; ring
      exact abs_le.1 h6)
    simp only at h5
    rw [mul_smul, hwI] at h5
    refine hstrict (g - u • nul M (v' a)) (M.utranslations.sub_mem hgT (hnulT u)) _ ?_
    have h6 : q' a + u • v' a + e + (g - u • nul M (v' a)) = p + e + u • I := by
      nth_rewrite 1 [hVI]
      rw [hg, smul_add]
      abel
    rwa [h6]
  obtain ⟨hqb, hpos, hvel⟩ := vnul_shadow_state hqx hqy hys hσy0 hs₁0 (by linarith)
    (by linarith) hη0.le hfree hnear (hab.trans_lt hηs)
  refine ⟨hxs, (q b, v b), ?_, ?_⟩
  · rw [hbσ]
    exact vnul_ap_orbit hqx hxs (by linarith) (by linarith) hqb
  rw [vnul_phase_eq (q b) (v b) (M.utranslations.sub_mem hgT (hnulT (b - a)))
    (inv_pos.2 hσy0)]
  refine (hball _ ?_).1
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
  have hσi : (M.speed y)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hσy0 two_pos]
    linarith [hσy.1]
  constructor
  · have h4 : q b + (g - (b - a) • nul M (v' a)) - z₁.1 =
        (q b - (q' a + (b - a) • v' a)) + (b - a) • I + (p - z₁.1) := by
      nth_rewrite 2 [hVI]
      rw [hg, smul_add]
      abel
    have h5 : ‖(b - a) • I‖ ≤ η * (2 * B) := by
      rw [norm_smul, Real.norm_eq_abs, ← hwI, norm_smul, Real.norm_eq_abs, abs_of_pos hσy0]
      have h6 : ‖(w : Conf ι ν)‖ ≤ B := by
        have h7 := norm_sub_norm_le w z₁.2
        have h8 : ‖(w : Conf ι ν)‖ = ‖w‖ := rfl
        have h9 : ‖(z₁.2 : Conf ι ν)‖ = ‖z₁.2‖ := rfl
        rw [hB, h8, h9]
        linarith [hpz1.2]
      gcongr
      exact hσy.2.le
    have h6 : ‖q b - (q' a + (b - a) • v' a)‖ ≤ C * η := (hCn _).trans (by gcongr)
    simp only
    rw [h4]
    linarith [norm_add_le ((q b - (q' a + (b - a) • v' a)) + (b - a) • I) (p - z₁.1),
      norm_add_le (q b - (q' a + (b - a) • v' a)) ((b - a) • I), hpz1.1]
  · have h4 : (M.speed y)⁻¹ • M.internal (v b) - z₁.2 =
        (M.speed y)⁻¹ • (M.internal (v b - v' a)) + (w - z₁.2) := by
      have h5 : M.internal (v b - v' a) = M.internal (v b) - M.internal (v' a) := by
        rw [← inL_apply, ← inL_apply, ← inL_apply, map_sub]
      rw [h5, smul_sub, hw]
      abel
    have h5 : ‖M.internal (v b - v' a)‖ ≤ C * (s₁⁻¹ * η) := by
      refine (hCn (M.internal (v b - v' a) : Conf ι ν)).trans ?_
      gcongr
      exact (internal_norm_le _).trans hvel
    have h6 : ‖(M.speed y)⁻¹ • (M.internal (v b - v' a))‖ ≤ 2 * (C * (s₁⁻¹ * η)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hσy0)]
      gcongr
    simp only
    rw [h4]
    linarith [norm_add_le ((M.speed y)⁻¹ • (M.internal (v b - v' a))) (w - z₁.2), hpz1.2]

/-! ### Almost every state visits an open set -/

/-- An open set with an interior state has positive measure. -/
theorem vnul_pos (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {U : Set M.UPhase} (hU : IsOpen U)
    (hne : ∃ z ∈ M.interiorStates, M.toPhase z ∈ U) : M.uliouville U ≠ 0 := by
  intro h0
  obtain ⟨z, hz, hzU⟩ := hne
  have h1 : ∀ᶠ w in 𝓝 z, w ∈ M.interiorStates ∧ M.toPhase w ∈ U :=
    (show ∀ᶠ w in 𝓝 z, w ∈ M.interiorStates from Tran.isOpen_interiorStates.mem_nhds hz).and
      ((Cuts.cut_continuousAt_toPhase hz.2).eventually (hU.mem_nhds hzU))
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1 h1
  obtain ⟨C, hC, hle⟩ := (Phco.phase_compare hν hN).2 (Metric.ball z R)
    Metric.isOpen_ball.measurableSet Metric.isBounded_ball fun y hy => (hball y hy).1
  have h2 := hle U hU.measurableSet
  rw [h0, mul_zero, nonpos_iff_eq_zero] at h2
  have h3 : Metric.ball z R ∩ M.toPhase ⁻¹' U = Metric.ball z R :=
    inter_eq_left.2 fun y hy => (hball y hy).2
  rw [h3] at h2
  exact (Metric.isOpen_ball.measure_pos (Measure.addHaar : Measure M.LState)
    ⟨z, Metric.mem_ball_self hR⟩).ne' h2

/-- For almost every lifted state the flow visits a set of positive measure at infinitely many times of a
sequence that depends on the speed. -/
theorem vnul_speed_visits (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {T : ℝ → M.UPhase → M.UPhase}
    (hT : M.IsUBilliardFlow T) (hmix : MixingFlow M.uliouville T) {O' : Set M.UPhase}
    (hO' : MeasurableSet O') (h0 : M.uliouville O' ≠ 0) {t : ℕ → ℝ → ℝ} (htm : ∀ j, Measurable (t j))
    (ht : ∀ s, Tendsto (fun j => t j s) atTop atTop) :
    ∀ᵐ y ∂(Measure.addHaar : Measure M.LState), y ∈ M.interiorStates →
      ∀ J : ℕ, ∃ j ≥ J, T (t j (M.massNorm y.2.1)) (M.toPhase y) ∈ O' := by
  let P : M.UPhase → ℝ → Prop := fun z s => 0 < s → ∀ J : ℕ, ∃ j ≥ J, T (t j s) z ∈ O'
  have hPm : MeasurableSet {p : M.UPhase × ℝ | P p.1 p.2} := by
    have h1 : {p : M.UPhase × ℝ | P p.1 p.2} = {p | 0 < p.2}ᶜ ∪
        ⋂ J : ℕ, ⋃ j : ℕ, {p | j ≥ J ∧ T (t j p.2) p.1 ∈ O'} := by
      ext p
      simp only [P, mem_union, mem_compl_iff, mem_ofPred_eq, mem_iInter, mem_iUnion]
      tauto
    rw [h1]
    refine (measurableSet_lt measurable_const measurable_snd).compl.union
      (MeasurableSet.iInter fun J => MeasurableSet.iUnion fun j => ?_)
    by_cases hj : j ≥ J
    · simp only [hj, true_and]
      have h2 : Measurable fun p : M.UPhase × ℝ => T (t j p.2) p.1 :=
        hT.measurable.comp (((htm j).comp measurable_snd).prodMk measurable_fst)
      exact h2 hO'
    · simp [hj]
  have h1 : ∀ᵐ z ∂M.uliouville, ∀ᵐ s ∂(volume : Measure ℝ), P z s := by
    rw [Measure.ae_ae_comm hPm]
    refine Eventually.of_forall fun s => ?_
    filter_upwards [Avoi.mixing_visits hT hmix hO' h0 (ht s)] with z hz _ using hz
  have h2 := Tran.ae_lift hν hN h1
  -- scaling of the speed
  have h3 : ∀ᵐ y ∂(Measure.addHaar : Measure M.LState), ∀ᵐ l ∂(volume : Measure ℝ),
      y ∈ M.interiorStates → P (M.toPhase y) (l * M.massNorm y.2.1) := by
    filter_upwards [h2] with y hy
    by_cases hyi : y ∈ M.interiorStates
    · have hs : M.massNorm y.2.1 ≠ 0 := (Tran.massNorm_pos fun h => hyi.2 (Subtype.ext h)).ne'
      have h4 := hy hyi
      rw [ae_iff] at h4 ⊢
      have h5 := Real.volume_preimage_mul_right hs {s | ¬ P (M.toPhase y) s}
      rw [h4, mul_zero] at h5
      refine measure_mono_null (fun l hl => ?_) h5
      simp only [mem_ofPred_eq, Classical.not_imp] at hl
      exact hl.2
    · exact Eventually.of_forall fun l hl => absurd hl hyi
  have hmeas : MeasurableSet {p : M.LState × ℝ |
      p.1 ∈ M.interiorStates → P (M.toPhase p.1) (p.2 * M.massNorm p.1.2.1)} := by
    have h4 : Measurable fun p : M.LState × ℝ => (M.toPhase p.1, p.2 * M.massNorm p.1.2.1) :=
      (Brid.measurable_toPhase.comp measurable_fst).prodMk
        (measurable_snd.mul (Tran.measurable_massNorm.comp measurable_fst))
    have h5 : {p : M.LState × ℝ |
        p.1 ∈ M.interiorStates → P (M.toPhase p.1) (p.2 * M.massNorm p.1.2.1)} =
        (Prod.fst ⁻¹' M.interiorStates)ᶜ ∪ (fun p : M.LState × ℝ =>
          (M.toPhase p.1, p.2 * M.massNorm p.1.2.1)) ⁻¹' {p | P p.1 p.2} := by
      ext p
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage]
      tauto
    rw [h5]
    exact (measurable_fst Tran.isOpen_interiorStates.measurableSet).compl.union (h4 hPm)
  rw [Measure.ae_ae_comm (p := fun (y : M.LState) (l : ℝ) =>
    y ∈ M.interiorStates → P (M.toPhase y) (l * M.massNorm y.2.1)) hmeas] at h3
  obtain ⟨l, hl, hl0⟩ : ∃ l : ℝ, (∀ᵐ y ∂(Measure.addHaar : Measure M.LState),
      y ∈ M.interiorStates → P (M.toPhase y) (l * M.massNorm y.2.1)) ∧ 0 < l := by
    by_contra hcon
    push Not at hcon
    have h4 : volume (Ioi (0 : ℝ)) = 0 := by
      refine measure_mono_null (fun l hl => ?_) (ae_iff.1 h3)
      intro h5
      exact absurd (hcon l h5) (not_le.2 hl)
    simp at h4
  obtain ⟨f, hf⟩ := Tran.exists_speedEquiv M (inv_ne_zero hl0.ne')
  filter_upwards [Tran.ae_comp f hl] with y hy hyi J
  rw [hf] at hy
  have hli : 0 < l⁻¹ := inv_pos.2 hl0
  have h5 : ((y.1, l⁻¹ • y.2) : M.LState) ∈ M.interiorStates :=
    ⟨hyi.1, smul_ne_zero hli.ne' hyi.2⟩
  have h6 := hy h5
  have h7 : M.toPhase (y.1, l⁻¹ • y.2) = M.toPhase y := by
    unfold toPhase
    simp only
    rw [Tran.toUnitSpeed_smul hli]
  have h8 : l * M.massNorm (l⁻¹ • y.2 : M.velSpace).1 = M.massNorm y.2.1 := by
    rw [Submodule.coe_smul, Tran.massNorm_smul hli, ← mul_assoc, mul_inv_cancel₀ hl0.ne', one_mul]
  simp only [P] at h6
  rw [h7, h8] at h6
  exact h6 (Tran.massNorm_pos fun h => hyi.2 (Subtype.ext h)) J

/-- Almost every state is in an open set after arbitrarily large multiples of a path length. -/
theorem vnul_ae (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {T : ℝ → M.UPhase → M.UPhase}
    (hT : M.IsUBilliardFlow T) (hmix : MixingFlow M.uliouville T) {U : Set M.UPhase}
    (hU : IsOpen U) (hne : ∃ z ∈ M.interiorStates, M.toPhase z ∈ U)
    (hUs : ∀ z ∈ U, ∀ q, M.uproj q = z.1 → M.UStrict q) {u : ℕ → ℝ} (hu : Tendsto u atTop atTop)
    (β : ℝ) :
    ∀ᵐ x ∂(Measure.addHaar : Measure (Conf ι ν × Conf ι ν)),
      M.UStrict x.1 → ∀ J : ℕ, ∃ j ≥ J, x ∈ vnulVis M U β (u j) := by
  have hgood : ∀ᵐ y ∂(Measure.addHaar : Measure M.LState), y ∈ M.interiorStates →
      Tran.Good T (M.toPhase y) := Tran.ae_lift hν hN hT.trajectory
  have hvis := vnul_speed_visits hν hN hT hmix hU.measurableSet (vnul_pos hν hN hU hne)
    (t := fun j s => u j - β * s) (fun j => by fun_prop)
    (fun s => tendsto_atTop_add_const_right _ _ hu)
  have hnz : ∀ᵐ y ∂(Measure.addHaar : Measure M.LState), y.2 ≠ 0 := by
    have h1 : LinearMap.ker (LinearMap.snd ℝ (Conf ι ν) M.velSpace) ≠ ⊤ := by
      intro h2
      obtain ⟨w, hw⟩ := Avoi.exists_velocity (M := M) hν hN
      have h3 : ((0, w) : M.LState) ∈ LinearMap.ker (LinearMap.snd ℝ (Conf ι ν) M.velSpace) := by
        rw [h2]
        trivial
      exact hw (LinearMap.mem_ker.1 h3)
    have h2 := Measure.addHaar_submodule (Measure.addHaar : Measure M.LState) _ h1
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with y hy h0
    exact hy (LinearMap.mem_ker.2 h0)
  filter_upwards [Avoi.ae_restState hgood, Avoi.ae_restState hvis, Avoi.ae_restState hnz]
    with x h1 h2 h3 hx J
  have hyi : M.restState x ∈ M.interiorStates := ⟨hx, h3⟩
  have hσ : 0 < M.speed x := Tran.massNorm_pos fun h => h3 (Subtype.ext h)
  obtain ⟨q, v, hreg, hq0, hv0, hproj⟩ := Tran.exists_lifted h3 (h1 hyi)
  obtain ⟨J', hJ'⟩ := (hu.eventually (eventually_gt_atTop (β * M.speed x))).exists_forall_of_atTop
  obtain ⟨j, hj, hjU⟩ := h2 hyi (max J J')
  refine ⟨j, (le_max_left _ _).trans hj, hx, ?_⟩
  have hpos := hJ' j ((le_max_right _ _).trans hj)
  set w : ℝ := (u j - β * M.speed x) / M.speed x with hw
  have hw0 : 0 < w := div_pos (by linarith) hσ
  have hwσ : u j - β * M.speed x = w * M.speed x := (div_mul_cancel₀ _ hσ.ne').symm
  have hs : M.massNorm (M.restState x).2.1 = M.speed x := rfl
  obtain ⟨h4, h5⟩ := hproj w
  rw [hs, mul_comm, ← hwσ] at h4 h5
  have hstr : M.UStrict (q w) := hUs _ hjU _ h4
  have hthr : M.Through (Icc 0 w) q v (M.restState x) :=
    ⟨(regularOn_iff _ _ _).2 fun τ _ => hreg τ, hq0, hv0⟩
  have hvm : v w ∈ M.velSpace ∧ M.massNorm (v w) = M.massNorm (v 0) :=
    Comi.comi_speed hw0 (fun τ _ => hreg τ) (by rw [hv0]; exact (M.restState x).2.2)
      (Comi.comi_not_hit_of_strict hstr)
  refine ⟨_, by rw [hwσ]; exact exit_afterPath hthr hx hw0 le_rfl hstr, ?_⟩
  have h6 : M.toPhase (M.restState (q w + w • nul M x.2, v w + nul M x.2)) =
      T (u j - β * M.speed x) (M.toPhase (M.restState x)) := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · rw [← h4]
      change M.uproj (q w + w • nul M x.2) = M.uproj (q w)
      refine (QuotientAddGroup.eq.2 ?_).symm
      rw [neg_add_cancel_left, ← map_smul]
      exact nul_mem_utranslations _
    · have h7 : (M.internal (v w + nul M x.2) : Conf ι ν) = v w := by
        rw [internal_eq, map_add, nul_of_mem hvm.1, nul_nul, zero_add, add_sub_cancel_right]
      change (M.massNorm (M.internal (v w + nul M x.2)).1)⁻¹ • (M.internal (v w + nul M x.2)).1 = _
      rw [h7, hvm.2, hv0, hs, h5, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]
  rw [h6]
  exact hjU

/-- The states in a ball that are not in an open set after finitely many multiples of a path length have a
small volume. -/
theorem vnul_small (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {T : ℝ → M.UPhase → M.UPhase}
    (hT : M.IsUBilliardFlow T) (hmix : MixingFlow M.uliouville T) {U : Set M.UPhase}
    (hU : IsOpen U) (hne : ∃ z ∈ M.interiorStates, M.toPhase z ∈ U)
    (hUs : ∀ z ∈ U, ∀ q, M.uproj q = z.1 → M.UStrict q) {u : ℕ → ℝ} (hu0 : ∀ j, 0 < u j)
    (hu : Tendsto u atTop atTop) (β : ℝ) (x₀ : Conf ι ν × Conf ι ν) (B : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, (Measure.addHaar : Measure (Conf ι ν × Conf ι ν))
      {x ∈ Metric.closedBall x₀ B | M.UStrict x.1 ∧ ∀ j < n, x ∉ vnulVis M U β (u j)} ≤
        ENNReal.ofReal δ := by
  have hstrict : IsOpen {q : Conf ι ν | M.UStrict q} := Comp.comp_isOpen_strict
  set F : ℕ → Set (Conf ι ν × Conf ι ν) := fun n => Metric.closedBall x₀ B ∩
    (Prod.fst ⁻¹' {q : Conf ι ν | M.UStrict q} ∩ ⋂ j : ℕ, {x | j < n → x ∉ vnulVis M U β (u j)})
    with hF
  have hFm : ∀ n, MeasurableSet (F n) := fun n => by
    refine Metric.isClosed_closedBall.measurableSet.inter ((measurable_fst hstrict.measurableSet).inter
      (MeasurableSet.iInter fun j => ?_))
    by_cases hj : j < n
    · simp only [hj, forall_const]
      exact (vnul_isOpen_vis hU (hu0 j)).measurableSet.compl
    · simp [hj]
  have hanti : Antitone F := fun n n' hnn x hx =>
    ⟨hx.1, hx.2.1, mem_iInter.2 fun j hj => mem_iInter.1 hx.2.2 j (hj.trans_le hnn)⟩
  have hlim := tendsto_measure_iInter_atTop
    (μ := (Measure.addHaar : Measure (Conf ι ν × Conf ι ν))) (fun n => (hFm n).nullMeasurableSet)
    hanti ⟨0, ((measure_mono inter_subset_left).trans_lt
      (isCompact_closedBall _ _).measure_lt_top).ne⟩
  have hzero : (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) (⋂ n, F n) = 0 := by
    have h1 := vnul_ae hν hN hT hmix hU hne hUs hu β
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h1)
    intro h2
    obtain ⟨j, -, hj⟩ := h2 (mem_iInter.1 hx 0).2.1 0
    exact mem_iInter.1 (mem_iInter.1 hx (j + 1)).2.2 j (Nat.lt_succ_self j) hj
  rw [hzero] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (Iic_mem_nhds (ENNReal.ofReal_pos.2 hδ))).exists
  refine ⟨n, (measure_mono ?_).trans hn⟩
  rintro x ⟨h1, h2, h3⟩
  exact ⟨h1, h2, mem_iInter.2 fun j hj => h3 j hj⟩

/-! ### The local statement -/

set_option maxHeartbeats 1000000 in
/-- Near a state of speed one with a sufficient window almost every state of the hypersurface with a regular
forward orbit is in a given open set after arbitrarily large multiples of a path length, when the clock
starts at the time `-β`. -/
theorem vnul_local (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate)
    (hin : SemialgebraicGraphs) {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀)
    {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (hmix : MixingFlow M.uliouville T)
    {x₀ : Conf ι ν × Conf ι ν} (hx : M.UStrict x₀.1) (hE : M.speed x₀ = 1)
    (hwin : M.HasWindow x₀) {W : Set (Conf ι ν × Conf ι ν)} (hW : IsOpen W) (hxW : x₀ ∈ W)
    {φ : Conf ι ν × Conf ι ν → ℝ} (hφ : ContDiffOn ℝ 1 φ W) (h0 : φ x₀ = 0)
    (hd : ∀ x ∈ W, φ x = 0 → ∃ z w : Conf ι ν, M.massInner z w < 0 ∧
      ∀ ξ, fderiv ℝ φ x ξ = M.massInner z ξ.1 + M.massInner w ξ.2)
    {V : Set M.UPhase} (hV : IsOpen V)
    (hne : ∃ x : Conf ι ν × Conf ι ν, M.UStrict x.1 ∧ 0 < M.speed x ∧ M.toPhase (M.restState x) ∈ V)
    {g : ℝ} (hg : 0 < g) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ ρ > (0 : ℝ), μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1]
      {x ∈ Metric.ball x₀ ρ | φ x = 0 ∧ (∃ q v, M.OrbitOf (Ici 0) q v x) ∧
        ∃ k₀ : ℕ, ∀ k ≥ k₀, x ∉ vnulVis M V β (k * g)} = 0 := by
  have hν1 : 1 ≤ ν := by omega
  obtain ⟨z, w, hzw, hzd⟩ := hd x₀ hxW h0
  set a : Conf ι ν × Conf ι ν := (w, -w) with ha
  set μ : Measure (Conf ι ν × Conf ι ν) := Measure.addHaar with hμ
  -- the constants of the ingredients
  obtain ⟨ρ₁, hρ₁, r, hr, hfoc⟩ := focusing_rate hx (hφ.contDiffAt (hW.mem_nhds hxW)) hzd hzw
  obtain ⟨ρ₂, hρ₂, D, hDm, hDi, hDb⟩ :=
    exists_distortion_majorant hν hN hε₀ hcoll hT hx hE hwin w
  obtain ⟨U, hU, hxU, θ, hθ, h, hh, C, hC, N, ℓ₀, hℓ₀, ℓ₁, ρ₃, hρ₃, hexit⟩ :=
    Model.exit_near_singular hν hN hε₀ hcoll hx hE hwin w
  obtain ⟨ρ₄, hρ₄, hcut⟩ := singular_cut_small hν hN hM hin hε₀ hcoll hT hx hE hW hxW hφ hd hU hxU hθ
    hh N hℓ₀ (ℓ₁ := ℓ₁) hC
  obtain ⟨c₀, hc₀, hflux⟩ := flux_le μ
  obtain ⟨V', hV', hne', hstrV', r₀, hr₀, hshadow⟩ := vnul_shadow hV hne
  obtain ⟨Cn, hCn, hCnb⟩ := stab_norm_sq_le (M := M)
  have hstrict : IsOpen {q : Conf ι ν | M.UStrict q} := Comp.comp_isOpen_strict
  set K : ℝ := ‖fderiv ℝ φ x₀‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  have hnear : ∀ᶠ x in 𝓝 x₀, x ∈ W ∧ M.UStrict x.1 ∧ ‖fderiv ℝ φ x‖ < K ∧ 1 / 2 < M.speed x ∧
      M.speed x < 2 := by
    have h1 : ContinuousAt (fun x => ‖fderiv ℝ φ x‖) x₀ :=
      ((hφ.contDiffAt (hW.mem_nhds hxW)).continuousAt_fderiv one_ne_zero).norm
    have h2 : ContinuousAt M.speed x₀ := Avol.continuous_speed.continuousAt
    exact (show ∀ᶠ x in 𝓝 x₀, x ∈ W from hW.mem_nhds hxW).and
      ((show ∀ᶠ x : Conf ι ν × Conf ι ν in 𝓝 x₀, M.UStrict x.1 from
        (hstrict.preimage continuous_fst).mem_nhds hx).and
      ((h1.eventually (gt_mem_nhds (lt_add_one _))).and
        ((h2.eventually (lt_mem_nhds (by rw [hE]; exact one_half_lt_one))).and
          (h2.eventually (gt_mem_nhds (by rw [hE]; exact one_lt_two))))))
  obtain ⟨ρ₅, hρ₅, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  set ρ₀ : ℝ := min (min ρ₁ ρ₂) (min (min ρ₃ ρ₄) ρ₅) with hρ₀
  have hρ₀0 : 0 < ρ₀ := by positivity
  have h01 : ρ₀ ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have h02 : ρ₀ ≤ ρ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have h03 : ρ₀ ≤ ρ₃ := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have h04 : ρ₀ ≤ ρ₄ := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have h05 : ρ₀ ≤ ρ₅ := (min_le_right _ _).trans (min_le_right _ _)
  have hB : ∀ x ∈ Metric.ball x₀ ρ₀, x ∈ W ∧ M.UStrict x.1 ∧ ‖fderiv ℝ φ x‖ < K ∧
      1 / 2 < M.speed x ∧ M.speed x < 2 := fun x hx => hball x (Metric.ball_subset_ball h05 hx)
  have hφB : ContDiffOn ℝ 1 φ (Metric.ball x₀ ρ₀) := hφ.mono fun x hx => (hB x hx).1
  -- the direction of the lifts is bounded
  have hdet : ∀ t : ℝ, 0 < t → ∀ x ∈ M.regularTo t, (fderiv ℝ (twoPoint M t) x).det ≠ 0 := by
    intro t ht x hxt h1
    have h2 := (twoPoint_props (M := M) ht).2.2.1 x hxt
    rw [h1, abs_zero] at h2
    exact h2.1.ne h2.2
  set K₂ : ℝ := ‖w‖ + √Cn * r⁻¹ + 1 with hK₂
  have hK₂0 : 0 < K₂ := by positivity
  have hdir : ∀ t ≥ (1 : ℝ), ∀ x ∈ Metric.ball x₀ ρ₀, x ∈ M.regularTo t →
      ‖dir (twoPoint M t) a x‖ < K₂ := by
    intro t ht x hxB hxt
    have ht0 : 0 < t := by linarith
    obtain ⟨h1, -⟩ := dir_spec (a := a) (hdet t ht0) hxt
    have h2 := (hfoc t ht x (Metric.ball_subset_ball h01 hxB) hxt _ h1).2
    have h3 : (dir (twoPoint M t) a x).1 = w := by
      obtain ⟨hxs, s, l, hF, rfl⟩ := hxt
      obtain ⟨L, hL, hL'⟩ := Twop.hasFDerivAt_twoPoint hxs hF
      rw [hL.fderiv, hL'] at h1
      exact congrArg Prod.fst h1
    have h4 : ‖(dir (twoPoint M t) a x).2‖ ≤ √Cn * r⁻¹ := by
      have h5 := hCnb (dir (twoPoint M t) a x).2
      rw [← rate_massNorm_sq] at h5
      have h6 := Real.sqrt_le_sqrt h5
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hCn.le,
        Real.sqrt_sq (rate_massNorm_nonneg _)] at h6
      exact h6.trans (by gcongr)
    rw [Prod.norm_def, max_lt_iff, h3]
    have h5 : 0 ≤ √Cn * r⁻¹ := by positivity
    constructor <;> linarith [norm_nonneg w]
  set n₁ : ℝ := (Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1 with hn₁
  set κ₀ : ℝ≥0∞ := ENNReal.ofReal (c₀ * r / K) with hκ₀
  have hκ₀0 : κ₀ ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hκ₀t : κ₀ ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨ρ₀ / 4, by positivity, ?_⟩
  -- it is enough to treat a fixed bound of the multiples
  have hfix : ∀ k₀ : ℕ, μH[n₁] {x ∈ Metric.ball x₀ (ρ₀ / 4) | φ x = 0 ∧
      (∃ q v, M.OrbitOf (Ici 0) q v x) ∧ ∀ k ≥ k₀, x ∉ vnulVis M V β (k * g)} = 0 := by
    intro k₀
    obtain ⟨k₁, hk₁⟩ := exists_nat_ge ((2 * β + 2) / g)
    let u : ℕ → ℝ := fun j => ((k₀ + k₁ + j : ℕ) : ℝ) * g
    have hu2 : ∀ j, 2 * β + 2 ≤ u j := fun j => by
      have h1 : (k₁ : ℝ) ≤ ((k₀ + k₁ + j : ℕ) : ℝ) := by exact_mod_cast (by omega)
      have h2 := (div_le_iff₀ hg).1 hk₁
      calc 2 * β + 2 ≤ k₁ * g := h2
        _ ≤ ((k₀ + k₁ + j : ℕ) : ℝ) * g := by gcongr
    have hu0 : ∀ j, 0 < u j := fun j => by linarith [hu2 j]
    have hut : Tendsto u atTop atTop := by
      refine Tendsto.atTop_mul_const hg (tendsto_natCast_atTop_atTop.comp ?_)
      exact tendsto_atTop_mono (fun j => Nat.le_add_left j (k₀ + k₁)) tendsto_id
    -- the states that avoid the open set up to a part of the time `t`
    let As : ℝ → Set (Conf ι ν × Conf ι ν) := fun t => {x ∈ Metric.ball x₀ (ρ₀ / 4) | φ x = 0 ∧
      x ∈ M.regularTo t ∧ ∀ j, u j ≤ t / 4 → x ∉ vnulVis M V β (u j)}
    have hcore : ∀ δ > (0 : ℝ), ∃ t₀ ≥ (1 : ℝ), ∀ t ≥ t₀, κ₀ * μH[n₁] (As t) ≤
        ENNReal.ofReal (3 * δ) := by
      intro δ hδ
      have hDint := Avol.lintegral_near hν1 hN hDm hDi (x₀ := x₀) (ρ := ρ₀)
        (fun x hx => ⟨(hB x hx).2.1, one_half_pos.trans (hB x hx).2.2.2.1⟩)
      obtain ⟨s₁, hs₁, hlayer⟩ := Avol.layer_integral_small μ hφB (fun x hx h1 h2 => by
        obtain ⟨z', w', h3, h4⟩ := hd x (hB x hx).1 h1
        have h5 := h4 (w', 0)
        rw [h2, mInner_zero_right, add_zero] at h5
        have h6 : (0 : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ) (w', 0) = 0 := rfl
        rw [h6] at h5
        simp only at h5
        linarith) hDint hδ
      obtain ⟨η₀, hη₀, hcutη⟩ := hcut δ hδ
      set m : ℝ := M.massNorm w with hm
      have hm0 : 0 ≤ m := rate_massNorm_nonneg _
      set η : ℝ := min (ρ₀ / (8 * K₂)) (min (min η₀ s₁ / (K * K₂)) (r₀ / (m + 1))) with hη
      have hη0 : 0 < η := by positivity
      have hη1 : K₂ * η ≤ ρ₀ / 8 := by
        calc K₂ * η ≤ K₂ * (ρ₀ / (8 * K₂)) := by gcongr; exact min_le_left _ _
          _ = ρ₀ / 8 := by field_simp
      have hη2 : K * (K₂ * η) ≤ min η₀ s₁ := by
        calc K * (K₂ * η) ≤ K * (K₂ * (min η₀ s₁ / (K * K₂))) := by
              gcongr
              exact (min_le_right _ _).trans (min_le_left _ _)
          _ = min η₀ s₁ := by field_simp
      have hη3 : η * m ≤ r₀ := by
        calc η * m ≤ r₀ / (m + 1) * (m + 1) := by
              gcongr
              · exact (min_le_right _ _).trans (min_le_right _ _)
              · linarith
          _ = r₀ := by field_simp
      obtain ⟨n₀, hn₀⟩ := vnul_small hν1 hN hT hmix hV' hne' hstrV' hu0 hut β x₀ ρ₀
        (δ := δ * η) (by positivity)
      have hsum0 : 0 ≤ ∑ j ∈ Finset.range n₀, u j := Finset.sum_nonneg fun j _ => (hu0 j).le
      refine ⟨1 + 4 * ∑ j ∈ Finset.range n₀, u j, by linarith, fun t ht => ?_⟩
      have ht1 : 1 ≤ t := by linarith
      have ht0 : 0 < t := by linarith
      have hjt : ∀ j < n₀, u j ≤ t / 4 := fun j hj => by
        have := Finset.single_le_sum (f := u) (fun j _ => (hu0 j).le) (Finset.mem_range.2 hj)
        linarith
      obtain ⟨hopen, hsmooth, hjac, -⟩ := twoPoint_props (M := M) ht0
      set Ψ := twoPoint M t with hΨdef
      set Ω : Set (Conf ι ν × Conf ι ν) := M.regularTo t ∩ Metric.ball x₀ ρ₀ with hΩdef
      have hΩ : IsOpen Ω := hopen.inter Metric.isOpen_ball
      have hΨ : ContDiffOn ℝ 2 Ψ Ω := hsmooth.mono inter_subset_left
      have hdetΩ : ∀ x ∈ Ω, (fderiv ℝ Ψ x).det ≠ 0 := fun x hx => hdet t ht0 x hx.1
      have hquart : Metric.ball x₀ (ρ₀ / 4) ⊆ Metric.ball x₀ (ρ₀ / 2) :=
        Metric.ball_subset_ball (by linarith)
      have hquart' : Metric.ball x₀ (ρ₀ / 4) ⊆ Metric.ball x₀ ρ₀ :=
        Metric.ball_subset_ball (by linarith)
      have hhalf : Metric.ball x₀ (ρ₀ / 2) ⊆ Metric.ball x₀ ρ₀ :=
        Metric.ball_subset_ball (by linarith)
      let A : ℝ → Set (Conf ι ν × Conf ι ν) := fun ε => As t ∩ {x | ∃ y, LiftsTo Ψ Ω a x y ε}
      have hAsm : MeasurableSet (As t) := by
        have h1 : MeasurableSet (Metric.ball x₀ (ρ₀ / 4) ∩ {x | φ x = 0}) := by
          have h2 : Metric.ball x₀ (ρ₀ / 4) ∩ {x | φ x = 0} =
              Metric.ball x₀ (ρ₀ / 4) \ (Metric.ball x₀ (ρ₀ / 4) ∩ φ ⁻¹' {0}ᶜ) := by
            ext x
            simp only [mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff, mem_preimage, mem_compl_iff,
              mem_singleton_iff]
            tauto
          rw [h2]
          exact Metric.isOpen_ball.measurableSet.diff
            ((hφB.continuousOn.mono hquart').isOpen_inter_preimage Metric.isOpen_ball
              isOpen_compl_singleton).measurableSet
        have h2 : As t = (Metric.ball x₀ (ρ₀ / 4) ∩ {x | φ x = 0}) ∩ (M.regularTo t ∩
            ⋂ j : ℕ, {x | u j ≤ t / 4 → x ∉ vnulVis M V β (u j)}) := by
          ext x
          simp only [As, mem_inter_iff, mem_ofPred_eq, mem_iInter]
          tauto
        rw [h2]
        refine h1.inter (hopen.measurableSet.inter (MeasurableSet.iInter fun j => ?_))
        by_cases hj : u j ≤ t / 4
        · simp only [hj, forall_const]
          exact (vnul_isOpen_vis hV (hu0 j)).measurableSet.compl
        · simp [hj]
      have hclaim : ∀ᶠ ε : ℝ in 𝓝[>] 0, κ₀ * μH[n₁] (A ε) ≤ ENNReal.ofReal (3 * δ) := by
        set n : ℕ := ⌈2 * t / h⌉₊ with hn
        filter_upwards [hcutη n, self_mem_nhdsWithin,
          (eventually_lt_nhds hη0).filter_mono nhdsWithin_le_nhds,
          (eventually_lt_nhds hρ₃).filter_mono nhdsWithin_le_nhds] with ε hε1 hε hε2 hε3
        have hε0 : (0 : ℝ) < ε := hε
        set S : Set (Conf ι ν × Conf ι ν) :=
          {y | ∃ x ∈ A ε, ∃ τ ∈ Ico 0 η, LiftsTo Ψ Ω a x y τ} with hS
        have hAΩ : A ε ⊆ Ω := fun x hx => ⟨hx.1.2.2.1, hquart' hx.1.1⟩
        have hflx := hflux Ω (A ε) S Ψ φ a (fun x => D (M.toPhase (M.restState x))) η ε r K hΩ hΨ
          (hφB.mono inter_subset_right) hε0 hε2.le hr hK0
          (fun x hx => ⟨hdetΩ x hx, (hB x hx.2).2.2.1.le, fun ξ hξ =>
            (hfoc t ht1 x (Metric.ball_subset_ball h01 hx.2) hx.1 ξ hξ).1⟩)
          (hDm.comp (Brid.measurable_toPhase.comp Avol.continuous_restState.measurable))
          (by
            filter_upwards [hDb t ht1] with x hx hxΩ ξ hξ
            have h1 := hx (Metric.ball_subset_ball h02 hxΩ.2) hxΩ.1 ξ hξ
            have h2 : (fun y => Real.log |(fderiv ℝ Ψ y).det|) =ᶠ[𝓝 x]
                fun y => Real.log (posJac M t y) := by
              filter_upwards [hopen.mem_nhds hxΩ.1] with y hy
              rw [(hjac y hy).2]
            rw [h2.fderiv_eq]
            exact h1)
          (hAsm.inter (isOpen_liftable hΩ hΨ hdetΩ hε0.le).measurableSet) hAΩ
          (fun x hx => ⟨hx.1.2.1, hx.2⟩) rfl
        -- the points that are reached
        have hSfacts : ∀ y ∈ S, y ∈ Metric.ball x₀ (ρ₀ / 2) ∧ |φ y| ≤ min η₀ s₁ ∧ y ∈ M.regularTo t ∧
            ∀ j < n₀, y ∉ vnulVis M V' β (u j) := by
          rintro y ⟨x, hxA, τ, hτ, hlift⟩
          have hτK : K₂ * τ ≤ ρ₀ / 8 := le_trans (by gcongr; exact hτ.2.le) hη1
          obtain ⟨c, hc, hc0, hcτ, hl⟩ := id hlift
          have hstay := Avol.lift_stays hΩ hΨ hdetΩ hK₂0 (fun x' h1 h2 => hdir t ht1 x' h1 h2.1)
            (hquart hxA.1.1) (by linarith) hc hc0 hl τ ⟨hτ.1, le_rfl⟩
          rw [hcτ] at hstay
          have hyB : y ∈ Metric.ball x₀ (ρ₀ / 2) := by
            have h1 := hxA.1.1
            rw [Metric.mem_ball, dist_eq_norm] at h1 ⊢
            have h2 : y - x₀ = (y - x) + (x - x₀) := by abel
            rw [h2]
            linarith [norm_add_le (y - x) (x - x₀), hstay.1]
          have hyΩ : y ∈ Ω := by
            rw [← hcτ]
            exact (hl τ ⟨hτ.1, le_rfl⟩).1
          refine ⟨hyB, ?_, hyΩ.1, fun j hj hvis => ?_⟩
          · have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := φ) (C := K)
              (fun x' hx' => (hφB.contDiffAt (Metric.isOpen_ball.mem_nhds hx')).differentiableAt
                one_ne_zero) (fun x' hx' => (hB x' hx').2.2.1.le) (convex_ball x₀ ρ₀)
              (hquart' hxA.1.1) (hhalf hyB)
            rw [hxA.1.2.1, sub_zero, Real.norm_eq_abs] at h1
            refine h1.trans (le_trans ?_ hη2)
            have h2 : K₂ * τ ≤ K₂ * η := by gcongr; exact hτ.2.le
            gcongr
            exact hstay.1.trans h2
          · -- the initial point of the lift is in the larger set after the same path length
            refine hxA.1.2.2.2 j (hjt j hj) ?_
            have hxΩ : x ∈ Ω := hAΩ hxA
            obtain ⟨q, v, hq, -⟩ := exit_orbit hxΩ.1
            obtain ⟨q', v', hq', -⟩ := exit_orbit hyΩ.1
            have hle : τ * m ≤ r₀ := le_trans (by gcongr; exact hτ.2.le) hη3
            have h9 : LiftsTo (twoPoint M t) (M.regularTo t) (w, -w) x y τ :=
              ⟨c, hc, hc0, hcτ, fun s hs => ⟨(hl s hs).1.1, (hl s hs).2⟩⟩
            have hbx := hB x hxΩ.2
            have hby := hB y hyΩ.2
            have h10 := vnul_time ht0 hτ.1 (Ω := Ω) inter_subset_left
              (fun x' hx' => (hB x' hx'.2).2.2.2.1) hlift (hu0 j) (hjt j hj)
            exact hshadow t (u j) β x y q v q' v' ht1 hβ (hu2 j) (hjt j hj) hq hq' hbx.2.1
              hbx.2.2.2 hby.2.2.2
              (fun s hs => (lift_displacement ht0 hτ.1 h9 hq hq' s hs).trans hle)
              (h10.trans (by rw [mul_comm]; exact hle)) hvis
        have hoe : ENNReal.ofReal (1 / η) * ENNReal.ofReal (δ * η) = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
        have hoe' : ENNReal.ofReal (1 / ε) * ENNReal.ofReal (δ * ε) = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
        have hb1 : ENNReal.ofReal (1 / η) * μ S ≤ ENNReal.ofReal δ := by
          rw [← hoe]
          refine mul_le_mul' le_rfl (le_trans (measure_mono fun y hy => ?_) hn₀)
          obtain ⟨h1, -, h3, h4⟩ := hSfacts y hy
          exact ⟨Metric.ball_subset_closedBall (hhalf h1), h3.1, h4⟩
        have hb2 : ∫⁻ x in S, D (M.toPhase (M.restState x)) ∂μ ≤ ENNReal.ofReal δ := by
          refine le_trans (lintegral_mono_set fun y hy => ?_) hlayer
          obtain ⟨h1, h2, -⟩ := hSfacts y hy
          exact ⟨hhalf h1, h2.trans (min_le_right _ _)⟩
        have hb3 : ENNReal.ofReal (1 / ε) * μ {y ∈ S | ¬ ∃ z, LiftsTo Ψ Ω a y z ε} ≤
            ENNReal.ofReal δ := by
          rw [← hoe']
          refine mul_le_mul' le_rfl (le_trans (measure_mono fun y hy => ?_) hε1)
          obtain ⟨h1, h2, h3, -⟩ := hSfacts y hy.1
          have h4 : ¬ ∃ z, LiftsTo (twoPoint M t) (M.regularTo t) (w, -w) y z ε := by
            rintro ⟨z', c, hc, hc0, hcε, hl⟩
            have hεK : K₂ * ε < ρ₀ / 2 := by
              have : K₂ * ε ≤ K₂ * η := by gcongr
              linarith
            have h5 := Avol.lift_stays hopen hsmooth (hdet t ht0) hK₂0
              (fun x' h1 h2 => hdir t ht1 x' h1 h2) h1 hεK hc hc0 hl
            exact hy.2 ⟨z', c, hc, hc0, hcε, fun s hs => ⟨⟨(hl s hs).1, (h5 s hs).2⟩, (hl s hs).2⟩⟩
          obtain ⟨k, hk1, hk2, z', hz', b, hb, hbd⟩ := hexit t ht1 y
            (Metric.ball_subset_ball h03 (hhalf h1)) h3 ε ⟨hε0, hε3⟩ h4
          refine ⟨Metric.ball_subset_ball h04 (hhalf h1), h2.trans (min_le_left _ _), k, hk1, ?_, z',
            hz', b, hb, hbd⟩
          have h5 : (k : ℝ) ≤ 2 * t / h := by
            rw [le_div_iff₀ hh]
            refine hk2.trans ?_
            have h6 := (hB y (hhalf h1)).2.2.2.2
            nlinarith
          exact_mod_cast h5.trans (Nat.le_ceil _)
        calc κ₀ * μH[n₁] (A ε) ≤ _ := hflx
          _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ :=
              add_le_add (add_le_add hb1 hb2) hb3
          _ = ENNReal.ofReal (3 * δ) := by
              rw [← ENNReal.ofReal_add hδ.le hδ.le, ← ENNReal.ofReal_add (by positivity) hδ.le]
              congr 1
              ring
      -- the sets with lifts of a given length exhaust the set
      have hexh : As t ⊆ ⋃ n : ℕ, A (1 / ((n : ℝ) + 1)) := by
        intro x hxt
        have hxΩ : x ∈ Ω := ⟨hxt.2.2.1, hquart' hxt.1⟩
        have h1 : LiftsTo Ψ Ω a x x 0 := ⟨fun _ => x, continuousOn_const, rfl, rfl, fun s hs =>
          ⟨hxΩ, by rw [le_antisymm hs.2 hs.1, zero_smul, add_zero]⟩⟩
        have h2 := lift_stable hΩ hΨ hdetΩ le_rfl h1 univ_mem
        have h3 : Tendsto (fun n : ℕ => (x, 1 / ((n : ℝ) + 1))) atTop (𝓝 (x, 0)) :=
          tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat
        obtain ⟨n, hn⟩ := (h3.eventually h2).exists
        obtain ⟨y, -, hy⟩ := hn (by positivity)
        exact mem_iUnion.2 ⟨n, hxt, y, hy⟩
      have hAmono : Monotone fun n : ℕ => A (1 / ((n : ℝ) + 1)) := by
        rintro n n' hnn x ⟨hx1, y, hy⟩
        have h1 : (n : ℝ) ≤ n' := by exact_mod_cast hnn
        obtain ⟨z', hz', -⟩ := lifts_split (σ := 1 / ((n' : ℝ) + 1)) (by positivity)
          (one_div_le_one_div_of_le (by positivity) (by linarith)) hy
        exact ⟨hx1, z', hz'⟩
      calc κ₀ * μH[n₁] (As t) ≤ κ₀ * μH[n₁] (⋃ n : ℕ, A (1 / ((n : ℝ) + 1))) :=
            mul_le_mul' le_rfl (measure_mono hexh)
        _ = ⨆ n : ℕ, κ₀ * μH[n₁] (A (1 / ((n : ℝ) + 1))) := by
            rw [hAmono.measure_iUnion, ENNReal.mul_iSup]
        _ ≤ ENNReal.ofReal (3 * δ) := by
            refine iSup_le fun n => ?_
            have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
              tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
                Eventually.of_forall fun n => by
                  rw [mem_Ioi]
                  positivity⟩
            obtain ⟨n', hn', hnn⟩ := ((h1.eventually hclaim).and (eventually_ge_atTop n)).exists
            exact (mul_le_mul' le_rfl (measure_mono (hAmono hnn))).trans hn'
    -- every orbit is free at the times shortly after a given time
    set Bad : Set (Conf ι ν × Conf ι ν) := {x ∈ Metric.ball x₀ (ρ₀ / 4) | φ x = 0 ∧
      (∃ q v, M.OrbitOf (Ici 0) q v x) ∧ ∀ k ≥ k₀, x ∉ vnulVis M V β (k * g)} with hBad
    have hsmall : ∀ δ > (0 : ℝ), κ₀ * μH[n₁] Bad ≤ ENNReal.ofReal (3 * δ) := by
      intro δ hδ
      obtain ⟨t₀, ht₀, hle⟩ := hcore δ hδ
      let Bs : ℕ → Set (Conf ι ν × Conf ι ν) := fun I =>
        ⋂ i : ℕ, {x | I ≤ i → x ∈ As (t₀ + 1 / ((i : ℝ) + 1))}
      have hBs : Monotone Bs := fun I I' hI x hx =>
        mem_iInter.2 fun i hi => mem_iInter.1 hx i (hI.trans hi)
      have hsub : Bad ⊆ ⋃ I, Bs I := by
        rintro x ⟨hxB, hx0, ⟨q, v, hreg, hq0⟩, havoid⟩
        obtain ⟨e, he, hfree⟩ := stab_free_right hreg (a := t₀) (by linarith)
        obtain ⟨I, hI⟩ := exists_nat_one_div_lt he
        refine mem_iUnion.2 ⟨I, mem_iInter.2 fun i hi => ?_⟩
        have hi' : (I : ℝ) ≤ i := by exact_mod_cast hi
        have h1 : 1 / ((i : ℝ) + 1) ≤ 1 / ((I : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have h2 : 0 < 1 / ((i : ℝ) + 1) := by positivity
        set t : ℝ := t₀ + 1 / ((i : ℝ) + 1) with ht
        have ht0 : 0 < t := by linarith
        have hregt : M.IsURegularTrajectoryOn (Icc 0 t) q v := fun τ hτ => hreg τ hτ.1
        have hxs : M.UStrict (q 0) := by
          have h3 := (hB x (Metric.ball_subset_ball (by linarith) hxB)).2.1
          rwa [← hq0] at h3
        obtain ⟨s, l, h3, hF, hsT, -, -⟩ := exists_follows_of_regular ht0 hregt
          ((ustrict_iff _).1 hxs).2 (hfree t ⟨by linarith, by linarith⟩)
        refine ⟨hxB, hx0, ?_, fun j _ => havoid (k₀ + k₁ + j) (by omega)⟩
        rw [← hq0]
        exact ⟨h3, s, l, hF, hsT⟩
      calc κ₀ * μH[n₁] Bad ≤ κ₀ * μH[n₁] (⋃ I, Bs I) := mul_le_mul' le_rfl (measure_mono hsub)
        _ = ⨆ I, κ₀ * μH[n₁] (Bs I) := by rw [hBs.measure_iUnion, ENNReal.mul_iSup]
        _ ≤ ENNReal.ofReal (3 * δ) := by
            refine iSup_le fun I => ?_
            have h1 : Bs I ⊆ As (t₀ + 1 / ((I : ℝ) + 1)) := fun x hx => mem_iInter.1 hx I le_rfl
            have h2 : 0 < 1 / ((I : ℝ) + 1) := by positivity
            exact (mul_le_mul' le_rfl (measure_mono h1)).trans (hle _ (by linarith))
    have h1 : Tendsto (fun δ : ℝ => ENNReal.ofReal (3 * δ)) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Continuous fun δ : ℝ => ENNReal.ofReal (3 * δ) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      have h3 := h2.tendsto 0
      rw [mul_zero, ENNReal.ofReal_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have h2 : κ₀ * μH[n₁] Bad ≤ 0 :=
      ge_of_tendsto h1 (by filter_upwards [self_mem_nhdsWithin] with δ hδ using hsmall δ hδ)
    exact (mul_eq_zero.1 (nonpos_iff_eq_zero.1 h2)).resolve_left hκ₀0
  -- the union over the bounds
  have hsub : {x ∈ Metric.ball x₀ (ρ₀ / 4) | φ x = 0 ∧ (∃ q v, M.OrbitOf (Ici 0) q v x) ∧
      ∃ k₀ : ℕ, ∀ k ≥ k₀, x ∉ vnulVis M V β (k * g)} ⊆ ⋃ k₀ : ℕ, {x ∈ Metric.ball x₀ (ρ₀ / 4) |
        φ x = 0 ∧ (∃ q v, M.OrbitOf (Ici 0) q v x) ∧ ∀ k ≥ k₀, x ∉ vnulVis M V β (k * g)} := by
    rintro x ⟨h1, h2, h3, k₀, h4⟩
    exact mem_iUnion.2 ⟨k₀, h1, h2, h3, h4⟩
  exact measure_mono_null hsub (measure_iUnion_null fun k₀ => hfix k₀)

/-! ### Transport to a state with a window -/

theorem vnul_rest_smul (p W : Conf ι ν) (c : ℝ) : M.restState (p, c • W) = (p, c • M.internal W) := by
  refine Prod.ext rfl ?_
  change M.internal (c • W) = c • M.internal W
  rw [← inL_apply, ← inL_apply, map_smul]

theorem vnul_speed_smul (p W : Conf ι ν) {c : ℝ} (hc : 0 < c) :
    M.speed (p, c • W) = c * M.speed (p, W) := by
  unfold speed
  simp only
  rw [Avog.internalFun_smul, Tran.massNorm_smul hc]

/-- When the state at the time `b`, with the speed changed by the factor `c⁻¹`, is in `U` after the path
length `r`, counted from the original state, then the original state is in `U` after this path length. -/
theorem vnul_later {U : Set M.UPhase} {x : Conf ι ν × Conf ι ν} (hx : M.UStrict x.1)
    {q v : ℝ → Conf ι ν} (hq : M.OrbitOf (Ici 0) q v x) {b c r : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hr : 0 < r) (hsp : M.speed (q b, v b) = M.speed x)
    (h : (q b, c⁻¹ • v b) ∈ vnulVis M U (b * c) r) :
    ∃ y, M.AfterPath r x y ∧ M.toPhase (M.restState y) ∈ U := by
  have hci : 0 < c⁻¹ := inv_pos.2 hc
  have hσ := vnul_vis_speed hr h
  obtain ⟨hs, z, hz, hzU⟩ := h
  set σ := M.speed (q b, c⁻¹ • v b) with hσd
  have hσx : M.speed x = c * σ := by
    rw [hσd, vnul_speed_smul _ _ hci, hsp, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have hσx0 : 0 < M.speed x := by rw [hσx]; exact mul_pos hc hσ
  set u : ℝ := r / σ - b * c with hu
  have huσ : r - b * c * σ = u * σ := by rw [hu, sub_mul, div_mul_cancel₀ _ hσ.ne']
  have horb : M.OrbitOf (Icc 0 u) (fun s => q (c⁻¹ * s + b)) (fun s => c⁻¹ • v (c⁻¹ * s + b))
      (q b, c⁻¹ • v b) := by
    refine ⟨(regularOn_iff _ _ _).2 fun s hs => ?_, by simp only [mul_zero, zero_add]⟩
    refine Tran.regularAt_affine hci ((regularOn_iff _ _ _).1 hq.1 _ ?_)
    have h1 : 0 ≤ c⁻¹ * s := mul_nonneg hci.le hs.1
    exact (by linarith : (0 : ℝ) ≤ c⁻¹ * s + b)
  rw [huσ] at hz
  obtain ⟨h1, hu0⟩ := vnul_ap_orbit_eq horb hs hσ le_rfl hz
  set w : ℝ := c⁻¹ * u + b with hw
  have hw0 : 0 < w := by positivity
  have hwr : w * M.speed x = r := by
    rw [hσx, hw, hu]
    field_simp
    ring
  have hzs := Cuts.cut_ap_strict hz
  rw [h1] at hzs hzU
  refine ⟨(q w, v w), ?_, ?_⟩
  · rw [← hwr]
    exact vnul_ap_orbit ⟨fun τ hτ => hq.1 τ hτ.1, hq.2⟩ hx hw0 le_rfl hzs
  · have h2 := vnul_phase_eq (M := M) (q w) (v w) M.utranslations.zero_mem hci
    rw [add_zero] at h2
    rw [h2, ← vnul_rest_smul]
    exact hzU

set_option maxHeartbeats 1000000 in
theorem vnul_visits_null (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate)
    (hin : SemialgebraicGraphs) {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀)
    {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (hmix : MixingFlow M.uliouville T)
    {W : Set (Conf ι ν × Conf ι ν)} (hW : IsOpen W) (hWi : ∀ x ∈ W, M.UStrict x.1)
    {φ : Conf ι ν × Conf ι ν → ℝ} (hφ : ContDiffOn ℝ 1 φ W)
    (hd : ∀ x ∈ W, φ x = 0 → M.NegForm (fderiv ℝ φ x))
    {U : Set M.UPhase} (hU : IsOpen U)
    (hne : ∃ x : Conf ι ν × Conf ι ν, M.UStrict x.1 ∧ 0 < M.speed x ∧ M.toPhase (M.restState x) ∈ U)
    {h : ℝ} (hh : 0 < h) :
    μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1]
      {x ∈ W | φ x = 0 ∧ M.WindowLater x ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ y, M.AfterPath (k * h) x y →
        M.toPhase (M.restState y) ∉ U} = 0 := by
  have hν1 : 1 ≤ ν := by omega
  set Bad : Set (Conf ι ν × Conf ι ν) := {x ∈ W | φ x = 0 ∧ M.WindowLater x ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
    ∀ y, M.AfterPath (k * h) x y → M.toPhase (M.restState y) ∉ U} with hBad
  refine measure_null_of_locally_null _ fun x₁ hx₁ => ?_
  obtain ⟨hx₁W, hx₁0, ⟨q₁, v₁, ⟨hreg₁, hq₁⟩, b, hb, hfree, hwin⟩, -⟩ := hx₁
  have hx₁s := hWi x₁ hx₁W
  have hq₁s : M.UStrict (q₁ 0) := by rw [← hq₁] at hx₁s; exact hx₁s
  obtain ⟨s, l, -, hF, hsT, hend, -⟩ := exists_follows_of_regular hb
    (fun τ hτ => hreg₁ τ hτ.1 : M.IsURegularTrajectoryOn (Icc 0 b) q₁ v₁)
    ((ustrict_iff _).1 hq₁s).2 hfree
  have hF₁ : Follows x₁.1 x₁.2 s l := by rw [← hq₁]; exact hF
  have hend₁ : endState x₁.1 x₁.2 s l = (q₁ b, v₁ b) := by rw [← hq₁]; exact hend
  -- the normalization of the speed
  set c : ℝ := M.speed (q₁ b, v₁ b) with hc
  have hc0 : 0 < c := Avog.speed_pos_of_window hν1 hN hwin
  have hci : 0 < c⁻¹ := inv_pos.2 hc0
  let Sc : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν) :=
    (ContinuousLinearMap.fst ℝ _ _).prod (c⁻¹ • ContinuousLinearMap.snd ℝ _ _)
  have hSc : ∀ y, Sc y = (y.1, c⁻¹ • y.2) := fun y => rfl
  have hScinj : Function.Injective Sc := by
    intro y y' h
    rw [hSc, hSc, Prod.mk.injEq] at h
    exact Prod.ext h.1 (smul_right_injective _ hci.ne' h.2)
  set E : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν :=
    fun y => Twop.endFun (l.map Prod.fst) (y, totalTime s l) with hEdef
  set G : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν := fun y => Sc (E y) with hG
  have hEs : ContDiffAt ℝ 2 E x₁ :=
    ContDiffAt.comp x₁ (g := Twop.endFun (l.map Prod.fst))
      (f := fun y : Conf ι ν × Conf ι ν => (y, totalTime s l))
      (Twop.contDiffAt_endFun l _ _ _ hF₁ _) (contDiffAt_id.prodMk contDiffAt_const)
  have hGs : ContDiffAt ℝ 2 G x₁ := Sc.contDiff.contDiffAt.comp x₁ hEs
  have hev := Avog.eventually_endFun hx₁s hF₁
  -- the derivative is invertible
  obtain ⟨-, s₁, l₁, hF₁', hT₁, hE₁, hD₁⟩ := hev.self_of_nhds
  obtain ⟨rfl, rfl⟩ := hF₁'.stab_unique _ _ _ _ _ _ hF₁ hT₁
  have hinj : Function.Injective
      ((Sc.comp (LinearMap.toContinuousLinearMap (tangentMap x₁.1 x₁.2 s₁ l₁)) :
        (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν)) :
          (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)) :=
    hScinj.comp (tangentMap_injective hF₁)
  let e' : (Conf ι ν × Conf ι ν) ≃L[ℝ] (Conf ι ν × Conf ι ν) :=
    (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv
  have he' : (e' : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν)) =
      Sc.comp (LinearMap.toContinuousLinearMap (tangentMap x₁.1 x₁.2 s₁ l₁)) := by
    refine ContinuousLinearMap.ext fun y => ?_
    rfl
  have hGd : HasFDerivAt G (e' : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν)) x₁ := by
    rw [he']
    exact Sc.hasFDerivAt.comp x₁ hD₁
  let e := hGs.toOpenPartialHomeomorph G hGd two_ne_zero
  have hx₁e : x₁ ∈ e.source := hGs.mem_toOpenPartialHomeomorph_source hGd two_ne_zero
  have hsymm : ContDiffAt ℝ 2 e.symm (G x₁) := hGs.to_localInverse hGd two_ne_zero
  set x₀ := G x₁ with hx₀
  have hx₀eq : x₀ = (q₁ b, c⁻¹ • v₁ b) := by
    have h1 : E x₁ = (q₁ b, v₁ b) := hE₁.symm.trans hend₁
    rw [hx₀, hG]
    simp only
    rw [h1, hSc]
  have hex₀ : e.symm x₀ = x₁ := e.left_inv hx₁e
  -- a neighbourhood of the new state
  set Good : Set (Conf ι ν × Conf ι ν) := {y | M.UStrict y.1 ∧ ∃ (s' : ℝ)
    (l' : List (M.Contact × ℝ)), Follows y.1 y.2 s' l' ∧ totalTime s' l' = totalTime s₁ l₁ ∧
      endState y.1 y.2 s' l' = E y ∧
      HasFDerivAt E (LinearMap.toContinuousLinearMap (tangentMap y.1 y.2 s' l')) y} with hGood
  have hGoodn : Good ∈ 𝓝 x₁ := hev
  have hxt : x₀ ∈ e.target := e.map_source hx₁e
  have hnear : ∀ᶠ y in 𝓝 x₀, y ∈ e.target ∧ e.symm y ∈ W ∧ e.symm y ∈ Good ∧
      ContDiffAt ℝ 2 e.symm y := by
    have h1 : Tendsto e.symm (𝓝 x₀) (𝓝 x₁) := by
      have := hsymm.continuousAt.tendsto
      rwa [hex₀] at this
    exact (show ∀ᶠ y in 𝓝 x₀, y ∈ e.target from e.open_target.mem_nhds hxt).and
      ((show ∀ᶠ y in 𝓝 x₀, e.symm y ∈ W from h1.eventually (hW.mem_nhds hx₁W)).and
        ((show ∀ᶠ y in 𝓝 x₀, e.symm y ∈ Good from h1.eventually hGoodn).and
          (hsymm.eventually (by decide))))
  obtain ⟨W', hW'sub, hW', hx₀W'⟩ := mem_nhds_iff.1 hnear
  have hφ' : ContDiffOn ℝ 1 (fun y => φ (e.symm y)) W' := fun y hy =>
    (ContDiffAt.comp y (hφ.contDiffAt (hW.mem_nhds (hW'sub hy).2.1))
      ((hW'sub hy).2.2.2.of_le one_le_two)).contDiffWithinAt
  have hd' : ∀ y ∈ W', φ (e.symm y) = 0 → ∃ z w : Conf ι ν, M.massInner z w < 0 ∧
      ∀ ξ, fderiv ℝ (fun y => φ (e.symm y)) y ξ = M.massInner z ξ.1 + M.massInner w ξ.2 := by
    intro y hy hy0
    obtain ⟨hyt, hyW, ⟨-, s', l', hF', hT', -, hD'⟩, hys⟩ := hW'sub hy
    obtain ⟨z, w, hzw, hzd⟩ := hd _ hyW hy0
    obtain ⟨z', w', h1, h2⟩ := Avog.conormal_transport l' _ _ _ hF' z w
    refine ⟨z', c • w', ?_, fun ξ => ?_⟩
    · rw [mInner_smul_right]
      exact mul_neg_of_pos_of_neg hc0 (h2.trans_lt hzw)
    · have hsd := (hys.differentiableAt two_ne_zero).hasFDerivAt
      have h3 : HasFDerivAt (fun y => φ (e.symm y)) _ y :=
        ((hφ.contDiffAt (hW.mem_nhds hyW)).differentiableAt one_ne_zero).hasFDerivAt.comp y hsd
      rw [h3.fderiv]
      set η := fderiv ℝ e.symm y ξ with hη
      change fderiv ℝ φ (e.symm y) η = _
      rw [hzd]
      -- the inverse of the derivative
      have h4 : HasFDerivAt (fun y => G (e.symm y)) _ y := (Sc.hasFDerivAt.comp _ hD').comp y hsd
      have h5 : (fun y => G (e.symm y)) =ᶠ[𝓝 y] id := by
        filter_upwards [e.open_target.mem_nhds hyt] with y' hy'
        exact e.right_inv hy'
      have h6 := h4.unique ((hasFDerivAt_id y).congr_of_eventuallyEq h5)
      have h7 : Sc (tangentMap (e.symm y).1 (e.symm y).2 s' l' η) = ξ :=
        congrArg (fun L : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν) => L ξ) h6
      rw [← h1 η, ← h7, hSc]
      simp only
      rw [mInner_smul_left, mInner_smul_right, ← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul]
  -- the local statement at the new state
  have hx₀s : M.UStrict x₀.1 := by
    rw [hx₀eq]
    have := hF₁.stab_strict_end
    rwa [hend₁] at this
  have hx₀E : M.speed x₀ = 1 := by
    rw [hx₀eq, vnul_speed_smul _ _ hci]
    exact inv_mul_cancel₀ hc0.ne'
  have hx₀w : M.HasWindow x₀ := by
    rw [hx₀eq]
    exact Avog.hasWindow_speed hwin hci
  obtain ⟨ρ, hρ, hnull⟩ := vnul_local hν hN hM hin hε₀ hcoll hT hmix hx₀s hx₀E hx₀w hW'
    hx₀W' hφ' (by rw [hex₀]; exact hx₁0) hd' hU hne hh (β := b * c) (by positivity)
  obtain ⟨K, t, ht, hlip⟩ := (hsymm.of_le one_le_two).exists_lipschitzOnWith
  -- the bad states near `x₁` are images of the bad states near `x₀`
  have hGc : ContinuousAt G x₁ := hGs.continuousAt
  have hUn : ∀ᶠ x in 𝓝 x₁, x ∈ Good ∧ x ∈ e.source ∧ G x ∈ t ∧ G x ∈ Metric.ball x₀ ρ :=
    (show ∀ᶠ x in 𝓝 x₁, x ∈ Good from hGoodn).and
      ((show ∀ᶠ x in 𝓝 x₁, x ∈ e.source from e.open_source.mem_nhds hx₁e).and
        ((hGc.eventually ht).and (hGc.eventually (Metric.ball_mem_nhds _ hρ))))
  refine ⟨Bad ∩ {x | x ∈ Good ∧ x ∈ e.source ∧ G x ∈ t ∧ G x ∈ Metric.ball x₀ ρ},
    inter_mem_nhdsWithin Bad hUn, ?_⟩
  set Bad' : Set (Conf ι ν × Conf ι ν) := {x ∈ Metric.ball x₀ ρ | φ (e.symm x) = 0 ∧
    (∃ q v, M.OrbitOf (Ici 0) q v x) ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, x ∉ vnulVis M U (b * c) (k * h)}
    with hBad'
  have hsub : Bad ∩ {x | x ∈ Good ∧ x ∈ e.source ∧ G x ∈ t ∧ G x ∈ Metric.ball x₀ ρ} ⊆
      e.symm '' (Bad' ∩ t) := by
    rintro x ⟨⟨hxW, hx0, ⟨q, v, ⟨hreg, hq⟩, -⟩, k₀, hk₀⟩, ⟨hxs, s', l', hF', hT', hE', -⟩, hxe, hxt',
      hxρ⟩
    have hinv' : e.symm (G x) = x := e.left_inv hxe
    -- the state at the time `b`
    have hTb : totalTime s' l' = b := hT'.trans hsT
    have h1 : endState x.1 x.2 s' l' = (q b, v b) := by
      have h2 : Follows (q 0) (v 0) s' l' := by rw [← hq] at hF'; exact hF'
      have h3 := h2.stab_endState_eq (fun τ hτ => hreg τ hτ.1) (by rw [← hq] at hxs; exact hxs)
      rw [hTb] at h3
      rw [← hq]
      exact h3
    have hGx : G x = (q b, c⁻¹ • v b) := by
      rw [hG]
      simp only
      rw [← hE', h1, hSc]
    have hsp : M.speed (q b, v b) = M.speed x := Cuts.cut_speed_after ⟨s', l', hF', rfl, h1⟩
    refine ⟨G x, ⟨⟨hxρ, by rw [hinv']; exact hx0, ⟨fun u => q (c⁻¹ * u + b),
      fun u => c⁻¹ • v (c⁻¹ * u + b), ?_, ?_⟩, max k₀ 1, fun k hk hvis => ?_⟩, hxt'⟩, hinv'⟩
    · rw [regularOn_iff]
      intro u hu
      refine Tran.regularAt_affine hci ((regularOn_iff _ _ _).1 hreg _ ?_)
      have h1 : 0 ≤ c⁻¹ * u := mul_nonneg hci.le hu
      exact (by linarith : (0 : ℝ) ≤ c⁻¹ * u + b)
    · simp only [mul_zero, zero_add]
      exact hGx.symm
    · rw [hGx] at hvis
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (le_max_right _ _).trans hk
      obtain ⟨y, hy, hyU⟩ := vnul_later hxs ⟨hreg, hq⟩ hb hc0 (by positivity) hsp hvis
      exact hk₀ k ((le_max_left _ _).trans hk) y hy hyU
  refine measure_mono_null hsub ?_
  have hdim : (0 : ℝ) ≤ (Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1 := by
    have h1 : 0 < Module.finrank ℝ (Conf ι ν × Conf ι ν) := by
      have : Nontrivial (Conf ι ν × Conf ι ν) := by
        obtain ⟨w, hw⟩ := Avoi.exists_velocity (M := M) hν1 hN
        exact ⟨(0, w.1), 0, fun h => hw (Subtype.ext (congrArg Prod.snd h))⟩
      exact Module.finrank_pos
    have h2 : (1 : ℝ) ≤ Module.finrank ℝ (Conf ι ν × Conf ι ν) := by exact_mod_cast h1
    linarith
  have h1 := (hlip.mono (inter_subset_right (s := Bad'))).hausdorffMeasure_image_le hdim
  rw [measure_mono_null inter_subset_left hnull, mul_zero] at h1
  exact nonpos_iff_eq_zero.1 h1

end Vnul

/-- On a hypersurface whose conormals have a negative quadratic form almost every state with a regular
forward orbit that has a sufficient window at some time visits a given open subset of the phase space
after arbitrarily large multiples of a given path length. -/
theorem visits_null (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate)
    (hin : SemialgebraicGraphs) {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀)
    {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (hmix : MixingFlow M.uliouville T)
    {W : Set (Conf ι ν × Conf ι ν)} (hW : IsOpen W) (hWi : ∀ x ∈ W, M.UStrict x.1)
    {φ : Conf ι ν × Conf ι ν → ℝ} (hφ : ContDiffOn ℝ 1 φ W)
    (hd : ∀ x ∈ W, φ x = 0 → M.NegForm (fderiv ℝ φ x))
    {U : Set M.UPhase} (hU : IsOpen U)
    (hne : ∃ x : Conf ι ν × Conf ι ν, M.UStrict x.1 ∧ 0 < M.speed x ∧ M.toPhase (M.restState x) ∈ U)
    {h : ℝ} (hh : 0 < h) :
    μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1]
      {x ∈ W | φ x = 0 ∧ M.WindowLater x ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ y, M.AfterPath (k * h) x y →
        M.toPhase (M.restState y) ∉ U} = 0 :=
  Vnul.vnul_visits_null hν hN hM hin hε₀ hcoll hT hmix hW hWi hφ hd hU hne hh

end Model

end HardBallsBox
