-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.NongenericCover

/-!
# The states with two non-rich tails whose velocity gets into a hyperplane

When the velocity of a regular trajectory gets into the hyperplane `⟨w, V⟩ = 0`, and is not in it at the
time zero, then it gets into it at a collision, and the symbol `e` of this collision satisfies
`R_e w ≠ 0`. After this collision the reversed state follows the word that consists of this one contact,
and its velocity is orthogonal to `w`. The closed set of the states of the hyperplane that follow this
word and have a poor tail contains no relatively open piece of the hyperplane. Otherwise the quadratic
form, which vanishes for the conormal `(0, w)`, would vanish after the contact too, because it does not
increase along the flow and is not negative on such a piece. Then `w` would be neutral for the word, so
that `R_e w` would be a multiple of `R_e V` for all states of the piece. This is false, because in the
hyperplane the relative velocity `R_e V` can be changed in every direction orthogonal to `R_e w`. The
covers are carried along the flow from the time after the collision to the time zero.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology Module
open scoped BigOperators ENNReal NNReal ContDiff

namespace Model

namespace Resc

open Sg19 Ngcv

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### The hyperplane -/

theorem resc_exists_orthogonal (hν : 2 ≤ ν) (u : EuclideanSpace ℝ (Fin ν)) :
    ∃ z : EuclideanSpace ℝ (Fin ν), z ≠ 0 ∧ inner ℝ u z = 0 := by
  have h : LinearMap.ker (innerₛₗ ℝ u) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp only [finrank_self, finrank_euclideanSpace_fin]; omega)
  obtain ⟨z, hz, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨z, h0, hz⟩

variable (M) in
/-- The linear form `(q, V) ↦ ⟨w, V⟩` on the states. -/
@[expose] noncomputable def rescForm (w : Conf ι ν) : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((M.massForm w).comp (LinearMap.snd ℝ (Conf ι ν) (Conf ι ν)))

theorem rescForm_apply (w : Conf ι ν) (x : Conf ι ν × Conf ι ν) :
    rescForm M w x = M.massInner w x.2 := massForm_apply w x.2

theorem resc_hyp {w : Conf ι ν} (hw : w ∈ M.velSpace) {W : Set (Conf ι ν × Conf ι ν)}
    (hWo : IsOpen W) (hW : ∀ x ∈ W, M.UStrict x.1) : NgcvHyp M W (rescForm M w) := by
  refine ⟨hWo, hW, (rescForm M w).analyticOnNhd W, fun x _ =>
    ⟨0, M.velSpace.zero_mem, w, hw, fun ξ => ?_⟩⟩
  rw [ContinuousLinearMap.fderiv, rescForm_apply, mInner_zero_left, zero_add]

/-- An open piece of the hyperplane `⟨w, V⟩ = 0` of states that follow one contact with a symbol `e`
with `R_e w ≠ 0` contains a state with a hit of another symbol late. -/
theorem resc_core [Nonempty ι] (hν : 2 ≤ ν) {P : Set M.Symbol} (hP : SlimEscapes M P) {a : ℝ}
    {w : Conf ι ν} (hw : w ∈ M.velSpace) {c : M.Contact} (hc : c.e.relVel w ≠ 0)
    {W : Set (Conf ι ν × Conf ι ν)} (hWo : IsOpen W) (hW : ∀ x ∈ W, FollowsWord ![c] x)
    {x₀ : Conf ι ν × Conf ι ν} (hx₀ : x₀ ∈ W) (h0 : M.massInner w x₀.2 = 0)
    (hno : ∀ x ∈ W, M.massInner w x.2 = 0 → x ∉ SlimLate M P a) : False := by
  have h := resc_hyp hw hWo fun x hx => (hW x hx).1
  -- the vector `w` is neutral for the contact
  have key : ∀ x ∈ W, M.massInner w x.2 = 0 → ∃ α : ℝ, α • c.e.relVel x.2 = c.e.relVel w := by
    intro x hx hx0
    obtain ⟨-, s, l, hF, hl⟩ := hW x hx
    have hl1 : l.map Prod.fst = [c] := by simpa using hl
    obtain ⟨b, rfl, hb⟩ := List.map_eq_singleton_iff.1 hl1
    obtain ⟨W', φ', h', hy, hback, htan⟩ := h.transport hx hF
    obtain ⟨z', hz', w', hw', hzw'⟩ := h'.conormal _ hy
    have hf : 0 ≤ M.massInner z' w' := by
      rw [← ngcvQ_eq hzw']
      refine ngcv_form_nonneg hP (a := a) h' hy ?_ ?_
      · obtain ⟨x', hx', h2, h3⟩ := hback _ hy
        rw [← h2, h3.unique (h.strict x' hx') (h.strict x hx) ⟨s, [b], hF, rfl, rfl⟩,
          rescForm_apply, hx0]
      · intro y hy' hy0 hl'
        obtain ⟨x', hx', h2, h3⟩ := hback y hy'
        refine hno x' hx' ?_ (ngcv_late_of_leads hF.totalTime_pos.le (h.strict x' hx') h3 hl')
        rw [← rescForm_apply, h2, hy0]
    have hpair : ∀ ξ : Conf ι ν × Conf ι ν, ξ.1 ∈ M.velSpace → ξ.2 ∈ M.velSpace →
        M.pair (z', w') (tangentMap x.1 x.2 s [b] ξ) = M.pair (0, w) ξ := fun ξ _ _ => by
      change M.massInner z' _ + M.massInner w' _ = M.massInner 0 _ + M.massInner w _
      rw [← hzw', htan, ContinuousLinearMap.fderiv, rescForm_apply, mInner_zero_left, zero_add]
    have hanti : M.massInner z' w' + s * M.massInner 0 0 ≤ M.massInner 0 w :=
      quadQ_antitone hF (n := (0, w)) (n' := (z', w')) ⟨M.velSpace.zero_mem, hw⟩ ⟨hz', hw'⟩ hpair
    rw [mInner_zero_left, mInner_zero_left, mul_zero, add_zero] at hanti
    obtain ⟨-, g2⟩ := Quad.neutral_of_quadQ_eq_zero hF (n := (0, w)) (n' := (z', w'))
      ⟨M.velSpace.zero_mem, hw⟩ ⟨hz', hw'⟩ hpair (mInner_zero_left w) (le_antisymm hanti hf)
    have g3 : b.1.e.relVel w ∈ Submodule.span ℝ {b.1.e.relVel x.2} := g2.1.2
    rw [hb] at g3
    exact Submodule.mem_span_singleton.1 g3
  obtain ⟨z, hz0, hz⟩ := resc_exists_orthogonal hν (c.e.relVel w)
  -- a change of the velocity inside the hyperplane
  have hγ : Tendsto (fun ε : ℝ => x₀ + ε • ((0, c.e.lift z) : Conf ι ν × Conf ι ν)) (𝓝 0) (𝓝 x₀) := by
    have h1 : Continuous fun ε : ℝ => x₀ + ε • ((0, c.e.lift z) : Conf ι ν × Conf ι ν) := by fun_prop
    simpa using h1.tendsto 0
  obtain ⟨ε, hε, hε0⟩ := (((hγ.eventually (hWo.mem_nhds hx₀)).filter_mono
    (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))).and self_mem_nhdsWithin).exists
  have hε0 : ε ≠ 0 := hε0
  obtain ⟨α, hα⟩ := key x₀ hx₀ h0
  obtain ⟨β, hβ⟩ := key _ hε (by
    change M.massInner w (x₀.2 + ε • c.e.lift z) = 0
    rw [mInner_add_right, h0, mInner_smul_right, mInner_lift, hz]; simp)
  replace hβ : β • c.e.relVel (x₀.2 + ε • c.e.lift z) = c.e.relVel w := hβ
  rw [map_add, map_smul, relVel_lift'] at hβ
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact hc (by rw [← hα, zero_smul])
  have hβ0 : β ≠ 0 := by
    rintro rfl
    exact hc (by rw [← hβ, zero_smul])
  have h1 : inner ℝ (c.e.relVel x₀.2) z = 0 := by
    have h2 := hz
    rw [← hα, real_inner_smul_left] at h2
    exact (mul_eq_zero.1 h2).resolve_left hα0
  have h2 := hz
  rw [← hβ, real_inner_smul_left, inner_add_left, h1, zero_add, real_inner_smul_left] at h2
  have h3 := (mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hβ0)).resolve_left hε0
  exact hz0 (inner_self_eq_zero.1 h3)

/-! ### The cover of the states before the collision -/

/-- The states of the hyperplane that follow the contact and from which no word leads after the time
`a` to a hit with a symbol outside `P`. -/
@[expose] def rescSet (w : Conf ι ν) (c : M.Contact) (P : Set M.Symbol) (a : ℝ) : Set M.LState :=
  {y | M.massInner w y.2.1 = 0 ∧ FollowsWord ![c] ((y.1, y.2.1) : Conf ι ν × Conf ι ν) ∧
    ((y.1, y.2.1) : Conf ι ν × Conf ι ν) ∉ SlimLate M P a}

theorem resc_cover_hit (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) {P : Set M.Symbol}
    (hP : SlimEscapes M P) {w : Conf ι ν} (hw : w ∈ M.velSpace) {c : M.Contact}
    (hc : c.e.relVel w ≠ 0) (a : ℝ) : SlimCov M (rescSet w c P a) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hc (map_zero _)
  refine slimCov_of_local fun y₁ hy₁ => ?_
  set V : Set M.LState := {y | FollowsWord ![c] ((y.1, y.2.1) : Conf ι ν × Conf ι ν)} with hV
  have hVo : IsOpen V := (isOpen_followsWord ![c]).preimage (Outs.outsIncl M).continuous
  obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hVo.mem_nhds (show y₁ ∈ V from hy₁.2.1))
  set ψ : M.LState →L[ℝ] ℝ := (rescForm M w).comp (Outs.outsIncl M) with hψ
  have hψa : ∀ y : M.LState, ψ y = M.massInner w y.2.1 := fun y => rescForm_apply w _
  have hψd : ∀ y, fderiv ℝ ψ y ≠ 0 := by
    intro y h1
    rw [ContinuousLinearMap.fderiv] at h1
    have h2 := congrArg (fun L : M.LState →L[ℝ] ℝ => L (0, ⟨w, hw⟩)) h1
    change ψ (0, ⟨w, hw⟩) = 0 at h2
    rw [hψa] at h2
    exact hw0 (mInner_self_eq_zero.1 h2)
  set A : Set M.LState := {y ∈ Metric.closedBall y₁ r | ψ y = 0 ∧
    ((y.1, y.2.1) : Conf ι ν × Conf ι ν) ∉ SlimLate M P a} with hA
  have hAV : A ⊆ V := fun y hy => hrV hy.1
  have hA0 : ∀ y ∈ A, ψ y = 0 := fun y hy => hy.2.1
  have hAc : IsClosed A := by
    have h3 : IsClosed {y : M.LState | ((y.1, y.2.1) : Conf ι ν × Conf ι ν) ∉ SlimLate M P a} :=
      (isOpen_slimLate P a).isClosed_compl.preimage (Outs.outsIncl M).continuous
    exact Metric.isClosed_closedBall.inter ((isClosed_eq ψ.continuous continuous_const).inter h3)
  refine ⟨Metric.closedBall y₁ r, Metric.closedBall_mem_nhds _ hr, (slimCov_one (A := A)
    (codimTwo_of_hypersurface hν hN hVo ψ.contDiff.contDiffOn (fun y _ _ => hψd y) hAc hAV hA0 ?_)
      ?_).mono ?_⟩
  · -- the hyperplane contains near each of its points states that are not in the piece
    rintro Oo hOo ⟨y₂, ⟨hy₂O, hy₂V⟩, hy₂0⟩
    by_contra! hcon
    set R : (Conf ι ν × Conf ι ν) →L[ℝ] M.LState :=
      LinearMap.toContinuousLinearMap (Avoi.restLin M) with hR
    have hRa : ∀ x, R x = (x.1, ngcvInt M x.2) := fun x => rfl
    have hRx : R (y₂.1, y₂.2.1) = y₂ := Prod.ext rfl (ngcvInt_of_mem y₂.2)
    refine resc_core hν hP (a := a) hw hc (W := R ⁻¹' (Oo ∩ V)) (x₀ := (y₂.1, y₂.2.1))
      ((hOo.inter hVo).preimage R.continuous) (fun x hx => ?_) ?_ ?_ fun x hx hx0 h5 => ?_
    · exact (ngcv_followsWord_congr (q := x.1) (V := (ngcvInt M x.2 : Conf ι ν)) (q' := x.1)
        (V' := x.2) (fun _ => rfl) (fun e => (ngcv_sameRel x.2 e).symm) hx.2).1
    · rw [mem_preimage, hRx]; exact ⟨hy₂O, hy₂V⟩
    · rw [← hψa]; exact hy₂0
    · refine (hcon (R x) hx ?_).2.2 (slimLate_congr (q := x.1) (V := x.2) (ngcv_sameRel x.2) h5)
      rw [hψa, hRa, ngcvInt_apply, slim_mInner_internal hw, hx0]
  · refine measure_null_of_locally_null _ fun y hy => ?_
    obtain ⟨O₂, hO₂, h1⟩ := Outs.outs_null_hypersurface (Measure.addHaar : Measure M.LState)
      (ψ.contDiff.contDiffAt (x := y)) (hψd y)
    have h2 : A ∩ O₂ ⊆ O₂ ∩ {y | ψ y = 0} := fun y' hy' => ⟨hy'.2, hA0 y' hy'.1⟩
    exact ⟨_, inter_mem_nhdsWithin _ hO₂, measure_mono_null h2 h1⟩
  · rintro y ⟨⟨h1, -, h3⟩, hyr⟩
    exact ⟨hyr, (hψa y).trans h1, h3⟩

/-! ### Trajectories: the collision at which the velocity gets into the hyperplane -/

/-- A vector without relative projection does not see the reflection. -/
theorem resc_mInner_out {w : Conf ι ν} (c : M.Contact) (hc : c.e.relVel w = 0) (q V : Conf ι ν) :
    M.massInner w (c.out q V) = M.massInner w V := by
  rw [c.out_eq, mInner_sub_right, mInner_smul_right, mInner_lift, hc]
  simp

/-- When the velocity is in the hyperplane at the time `a > 0` and not at the time zero, there is a
rational time `T > 0` shortly after a collision such that the reversed state at the time `T` belongs to
the hyperplane and follows the contact of this collision, whose symbol satisfies `R_e w ≠ 0`. -/
theorem resc_exists_time {q v : ℝ → Conf ι ν} (H : ∀ t, M.RegularAt q v t) {w : Conf ι ν}
    (h0 : M.massInner w (v 0) ≠ 0) {a : ℝ} (ha : 0 < a) (h1 : M.massInner w (v a) = 0) :
    ∃ T : ℚ, 0 < T ∧ M.UStrict (q T) ∧ M.massInner w (v T) = 0 ∧ ∃ c : M.Contact,
      c.e.relVel w ≠ 0 ∧ FollowsWord ![c] (q T, -v T) := by
  set S : Set ℝ := {u ∈ Icc 0 a | M.massInner w (v u) ≠ 0} with hS
  have hS0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ha.le⟩, h0⟩
  have hSb : BddAbove S := ⟨a, fun u hu => hu.1.2⟩
  set t := sSup S with ht
  have ht0 : 0 ≤ t := le_csSup hSb hS0
  have hta : t ≤ a := csSup_le ⟨0, hS0⟩ fun u hu => hu.1.2
  obtain ⟨vm, ε, hε, hl, hr, hcase⟩ := H t
  have hvt : M.massInner w (v t) = 0 := by
    by_contra hne
    have hlt : t < a := lt_of_le_of_ne hta fun h => hne (by rw [h, h1])
    obtain ⟨u, hu1, hu2⟩ := exists_between (lt_min hlt (lt_add_of_pos_right t hε))
    have h2 : u ∈ S := ⟨⟨ht0.trans hu1.le, hu2.le.trans (min_le_left _ _)⟩, by
      rw [(hr u ⟨hu1.le, hu2.trans_le (min_le_right _ _)⟩).1]; exact hne⟩
    exact absurd (le_csSup hSb h2) (not_le.2 hu1)
  have hvm : M.massInner w vm ≠ 0 := by
    obtain ⟨u, hu, hut⟩ := exists_lt_of_lt_csSup ⟨0, hS0⟩ (sub_lt_self t hε)
    have h2 : u ≠ t := fun h => hu.2 (by rw [h, hvt])
    rw [← (hl u ⟨hut, lt_of_le_of_ne (le_csSup hSb hu) h2⟩).1]
    exact hu.2
  rcases hcase with ⟨h2, -⟩ | ⟨c, hc, hin, hout⟩
  · exact absurd (h2 ▸ hvt) hvm
  have hcw : c.e.relVel w ≠ 0 := fun h => hvm (by rw [← resc_mInner_out c h (q t), ← hout, hvt])
  obtain ⟨δ, hδ, hstr⟩ := Tran.RegularAt.eventually_strict H t
  obtain ⟨T, hT1, hT2⟩ := exists_rat_btwn (lt_add_of_pos_right t (lt_min hε hδ))
  have hTε : (T : ℝ) < t + ε := hT2.trans_le (by gcongr; exact min_le_left _ _)
  have hTδ : (T : ℝ) < t + δ := hT2.trans_le (by gcongr; exact min_le_right _ _)
  obtain ⟨hvT, hqT⟩ := hr T ⟨hT1.le, hTε⟩
  have hsT : M.UStrict (q T) := hstr T (by rw [abs_lt]; constructor <;> linarith) hT1.ne'
  -- the reversed state flies back to the collision
  have hfl : ∀ u : ℝ, 0 ≤ u → u ≤ T - t → q T + u • -v T = q (T - u) := by
    intro u hu0 hu1
    rw [(hr (T - u) ⟨by linarith, by linarith⟩).2, hqT, hvT]
    module
  have hhit : q T + ((T : ℝ) - t) • -v T = q t := by
    rw [hfl _ (by linarith) le_rfl, sub_sub_cancel]
  have hrev : c.out (q t) (-v T) = -vm := by
    rw [hvT, hout, Tran.out_neg, out_out c _ _ hc.1]
  set σ := min ε δ / 2 with hσ
  have hσ0 : 0 < σ := by have := lt_min hε hδ; positivity
  have hσε : σ < ε := by have := min_le_left ε δ; rw [hσ]; linarith [lt_min hε hδ]
  have hσδ : σ < δ := by have := min_le_right ε δ; rw [hσ]; linarith [lt_min hε hδ]
  refine ⟨T, by exact_mod_cast ht0.trans_lt hT1, hsT, by rw [hvT, hvt], c, hcw, hsT, (T : ℝ) - t,
    [(c, σ)], ⟨by linarith, fun u hu => ?_, ?_, ?_, ?_⟩, by simp⟩
  · simp only
    rw [hfl u hu.1.le hu.2.le]
    exact hstr _ (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]) (by linarith [hu.2])
  · simp only
    rw [hhit]; exact hc
  · simp only
    rw [hhit, map_neg, inner_neg_right, hvT, hout, c.inner_rel_out _ _ hc.1, neg_neg]
    exact hin
  · simp only
    rw [hhit, hrev]
    refine ⟨hσ0, fun u hu => ?_⟩
    have h3 := (hl (t - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).2
    have h4 : q t + u • -vm = q (t - u) := by rw [h3]; module
    rw [h4]
    exact hstr _ (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]) (by linarith [hu.1])

/-! ### The cover -/

/-- The states with two non-rich tails whose velocity gets into a given hyperplane at a later time, but is
not in it at the beginning, are covered by countably many closed null sets of topological
codimension at least two. -/
theorem resonant_nonrich_cover (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate)
    {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀) (hin : SemialgebraicGraphs)
    (hs : M.SmallerSettled) (hx : M.SmallerExcluded) {w : Conf ι ν} (hw : w ∈ M.velSpace)
    (hw0 : w ≠ 0) :
    M.SlimCovered {x ∈ M.interiorStates | M.massInner w x.2.1 ≠ 0 ∧ ∃ q v, M.NonrichOrbit q v x ∧
      ∃ a > (0 : ℝ), M.UStrict (q a) ∧ M.massInner w (v a) = 0} := by
  classical
  have hno := thin_no_orbit hν hN hM hε₀ hcoll
  have : Countable M.Contact := Brid.countable_contact M
  have hc₂ : Countable (SlimTail ι ν) := inferInstance
  let Z : ℚ × M.Contact × SlimTail ι ν × ℕ → Set M.LState := fun i =>
    if SlimEscapes M (slimSymbols M i.2.2.1) ∧ i.2.1.e.relVel w ≠ 0 then
      {x | M.UStrict x.1 ∧ ∃ y ∈ rev ⁻¹' rescSet w i.2.1 (slimSymbols M i.2.2.1) (i.2.2.2 : ℝ),
        SlimLeads M (i.1 : ℝ) (x.1, x.2.1) (y.1, y.2.1)} else ∅
  have hcov : SlimCov M (⋃ i, Z i) := by
    refine slimCov_iUnion fun i => ?_
    by_cases h : SlimEscapes M (slimSymbols M i.2.2.1) ∧ i.2.1.e.relVel w ≠ 0
    · simp only [Z, h, ne_eq, not_false_eq_true, and_self, ite_true]
      exact ngcv_cover_flow (resc_cover_hit hν hN h.1 hw h.2 _).rev _
    · simp only [Z, h, ite_false]
      exact slimCov_empty
  refine hcov.mono ?_
  rintro x ⟨hxi, hxw, q, v, ⟨hreg, h0, -, hb, -, -⟩, a₀, ha₀, -, hva⟩
  have H : ∀ t, M.RegularAt q v t := fun t => (regularOn_iff _ _ _).1 hreg t (mem_univ t)
  obtain ⟨w', H', hw'⟩ := Tran.exists_reversed H
  have hf' : ¬ M.RichForward (fun u => q (-u)) w' := fun h1 =>
    hb (ngcv_rich_reverse H H' (fun _ => rfl) h1)
  obtain ⟨K, hK, b, hKb⟩ := ngcv_tail hν hN hin hno hs hx H' hf'
  obtain ⟨hq0, hv0⟩ := Prod.ext_iff.1 h0
  simp only at hq0 hv0
  obtain ⟨T, hT0, hTs, hTw, c, hc, hfw⟩ := resc_exists_time H (by rw [hv0]; exact hxw) ha₀ hva
  have hT : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT0
  obtain ⟨a, ha⟩ := exists_nat_ge (b + (T : ℝ))
  obtain ⟨s, l, hF, hTT, hE, -⟩ := Rfam.exists_piece hreg hT hTs
  rw [sub_zero] at hTT
  have hmem : v T ∈ M.velSpace := by
    have h1 := Rfam.endState_snd l (q 0) (v 0) s
    rw [hE] at h1
    simp only at h1
    rw [h1]
    exact Word.map_mem_velSpace _ (by rw [hv0]; exact x.2.2)
  -- the backward orbit
  have hlate : ((q T, -v T) : Conf ι ν × Conf ι ν) ∉ SlimLate M (slimSymbols M K) (a : ℝ) := by
    refine slim_not_late (Nat.cast_nonneg a) (q := fun u => q (-(u + -T)))
      (v := fun u => w' (u + -T))
      ⟨(regularOn_iff _ _ _).2 fun t _ => ngcv_regular_shift H' (-T) t, ?_⟩ ?_
    · simp only [zero_add]
      rw [hw' _ (by rw [neg_neg]; exact hTs), neg_neg]
    · exact (ngcv_symbols_sub (ngcv_regular_shift H' (-T)) H' fun t ht =>
        ⟨t + -T, mem_Ioi.2 (by linarith [mem_Ioi.1 ht]), rfl⟩).trans hKb
  refine mem_iUnion.2 ⟨(T, c, K, a), ?_⟩
  simp only [Z, hK, hc, ne_eq, not_false_eq_true, and_self, ite_true]
  refine ⟨hxi.1, (q T, ⟨v T, hmem⟩), ⟨?_, hfw, hlate⟩, s, l, by rw [← hq0, ← hv0]; exact hF, hTT,
    by rw [← hq0, ← hv0]; exact hE⟩
  change M.massInner w (-v T) = 0
  rw [stab_neg_right, hTw, neg_zero]

end Resc

alias resonant_nonrich_cover := Resc.resonant_nonrich_cover

end Model

end HardBallsBox
