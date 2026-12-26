-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Definitions
public import HardBallsBox.ReductionDefs
public import Mathlib
public import HardBallsBox.Proofs.ReductionBase
public import HardBallsBox.Proofs.KMixing
public import HardBallsBox.Proofs.AlmostSure
public import HardBallsBox.Proofs.PhysicalFlow
public import HardBallsBox.Proofs.NonrichNull
public import HardBallsBox.Proofs.WallExclusion
public import HardBallsBox.Proofs.InductionErgodic
public import HardBallsBox.Proofs.FlowExists
public import HardBallsBox.Proofs.CollisionBound
public import HardBallsBox.Proofs.LocalCollisions
public import HardBallsBox.Proofs.FlowMeasure
public import HardBallsBox.Proofs.Descent
public import HardBallsBox.Proofs.HyperbolicDescent
public import HardBallsBox.Proofs.TailAntipodal
public import HardBallsBox.Proofs.Liouville

/-!
# The induction step, from two-sided slimness

The unfolded flow is a one-parameter group of maps up to null sets, because a regular trajectory is
determined by its state at one time. So the theorem that a `K`-flow is mixing applies to it.
For a system whose smaller systems are settled the Ansatz, local ergodicity, the exclusion of walls and
two-sided slimness give the ergodic properties of the unfolded flow, and the system is settled itself.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

namespace Setl

section Flow

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### Translated and shifted trajectories -/

omit [Fintype ι] [LinearOrder ι] in
/-- The relative position of a contact changes by a lattice vector under a translation. -/
theorem setl_relVel_eq_shiftVec {h : Conf ι ν} (hh : h ∈ M.utranslations) (e : M.Symbol) :
    ∃ k : Fin ν → ℤ, e.relVel h = M.shiftVec k := by
  have h1 : ∀ s, ∃ k : ℤ, h e.i s - ((e.ε s : ℤ) : ℝ) * h e.j s = k * M.period s := by
    intro s
    by_cases hs : s ∈ M.box
    · obtain ⟨a, ha⟩ := hh.1 s hs e.i
      obtain ⟨b, hb⟩ := hh.1 s hs e.j
      refine ⟨a - (e.ε s : ℤ) * b, ?_⟩
      rw [ha, hb, period, ite_eq_left hs]
      push_cast
      ring
    · obtain ⟨c, hc⟩ := hh.2 s hs
      obtain ⟨a, ha⟩ := hc e.i
      obtain ⟨b, hb⟩ := hc e.j
      refine ⟨a - b, ?_⟩
      rw [ha, hb, period, ite_eq_right hs, e.parity s hs]
      push_cast
      ring
  choose k hk using h1
  refine ⟨k, ?_⟩
  ext s
  exact hk s

omit [Fintype ι] [LinearOrder ι] in
theorem setl_shiftVec_sub (n k : Fin ν → ℤ) :
    M.shiftVec (n - k) = M.shiftVec n - M.shiftVec k := by
  ext s
  change ((n s - k s : ℤ) : ℝ) * M.period s = n s * M.period s - k s * M.period s
  push_cast
  ring

/-- A translation of the unfolded torus carries regular trajectories to regular trajectories. -/
theorem setl_add_translation {q v : ℝ → Conf ι ν} (hq : M.IsURegularTrajectoryOn univ q v)
    {h : Conf ι ν} (hh : h ∈ M.utranslations) :
    M.IsURegularTrajectoryOn univ (fun t => q t + h) v := by
  choose k hk using fun e : M.Symbol => setl_relVel_eq_shiftVec hh e
  have h1 : ∀ (c c' : M.Contact) (p : Conf ι ν), c'.e = c.e → c'.n = c.n - k c.e →
      c.rel (p + h) = c'.rel p := by
    intro c c' p he hn
    unfold Contact.rel
    rw [he, hn, map_add, hk, setl_shiftVec_sub]
    abel
  rw [regularOn_iff] at hq ⊢
  intro t ht
  obtain ⟨vm, ε, hε, hl, hr, hcase⟩ := hq t ht
  refine ⟨vm, ε, hε, fun u hu => ⟨(hl u hu).1, ?_⟩, fun u hu => ⟨(hr u hu).1, ?_⟩, ?_⟩
  · change q u + h = q t + h + (u - t) • vm
    rw [(hl u hu).2]; abel
  · change q u + h = q t + h + (u - t) • v t
    rw [(hr u hu).2]; abel
  · rcases hcase with ⟨hv, hs⟩ | ⟨c, hc, hneg, hout⟩
    · refine Or.inl ⟨hv, fun c => ?_⟩
      rw [h1 c ⟨c.e, c.n - k c.e, c.lt⟩ (q t) rfl rfl]
      exact hs _
    · have h2 : (⟨c.e, c.n + k c.e, c.lt⟩ : M.Contact).rel (q t + h) = c.rel (q t) :=
        h1 _ _ _ rfl (by simp)
      refine Or.inr ⟨⟨c.e, c.n + k c.e, c.lt⟩, ⟨by rw [h2]; exact hc.1, fun c' hc' => ?_⟩, ?_, ?_⟩
      · rw [h1 c' ⟨c'.e, c'.n - k c'.e, c'.lt⟩ (q t) rfl rfl]
        refine hc.2 _ fun h3 => hc' ?_
        subst h3
        cases c'
        simp
      · rw [h2]; exact hneg
      · rw [hout]
        unfold Contact.out
        rw [h2]

/-- A regular trajectory stays regular when the clock is shifted. -/
theorem setl_shift_time {q v : ℝ → Conf ι ν} (hq : M.IsURegularTrajectoryOn univ q v) (r : ℝ) :
    M.IsURegularTrajectoryOn univ (fun t => q (t + r)) (fun t => v (t + r)) := by
  intro t _
  obtain ⟨hadm, vm, ε, hε, hl, hr, hcase⟩ := hq (t + r) (mem_univ _)
  refine ⟨hadm, vm, ε, hε, fun u hu => ?_, fun u hu => ?_, hcase⟩
  · obtain ⟨h1, h2⟩ := hl (u + r) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    refine ⟨h1, ?_⟩
    change q (u + r) = q (t + r) + (u - t) • vm
    rw [h2, add_sub_add_right_eq_sub]
  · obtain ⟨h1, h2⟩ := hr (u + r) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    refine ⟨h1, ?_⟩
    change q (u + r) = q (t + r) + (u - t) • v (t + r)
    rw [h2, add_sub_add_right_eq_sub]

/-! ### Uniqueness of the trajectories for all times -/

/-- At a given position the incoming and the outgoing velocity determine each other. -/
theorem setl_passage_iff {p a b a' b' : Conf ι ν}
    (h : (b = a ∧ M.UStrict p) ∨ ∃ c : M.Contact, c.Only p ∧
      inner ℝ (c.rel p) (c.e.relVel a) < 0 ∧ b = c.out p a)
    (h' : (b' = a' ∧ M.UStrict p) ∨ ∃ c : M.Contact, c.Only p ∧
      inner ℝ (c.rel p) (c.e.relVel a') < 0 ∧ b' = c.out p a') : a = a' ↔ b = b' := by
  rcases h with ⟨h1, h2⟩ | ⟨c, hc, -, h2⟩ <;> rcases h' with ⟨h1', h2'⟩ | ⟨c', hc', -, h2'⟩
  · rw [h1, h1']
  · exact absurd hc'.1 (h2 c').ne'
  · exact absurd hc.1 (h2' c).ne'
  · obtain rfl : c' = c := by
      by_contra hne
      exact absurd hc'.1 (hc.2 c' hne).ne'
    rw [h2, h2']
    refine ⟨fun h => by rw [h], fun h => ?_⟩
    rw [← out_out c' p a hc.1, h, out_out c' p a' hc.1]

/-- Around every time, two regular trajectories agree everywhere or nowhere. -/
theorem setl_local_unique {q v q' v' : ℝ → Conf ι ν} (h : M.IsURegularTrajectoryOn univ q v)
    (h' : M.IsURegularTrajectoryOn univ q' v') (t : ℝ) :
    ∃ ε > 0, ∀ u ∈ Ioo (t - ε) (t + ε),
      (q u = q' u ∧ v u = v' u) ↔ (q t = q' t ∧ v t = v' t) := by
  rw [regularOn_iff] at h h'
  obtain ⟨a, ε, hε, hl, hr, hc⟩ := h t (mem_univ t)
  obtain ⟨a', ε', hε', hl', hr', hc'⟩ := h' t (mem_univ t)
  have key : q t = q' t → (a = a' ↔ v t = v' t) := by
    intro hqt
    rw [← hqt] at hc'
    exact setl_passage_iff hc hc'
  refine ⟨min ε ε', lt_min hε hε', fun u hu => ?_⟩
  have hm1 := min_le_left ε ε'
  have hm2 := min_le_right ε ε'
  rcases lt_or_ge u t with hut | hut
  · obtain ⟨e1, e2⟩ := hl u ⟨by linarith [hu.1], hut⟩
    obtain ⟨e1', e2'⟩ := hl' u ⟨by linarith [hu.1], hut⟩
    rw [e1, e2, e1', e2']
    constructor
    · rintro ⟨h1, h2⟩
      rw [h2] at h1
      have h3 := add_right_cancel h1
      exact ⟨h3, (key h3).1 h2⟩
    · rintro ⟨h1, h2⟩
      have h3 := (key h1).2 h2
      exact ⟨by rw [h1, h3], h3⟩
  · obtain ⟨e1, e2⟩ := hr u ⟨hut, by linarith [hu.2]⟩
    obtain ⟨e1', e2'⟩ := hr' u ⟨hut, by linarith [hu.2]⟩
    rw [e1, e2, e1', e2']
    constructor
    · rintro ⟨h1, h2⟩
      rw [h2] at h1
      exact ⟨add_right_cancel h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, h2], h2⟩

/-- A regular trajectory is determined by its state at time `0`. -/
theorem setl_unique {q v q' v' : ℝ → Conf ι ν} (h : M.IsURegularTrajectoryOn univ q v)
    (h' : M.IsURegularTrajectoryOn univ q' v') (hq : q 0 = q' 0) (hv : v 0 = v' 0) (t : ℝ) :
    q t = q' t ∧ v t = v' t := by
  set A : Set ℝ := {t | q t = q' t ∧ v t = v' t} with hA
  have hnhds : ∀ t, ∀ᶠ u in 𝓝 t, u ∈ A ↔ t ∈ A := by
    intro t
    obtain ⟨ε, hε, h1⟩ := setl_local_unique h h' t
    filter_upwards [Ioo_mem_nhds (show t - ε < t by linarith) (show t < t + ε by linarith)]
      with u hu using h1 u hu
  have hopen : IsOpen A := isOpen_iff_mem_nhds.2 fun t ht => by
    filter_upwards [hnhds t] with u hu using hu.2 ht
  have hclosed : IsClosed A := isOpen_compl_iff.1 <| isOpen_iff_mem_nhds.2 fun t ht => by
    filter_upwards [hnhds t] with u hu using fun hu' => ht (hu.1 hu')
  have huniv : A = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, hq, hv⟩
  have : t ∈ A := huniv ▸ mem_univ t
  exact this

/-! ### The unfolded flow as a measure preserving flow -/

/-- The unfolded flow is a one-parameter group of maps, up to null sets. -/
theorem setl_flow_add {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) {t : ℝ}
    (ht : MeasurePreserving (T t) M.uliouville M.uliouville) (s : ℝ) :
    ∀ᵐ x ∂M.uliouville, T (s + t) x = T s (T t x) := by
  filter_upwards [hT.trajectory, ht.quasiMeasurePreserving.ae hT.trajectory] with x hx hy
  obtain ⟨-, q, v, hq, hqv⟩ := hx
  obtain ⟨hy0, q', v', hq', hqv'⟩ := hy
  have h1 : M.uproj (q t) = M.uproj (q' 0) := by rw [(hqv t).1, (hqv' 0).1, hy0]
  have h2 : v t = v' 0 := by rw [(hqv t).2, (hqv' 0).2, hy0]
  have hh : -q t + q' 0 ∈ M.utranslations := QuotientAddGroup.eq.1 h1
  obtain ⟨h3, h4⟩ := setl_unique
    (setl_add_translation (setl_shift_time hq t) hh) hq'
    (by simp only [zero_add, add_neg_cancel_left]) (by simpa only [zero_add] using h2) s
  refine Prod.ext ?_ (Subtype.ext ?_)
  · rw [← (hqv (s + t)).1, ← (hqv' s).1]
    refine QuotientAddGroup.eq.2 ?_
    have h5 : -q (s + t) + q' s = -q t + q' 0 := by rw [← h3]; abel
    rw [h5]
    exact hh
  · rw [← (hqv (s + t)).2, ← (hqv' s).2, ← h4]

/-- The normalized Liouville measure of the unfolded system is a probability measure. -/
theorem setl_isProbabilityMeasure (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    (hne : (interior M.confSpace).Nonempty) : IsProbabilityMeasure M.uliouville := by
  obtain ⟨π, -, -, hmp, -⟩ := M.exists_phase_folding (by omega) hN hne
  have hprob : IsProbabilityMeasure M.liouville := isProbabilityMeasure_liouville M hν hN hne
  refine ⟨?_⟩
  rw [← preimage_univ (f := π), hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet]
  exact measure_univ

end Flow

section Induction

variable {ι : Type} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- An unfolded flow with the `K`-property is mixing. -/
theorem setl_mixing (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    (hne : (interior M.confSpace).Nonempty) {T : ℝ → M.UPhase → M.UPhase}
    (hT : M.IsUBilliardFlow T) (hK : KFlow M.uliouville T) : MixingFlow M.uliouville T := by
  have hprob : IsProbabilityMeasure M.uliouville := setl_isProbabilityMeasure hν hN hne
  have hTmp : ∀ t, MeasurePreserving (T t) M.uliouville M.uliouville :=
    flow_measurePreserving (by omega) hN hT
  exact hK.mixing hTmp fun s t => setl_flow_add hT (hTmp t) s

/-- Under the hypothesis (H) the unfolded system is a non-degenerate billiard with a uniform collision
bound. -/
theorem unfoldedBilliard_of_hypothesisH (hloc : LocalCollisionTheorem) (hν : 2 ≤ ν)
    (hN : 2 ≤ Fintype.card ι) (hH : M.HypothesisH) : M.UnfoldedBilliard := by
  obtain ⟨hM, hne⟩ := nondegenerate_of_hypothesisH hH hN
  obtain ⟨N₀, ε₀, hε₀, hphys⟩ := physicalCollisionBound_of_local hloc hM
  obtain ⟨N₁, ε₁, hε₁, hcoll⟩ := collisionBound_of_physical M hM hε₀ hphys
  exact ⟨hν, hN, setl_isProbabilityMeasure hν hN hne,
    fun q hq a ha h0 hsum => M.unfolded_nondegenerate hM q hq a ha h0 hsum, N₁, ε₁, hε₁, hcoll⟩

/-- **Theorem 7.5**, the induction step for the unfolded system, from two-sided slimness. -/
theorem settled_of_slimness (hin : InductionTheorems) (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    (hH : M.HypothesisH) (hs : M.SmallerSettled) (hslim : M.LiftedSlimness) :
    M.Settled ∧ ∀ T : ℝ → M.UPhase → M.UPhase, M.IsUBilliardFlow T →
      UCompletelyHyperbolic T ∧ ErgodicFlow M.uliouville T ∧ KFlow M.uliouville T := by
  obtain ⟨hM, hne⟩ := nondegenerate_of_hypothesisH hH hN
  have hbil : M.UnfoldedBilliard := unfoldedBilliard_of_hypothesisH hin.collisionBound hν hN hH
  obtain ⟨N₁, ε₁, hε₁, hcoll⟩ := hbil.2.2.2.2
  have hrich : M.RichWordsTheorem := hin.richWords M
  have hA : M.Ansatz := ansatz_of_smaller hν hN hM hε₁ hcoll hin.semialgebraic hs hrich
    fun S hS => hin.richWords (M.sub Finset.univ S hS)
  have key : ∀ T : ℝ → M.UPhase → M.UPhase, M.IsUBilliardFlow T → AlmostSureSufficiency T ∧
      UCompletelyHyperbolic T ∧ ErgodicFlow M.uliouville T ∧ KFlow M.uliouville T := by
    intro T hT
    have hloc : LocalErgodicity T := hin.localErgodicity M hbil hA T hT
    have hex : WallExclusion T :=
      wall_exclusion hν hN hM hin.semialgebraic hA hε₁ hcoll hT hloc
    have herg : ErgodicFlow M.uliouville T :=
      ergodic_of_induction hν hN hH hT hslim hrich hloc hex
    have hsuff : AlmostSureSufficiency T :=
      almostSureSufficiency_of_slimness hν hN hT hslim hrich
    have hhyp : UCompletelyHyperbolic T := hin.hyperbolicity M hbil T hT hsuff
    have hK : KFlow M.uliouville T := hin.kProperty M hbil T hT hhyp herg
    exact ⟨hsuff, hhyp, herg, hK⟩
  obtain ⟨T, hT⟩ := exists_uBilliardFlow hν hN hM hε₁ hcoll
  obtain ⟨hsuff, -, -, hK⟩ := key T hT
  exact ⟨⟨hM, ⟨N₁, ε₁, hε₁, hcoll⟩, ⟨T, hT, setl_mixing hν hN hne hT hK⟩, hA,
    windowLater_ae hν hN hT hsuff⟩, fun T' hT' => (key T' hT').2⟩

end Induction

end Setl

alias settled_of_slimness := Setl.settled_of_slimness
alias unfoldedBilliard_of_hypothesisH := Setl.unfoldedBilliard_of_hypothesisH

end Model

end HardBallsBox
