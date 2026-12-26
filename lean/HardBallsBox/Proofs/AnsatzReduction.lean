-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.TailBase
public import HardBallsBox.Proofs.OutgoingRegular
public import HardBallsBox.Proofs.OutgoingSufficient
public import HardBallsBox.Proofs.RankFamily

/-!
# The Ansatz follows from the null set of the non-rich orbits

Almost every simple outgoing singular state has a regular forward orbit. If this orbit is rich, it is
almost surely sufficient. So the forward half of the Ansatz holds as soon as the states with a
non-rich and insufficient orbit form a null set.

The backward half is the forward half after time reversal. The map `(q, V) ↦ (q, -V)` is an isometry
that exchanges the incoming and the outgoing section. The reversal `t ↦ (q (-t), -v (-t))` of a
regular forward orbit, with the velocities at the collision times made right-continuous, is a regular
backward orbit, and the reversal of a word carries the neutral space to the neutral space.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

namespace Ansr

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### Null sets under the reversal of the velocity -/

omit [LinearOrder ι] in
/-- The reversal of the velocity is an isometry. -/
theorem ansr_isometry_neg_snd :
    Isometry fun x : Conf ι ν × Conf ι ν => (x.1, -x.2) :=
  Isometry.of_dist_eq fun x y => by simp only [Prod.dist_eq, dist_neg_neg]

/-- The reversal of the velocity preserves the null sets of the sections. -/
theorem ansr_sectionNull_neg {A B : Set (Conf ι ν × Conf ι ν)} (h : M.SectionNull A)
    (hBA : ∀ x ∈ B, (x.1, -x.2) ∈ A) : M.SectionNull B := by
  unfold SectionNull at h ⊢
  have hsurj : Function.Surjective fun x : Conf ι ν × Conf ι ν => (x.1, -x.2) :=
    fun x => ⟨(x.1, -x.2), by simp⟩
  rw [← ansr_isometry_neg_snd.hausdorffMeasure_image (Or.inr hsurj)] at h
  refine measure_mono_null (fun x hx => ?_) h
  exact ⟨(x.1, -x.2), hBA x hx, by simp⟩

/-! ### Reversal of orbits -/

/-- A segment of a regular trajectory that follows a word from the time `a` on ends at the state of the
trajectory. -/
theorem ansr_endState_eq {q v : ℝ → Conf ι ν} {a b s : ℝ} {l : List (M.Contact × ℝ)}
    (hreg : M.IsURegularTrajectoryOn (Icc a b) q v) (h0 : M.UStrict (q a))
    (hF : Follows (q a) (v a) s l) (hT : totalTime s l = b - a) :
    endState (q a) (v a) s l = (q b, v b) := by
  have hreg' : M.IsURegularTrajectoryOn (Icc 0 (totalTime s l)) (shift q a) (shift v a) := by
    intro τ hτ
    obtain ⟨h1, vm, δ, hδ, h2, h3, h4⟩ :=
      hreg (a + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    refine ⟨h1, vm, δ, hδ, fun u hu => ?_, fun u hu => ?_, h4⟩
    · obtain ⟨h5, h6⟩ := h2 (a + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      exact ⟨h5, h6.trans (by rw [add_sub_add_left_eq_sub]; rfl)⟩
    · obtain ⟨h5, h6⟩ := h3 (a + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      exact ⟨h5, h6.trans (by rw [add_sub_add_left_eq_sub]; rfl)⟩
  have h1 := Follows.stab_endState_eq hreg' (by rw [stab_shift_zero]; exact h0)
    (by rw [stab_shift_zero, stab_shift_zero]; exact hF)
  rw [stab_shift_zero, stab_shift_zero, hT] at h1
  rw [h1, shift, shift, add_sub_cancel]

/-- The reversal of a sufficient interval. The reversed trajectory `(q', v')` has to agree with
`(q (-t), -v (-t))` only at the time `-b`, where the reversed interval starts. -/
theorem ansr_sufficientOn_reverse {q v q' v' : ℝ → Conf ι ν} {a b : ℝ}
    (hreg : M.IsURegularTrajectoryOn (Icc a b) q v) (h : M.SufficientOn q v a b)
    (hqb : q' (-b) = q b) (hvb : M.UStrict (q b) → v' (-b) = -v b) :
    M.SufficientOn q' v' (-b) (-a) := by
  obtain ⟨hab, hfree, s, l, hF, hT, hN⟩ := h
  have ha : M.UStrict (q a) := (ustrict_iff _).2 ⟨(hreg a ⟨le_rfl, hab.le⟩).1, hfree⟩
  have hE := ansr_endState_eq hreg ha hF hT
  have hb : M.UStrict (q b) := by
    have h1 := Follows.stab_strict_end l _ _ _ hF
    rwa [hE] at h1
  have hV : v a ∈ M.velSpace :=
    Word.neutral_le _ _ (by rw [hN]; exact Submodule.mem_span_singleton_self _)
  obtain ⟨s', l', g1, g2, -, g4⟩ := Rfam.follows_reverse l _ _ _ ha hF
  have h5 := Rfam.neutral_reverse_eq_span (Rfam.isUnit_wordOf l _ _ _ hF) hV hN
  rw [← Rfam.endState_snd] at h5
  rw [hE] at g1 g4 h5
  simp only at g1 g4 h5
  refine ⟨neg_lt_neg hab, ?_, s', l', ?_, by rw [g2, hT]; ring, ?_⟩
  · unfold IsFree
    rw [hqb]
    exact ((ustrict_iff _).1 hb).2
  · rw [hqb, hvb hb]; exact g1
  · rw [hqb, hvb hb, g4]; exact h5

/-- The reversal of a forward orbit is a backward orbit of the state with the opposite velocity. -/
theorem ansr_exists_backwardOrbit {q v : ℝ → Conf ι ν} {x : Conf ι ν × Conf ι ν}
    (h : M.IsForwardOrbit q v (x.1, -x.2)) :
    ∃ w : ℝ → Conf ι ν, M.IsBackwardOrbit (fun t => q (-t)) w x ∧
      ∀ t < 0, M.UStrict (q (-t)) → w t = -v (-t) := by
  obtain ⟨h0, ⟨ε, hε, hfree⟩, hreg⟩ := h
  obtain ⟨hq0, hv0⟩ := Prod.mk.inj h0
  obtain ⟨w, hw, hw'⟩ := Sfam.exists_reversed hreg
  rw [neg_zero] at hw hw'
  -- the velocity at the time `0` is prescribed
  set w₀ : ℝ → Conf ι ν := fun t => if t < 0 then w t else -v 0 with hw₀
  have hneg : ∀ t < 0, w₀ t = w t := fun t ht => by simp [hw₀, ht]
  have hzero : w₀ 0 = -v 0 := by simp [hw₀]
  have hs : ∀ t < 0, M.UStrict (q (-t)) → w₀ t = -v (-t) := fun t ht hst => by
    rw [hneg t ht, hw' t ht hst]
  refine ⟨w₀, ⟨?_, ⟨ε, hε, fun u hu => ?_⟩, ?_⟩, hs⟩
  · exact Prod.ext (by simp [hq0]) (by simp [hzero, hv0])
  · rcases hu.2.eq_or_lt with rfl | hu0
    · simp
    have hu1 : -u ∈ Ico 0 ε := ⟨by linarith, by linarith [hu.1]⟩
    obtain ⟨h1, h2⟩ := hfree (-u) hu1
    have hstrict : M.UStrict (q (-u)) := by
      refine ((regularOn_iff _ _ _).1 hreg (-u) (mem_Ioi.2 (by linarith))).strict (a := 0)
        (by linarith) fun z hz => ?_
      rw [h1, (hfree z ⟨hz.1.le, hz.2.trans hu1.2⟩).1]
    refine ⟨by rw [hs u hu0 hstrict, h1, hzero], ?_⟩
    simp only [neg_zero]
    rw [h2, hzero]; module
  · refine (regularOn_iff _ _ _).2 fun t ht => ?_
    have ht0 : t < 0 := ht
    obtain ⟨vm, δ, hδ, h1, h2, h3⟩ := (regularOn_iff _ _ _).1 hw t ht
    refine ⟨vm, min δ (-t), lt_min hδ (by linarith), fun u hu => ?_, fun u hu => ?_, ?_⟩
    · rw [hneg u (hu.2.trans ht0)]
      exact h1 u ⟨by linarith [hu.1, min_le_left δ (-t)], hu.2⟩
    · rw [hneg u (by linarith [hu.2, min_le_right δ (-t)]), hneg t ht0]
      exact h2 u ⟨hu.1, by linarith [hu.2, min_le_left δ (-t)]⟩
    · rw [hneg t ht0]; exact h3

/-- A state has a sufficient past when the state with the opposite velocity has a sufficient future. -/
theorem ansr_backwardSufficient {x : Conf ι ν × Conf ι ν} (h : M.ForwardSufficient (x.1, -x.2)) :
    M.BackwardSufficient x := by
  obtain ⟨q, v, ho, a, b, ha, hS⟩ := h
  obtain ⟨w, hw, hw'⟩ := ansr_exists_backwardOrbit ho
  have hb : 0 < b := ha.trans hS.1
  refine ⟨_, w, hw, -b, -a, neg_lt_zero.2 ha,
    ansr_sufficientOn_reverse (fun t ht => ho.2.2 t (ha.trans_le ht.1)) hS ?_ fun hsb => ?_⟩
  · simp only [neg_neg]
  · have h1 := hw' (-b) (neg_lt_zero.2 hb) (by rw [neg_neg]; exact hsb)
    rwa [neg_neg] at h1

/-! ### The reduction -/

/-- The Ansatz follows when the non-rich forward orbits that are not sufficient form a null set of the
outgoing section. -/
theorem ansatz_of_nonrich_null (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate)
    {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀)
    (hrich : M.RichWordsTheorem)
    (h : M.SectionNull {x ∈ M.nonrichOutgoing | ¬ M.ForwardSufficient x}) : M.Ansatz := by
  have hfwd : M.SectionNull {x ∈ M.outgoingSection | ¬ M.ForwardSufficient x} := by
    refine measure_mono_null ?_ (measure_union_null (measure_union_null
      (outgoing_regular_ae hν hN hM hε₀ hcoll) h) (outgoing_rich_sufficient_ae hν hN hrich))
    rintro x ⟨hx, hns⟩
    by_cases ho : ∃ q v, M.IsForwardOrbit q v x
    · obtain ⟨q, v, ho⟩ := ho
      by_cases hr : M.RichForward q v
      · exact Or.inr ⟨hx, ⟨q, v, ho, hr⟩, hns⟩
      · exact Or.inl (Or.inr ⟨⟨hx, q, v, ho, hr⟩, hns⟩)
    · exact Or.inl (Or.inl ⟨hx, ho⟩)
  exact ⟨hfwd, ansr_sectionNull_neg hfwd fun x hx =>
    ⟨hx.1, fun hs => hx.2 (ansr_backwardSufficient hs)⟩⟩

end Ansr

alias ansatz_of_nonrich_null := Ansr.ansatz_of_nonrich_null

end Model

end HardBallsBox
