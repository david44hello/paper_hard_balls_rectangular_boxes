-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.ReductionBase
public import HardBallsBox.Proofs.ExclusionBase
public import HardBallsBox.Proofs.InsufficientTube
public import HardBallsBox.Proofs.WallReturn
public import HardBallsBox.Proofs.WallTransport
public import HardBallsBox.Proofs.Companions
public import HardBallsBox.Proofs.FreeInterval
public import HardBallsBox.Proofs.RateDisplacement
public import HardBallsBox.Proofs.PhaseCompare
public import HardBallsBox.Proofs.FlowMeasure
public import HardBallsBox.Proofs.WallExclusion
public import HardBallsBox.Proofs.WallConormal
public import HardBallsBox.Proofs.OutgoingRegular
public import HardBallsBox.Proofs.AvoidingNull
public import HardBallsBox.Proofs.CutVolume
public import HardBallsBox.Proofs.SingularGraphs
public import HardBallsBox.Proofs.SingularChart

/-!
# States without a sufficient window in the future do not form a hypersurface with a negative form

Let `φ = 0` be a hypersurface whose conormals `(z, w)` have a negative inner product and which is, in its
domain, exactly the set of the states without a sufficient word in the future. The complement of this
set does not contain the images of the states beside the hypersurface under the flow, but the set
itself is carried into itself forward in time, because a sufficient word from a later state prolongs
to one from the earlier state.

The states of the hypersurface that run into a singularity are null in its dimension: the conormals of
the future singularities have a positive quadratic form. Hence a thin layer over the hypersurface keeps
a fixed part of its volume when the states near a singularity before a given time are removed. An orbit
that starts in the rest of the layer and has no companion on the hypersurface up to its return has a
companion that runs into a singularity late. Shortly before this singularity the orbit is near a state
whose orbit has no sufficient interval during a long time, and the volume of the states of this kind
is small. Counting the visits gives an orbit with a companion on the hypersurface up to its return.

This is used twice. The first return carries a point of the hypersurface along a very long regular segment
back to the hypersurface. The image of the hypersurface there lies in the hypersurface, so that both
have proportional conormals, and the transported conormal has grown. The second return gives an orbit
at the height `δ` with a companion at a distance of at most a multiple of `δ`; carried back along the first
segment the height is much larger than `δ`, but the companion is still near, which is impossible.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal ContDiff

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

namespace Wl74

/-! ### Words after a translation and a change of the speed -/

theorem wl_smul_time {k : ℝ} (hk : 0 < k) (s : ℝ) (V : Conf ι ν) : (k⁻¹ * s) • k • V = s • V := by
  rw [smul_smul, mul_right_comm, inv_mul_cancel₀ hk.ne', one_mul]

theorem wl_mul_mem {k : ℝ} (hk : 0 < k) {s u : ℝ} (hu : u < k⁻¹ * s) : u * k < s := by
  have h1 := mul_lt_mul_of_pos_right hu hk
  rwa [mul_right_comm, inv_mul_cancel₀ hk.ne', one_mul] at h1

theorem wl_mul_mem_le {k : ℝ} (hk : 0 < k) {s u : ℝ} (hu : u ≤ k⁻¹ * s) : u * k ≤ s := by
  have h1 := mul_le_mul_of_nonneg_right hu hk.le
  rwa [mul_right_comm, inv_mul_cancel₀ hk.ne', one_mul] at h1

/-- A translated state with another speed follows a word with the same symbols and normals. -/
theorem wl_follows_move {h : Conf ι ν} (hh : h ∈ M.utranslations) {k : ℝ} (hk : 0 < k)
    (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ), Follows q V s l →
    ∃ l' : List (M.Contact × ℝ), Follows (q + h) (k • V) (k⁻¹ * s) l' ∧
      totalTime (k⁻¹ * s) l' = k⁻¹ * totalTime s l ∧
      wordOf (q + h) (k • V) (k⁻¹ * s) l' = wordOf q V s l := by
  obtain ⟨f, hf⟩ := Tran.exists_contact_perm hh
  have hrel : ∀ c q, (f.symm c).rel (q + h) = c.rel q := fun c q => by
    rw [(hf (f.symm c) q).2, f.apply_symm_apply]
  have he : ∀ c, (f.symm c).e = c.e := fun c => by
    rw [← (hf (f.symm c) 0).1, f.apply_symm_apply]
  have hpos : ∀ (q V : Conf ι ν) (s : ℝ), q + h + (k⁻¹ * s) • k • V = q + s • V + h := by
    intro q V s
    rw [wl_smul_time hk, add_right_comm]
  have hpos' : ∀ (q V : Conf ι ν) (u : ℝ), q + h + u • k • V = q + (u * k) • V + h := by
    intro q V s
    rw [smul_smul, add_right_comm]
  induction l with
  | nil =>
    rintro q V s ⟨h1, h2⟩
    refine ⟨[], ⟨mul_pos (inv_pos.2 hk) h1, fun u hu => ?_⟩, by simp [stab_totalTime_nil], rfl⟩
    rw [hpos']
    exact Tran.ustrict_translation hh (h2 _ ⟨mul_pos hu.1 hk, wl_mul_mem_le hk hu.2⟩)
  | cons a l ih =>
    rintro q V s ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨l', h6, h7, h8⟩ := ih _ _ _ h5
    have hout : (f.symm a.1).out (q + s • V + h) (k • V) = k • a.1.out (q + s • V) V := by
      rw [Contact.out, hrel, he, map_smul, Contact.out]
    refine ⟨(f.symm a.1, k⁻¹ * a.2) :: l', ⟨mul_pos (inv_pos.2 hk) h1, fun u hu => ?_, ?_, ?_, ?_⟩,
      ?_, ?_⟩
    · rw [hpos']
      exact Tran.ustrict_translation hh (h2 _ ⟨mul_pos hu.1 hk, wl_mul_mem hk hu.2⟩)
    · rw [hpos]
      refine ⟨by rw [hrel]; exact h3.1, fun d hd => ?_⟩
      rw [(hf d _).2]
      exact h3.2 (f d) fun h8 => hd (by rw [← h8, f.symm_apply_apply])
    · rw [hpos, hrel, he, map_smul, real_inner_smul_right]
      exact mul_neg_of_pos_of_neg hk h4
    · rw [hpos, hout]; exact h6
    · rw [totalTime_cons, totalTime_cons]
      simp only
      rw [h7]; ring
    · rw [wordOf, wordOf, hpos, hout, h8, hrel, he]

theorem wl_ends_move {h : Conf ι ν} (hh : h ∈ M.utranslations) {k : ℝ} (hk : 0 < k)
    {l : List (M.Contact × ℝ)} {q V : Conf ι ν} {s : ℝ} (hE : EndsSingular q V s l) :
    ∃ l' : List (M.Contact × ℝ), EndsSingular (q + h) (k • V) (k⁻¹ * s) l' ∧
      totalTime (k⁻¹ * s) l' = k⁻¹ * totalTime s l := by
  obtain ⟨l', h7, h8⟩ := Retu.retu_ends_translate hh l _ _ _ hE
  have h11 : totalTime s l' = totalTime s l := by rw [totalTime, h8, totalTime]
  refine ⟨l'.map fun p => (p.1, k⁻¹ * p.2), Retu.retu_ends_scale hk l' _ _ _ h7, ?_⟩
  rw [← h11]
  simp only [totalTime, List.map_map, Function.comp_def, List.sum_map_mul_left, mul_add]

/-! ### Sufficient words -/

/-- The state follows a word whose neutral space is the line of the velocity. -/
@[expose] def WlWindow (x : M.LState) : Prop :=
  ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows x.1 x.2.1 s l ∧
    Word.neutral (wordOf x.1 x.2.1 s l) x.2.1 = Submodule.span ℝ {x.2.1}

theorem wl_window_iff [Nonempty ι] (x : M.LState) : M.HasWindow (x.1, x.2.1) ↔ WlWindow x := by
  unfold HasWindow WlWindow
  simp only [Cuts.cut_internalFun_of_mem x.2.2]

theorem wl_window_move [Nonempty ι] {x : M.LState} (hx : WlWindow x) {h : Conf ι ν}
    (hh : h ∈ M.utranslations) {k : ℝ} (hk : 0 < k) :
    WlWindow ((x.1 + h, k • x.2) : M.LState) := by
  obtain ⟨s, l, hF, hn⟩ := hx
  obtain ⟨l', h1, -, h2⟩ := wl_follows_move hh hk l _ _ _ hF
  refine ⟨k⁻¹ * s, l', h1, ?_⟩
  change Word.neutral (wordOf (x.1 + h) (k • x.2.1) (k⁻¹ * s) l') (k • x.2.1) =
    Submodule.span ℝ {k • x.2.1}
  rw [h2, Avog.neutral_smul _ _ hk.ne', hn, Submodule.span_singleton_smul_eq (IsUnit.mk0 k hk.ne')]

/-- A sufficient word from the end of a segment prolongs to a sufficient word from its start. -/
theorem wl_window_concat (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ), Follows q V s l →
    V ∈ M.velSpace → ∀ (s' : ℝ) (l' : List (M.Contact × ℝ)),
    Follows (endState q V s l).1 (endState q V s l).2 s' l' →
    Word.neutral (wordOf (endState q V s l).1 (endState q V s l).2 s' l') (endState q V s l).2 =
      Submodule.span ℝ {(endState q V s l).2} →
    ∃ (r : ℝ) (k : List (M.Contact × ℝ)), Follows q V r k ∧
      Word.neutral (wordOf q V r k) V = Submodule.span ℝ {V} := by
  induction l with
  | nil =>
    intro q V s hF hV s' l' hF' hn
    simp only [endState] at hF' hn
    refine ⟨s + s', l', (hF'.prolong hF.1 hF.2).1, ?_⟩
    rw [← hn]
    congr 1
    cases l' with
    | nil => rfl
    | cons a l' =>
      have h1 : q + (s + s') • V = q + s • V + s' • V := by module
      rw [wordOf, wordOf, h1]
  | cons a l ih =>
    intro q V s hF hV s' l' hF' hn
    obtain ⟨h1, h2, h3, h4, h5⟩ := hF
    obtain ⟨r, k, h6, h7⟩ := ih _ _ _ h5 (out_mem _ _ hV) s' l' hF' hn
    refine ⟨s, (a.1, r) :: k, ⟨h1, h2, h3, h4, h6⟩, le_antisymm ?_ ?_⟩
    · rintro u ⟨-, hu⟩
      have h8 : a.1.out (q + s • V) u ∈ Word.neutral
          (wordOf (q + s • V) (a.1.out (q + s • V) V) r k) (a.1.out (q + s • V) V) := hu
      rw [h7] at h8
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h8
      refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
      rw [← out_out a.1 (q + s • V) u h3.1, ← hc, Tran.out_smul, out_out a.1 _ _ h3.1]
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Word.self_mem_neutral _ hV

/-- The state at a free time of a regular orbit. -/
theorem wl_state {x : M.LState} (hx : x ∈ M.interiorStates) {t₁ : ℝ} {q v : ℝ → Conf ι ν}
    (h : M.Through (Icc 0 t₁) q v x) {t : ℝ} (ht : t ∈ Icc 0 t₁) (hs : M.UStrict (q t)) :
    ∃ hV : v t ∈ M.velSpace, ((q t, ⟨v t, hV⟩) : M.LState) ∈ M.interiorStates ∧
      (WlWindow ((q t, ⟨v t, hV⟩) : M.LState) → WlWindow x) := by
  obtain ⟨hreg, hq, hv⟩ := h
  rcases ht.1.eq_or_lt with h1 | h1
  · subst h1
    have hV : v 0 ∈ M.velSpace := by rw [hv]; exact x.2.2
    have h2 : ((q 0, ⟨v 0, hV⟩) : M.LState) = x := Prod.ext hq (Subtype.ext hv)
    refine ⟨hV, ?_⟩
    rw [h2]
    exact ⟨hx, id⟩
  · obtain ⟨s, l, -, hF, -, hE, -⟩ := exists_follows_of_regular h1
      (fun u hu => hreg u ⟨hu.1, hu.2.trans ht.2⟩)
      (by rw [hq]; exact ((ustrict_iff _).1 hx.1).2) ((ustrict_iff _).1 hs).2
    rw [hq, hv] at hF hE
    have hV : v t ∈ M.velSpace := by
      have h2 := Retu.retu_end_mem l x.1 x.2.1 s x.2.2
      rwa [hE] at h2
    refine ⟨hV, ⟨hs, fun h2 => hx.2 (Subtype.ext ?_)⟩, ?_⟩
    · by_contra h3
      have h4 := Tran.endState_massInner l _ _ _ hF
      have h5 : v t = 0 := congrArg Subtype.val h2
      rw [hE] at h4
      change M.massInner (v t) (v t) = _ at h4
      rw [h5, mInner_zero_left] at h4
      exact (mInner_self_pos h3).ne' h4.symm
    · rintro ⟨s', l', h2, h3⟩
      refine wl_window_concat l _ _ _ hF x.2.2 s' l' ?_ ?_
      · rw [hE]; exact h2
      · rw [hE]; exact h3

/-- A state without a sufficient word has no sufficient interval on its forward orbit. -/
theorem wl_not_sufficient {x : M.LState} (hx : x ∈ M.interiorStates) (hw : ¬ WlWindow x) {t₁ : ℝ}
    {q v : ℝ → Conf ι ν} (h : M.Through (Icc 0 t₁) q v x) {a a' : ℝ} (ha : 0 ≤ a) (ha' : a' ≤ t₁)
    (hs : M.SufficientOn q v a a') : False := by
  obtain ⟨haa, hfree, s, l, hF, -, hn⟩ := hs
  have hat : a ∈ Icc 0 t₁ := ⟨ha, haa.le.trans ha'⟩
  have hstr : M.UStrict (q a) := (ustrict_iff _).2 ⟨(h.1 a hat).1, hfree⟩
  obtain ⟨hV, -, h1⟩ := wl_state hx h hat hstr
  exact hw (h1 ⟨s, l, hF, hn⟩)

/-! ### Words that end in a singularity -/

/-- A state that follows a word into a state that runs into a singularity runs into it, too. -/
theorem wl_ends_concat (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ), Follows q V s l →
    ∀ (s' : ℝ) (l' : List (M.Contact × ℝ)),
    EndsSingular (endState q V s l).1 (endState q V s l).2 s' l' →
    ∃ (r : ℝ) (k : List (M.Contact × ℝ)), EndsSingular q V r k ∧
      totalTime r k = totalTime s l + totalTime s' l' := by
  induction l with
  | nil =>
    intro q V s hF s' l' hE
    simp only [endState] at hE
    have h1 : q + (s + s') • V = q + s • V + s' • V := by module
    have hfr : (∀ u ∈ Ioo 0 s', M.UStrict (q + s • V + u • V)) →
        ∀ u ∈ Ioo 0 (s + s'), M.UStrict (q + u • V) := by
      intro h u hu
      rcases le_or_gt u s with h2 | h2
      · exact hF.2 u ⟨hu.1, h2⟩
      · have h3 := h (u - s) ⟨by linarith, by linarith [hu.2]⟩
        have h4 : q + s • V + (u - s) • V = q + u • V := by module
        rwa [h4] at h3
    refine ⟨s + s', l', ?_, by rw [stab_totalTime_nil]; unfold totalTime; ring⟩
    cases l' with
    | nil =>
      obtain ⟨h2, h3, h4⟩ := hE
      exact ⟨add_pos hF.1 h2, hfr h3, by rw [h1]; exact h4⟩
    | cons a l' =>
      obtain ⟨h2, h3, h4, h5, h6⟩ := hE
      exact ⟨add_pos hF.1 h2, hfr h3, by rw [h1]; exact h4, by rw [h1]; exact h5,
        by rw [h1]; exact h6⟩
  | cons a l ih =>
    intro q V s hF s' l' hE
    obtain ⟨h1, h2, h3, h4, h5⟩ := hF
    obtain ⟨r, k, h6, h7⟩ := ih _ _ _ h5 s' l' hE
    refine ⟨s, (a.1, r) :: k, ⟨h1, h2, h3, h4, h6⟩, ?_⟩
    rw [totalTime_cons, totalTime_cons, h7]; ring

/-- A state that runs into a singularity follows the same contacts up to a time shortly before it. -/
theorem wl_shorten (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ), EndsSingular q V s l →
    ∃ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows q V s' l' ∧ l'.length = l.length ∧
      totalTime s' l' ≤ totalTime s l := by
  induction l with
  | nil =>
    rintro q V s ⟨hs, hfree, -⟩
    refine ⟨s / 2, [], ⟨by linarith, fun u hu => hfree u ⟨hu.1, by linarith [hu.2]⟩⟩, rfl, ?_⟩
    rw [stab_totalTime_nil, stab_totalTime_nil]; linarith
  | cons a l ih =>
    rintro q V s ⟨hs, hfree, h1, h2, h3⟩
    obtain ⟨s', l', h4, h5, h6⟩ := ih _ _ _ h3
    refine ⟨s, (a.1, s') :: l', ⟨hs, hfree, h1, h2, h4⟩, by simp [h5], ?_⟩
    rw [totalTime_cons, totalTime_cons]
    simp only
    linarith

/-- A path with many hits before a singularity is long. -/
theorem wl_ends_length {N₀ : ℕ} {ε₀ : ℝ} (hcoll : M.CollisionBound N₀ ε₀) {q V : Conf ι ν} {s : ℝ}
    {l : List (M.Contact × ℝ)} (hE : EndsSingular q V s l) (hV : V ∈ M.velSpace) (hV0 : V ≠ 0)
    {k : ℕ} (hk : k * N₀ < l.length) : k * ε₀ ≤ totalTime s l * M.massNorm V := by
  have hn : 0 < M.massNorm V := Comp.comp_massNorm_pos hV0
  have hE' := Retu.retu_ends_scale (inv_pos.2 hn) l _ _ _ hE
  obtain ⟨s', l', h1, h2, h3⟩ := wl_shorten _ _ _ _ hE'
  have h4 := Outr.outr_word_time hcoll h1 (M.velSpace.smul_mem _ hV) (Ssnu.ssnu_kinetic_unit hV0)
    (k := k) (by rw [h2, List.length_map]; exact hk)
  refine h4.trans (h3.trans (le_of_eq ?_))
  simp only [totalTime, List.map_map, Function.comp_def, List.sum_map_mul_left, inv_inv]
  ring

/-- Along an orbit with its first singularity at `t₀` the state at the time `t` runs into the
singularity after the time `t₀ - t`. -/
theorem wl_ends_time {q v : ℝ → Conf ι ν} {t₀ : ℝ} (hreg : ∀ u ∈ Ico 0 t₀, M.RegularAt q v u)
    (hno : ¬ ∃ q' v' : ℝ → Conf ι ν, (∀ u ∈ Icc 0 t₀, M.RegularAt q' v' u) ∧ q' 0 = q 0 ∧
      v' 0 = v 0) {t : ℝ} (ht : t ∈ Ico 0 t₀) (hs : M.UStrict (q t)) {s : ℝ}
    {l : List (M.Contact × ℝ)} (hE : EndsSingular (q t) (v t) s l) : totalTime s l = t₀ - t := by
  obtain ⟨hZ, hT⟩ := Good.good_singularHit l _ _ _ hE
  have hshift : ∀ u, 0 ≤ u → t + u < t₀ → M.RegularAt (fun u => q (t + u)) (fun u => v (t + u)) u :=
    fun u hu hu' => Defi.graphs_regularAt_shift (hreg (t + u) ⟨by linarith [ht.1], hu'⟩)
  rcases lt_trichotomy (totalTime s l) (t₀ - t) with h | h | h
  · -- the singularity would come at a regular time
    exfalso
    obtain ⟨w, ε, hε, h1, -, h2⟩ := hshift (totalTime s l) hT.le (by linarith)
    obtain ⟨δ, hδ, s', l', h3, h4, h5⟩ := Good.good_shorten l _ _ _ hE ε hε
    have h6 : endState (q t) (v t) s' l' = (q (t + totalTime s' l'), v (t + totalTime s' l')) := by
      have h7 := Follows.stab_endState_eq (q := fun u => q (t + u)) (v := fun u => v (t + u))
        (s := s') (l := l') ((regularOn_iff _ _ _).2 fun u hu => hshift u hu.1 (by
          have := hu.2; rw [h4] at this; linarith [hδ.1])) (by simpa using hs) (by simpa using h3)
      simpa using h7
    rw [h5, h4] at h6
    obtain ⟨h7, h8⟩ := Prod.mk.inj h6
    obtain ⟨h9, h10⟩ := h1 (totalTime s l - δ) ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
    simp only at h9 h10
    rw [← h8] at h9
    rw [← h7, ← h9] at h10
    have h11 : q (t + totalTime s l) = (endState (q t) (v t) s l).1 := by
      have h12 : (totalTime s l - δ - totalTime s l) • (endState (q t) (v t) s l).2 =
        -(δ • (endState (q t) (v t) s l).2) := by module
      rw [h12, ← sub_eq_add_neg] at h10
      exact (sub_left_injective h10).symm
    simp only at h2
    rw [h11, ← h9] at h2
    rcases h2 with ⟨-, h2⟩ | ⟨c, h2, h3, -⟩
    · obtain ⟨c, hc⟩ := hZ.1
      exact (h2 c).ne' hc
    · exact hZ.2 ⟨c, h2, h3⟩
  · exact h
  · -- the orbit could be continued
    exfalso
    obtain ⟨δ, hδ, s', l', h3, h4, -⟩ := Good.good_shorten l _ _ _ hE (totalTime s l - (t₀ - t))
      (by linarith)
    obtain ⟨Q, W, h5, h6, h7, -⟩ := exists_trajectory_of_follows hs h3
    rw [h4, regularOn_iff] at h5
    have hag : ∀ u ∈ Ico t t₀, q u = Q (u - t) ∧ v u = W (u - t) := by
      intro u hu
      have h8 := stab_regular_unique (T := u - t) (fun τ hτ => hshift τ hτ.1 (by linarith [hτ.2, hu.2]))
        (fun τ hτ => h5 τ ⟨hτ.1, by linarith [hτ.2, hu.2, hδ.2]⟩) (by simp [h6]) (by simp [h7])
        (u - t) ⟨by linarith [hu.1], le_rfl⟩
      simpa using h8
    refine hno ⟨fun u => if u < t₀ then q u else Q (u - t), fun u => if u < t₀ then v u else W (u - t),
      fun u hu => ?_, by simp [ht.1.trans_lt ht.2], by simp [ht.1.trans_lt ht.2]⟩
    rcases hu.2.eq_or_lt with rfl | hlt
    · have h8 : M.RegularAt (fun r => Q (r - t)) (fun r => W (r - t)) u :=
        Good.good_shift (h5 (u - t) ⟨by linarith [ht.2], by linarith [hδ.2]⟩)
      refine Good.good_congr h8 (sub_pos.2 ht.2) fun r hr => ?_
      rcases lt_or_ge r u with h9 | h9
      · simp only [h9, ite_true]
        exact hag r ⟨by linarith [hr.1], h9⟩
      · simp [not_lt.2 h9]
    · refine Good.good_congr (hreg u ⟨hu.1, hlt⟩) (sub_pos.2 hlt) fun r hr => ?_
      have h9 : r < t₀ := by linarith [hr.2]
      simp [h9]

/-! ### The conormals of the hypersurface -/

/-- The conormals are the values of a continuous function. -/
theorem wl_conormal {W : Set M.LState} {φ : M.LState → ℝ} (hw : M.IsInsufficiencyWall W φ) :
    ∃ n : M.LState → Conf ι ν × Conf ι ν, ContinuousOn n W ∧ ∀ x ∈ W, φ x = 0 →
      (n x).1 ∈ M.velSpace ∧ (n x).2 ∈ M.velSpace ∧ M.massInner (n x).1 (n x).2 < 0 ∧
      M.massInner (n x).1 x.2.1 = 0 ∧ M.massInner (n x).2 x.2.1 = 0 ∧
      ∀ ξ : M.LState, fderiv ℝ φ x ξ = M.massInner (n x).1 ξ.1 + M.massInner (n x).2 ξ.2.1 := by
  have hex : ∃ Ψ : (M.LState →L[ℝ] ℝ) →ₗ[ℝ] (M.velSpace × M.velSpace),
      Ψ.comp (Quad.conormalForm M) = LinearMap.id :=
    LinearMap.exists_leftInverse_of_injective (K := ℝ) (V := M.velSpace × M.velSpace)
      (V' := M.LState →L[ℝ] ℝ) (Quad.conormalForm M) Quad.conormalForm_ker
  obtain ⟨Ψ, hΨ⟩ := hex
  have hΨc : Continuous Ψ := LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ)
    (E := M.LState →L[ℝ] ℝ) (F' := M.velSpace × M.velSpace) Ψ
  have hc : ContinuousOn (fun y => Ψ (fderiv ℝ φ y)) W :=
    hΨc.comp_continuousOn
      (hw.smooth.continuousOn_fderiv_of_isOpen hw.isOpen (by exact_mod_cast le_top))
  refine ⟨fun y => ((Ψ (fderiv ℝ φ y)).1.1, (Ψ (fderiv ℝ φ y)).2.1), ?_, fun y hy h0 => ?_⟩
  · exact (continuous_subtypeVal.comp_continuousOn (continuous_fst.comp_continuousOn hc)).prodMk
      (continuous_subtypeVal.comp_continuousOn (continuous_snd.comp_continuousOn hc))
  · obtain ⟨z, h1, w, h2, h3, h4, h5, h6⟩ := hw.conormal y hy h0
    have h7 : fderiv ℝ φ y = Quad.conormalForm M (⟨z, h1⟩, ⟨w, h2⟩) :=
      ContinuousLinearMap.ext fun ξ => by rw [h6, Quad.conormalForm_apply]
    have h8 := LinearMap.congr_fun hΨ (⟨z, h1⟩, ⟨w, h2⟩)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h8
    simp only [h7, h8]
    refine ⟨h1, h2, h3, h4, h5, fun ξ => ?_⟩
    rw [Quad.conormalForm_apply]

/-- Near a point of the hypersurface the quadratic form is uniformly negative and the conormals are
bounded. -/
theorem wl_conormal_bounds {W : Set M.LState} {φ : M.LState → ℝ} (hw : M.IsInsufficiencyWall W φ)
    {n : M.LState → Conf ι ν × Conf ι ν} (hn : ContinuousOn n W)
    (hn' : ∀ x ∈ W, φ x = 0 → M.massInner (n x).1 (n x).2 < 0) {x₁ : M.LState} (hx : x₁ ∈ W)
    (h0 : φ x₁ = 0) :
    ∃ q₀ > (0 : ℝ), ∃ N₁ > (0 : ℝ), ∀ᶠ x in 𝓝 x₁, M.massInner (n x).1 (n x).2 ≤ -q₀ ∧
      M.massInner (n x).1 (n x).1 + M.massInner (n x).2 (n x).2 ≤ N₁ := by
  have h1 : ContinuousOn (fun y => (n y).1) W := continuous_fst.comp_continuousOn hn
  have h2 : ContinuousOn (fun y => (n y).2) W := continuous_snd.comp_continuousOn hn
  have hneg := hn' x₁ hx h0
  have hW := hw.isOpen.mem_nhds hx
  have c1 := (Quad.continuousOn_massInner h1 h2).continuousAt hW
  have c2 := ((Quad.continuousOn_massInner h1 h1).add
    (Quad.continuousOn_massInner h2 h2)).continuousAt hW
  have h3 := mInner_self_nonneg (M := M) (n x₁).1
  have h4 := mInner_self_nonneg (M := M) (n x₁).2
  refine ⟨-M.massInner (n x₁).1 (n x₁).2 / 2, by linarith,
    M.massInner (n x₁).1 (n x₁).1 + M.massInner (n x₁).2 (n x₁).2 + 1, by positivity, ?_⟩
  have e1 := c1.eventually_lt_const (show _ < M.massInner (n x₁).1 (n x₁).2 / 2 by linarith)
  have e2 := c2.eventually_lt_const (lt_add_one _)
  filter_upwards [e1, e2] with x hx1 hx2
  exact ⟨by linarith, hx2.le⟩

theorem wl_zero_iff [Nonempty ι] {W : Set M.LState} {φ : M.LState → ℝ}
    (hw : M.IsInsufficiencyWall W φ) {x : M.LState} (hx : x ∈ W) : φ x = 0 ↔ ¬ WlWindow x := by
  rw [hw.insufficient_iff x hx, wl_window_iff]

/-- The translated state with another speed has no sufficient word either. -/
theorem wl_no_window_move [Nonempty ι] {x : M.LState} (hx : ¬ WlWindow x) {h : Conf ι ν}
    (hh : h ∈ M.utranslations) {k : ℝ} (hk : 0 < k) :
    ¬ WlWindow ((x.1 + h, k • x.2) : M.LState) := by
  intro h1
  refine hx ?_
  have h2 := wl_window_move h1 (neg_mem hh) (inv_pos.2 hk)
  simpa [smul_smul, hk.ne'] using h2

/-! ### The singular states on the hypersurface -/

theorem wl_dim (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) : (4 : ℝ) ≤ Module.finrank ℝ M.LState := by
  have h1 : Module.finrank ℝ (Conf ι ν) = Fintype.card ι * ν := by
    rw [Module.finrank_pi_fintype]; simp
  have h2 : 2 * 2 ≤ Fintype.card ι * ν := Nat.mul_le_mul hN hν
  have h3 : 4 ≤ Module.finrank ℝ M.LState := by
    rw [Module.finrank_prod, h1]; omega
  exact_mod_cast h3

/-- The states of the hypersurface that run into a singularity form a null set in its dimension,
because the conormals of the future singularities have a positive quadratic form. -/
theorem wl_singular_null (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) {W : Set M.LState}
    {φ : M.LState → ℝ} (hw : M.IsInsufficiencyWall W φ) :
    μH[(Module.finrank ℝ M.LState : ℝ) - 1] {x : M.LState | (x ∈ W ∧ φ x = 0) ∧
      ∃ (s : ℝ) (l : List (M.Contact × ℝ)), EndsSingular x.1 x.2.1 s l} = 0 := by
  have hC := Outr.outr_countable_contact M
  have hdim := wl_dim (M := M) hν hN
  refine Outr.outr_null_of_local (F := Fin 2 → ℝ) (J := List M.Contact × Outr.EndType M)
    (f := fun j y i => (![φ, fun y => Outr.endFun j.2 (Outr.runHits j.1 (Outr.inclL M y))] :
      Fin 2 → M.LState → ℝ) i y) ?_ ?_ (by linarith)
  · rintro x ⟨⟨hx, h0⟩, s, l, hE⟩
    obtain ⟨j, hj0, hjc, a, ha, b, -, -, hab, hjd⟩ := Outr.outr_endsSingular l x.1 x.2.1 s hE
    obtain ⟨z, hz, w, hwv, hzw, -, -, hd⟩ := hw.conormal x hx h0
    set g : M.LState → ℝ :=
      fun y => Outr.endFun j (Outr.runHits (l.map Prod.fst) (Outr.inclL M y)) with hg
    have hφc : ContDiffAt ℝ 1 φ x :=
      (hw.smooth.contDiffAt (hw.isOpen.mem_nhds hx)).of_le (by exact_mod_cast le_top)
    have hgc : ContDiffAt ℝ 1 g x :=
      ContDiffAt.comp x (g := fun x => Outr.endFun j (Outr.runHits (l.map Prod.fst) x))
        (f := Outr.inclL M) hjc (Outr.inclL M).contDiff.contDiffAt
    have hgd : ∀ ξ : M.LState, fderiv ℝ g x ξ = M.massInner a ξ.1 + M.massInner b ξ.2.1 := by
      intro ξ
      have h3 : HasFDerivAt (fun x => Outr.endFun j (Outr.runHits (l.map Prod.fst) x))
          (fderiv ℝ (fun x => Outr.endFun j (Outr.runHits (l.map Prod.fst) x)) (x.1, x.2.1))
          (Outr.inclL M x) := (hjc.differentiableAt (by simp)).hasFDerivAt
      have h4 : HasFDerivAt g ((fderiv ℝ (fun x => Outr.endFun j
          (Outr.runHits (l.map Prod.fst) x)) (x.1, x.2.1)).comp (Outr.inclL M)) x :=
        h3.comp x (Outr.inclL M).hasFDerivAt
      rw [h4.fderiv]
      exact hjd (ξ.1, ξ.2.1)
    refine ⟨(l.map Prod.fst, j), ?_, ?_, ?_⟩
    · refine contDiffAt_pi.2 fun i => ?_
      fin_cases i
      · exact hφc
      · exact hgc
    · funext i
      fin_cases i
      · exact h0
      · exact hj0
    · refine Outr.outr_surjective (f := (![φ, g] : Fin 2 → M.LState → ℝ)) (fun i => ?_) fun c hc => ?_
      · fin_cases i
        · exact hφc.differentiableAt (by simp)
        · exact hgc.differentiableAt (by simp)
      · have hc' : ∀ ξ : M.LState, c 0 * (M.massInner z ξ.1 + M.massInner w ξ.2.1) +
            c 1 * (M.massInner a ξ.1 + M.massInner b ξ.2.1) = 0 := by
          intro ξ
          have h1 := hc ξ
          rw [Fin.sum_univ_two] at h1
          rw [← hd, ← hgd]
          exact h1
        have e1 : c 0 • z + c 1 • a = 0 := by
          refine mInner_self_eq_zero (M := M).1 ?_
          have h1 := hc' (c 0 • z + c 1 • a, 0)
          simp only [ZeroMemClass.coe_zero, mInner_zero_right, add_zero] at h1
          rw [mInner_add_left, mInner_smul_left, mInner_smul_left]
          exact h1
        have e2 := hc' (0, ⟨c 1 • a, M.velSpace.smul_mem _ ha⟩)
        simp only [mInner_zero_right, zero_add] at e2
        have e3 : c 1 • a = -(c 0 • z) := (neg_eq_of_add_eq_zero_right e1).symm
        have e4 : c 0 ^ 2 * M.massInner z w = c 1 ^ 2 * M.massInner a b := by
          have h1 : M.massInner w (c 1 • a) = -(c 0 * M.massInner z w) := by
            rw [e3, stab_neg_right, mInner_smul_right, mInner_comm w z]
          rw [h1, mInner_smul_right, mInner_comm b a] at e2
          linarith
        have h1 : c 1 = 0 := by
          by_contra h2
          have h3 : 0 < c 1 ^ 2 * M.massInner a b := by positivity
          have h4 := mul_nonneg (sq_nonneg (c 0)) (neg_pos.2 hzw).le
          linarith
        have h2 : c 0 = 0 := by
          rw [h1] at e4
          have h3 : c 0 ^ 2 * M.massInner z w = 0 := by rw [e4]; ring
          exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h3).resolve_right hzw.ne)
        funext i
        fin_cases i
        · exact h2
        · exact h1
  · rw [Module.finrank_fin_fun]
    push_cast
    linarith

/-! ### Points of the phase space with the same image -/

/-- Two states with the same phase point differ by a translation and a change of the speed. -/
theorem wl_phase_eq {x z : M.LState} {b : ℝ} (hz : M.massNorm z.2.1 = b)
    (hx : 0 < M.massNorm x.2.1) (h : M.toPhase z = M.toPhase x) :
    -z.1 + x.1 ∈ M.utranslations ∧
      x = ((z.1 + (-z.1 + x.1), (M.massNorm x.2.1 / b) • z.2) : M.LState) := by
  have h2 : -z.1 + x.1 ∈ M.utranslations := QuotientAddGroup.eq.1 (congrArg Prod.fst h)
  have h3 : b⁻¹ • z.2 = (M.massNorm x.2.1)⁻¹ • x.2 := by
    have h4 : M.toUnitSpeed z.2 = M.toUnitSpeed x.2 := congrArg Prod.snd h
    rwa [toUnitSpeed, toUnitSpeed, hz] at h4
  refine ⟨h2, Prod.ext (by simp) ?_⟩
  change x.2 = (M.massNorm x.2.1 / b) • z.2
  rw [div_eq_mul_inv, mul_smul, h3, smul_inv_smul₀ hx.ne']

theorem wl_dist_move {z y : M.LState} {h : Conf ι ν} {a A d : ℝ} (ha : 0 < a) (haA : a ≤ A)
    (hA : 1 ≤ A) (hd : dist z y ≤ d) :
    dist ((z.1 + h, a • z.2) : M.LState) ((y.1 + h, a • y.2) : M.LState) ≤ A * d := by
  have hA0 : 0 < A := one_pos.trans_le hA
  have hd0 : 0 ≤ d := dist_nonneg.trans hd
  rw [Prod.dist_eq] at hd
  obtain ⟨h6, h7⟩ := max_le_iff.1 hd
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · simp only [dist_add_right]
    nlinarith [dist_nonneg (x := z.1) (y := y.1)]
  · change dist (a • z.2.1) (a • y.2.1) ≤ A * d
    rw [dist_smul₀, Real.norm_of_nonneg ha.le]
    exact mul_le_mul haA h7 dist_nonneg hA0.le

/-! ### The layer without the states near an early singularity -/

/-- The first flight of a state that runs into a singularity ends at a contact. -/
theorem wl_first_flight {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)}
    (h : EndsSingular q V s l) : 0 < s ∧ ∃ c : M.Contact, ‖c.rel (q + s • V)‖ = 2 * M.radius := by
  cases l with
  | nil => exact ⟨h.1, h.2.2.1⟩
  | cons a l => exact ⟨h.1, a.1, h.2.2.1.1⟩

/-- The volume of the layer, measured at a fixed speed. -/
theorem wl_layer {W : Set M.LState} {φ : M.LState → ℝ} (hw : M.IsInsufficiencyWall W φ)
    {x₁ : M.LState} (hx : x₁ ∈ W) (h0 : φ x₁ = 0) {U : Set M.LState} (hU : U ∈ 𝓝 x₁) :
    ∃ c > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo 0 δ₀, ENNReal.ofReal (c * δ) ≤
      (Measure.addHaar : Measure M.LState) {x ∈ {x | x ∈ U ∧
        Phco.phcoSpeed M (M.massNorm x₁.2.1) x ∈ U} |
        δ / 2 < φ (Phco.phcoSpeed M (M.massNorm x₁.2.1) x) ∧
          φ (Phco.phcoSpeed M (M.massNorm x₁.2.1) x) < δ} := by
  have hi : x₁ ∈ M.interiorStates := hw.subset hx
  set b := M.massNorm x₁.2.1 with hb
  have hself : Phco.phcoSpeed M b x₁ = x₁ := Phco.phcoSpeed_self hi
  have hσ := Phco.phco_contDiffAt_speed b hi
  have hφ : ContDiffAt ℝ 1 φ x₁ :=
    (hw.smooth.contDiffAt (hw.isOpen.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  have hψ : ContDiffAt ℝ 1 (fun x => φ (Phco.phcoSpeed M b x)) x₁ := by
    refine ContDiffAt.comp (g := φ) x₁ ?_ hσ
    rwa [hself]
  have hstrict := hψ.hasStrictFDerivAt_fderiv one_ne_zero
  obtain ⟨z, hz, w, hwz, hzw, -, hwV, hd⟩ := hw.conormal x₁ hx h0
  set ξ : M.LState := (z, ⟨w, hwz⟩) with hξ
  have hpos : 0 < fderiv ℝ φ x₁ ξ := by
    rw [hd]
    have h2 := mInner_self_nonneg (M := M) w
    have h3 : z ≠ 0 := by
      rintro rfl
      rw [mInner_zero_left] at hzw
      exact lt_irrefl _ hzw
    exact add_pos_of_pos_of_nonneg (mInner_self_pos h3) h2
  have hder : fderiv ℝ (fun x => φ (Phco.phcoSpeed M b x)) x₁ ξ = fderiv ℝ φ x₁ ξ := by
    have h4 : HasDerivAt (fun t : ℝ => x₁ + t • ξ) ξ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add x₁
    have h5 := hstrict.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h4 (by simp)
    have h6 := (hφ.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (Phco.phco_hasDerivAt_speed hi (ξ := ξ) hwV) (by simp [← hb, hself])
    exact h5.unique h6
  have hone : fderiv ℝ (fun x => φ (Phco.phcoSpeed M b x)) x₁ ((fderiv ℝ φ x₁ ξ)⁻¹ • ξ) = 1 := by
    rw [map_smul, hder, smul_eq_mul, inv_mul_cancel₀ hpos.ne']
  have hU' : {x : M.LState | x ∈ U ∧ Phco.phcoSpeed M b x ∈ U} ∈ 𝓝 x₁ :=
    inter_mem hU (hσ.continuousAt.preimage_mem_nhds (by rw [hself]; exact hU))
  exact Phco.phco_layer (Measure.addHaar : Measure M.LState) hstrict
    (by simp only [hself, h0]) hone hU'

/-- The layer over the hypersurface contains a measurable set, of a measure that is at least a multiple
of the height, whose states are not near a state of the hypersurface and near a state that runs into a
singularity before a given time. The factor does not depend on this time. -/
theorem wl_late_layer (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hin : SemialgebraicGraphs) {N₀ : ℕ}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀) {T : ℝ → M.UPhase → M.UPhase}
    (hT : M.IsUBilliardFlow T) {W : Set M.LState} {φ : M.LState → ℝ}
    (hw : M.IsInsufficiencyWall W φ) {x₁ : M.LState} (hx : x₁ ∈ W) (h0 : φ x₁ = 0) {ρ s₀ : ℝ}
    (hρ : 0 < ρ) (hs₀ : 0 < s₀) (hρW : Metric.ball x₁ (2 * ρ) ⊆ W)
    (hfree : ∀ x ∈ Metric.ball x₁ ρ, ∀ u ∈ Icc 0 s₀, M.UStrict (x.1 + u • x.2.1))
    (hspeed : ∀ x ∈ Metric.ball x₁ ρ, M.massNorm x₁.2.1 / 2 ≤ M.massNorm x.2.1 ∧
      M.massNorm x.2.1 ≤ 2 * M.massNorm x₁.2.1) {κ : ℝ} (hκ : 0 < κ) (hκρ : κ ≤ ρ) :
    ∃ c > (0 : ℝ), ∀ T₀ : ℝ, ∀ C₁ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo 0 δ₀, ∃ U : Set M.UPhase,
      MeasurableSet U ∧ ENNReal.ofReal (c * δ) ≤ M.uliouville U ∧
      U ⊆ M.toPhase '' {x ∈ Metric.ball x₁ κ |
        M.kinetic x.2.1 = M.kinetic x₁.2.1 ∧ δ / 2 < φ x ∧ φ x < δ} ∧
      ∀ y ∈ Metric.ball x₁ ρ, M.kinetic y.2.1 = M.kinetic x₁.2.1 → M.toPhase y ∈ U →
        ∀ p ∈ Metric.ball x₁ ρ, dist y p < C₁ * δ → ∀ f ∈ Metric.ball x₁ ρ, φ f = 0 →
          dist y f < C₁ * δ → ∀ (s : ℝ) (l : List (M.Contact × ℝ)),
            EndsSingular p.1 p.2.1 s l → T₀ < totalTime s l := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hν1 : 1 ≤ ν := by omega
  have := Retu.retu_isFinite M
  have hi : x₁ ∈ M.interiorStates := hw.subset hx
  set b := M.massNorm x₁.2.1 with hb
  have hb0 : 0 < b := Phco.phco_pos hi
  have hρW' : Metric.ball x₁ ρ ⊆ W := (Metric.ball_subset_ball (by linarith)).trans hρW
  have hκW : Metric.ball x₁ κ ⊆ W := (Metric.ball_subset_ball hκρ).trans hρW'
  have hball : Metric.ball x₁ κ ⊆ M.interiorStates := hκW.trans hw.subset
  obtain ⟨c, hc, δ₁, hδ₁, hlayer⟩ := wl_layer hw hx h0 (Metric.ball_mem_nhds x₁ hκ)
  obtain ⟨C, hC, hcmp⟩ := (phase_compare (M := M) hν1 hN).2 (Metric.ball x₁ κ)
    Metric.isOpen_ball.measurableSet Metric.isBounded_ball hball
  have hC0 : 0 ≤ C.toReal := ENNReal.toReal_nonneg
  refine ⟨c / (2 * (C.toReal + 1)), by positivity, fun T₀ C₁ hC₁ => ?_⟩
  -- the states that run into a singularity before the time `T₀`
  obtain ⟨k, hk⟩ := exists_nat_gt (T₀ * (2 * b) / ε₀)
  have hk' : T₀ * (2 * b) < k * ε₀ := (div_lt_iff₀ hε₀).1 hk
  obtain ⟨S, m, hm, hS1, hS2, hS3, hS4, m', L, e, g, hg, hSg⟩ :=
    singularSoon_graphs (M := M) hν hN hin hT (k * N₀) (ℓ₀ := s₀ * (b / 2)) (ℓ₁ := T₀ * (2 * b))
      (by positivity) (‖x₁‖ + 2 * ρ)
  have hF₀W : Metric.closedBall x₁ (3 / 2 * ρ) ⊆ W :=
    (Metric.closedBall_subset_ball (by linarith)).trans hρW
  set F₀ : Set M.LState := Metric.closedBall x₁ (3 / 2 * ρ) ∩ φ ⁻¹' {0} with hF₀def
  have hF₀ : IsClosed F₀ := (hw.smooth.continuousOn.mono hF₀W).preimage_isClosed_of_isClosed
    Metric.isClosed_closedBall isClosed_singleton
  have hnull : μH[(m : ℝ)] (closure S ∩ closure F₀) = 0 := by
    have h1 := wl_singular_null hν hN hw
    rw [hm, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h1
    refine measure_mono_null ?_ (measure_union_null hS4 h1)
    rintro x ⟨hxS', hxF⟩
    rw [hF₀.closure_eq] at hxF
    by_cases hxS : x ∈ S
    · obtain ⟨-, s, l, hE, -⟩ := hS2 hxS
      exact Or.inr ⟨⟨hF₀W hxF.1, hxF.2⟩, s, l, hE⟩
    · exact Or.inl ⟨hxS', hxS⟩
  obtain ⟨ρ₀, hρ₀, htube⟩ := tube_small (Measure.addHaar : Measure M.LState) hS3 e g hg hSg hnull
    (ε := c / (4 * C₁)) (by positivity)
  refine ⟨min δ₁ (min ρ₀ (ρ / 2) / (2 * C₁)), by positivity, fun δ hδ => ?_⟩
  have hδ0 : 0 < δ := hδ.1
  have hδ1 : δ < δ₁ := hδ.2.trans_le (min_le_left _ _)
  have hδ2 : 2 * (C₁ * δ) < min ρ₀ (ρ / 2) := by
    have := (lt_div_iff₀ (by positivity)).1 (hδ.2.trans_le (min_le_right _ _))
    linarith
  obtain ⟨hd1, hd2⟩ := lt_min_iff.1 hδ2
  have hd0 : 0 < C₁ * δ := by positivity
  set d := C₁ * δ with hd
  -- the early states of the layer
  have hop : ∀ A : Set M.LState, IsOpen {x : M.LState | ∃ s ∈ A, dist x s < d} := fun A => by
    have h1 : {x : M.LState | ∃ s ∈ A, dist x s < d} = ⋃ s ∈ A, Metric.ball s d := by
      ext x; simp
    rw [h1]
    exact isOpen_biUnion fun s _ => Metric.isOpen_ball
  set O : Set M.LState := Metric.ball x₁ ρ ∩
    ({x | ∃ p ∈ {p ∈ Metric.ball x₁ ρ | ∃ (s : ℝ) (l : List (M.Contact × ℝ)),
        EndsSingular p.1 p.2.1 s l ∧ totalTime s l ≤ T₀}, dist x p < d} ∩
      {x | ∃ f ∈ {f ∈ Metric.ball x₁ ρ | φ f = 0}, dist x f < d}) with hOdef
  have hO : IsOpen O := Metric.isOpen_ball.inter ((hop _).inter (hop _))
  have hOi : O ⊆ M.interiorStates := inter_subset_left.trans (hρW'.trans hw.subset)
  set Y := M.toPhase '' {x ∈ O | M.kinetic x.2.1 = M.kinetic x₁.2.1} with hYdef
  have hY : MeasurableSet Y := Phco.phco_measurable_image hO hOi hi
  set U₀ := M.toPhase '' {x ∈ Metric.ball x₁ κ |
    M.kinetic x.2.1 = M.kinetic x₁.2.1 ∧ δ / 2 < φ x ∧ φ x < δ} with hU₀def
  have hU₀ : MeasurableSet U₀ := by
    have hO' : IsOpen (Metric.ball x₁ κ ∩ φ ⁻¹' Ioo (δ / 2) δ) :=
      (hw.smooth.continuousOn.mono hκW).isOpen_inter_preimage Metric.isOpen_ball isOpen_Ioo
    convert Phco.phco_measurable_image hO' (inter_subset_left.trans hball) hi using 2
    ext x
    exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
  refine ⟨U₀ \ Y, hU₀.diff hY, ?_, sdiff_subset, ?_⟩
  · have h1 : {x ∈ {x | x ∈ Metric.ball x₁ κ ∧ Phco.phcoSpeed M b x ∈ Metric.ball x₁ κ} |
        δ / 2 < φ (Phco.phcoSpeed M b x) ∧ φ (Phco.phcoSpeed M b x) < δ} ⊆
        (Metric.ball x₁ κ ∩ M.toPhase ⁻¹' (U₀ \ Y)) ∪
          {x | (∃ s ∈ S, dist x s ≤ 2 * d) ∧ ∃ f ∈ F₀, dist x f ≤ 2 * d} := by
      rintro x ⟨⟨hx1, hx2⟩, hx3⟩
      have hxi := hball hx1
      by_cases hxY : M.toPhase x ∈ Y
      · right
        obtain ⟨z, ⟨⟨hzb, ⟨p, ⟨hp, s, l, hE, hsT⟩, hzp⟩, f, ⟨hf, hf0⟩, hzf⟩, hzk⟩, hzx⟩ := hxY
        have hzn : M.massNorm z.2.1 = b := Phco.phco_massNorm_eq hzk
        obtain ⟨h2, h3⟩ := wl_phase_eq hzn (Phco.phco_pos hxi) hzx
        have hspx := hspeed x (Metric.ball_subset_ball hκρ hx1)
        have ha : 0 < M.massNorm x.2.1 / b := div_pos (Phco.phco_pos hxi) hb0
        have ha2 : M.massNorm x.2.1 / b ≤ 2 := (div_le_iff₀ hb0).2 hspx.2
        have h4 := wl_dist_move (h := -z.1 + x.1) ha ha2 one_le_two hzp.le
        have h5 := wl_dist_move (h := -z.1 + x.1) ha ha2 one_le_two hzf.le
        rw [← h3] at h4 h5
        have hxx : dist x x₁ < ρ := (Metric.mem_ball.1 hx1).trans_le hκρ
        refine ⟨⟨_, hS1 ⟨Retu.retu_singularSoon_move ?_ h2 ha, ?_⟩, h4⟩, _, ⟨?_, ?_⟩, h5⟩
        · have hpi := hw.subset (hρW' hp)
          have hps := hspeed p hp
          have hp0 := Phco.phco_pos hpi
          have hTpos := (Good.good_singularHit l _ _ _ hE).2
          have h6 : totalTime s l * M.massNorm p.2.1 ≤ T₀ * (2 * b) :=
            mul_le_mul hsT hps.2 hp0.le (hTpos.le.trans hsT)
          refine ⟨hpi, s, l, hE, ?_, ?_, h6⟩
          · by_contra h7
            have h8 := wl_ends_length hcoll hE p.2.2 (fun h => hpi.2 (Subtype.ext h)) (not_le.1 h7)
            linarith
          · refine mul_le_mul ?_ hps.1 (by positivity) (wl_first_flight hE).1.le
            by_contra h7
            obtain ⟨h8, c', h9⟩ := wl_first_flight hE
            exact (hfree p hp s ⟨h8.le, (not_le.1 h7).le⟩ c').ne' h9
        · rw [Metric.mem_closedBall]
          have h6 := dist_triangle_left
            ((p.1 + (-z.1 + x.1), (M.massNorm x.2.1 / b) • p.2) : M.LState) 0 x
          have h7 := dist_triangle x x₁ 0
          rw [dist_zero_right x₁] at h7
          linarith
        · rw [Metric.mem_closedBall]
          have h6 := dist_triangle_left
            ((f.1 + (-z.1 + x.1), (M.massNorm x.2.1 / b) • f.2) : M.LState) x₁ x
          linarith
        · have hfW : ((f.1 + (-z.1 + x.1), (M.massNorm x.2.1 / b) • f.2) : M.LState) ∈ W := by
            refine hF₀W ?_
            rw [Metric.mem_closedBall]
            have h6 := dist_triangle_left
              ((f.1 + (-z.1 + x.1), (M.massNorm x.2.1 / b) • f.2) : M.LState) x₁ x
            linarith
          exact (wl_zero_iff hw hfW).2
            (wl_no_window_move ((wl_zero_iff hw (hρW' hf)).1 hf0) h2 ha)
      · left
        refine ⟨hx1, ⟨Phco.phcoSpeed M b x, ⟨hx2, ?_, hx3⟩, Phco.phcoSpeed_toPhase hb0 hxi⟩, hxY⟩
        rw [Phco.phcoSpeed_kinetic b hxi, Phco.phco_kinetic_eq]
    have h2 : ENNReal.ofReal (c * δ) ≤ C * M.uliouville (U₀ \ Y) + ENNReal.ofReal (c * δ / 2) := by
      refine (hlayer δ ⟨hδ0, hδ1⟩).trans ((measure_mono h1).trans ((measure_union_le _ _).trans ?_))
      refine add_le_add (hcmp _ (hU₀.diff hY)) ((htube (2 * d) ⟨by positivity, hd1⟩).trans
        (le_of_eq ?_))
      congr 1
      rw [hd]; field_simp; ring
    have hu : M.uliouville (U₀ \ Y) ≠ ⊤ := measure_ne_top _ _
    have h3 := (ENNReal.ofReal_le_iff_le_toReal
      (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hC hu, ENNReal.ofReal_ne_top⟩)).1 h2
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top hC hu) ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)] at h3
    refine (ENNReal.ofReal_le_iff_le_toReal hu).2 ?_
    have h4 : 0 ≤ (M.uliouville (U₀ \ Y)).toReal := ENNReal.toReal_nonneg
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  · rintro y hy hyk ⟨-, hyY⟩ p hp hyp f hf hf0 hyf s l hE
    by_contra h1
    exact hyY ⟨y, ⟨⟨hy, ⟨p, ⟨hp, s, l, hE, not_lt.1 h1⟩, hyp⟩, f, ⟨hf, hf0⟩, hyf⟩, hyk⟩, rfl⟩

/-! ### The tube in the phase space -/

/-- An orbit that is sufficient on an interval stays so after a translation and a change of the
speed. -/
theorem wl_sufficient_move {q v : ℝ → Conf ι ν} [Nonempty ι] {h : Conf ι ν}
    (hh : h ∈ M.utranslations) {a : ℝ} (ha : 0 < a) {α α' : ℝ}
    (hs : M.SufficientOn (fun u => q (a * u) + h) (fun u => a • v (a * u)) α α') :
    M.SufficientOn q v (a * α) (a * α') := by
  obtain ⟨haa, hfree, s, l, hF, hT, hn⟩ := hs
  simp only at hF hn
  obtain ⟨l', h1, h2, h3⟩ := wl_follows_move (neg_mem hh) (inv_pos.2 ha) l _ _ _ hF
  rw [add_neg_cancel_right, inv_smul_smul₀ ha.ne'] at h1 h3
  rw [inv_inv] at h1 h2 h3
  refine ⟨mul_lt_mul_of_pos_left haa ha, ?_, a * s, l', h1, by rw [h2, hT]; ring, ?_⟩
  · obtain ⟨f, hf⟩ := Tran.exists_contact_perm hh
    rintro e n hen
    have h4 : ‖(⟨e, n, hen.1⟩ : M.Contact).rel (q (a * α))‖ = 2 * M.radius :=
      ((⟨e, n, hen.1⟩ : M.Contact).uactive_iff _).1 hen
    refine hfree (f.symm ⟨e, n, hen.1⟩).e (f.symm ⟨e, n, hen.1⟩).n
      (((f.symm ⟨e, n, hen.1⟩).uactive_iff _).2 ?_)
    change ‖(f.symm ⟨e, n, hen.1⟩).rel (q (a * α) + h)‖ = 2 * M.radius
    rw [(hf _ _).2, f.apply_symm_apply, h4]
  · rw [h3, ← Avog.neutral_smul _ _ ha.ne', hn,
      Submodule.span_singleton_smul_eq (IsUnit.mk0 a ha.ne')]

variable (M) in
/-- The states within the distance `d` of a state that runs into a singularity soon and of a state whose
orbit has no sufficient interval between the time `-L` and shortly before that singularity. -/
@[expose] def wlNear (N : ℕ) (ℓ₀ ℓ₁ L d : ℝ) : Set M.LState :=
  {x | ∃ p ∈ M.singularSoon N ℓ₀ ℓ₁, dist x p < d ∧
    ∃ (s : ℝ) (l : List (M.Contact × ℝ)), EndsSingular p.1 p.2.1 s l ∧
      ∃ (f : M.LState) (q v : ℝ → Conf ι ν), dist x f < d ∧
        M.Through (Icc (-L) (totalTime s l - 1 / L)) q v f ∧
        ¬ ∃ a a', -L < a ∧ a' < totalTime s l - 1 / L ∧ M.SufficientOn q v a a'}

theorem wl_isOpen_near (N : ℕ) (ℓ₀ ℓ₁ L d : ℝ) : IsOpen (wlNear M N ℓ₀ ℓ₁ L d) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨p, hp, hxp, s, l, hE, f, q, v, hxf, h1, h2⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.2 hxp),
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball.2 hxf)] with y hy1 hy2
  exact ⟨p, hp, hy1, s, l, hE, f, q, v, hy2, h1, h2⟩

/-- The Liouville measure is bounded by the volume of the lifted states of a bounded region whose speed
lies between `r / 2` and `r`. -/
theorem wl_compare_speed (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) : ∃ B r C : ℝ, 0 < r ∧ 0 ≤ C ∧
    ∀ A : Set M.UPhase, MeasurableSet A → M.uliouville A ≤ ENNReal.ofReal C *
      (Measure.addHaar : Measure M.LState) ({x ∈ Metric.closedBall 0 B |
        r / 2 ≤ M.massNorm x.2.1 ∧ M.massNorm x.2.1 ≤ r} ∩ M.toPhase ⁻¹' A) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hν1 : 1 ≤ ν := by omega
  obtain ⟨⟨D, -, hDb, hDi, c, -, hc, hD⟩, -⟩ := phase_compare (M := M) hν1 hN
  obtain ⟨B₀, hB₀⟩ := hDb.subset_closedBall 0
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : M.LState) B₀).exists_bound_of_continuousOn
    (Comp.comp_continuous_massNorm (M := M)).continuousOn
  obtain ⟨C₀, hC₀, hnorm⟩ := Excl.excl_norm M
  set r : ℝ := max 1 K with hrdef
  have hr : 0 < r := one_pos.trans_le (le_max_left _ _)
  refine ⟨max B₀ (C₀ * r), r, 2 * c.toReal, hr, by positivity, fun A hA => ?_⟩
  set μ := (Measure.addHaar : Measure M.LState) with hμ
  set E : Set M.LState := {x | ‖x.1‖ ≤ B₀ ∧ 0 < M.massNorm x.2.1 ∧ M.massNorm x.2.1 ≤ r} ∩
    M.toPhase ⁻¹' A with hE
  set E' : Set M.LState := {x ∈ Metric.closedBall 0 (max B₀ (C₀ * r)) |
    r / 2 ≤ M.massNorm x.2.1 ∧ M.massNorm x.2.1 ≤ r} ∩ M.toPhase ⁻¹' A with hE'
  have hEb : E ⊆ Metric.closedBall 0 (max B₀ (C₀ * r)) := by
    rintro x ⟨⟨h1, h2, h3⟩, -⟩
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le (h1.trans (le_max_left _ _)) ?_
    refine le_trans ?_ (le_max_right _ _)
    exact (hnorm x.2.1).trans (mul_le_mul_of_nonneg_left h3 hC₀.le)
  have hfin : ∀ {S : Set M.LState}, S ⊆ Metric.closedBall 0 (max B₀ (C₀ * r)) → μ S ≠ ⊤ :=
    fun h => ((measure_mono h).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
  -- the doubling of the speed
  set f : M.LState →ₗ[ℝ] M.LState :=
    (LinearMap.id : Conf ι ν →ₗ[ℝ] Conf ι ν).prodMap ((2 : ℝ) • LinearMap.id) with hf
  have hfx : ∀ x : M.LState, f x = (x.1, (2 : ℝ) • x.2) := fun x => rfl
  have hdet : LinearMap.det f = 2 ^ Module.finrank ℝ M.velSpace := by
    rw [hf, LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_smul, LinearMap.det_id]
    simp
  have hdim : 1 ≤ Module.finrank ℝ M.velSpace := by
    obtain ⟨w, hw⟩ := Avoi.exists_velocity (M := M) hν1 hN
    have : Nontrivial M.velSpace := ⟨w, 0, hw⟩
    exact Module.finrank_pos
  have h1 : μ (f ⁻¹' E) ≤ ENNReal.ofReal (1 / 2) * μ E := by
    rw [Measure.addHaar_preimage_linearMap μ (by rw [hdet]; positivity), hdet]
    gcongr
    rw [abs_of_pos (by positivity), one_div]
    refine inv_anti₀ two_pos ?_
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ Module.finrank ℝ M.velSpace := pow_le_pow_right₀ one_le_two hdim
  have h2 : E ⊆ f ⁻¹' E ∪ E' := by
    rintro x ⟨⟨h3, h4, h5⟩, h6⟩
    rcases le_or_gt (r / 2) (M.massNorm x.2.1) with h7 | h7
    · exact Or.inr ⟨⟨hEb ⟨⟨h3, h4, h5⟩, h6⟩, h7, h5⟩, h6⟩
    · left
      have h8 : M.massNorm (((2 : ℝ) • x.2 : M.velSpace) : Conf ι ν) = 2 * M.massNorm x.2.1 :=
        Comp.comp_massNorm_smul two_pos _
      rw [mem_preimage, hfx]
      refine ⟨⟨h3, ?_, ?_⟩, ?_⟩
      · change 0 < M.massNorm (((2 : ℝ) • x.2 : M.velSpace) : Conf ι ν)
        rw [h8]; positivity
      · change M.massNorm (((2 : ℝ) • x.2 : M.velSpace) : Conf ι ν) ≤ r
        rw [h8]; linarith
      · have h9 : M.toPhase ((x.1, (2 : ℝ) • x.2) : M.LState) = M.toPhase x :=
          Prod.ext rfl (Comp.comp_toUnitSpeed_smul two_pos x.2)
        rw [mem_preimage, h9]
        exact h6
  have hE'f : μ E' ≠ ⊤ := hfin fun x hx => hx.1.1
  have h3 : μ E ≤ ENNReal.ofReal (1 / 2) * μ E + μ E' :=
    (measure_mono h2).trans ((measure_union_le _ _).trans (add_le_add h1 le_rfl))
  have h4 : μ E ≤ ENNReal.ofReal 2 * μ E' := by
    have hEf : μ E ≠ ⊤ := hfin hEb
    have h5 := ENNReal.toReal_mono (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEf, hE'f⟩) h3
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEf) hE'f, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num)] at h5
    rw [← ENNReal.toReal_le_toReal hEf (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE'f),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
    linarith
  rw [hD A hA]
  calc c * μ (D ∩ M.toPhase ⁻¹' A) ≤ c * μ E := by
        refine mul_le_mul_right (measure_mono ?_) c
        rintro x ⟨hxD, hxA⟩
        have h5 := hB₀ hxD
        have h6 := (le_abs_self _).trans (hK x h5)
        rw [mem_closedBall_zero_iff, Prod.norm_def] at h5
        exact ⟨⟨(le_max_left _ _).trans h5, Phco.phco_pos (hDi hxD), h6.trans (le_max_right _ _)⟩, hxA⟩
    _ ≤ c * (ENNReal.ofReal 2 * μ E') := by gcongr
    _ = ENNReal.ofReal (2 * c.toReal) * μ E' := by
        rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_toReal hc]; ring

/-- The Liouville measure of the tube is small compared with the distance, when `L` is large. -/
theorem wl_slice_small (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate)
    (hin : SemialgebraicGraphs) (hA : M.Ansatz) {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hcoll : M.CollisionBound N₀ ε₀) {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T)
    (N : ℕ) {ℓ₀ ℓ₁ : ℝ} (hℓ : 0 < ℓ₀) {b : ℝ} (hb : 0 < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ L > (0 : ℝ), ∃ d₀ > (0 : ℝ), ∀ d ∈ Ioo 0 d₀,
      M.uliouville (M.toPhase '' {x | M.massNorm x.2.1 = b ∧ x ∈ wlNear M N ℓ₀ ℓ₁ L d}) ≤
        ENNReal.ofReal (ε * d) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨B, r, C, hr, hC, hcmp⟩ := wl_compare_speed (M := M) hν hN
  set A : ℝ := max 1 (max (r / b) (2 * b / r)) with hAdef
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA2 : r / b ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hA3 : 2 * b / r ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have hA0 : 0 < A := one_pos.trans_le hA1
  obtain ⟨L, hL, h1⟩ := insufficient_tube hν hN hM hin hA hε₀ hcoll hT N (ℓ₁ := ℓ₁) hℓ B
    (half_pos hr) (ε := ε / (A * (C + 1))) (by positivity)
  obtain ⟨ρ₀, hρ₀, h2⟩ := h1 L le_rfl
  refine ⟨A * L, by positivity, ρ₀ / A, by positivity, fun d hd => ?_⟩
  have hd0 : 0 < d := hd.1
  have h3 := h2 (A * d) ⟨by positivity, by
    have := hd.2; rwa [lt_div_iff₀ hA0, mul_comm] at this⟩
  refine (hcmp _ (Retu.retu_measurable_slice (wl_isOpen_near N ℓ₀ ℓ₁ (A * L) d) hb)).trans ?_
  calc _ ≤ ENNReal.ofReal C * ENNReal.ofReal (ε / (A * (C + 1)) * (A * d)) := by
        refine mul_le_mul_right ((measure_mono ?_).trans h3) _
        rintro x ⟨⟨hxB, hx1, hx2⟩, z, ⟨hzb, p, hp, hzp, s, l, hE, f, q, v, hzf, hth, hns⟩, hzx⟩
        have hx0 : 0 < M.massNorm x.2.1 := (half_pos hr).trans_le hx1
        obtain ⟨hh, hxe⟩ := wl_phase_eq hzb hx0 hzx
        have ha : 0 < M.massNorm x.2.1 / b := div_pos hx0 hb
        have haA : M.massNorm x.2.1 / b ≤ A := le_trans (by gcongr) hA2
        have haA' : 1 ≤ M.massNorm x.2.1 / b * A := by
          calc (1 : ℝ) = (r / 2) / b * (2 * b / r) := by field_simp
            _ ≤ _ := by gcongr
        have h4 := wl_dist_move (h := -z.1 + x.1) ha haA hA1 hzp.le
        have h5 := wl_dist_move (h := -z.1 + x.1) ha haA hA1 hzf.le
        rw [← hxe] at h4 h5
        set h := -z.1 + x.1 with hhdef
        set a := M.massNorm x.2.1 / b with hadef
        obtain ⟨l', hE', hT'⟩ := wl_ends_move hh ha hE
        obtain ⟨ψ, hψ⟩ := Defi.graphs_exists_contactEquiv hh
        have hL' : a * L ≤ A * L := by gcongr
        have hL'' : 1 / (A * L) ≤ a * (1 / L) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) hL]
          nlinarith
        have hTa : a * totalTime (a⁻¹ * s) l' = totalTime s l := by
          rw [hT', mul_inv_cancel_left₀ ha.ne']
        refine ⟨hxB, hx1, _, Retu.retu_singularSoon_move hp hh ha, h4, a⁻¹ * s, l', hE',
          ((f.1 + h, a • f.2) : M.LState), fun u => q (a * u) + h, fun u => a • v (a * u), h5,
          ⟨(regularOn_iff _ _ _).2 fun u hu => ?_, by simp [hth.2.1], by simp [hth.2.2]⟩, ?_⟩
        · refine Defi.graphs_regularAt_move hψ ha ((regularOn_iff _ _ _).1 hth.1 _ ⟨?_, ?_⟩)
          · have := mul_le_mul_of_nonneg_left hu.1 ha.le
            linarith
          · have := mul_le_mul_of_nonneg_left hu.2 ha.le
            rw [mul_sub, hTa] at this
            linarith
        · rintro ⟨α, α', h6, h7, h8⟩
          refine hns ⟨a * α, a * α', ?_, ?_, wl_sufficient_move hh ha h8⟩
          · have := mul_lt_mul_of_pos_left h6 ha
            linarith
          · have := mul_lt_mul_of_pos_left h7 ha
            rw [mul_sub, hTa] at this
            linarith
    _ = ENNReal.ofReal (C * (ε / (A * (C + 1)) * (A * d))) := by
        rw [ENNReal.ofReal_mul hC]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h4 : C * (ε / (A * (C + 1)) * (A * d)) = ε * d * (C / (C + 1)) := by field_simp
        rw [h4]
        exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))

/-! ### Companions and the tube -/

/-- Two states that fly freely for the time `s₀` and stay `η`-near during this time. -/
theorem wl_start_dist {C₀ : ℝ} (hC₀ : 0 < C₀) (hle : ∀ x : Conf ι ν, ‖x‖ ≤ C₀ * M.massNorm x)
    {s₀ η : ℝ} (hs₀ : 0 < s₀) {x y : M.LState}
    (hx : ∀ u ∈ Icc 0 s₀, M.UStrict (x.1 + u • x.2.1))
    (hy : ∀ u ∈ Icc 0 s₀, M.UStrict (y.1 + u • y.2.1)) {q v q' v' : ℝ → Conf ι ν}
    (hq : ∀ t ∈ Icc 0 s₀, M.RegularAt q v t) (hq0 : q 0 = y.1) (hv0 : v 0 = y.2.1)
    (hq' : ∀ t ∈ Icc 0 s₀, M.RegularAt q' v' t) (hq0' : q' 0 = x.1) (hv0' : v' 0 = x.2.1)
    (hd : ∀ t ∈ Icc 0 s₀, M.massNorm (q' t - q t) ≤ η) :
    dist y x ≤ C₀ * (1 + 2 / s₀) * η := by
  have hline : ∀ (z : M.LState) (p w : ℝ → Conf ι ν),
      (∀ u ∈ Icc 0 s₀, M.UStrict (z.1 + u • z.2.1)) → (∀ t ∈ Icc 0 s₀, M.RegularAt p w t) →
      p 0 = z.1 → w 0 = z.2.1 → p s₀ = z.1 + s₀ • z.2.1 := by
    intro z p w hz hp hp0 hw0
    have h1 := (Excl.excl_agree isPreconnected_Icc (q := p) (v := w)
      (q' := fun u => z.1 + (u - 0) • z.2.1) (v' := fun _ => z.2.1) hp
      (fun u hu => Excl.excl_regular_line (by rw [sub_zero]; exact hz u hu))
      (left_mem_Icc.2 hs₀.le) (right_mem_Icc.2 hs₀.le) (by simp [hp0]) hw0).1
    simpa using h1
  have h1 := hd 0 (left_mem_Icc.2 hs₀.le)
  have h2 := hd s₀ (right_mem_Icc.2 hs₀.le)
  rw [hq0, hq0'] at h1
  rw [hline y q v hy hq hq0 hv0, hline x q' v' hx hq' hq0' hv0'] at h2
  have h3 := Comi.comi_affine hs₀ h1 h2
  have hη : 0 ≤ η := (Real.sqrt_nonneg _).trans h1
  have h4 := (hle _).trans (mul_le_mul_of_nonneg_left h1 hC₀.le)
  have h5 := (hle _).trans (mul_le_mul_of_nonneg_left h3 hC₀.le)
  have h6 : 0 ≤ C₀ * (2 / s₀ * η) := by positivity
  have h7 : 0 ≤ C₀ * η := by positivity
  have h8 : C₀ * (1 + 2 / s₀) * η = C₀ * η + C₀ * (2 / s₀ * η) := by ring
  rw [h8, dist_comm]
  exact Excl.excl_dist h4 h5 h7 h6

/-- An orbit with a singular companion and a companion on the hypersurface is in the tube during an
interval of fixed length, unless the singularity comes early. -/
theorem wl_near [Nonempty ι] {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀)
    {W : Set M.LState} {φ : M.LState → ℝ} (hw : M.IsInsufficiencyWall W φ) {x₁ : M.LState}
    {ρ s₀ b : ℝ} (hs₀ : 0 < s₀) (hb : 0 < b) (hρW : Metric.ball x₁ ρ ⊆ W)
    (hfree : ∀ x ∈ Metric.ball x₁ ρ, ∀ u ∈ Icc 0 s₀, M.UStrict (x.1 + u • x.2.1))
    (hspeed : ∀ x ∈ Metric.ball x₁ ρ, b / 2 ≤ M.massNorm x.2.1 ∧ M.massNorm x.2.1 ≤ 2 * b) :
    ∃ Δ > (0 : ℝ), ∃ ε₁ ∈ Ioo 0 s₀, ∃ N : ℕ, ∃ ℓ₀ > (0 : ℝ), ∃ ℓ₁ : ℝ, ∃ C > (0 : ℝ),
      ∀ y ∈ Metric.ball x₁ ρ, ∀ q v, M.Through univ q v y → ∀ η > (0 : ℝ), ∀ t₀ > s₀, ∀ L > (0 : ℝ),
        ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₁ → ε₂ ≤ 1 / L → ε₂ ≤ s₀ / 2 →
        SingularCompanion x₁ ρ η t₀ q → WallCompanion φ x₁ ρ η (t₀ - ε₂) q →
        (∃ p ∈ Metric.ball x₁ ρ, dist y p < C * η ∧ ∃ f ∈ Metric.ball x₁ ρ, φ f = 0 ∧
          dist y f < C * η ∧ ∃ (s : ℝ) (l : List (M.Contact × ℝ)), EndsSingular p.1 p.2.1 s l ∧
            totalTime s l ≤ L + 2 * ℓ₁ / b) ∨
        ∃ a ≥ (0 : ℝ), a + Δ ≤ t₀ - ε₁ ∧ ∀ t ∈ Icc a (a + Δ), ∀ hV : v t ∈ M.velSpace,
          ((q t, ⟨v t, hV⟩) : M.LState) ∈ wlNear M N ℓ₀ ℓ₁ L (C * η) := by
  obtain ⟨Δ, hΔ, ε₁, hε₁, N, ℓ₀, hℓ₀, ℓ₁, C, hC, h⟩ := common_free_interval hε₀ hcoll hs₀ hb
  obtain ⟨C₀, hC₀, hle⟩ := Excl.excl_norm M
  refine ⟨Δ, hΔ, ε₁, hε₁, N, ℓ₀, hℓ₀, ℓ₁, C₀ * (1 + C + 2 / (s₀ / 2)), by positivity, ?_⟩
  rintro y hy q v hth η hη t₀ ht₀ L hL ε₂ hε₂ hε₂₁ hε₂L hε₂s ⟨p, hp, qp, vp, hthp, hnp, hdp⟩
    ⟨x, hx, hφx, qx, vx, hthx, hdx⟩
  have hsub : Icc 0 (t₀ - ε₁) ⊆ Icc 0 (t₀ - ε₂) := Icc_subset_Icc le_rfl (by linarith)
  have hsub' : Icc 0 (t₀ - ε₂) ⊆ Ico 0 t₀ := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨a, ha, haΔ, h1⟩ := h p x y qp vp qx vx q v t₀ η
    (by
      rintro z (rfl | rfl | rfl)
      · exact ⟨(hspeed _ hp).1, (hspeed _ hp).2, hfree _ hp⟩
      · exact ⟨(hspeed _ hx).1, (hspeed _ hx).2, hfree _ hx⟩
      · exact ⟨(hspeed _ hy).1, (hspeed _ hy).2, hfree _ hy⟩)
    ht₀ hthp hnp ⟨fun u hu => hthx.1 u (hsub hu), hthx.2⟩ ⟨fun u _ => hth.1 u trivial, hth.2⟩
    (fun t ht => ⟨hdp t (hsub' (hsub ht)), hdx t (hsub ht)⟩)
  have hpi : p ∈ M.interiorStates := hw.subset (hρW hp)
  have hxi : x ∈ M.interiorStates := hw.subset (hρW hx)
  have hregp := (regularOn_iff _ _ _).1 hthp.1
  have hregx := (regularOn_iff _ _ _).1 hthx.1
  have hregq := (regularOn_iff _ _ _).1 hth.1
  have hno : ¬ ∃ q' v' : ℝ → Conf ι ν, (∀ u ∈ Icc 0 t₀, M.RegularAt q' v' u) ∧ q' 0 = qp 0 ∧
      v' 0 = vp 0 := by
    rintro ⟨q', v', h2, h3, h4⟩
    exact hnp ⟨q', v', (regularOn_iff _ _ _).2 h2, h3.trans hthp.2.1, h4.trans hthp.2.2⟩
  -- the time to the singularity
  have hend : ∀ t ∈ Icc a (a + Δ), ∃ (hV : vp t ∈ M.velSpace) (s : ℝ) (l : List (M.Contact × ℝ)),
      ((qp t, ⟨vp t, hV⟩) : M.LState) ∈ M.singularSoon N ℓ₀ ℓ₁ ∧
      EndsSingular (qp t) (vp t) s l ∧ totalTime s l = t₀ - t ∧
      totalTime s l * M.massNorm (vp t) ≤ ℓ₁ := by
    intro t ht
    obtain ⟨⟨hV, hS⟩, -⟩ := h1 t ht
    obtain ⟨hi, s, l, hE, h2, h3, h4⟩ := id hS
    exact ⟨hV, s, l, hS, hE, wl_ends_time hregp hno
      ⟨ha.trans ht.1, by linarith [ht.2, hε₁.1]⟩ hi.1 hE, h4⟩
  have hC1 : C₀ * (1 + C) * η < C₀ * (1 + C + 2 / (s₀ / 2)) * η := by
    have : 0 < C₀ * (2 / (s₀ / 2)) * η := by positivity
    linarith
  have hC2 : C₀ * (1 + 2 / (s₀ / 2)) * η < C₀ * (1 + C + 2 / (s₀ / 2)) * η := by
    have : 0 < C₀ * C * η := by positivity
    linarith
  rcases le_or_gt t₀ (L + 2 * ℓ₁ / b) with hcase | hcase
  · -- the singularity comes early
    left
    have hs₂ : 0 < s₀ / 2 := half_pos hs₀
    have hsub₀ : Icc 0 (s₀ / 2) ⊆ Icc 0 s₀ := Icc_subset_Icc le_rfl (by linarith)
    have hsub₂ : Icc 0 (s₀ / 2) ⊆ Icc 0 (t₀ - ε₂) := Icc_subset_Icc le_rfl (by linarith)
    refine ⟨p, hp, lt_of_le_of_lt (wl_start_dist hC₀ hle hs₂ (fun u hu => hfree p hp u (hsub₀ hu))
      (fun u hu => hfree y hy u (hsub₀ hu)) (fun t _ => hregq t trivial) hth.2.1 hth.2.2
      (fun t ht => hregp t (hsub' (hsub₂ ht))) hthp.2.1 hthp.2.2
      fun t ht => hdp t (hsub' (hsub₂ ht))) hC2, x, hx, hφx,
      lt_of_le_of_lt (wl_start_dist hC₀ hle hs₂ (fun u hu => hfree x hx u (hsub₀ hu))
      (fun u hu => hfree y hy u (hsub₀ hu)) (fun t _ => hregq t trivial) hth.2.1 hth.2.2
      (fun t ht => hregx t (hsub₂ ht)) hthx.2.1 hthx.2.2 fun t ht => hdx t (hsub₂ ht)) hC2, ?_⟩
    have hT : a + Δ ∈ Icc a (a + Δ) := ⟨by linarith, le_rfl⟩
    obtain ⟨hV, s, l, hS, hE, hT1, -⟩ := hend _ hT
    have hpos : 0 < a + Δ := by linarith
    obtain ⟨s', l', -, hF, hT2, hE2, -⟩ := exists_follows_of_regular hpos
      ((regularOn_iff _ _ _).2 fun u hu => hregp u ⟨hu.1, by linarith [hu.2, hε₁.1]⟩)
      (by rw [hthp.2.1]; exact ((ustrict_iff _).1 hpi.1).2) ((ustrict_iff _).1 hS.1.1).2
    rw [hthp.2.1, hthp.2.2] at hF hE2
    obtain ⟨r, k, h3, h4⟩ := wl_ends_concat l' _ _ _ hF s l (by rw [hE2]; exact hE)
    exact ⟨r, k, h3, by rw [h4, hT1, hT2]; linarith⟩
  · right
    refine ⟨a, ha, haΔ, fun t ht hV => ?_⟩
    obtain ⟨-, hv1, hv2, hstr⟩ := h1 t ht
    obtain ⟨hVp, s, l, hS, hE, hT1, hT2⟩ := hend t ht
    have ht' : t ∈ Icc 0 (t₀ - ε₁) := ⟨ha.trans ht.1, ht.2.trans haΔ⟩
    have hd : ∀ (q₁ v₁ : Conf ι ν) (hV₁ : v₁ ∈ M.velSpace), M.massNorm (q₁ - q t) ≤ η →
        M.massNorm (v₁ - v t) ≤ C * η →
        dist ((q t, ⟨v t, hV⟩) : M.LState) (q₁, ⟨v₁, hV₁⟩) < C₀ * (1 + C + 2 / (s₀ / 2)) * η := by
      intro q₁ v₁ hV₁ h2 h3
      have h4 := (hle _).trans (mul_le_mul_of_nonneg_left h2 hC₀.le)
      have h5 := (hle _).trans (mul_le_mul_of_nonneg_left h3 hC₀.le)
      refine lt_of_le_of_lt ?_ hC1
      rw [dist_comm]
      have h6 : C₀ * (1 + C) * η = C₀ * η + C₀ * (C * η) := by ring
      rw [h6]
      exact Excl.excl_dist h4 h5 (by positivity) (by positivity)
    -- the time since the start is larger than `L`
    have hLt : L ≤ t := by
      have hhit : ¬ M.IsHit qp t := Comi.comi_not_hit_of_strict hS.1.1
      have h2 : M.massNorm (vp t) = M.massNorm p.2.1 := by
        rcases ht'.1.eq_or_lt with h3 | h3
        · rw [← h3, hthp.2.2]
        · rw [(Comi.comi_speed h3 (fun u hu => hregp u ⟨hu.1, by linarith [hu.2, ht'.2, hε₁.1]⟩)
            (by rw [hthp.2.2]; exact p.2.2) hhit).2, hthp.2.2]
      have h3 := (hspeed p hp).1
      rw [hT1, h2] at hT2
      have h4 : 0 ≤ t₀ - t := by linarith [ht'.2, hε₁.1]
      have h5 : (t₀ - t) * (b / 2) ≤ ℓ₁ := (mul_le_mul_of_nonneg_left h3 h4).trans hT2
      have h6 : t₀ - t ≤ 2 * ℓ₁ / b := by rw [le_div_iff₀ hb]; linarith
      linarith
    obtain ⟨hVx, hfi, hfl⟩ := wl_state hxi hthx (hsub ht') hstr
    have hnw : ¬ WlWindow x := (wl_zero_iff hw (hρW hx)).1 hφx
    refine ⟨_, hS, hd _ _ hVp (hdp t (hsub' (hsub ht'))) hv1, s, l, hE, (qx t, ⟨vx t, hVx⟩),
      fun u => qx (t + u), fun u => vx (t + u), hd _ _ hVx (hdx t (hsub ht')) hv2,
      ⟨(regularOn_iff _ _ _).2 fun u hu => Defi.graphs_regularAt_shift (hregx (t + u) ⟨?_, ?_⟩),
        by simp, by simp⟩, ?_⟩
    · linarith [hu.1]
    · have := hu.2
      rw [hT1] at this
      linarith
    · rintro ⟨α, α', h2, h3, h4, h5, s', l', h6, h7, h8⟩
      rw [hT1] at h3
      exact wl_not_sufficient hxi hnw hthx (a := t + α) (a' := t + α') (by linarith) (by linarith)
        ⟨by linarith, h5, s', l', h6, by rw [h7]; ring, h8⟩

/-! ### The return -/

/-- A small ball around a point of the hypersurface. -/
theorem wl_ball {W : Set M.LState} {φ : M.LState → ℝ} (hw : M.IsInsufficiencyWall W φ)
    {x₁ : M.LState} (hx : x₁ ∈ W) {P : M.LState → Prop} (hP : ∀ᶠ x in 𝓝 x₁, P x) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ρ > (0 : ℝ), ∃ s₀ > (0 : ℝ), ρ ≤ ε ∧ Metric.ball x₁ (2 * ρ) ⊆ W ∧
      (∀ x ∈ Metric.ball x₁ ρ, ∀ u ∈ Icc 0 s₀, M.UStrict (x.1 + u • x.2.1)) ∧
      (∀ x ∈ Metric.ball x₁ ρ, M.massNorm x₁.2.1 / 2 ≤ M.massNorm x.2.1 ∧
        M.massNorm x.2.1 ≤ 2 * M.massNorm x₁.2.1) ∧ ∀ x ∈ Metric.ball x₁ ρ, P x := by
  have hb : 0 < M.massNorm x₁.2.1 := Phco.phco_pos (hw.subset hx)
  have hc := (Comp.comp_continuous_massNorm (M := M)).continuousAt (x := x₁)
  have h1 : ∀ᶠ x : M.LState in 𝓝 x₁, x ∈ W ∧ P x ∧
      M.massNorm x.2.1 ∈ Ioo (M.massNorm x₁.2.1 / 2) (2 * M.massNorm x₁.2.1) :=
    (hw.isOpen.eventually_mem hx).and
      (hP.and (hc.eventually (Ioo_mem_nhds (by linarith) (by linarith))))
  obtain ⟨ρ₁, hρ₁, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  obtain ⟨s₀, hs₀, σ, hσ, h4⟩ := Excl.excl_free_ball (hw.subset hx).1
  have hρ : 0 < min ε (min (ρ₁ / 2) σ) := by positivity
  have h5 : min ε (min (ρ₁ / 2) σ) ≤ ρ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h6 : min ε (min (ρ₁ / 2) σ) ≤ σ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min ε (min (ρ₁ / 2) σ), hρ, s₀, hs₀, min_le_left _ _,
    fun x hx => ?_, fun x hx u hu => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact (h2 x (Metric.ball_subset_ball (by linarith) hx)).1
  · exact h4 x (Metric.ball_subset_ball h6 hx) u (by rw [abs_of_nonneg hu.1]; exact hu.2) _
      (by simpa using hσ)
  · have h7 := (h2 x (Metric.ball_subset_ball (by linarith) hx)).2.2
    exact ⟨h7.1.le, h7.2.le⟩
  · exact (h2 x (Metric.ball_subset_ball (by linarith) hx)).2.1

/-- A return with a companion on the hypersurface: near every one of its points there are arbitrarily
thin layers and an orbit that comes back to its layer after an arbitrarily long time and has a
companion on the hypersurface up to the time of the return. -/
theorem wl_return (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate)
    (hin : SemialgebraicGraphs) (hA : M.Ansatz) {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hcoll : M.CollisionBound N₀ ε₀) {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T)
    {W : Set M.LState} {φ : M.LState → ℝ} (hw : M.IsInsufficiencyWall W φ) {x₁ : M.LState}
    (hx : x₁ ∈ W) (h0 : φ x₁ = 0) {r : ℝ} (hr : 0 < r) (hrate : ∀ᶠ x in 𝓝 x₁, HasRate φ r x)
    (R₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Ioo 0 ε, ∃ y ∈ Metric.ball x₁ ε, δ / 2 < φ y ∧ φ y < δ ∧ ∃ q v, M.Through univ q v y ∧
      ∃ R > R₀, ∃ h ∈ M.utranslations, ∃ y' ∈ Metric.ball x₁ ε, y'.1 = q R + h ∧ y'.2.1 = v R ∧
        δ / 2 < φ y' ∧ φ y' < δ ∧ WallCompanion φ x₁ ε (2 * δ / r) R q := by
  by_contra hcon
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hν1 : 1 ≤ ν := by omega
  have := Retu.retu_isFinite M
  have hb : 0 < M.massNorm x₁.2.1 := Phco.phco_pos (hw.subset hx)
  obtain ⟨ρ, hρ, s₀, hs₀, hρε, hρW₂, hfree, hspeed, hrate'⟩ := wl_ball hw hx hrate hε
  have hρW : Metric.ball x₁ ρ ⊆ W := (Metric.ball_subset_ball (by linarith)).trans hρW₂
  have hφ : ContDiffOn ℝ 1 φ (Metric.ball x₁ ρ) :=
    (hw.smooth.of_le (by exact_mod_cast le_top)).mono hρW
  obtain ⟨κ, hκ, hcomp⟩ := singular_and_wall hρ hr hs₀ hφ hfree (fun x hx _ => hrate' x hx)
  obtain ⟨Δ, hΔ, ε₁, hε₁, N, ℓ₀, hℓ₀, ℓ₁, C, hC, hnear⟩ :=
    wl_near hε₀ hcoll hw hs₀ hb hρW hfree hspeed
  obtain ⟨c, hc, hlate⟩ := wl_late_layer hν hN hin hε₀ hcoll hT hw hx h0 hρ hs₀ hρW₂ hfree hspeed
    (lt_min hκ hρ) (min_le_right κ ρ)
  set b := M.massNorm x₁.2.1 with hbdef
  obtain ⟨m, hm⟩ := exists_nat_gt (max (R₀ / Δ) 0)
  have hm0' : (0 : ℝ) < m := (le_max_right _ _).trans_lt hm
  have hm0 : 0 < m := by exact_mod_cast hm0'
  have hmR : R₀ < m * Δ := (div_lt_iff₀ hΔ).1 ((le_max_left _ _).trans_lt hm)
  obtain ⟨L, hL, d₀, hd₀, hsmall⟩ := wl_slice_small hν hN hM hin hA hε₀ hcoll hT N (ℓ₁ := ℓ₁) hℓ₀ hb
    (ε := c * r / (4 * m * C)) (by positivity)
  obtain ⟨δ₀, hδ₀, hlayer⟩ := hlate (L + 2 * ℓ₁ / b) (C * (2 / r)) (by positivity)
  -- the time between the end of the companion and the singularity
  obtain ⟨ε₂, hε₂, hε₂₁, hε₂L, hε₂s⟩ : ∃ ε₂ > (0 : ℝ), ε₂ ≤ ε₁ ∧ ε₂ ≤ 1 / L ∧ ε₂ ≤ s₀ / 2 := by
    have := hε₁.1
    exact ⟨min ε₁ (min (1 / L) (s₀ / 2)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  -- the height of the layer
  obtain ⟨δ, hδ, hδε, hδκ, hδδ, hδd⟩ : ∃ δ > (0 : ℝ), δ < ε ∧ δ < κ ∧ δ < δ₀ ∧
      C * (2 * δ / r) < d₀ := by
    have h1 : 0 < min (min ε κ) (min δ₀ (d₀ * r / (2 * C))) := by positivity
    obtain ⟨δ, h2, h3⟩ := exists_between h1
    simp only [lt_min_iff] at h3
    refine ⟨δ, h2, h3.1.1, h3.1.2, h3.2.1, ?_⟩
    have h4 := (lt_div_iff₀ (by positivity)).1 h3.2.2
    rw [mul_div_assoc', div_lt_iff₀ hr]
    linarith
  obtain ⟨U, hU, hUc, hUs, hUl⟩ := hlayer δ ⟨hδ, hδδ⟩
  have hη : 0 < 2 * δ / r := by positivity
  have hηC : C * (2 * δ / r) = C * (2 / r) * δ := by ring
  set V := M.toPhase '' {x | M.massNorm x.2.1 = b ∧ x ∈ wlNear M N ℓ₀ ℓ₁ L (C * (2 * δ / r))}
    with hVdef
  have hV : MeasurableSet V := Retu.retu_measurable_slice (wl_isOpen_near _ _ _ _ _) hb
  have hVc := hsmall (C * (2 * δ / r)) ⟨by positivity, hδd⟩
  have hpres := fun t => flow_measurePreserving hν1 hN hT t
  set V' : Set M.UPhase := ⋃ k ∈ Finset.range m, T (b * (k * Δ)) ⁻¹' V with hV'def
  have hV' : MeasurableSet V' :=
    Finset.measurableSet_biUnion _ fun k _ => (hpres _).measurable hV
  -- the visits
  have hvisit : ∀ᵐ y ∂M.uliouville, y ∈ U → ∀ j > 0, (T (b * (m * Δ)))^[j] y ∈ U →
      (∀ i, 0 < i → i < j → (T (b * (m * Δ)))^[i] y ∉ U) →
      ∃ i < j, (T (b * (m * Δ)))^[i] y ∈ V' := by
    have hadd : ∀ᵐ y ∂M.uliouville, ∀ i k : ℕ, T (b * (k * Δ)) (T (i * (b * (m * Δ))) y) =
        T (i * (b * (m * Δ)) + b * (k * Δ)) y :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun k => Retu.retu_flow_add hT hν1 hN _ (by positivity)
    have hgood : ∀ᵐ y ∂M.uliouville, Tran.Good T y := hT.trajectory
    filter_upwards [hgood, Retu.retu_iterate hT hν1 hN (s := b * (m * Δ)) (by positivity), hadd]
      with y hg hit hadd
    intro hyU j hj hjU _
    obtain ⟨y, ⟨hy, hkin, hφ1, hφ2⟩, rfl⟩ := hUs hyU
    obtain ⟨y', ⟨hy', hkin', hφ1', hφ2'⟩, hjy⟩ := hUs hjU
    have hyρ := Metric.ball_subset_ball (min_le_right κ ρ) hy
    have hyκ := Metric.ball_subset_ball (min_le_left κ ρ) hy
    have hyρ' := Metric.ball_subset_ball (min_le_right κ ρ) hy'
    have hyi := hw.subset (hρW hyρ)
    have hyb : M.massNorm y.2.1 = b := Retu.retu_massNorm_eq hkin
    have hyb' : M.massNorm y'.2.1 = b := Retu.retu_massNorm_eq hkin'
    obtain ⟨q, v, hreg, hq0, hv0, hqv⟩ := Tran.exists_lifted hyi.2 hg
    rw [hyb] at hqv
    have hth : M.Through univ q v y := ⟨(regularOn_iff _ _ _).2 fun t _ => hreg t, hq0, hv0⟩
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hR0 : 0 < (j : ℝ) * (m * Δ) := by positivity
    have hRR : R₀ < (j : ℝ) * (m * Δ) := by nlinarith [mul_pos hm0' hΔ]
    rw [hit j] at hjy
    have h1 : b * ((j : ℝ) * (m * Δ)) = j * (b * (m * Δ)) := by ring
    obtain ⟨hqR, hvR⟩ := hqv ((j : ℝ) * (m * Δ))
    rw [h1, ← hjy] at hqR hvR
    have hh : -q ((j : ℝ) * (m * Δ)) + y'.1 ∈ M.utranslations := QuotientAddGroup.eq.1 hqR
    have hvR' : y'.2.1 = v ((j : ℝ) * (m * Δ)) := by
      rw [hvR]
      change _ = b • ((M.massNorm y'.2.1)⁻¹ • y'.2.1)
      rw [hyb', smul_inv_smul₀ hb.ne']
    have hφ0 : 0 < φ y := (half_pos hδ).trans hφ1
    have hηle : 2 * φ y / r ≤ 2 * δ / r := by gcongr
    rcases hcomp y hyκ hφ0 (hφ2.trans hδκ) _ hR0 q v ⟨fun u _ => hth.1 u trivial, hth.2⟩
      with h2 | h2
    · exact (hcon ⟨δ, ⟨hδ, hδε⟩, y, Metric.ball_subset_ball hρε hyρ, hφ1, hφ2, q, v, hth, _, hRR,
        _, hh, y', Metric.ball_subset_ball hρε hyρ', by abel, hvR', hφ1', hφ2',
        Retu.retu_wall_mono hρε hηle h2⟩).elim
    obtain ⟨t₀, ht₀, hsc, hwc⟩ := h2 ε₂ ⟨hε₂, by linarith⟩
    rcases hnear y hyρ q v hth _ hη t₀ ht₀.1 L hL ε₂ hε₂ hε₂₁ hε₂L hε₂s
      (Retu.retu_singular_mono hηle hsc) (Retu.retu_wall_mono le_rfl hηle hwc) with
      ⟨p, hp, hyp, f, hf, hf0, hyf, s, l, hE, hTs⟩ | ⟨a, ha, haΔ, hin⟩
    · rw [hηC] at hyp hyf
      exact absurd hTs (not_le.2 (hUl y hyρ hkin hyU p hp hyp f hf hf0 hyf s l hE))
    -- the sampling time
    set k := ⌈a / Δ⌉₊ with hk
    have hk1 : a ≤ k * Δ := (div_le_iff₀ hΔ).1 (Nat.le_ceil _)
    have hk2 : k * Δ ≤ a + Δ := by
      have h3 := (Nat.ceil_lt_add_one (div_nonneg ha hΔ.le)).le
      calc k * Δ ≤ (a / Δ + 1) * Δ := by gcongr
        _ = a + Δ := by field_simp
    have hkj : k < m * j := by
      have h3 : (k : ℝ) * Δ < (m * j : ℝ) * Δ := by linarith [ht₀.2, hε₁.1]
      exact_mod_cast lt_of_mul_lt_mul_right h3 hΔ.le
    refine ⟨k / m, Nat.div_lt_of_lt_mul hkj, mem_iUnion₂.2 ⟨k % m,
      Finset.mem_range.2 (Nat.mod_lt _ hm0), ?_⟩⟩
    rw [mem_preimage, hit (k / m), hadd (k / m) (k % m)]
    have h3 : ((k / m : ℕ) : ℝ) * (b * (m * Δ)) + b * ((k % m : ℕ) * Δ) = b * (k * Δ) := by
      have h4 : (m : ℝ) * (k / m : ℕ) + (k % m : ℕ) = k := by exact_mod_cast Nat.div_add_mod k m
      linear_combination b * Δ * h4
    rw [h3]
    obtain ⟨hqk, hvk⟩ := hqv (k * Δ)
    have hVk : v (k * Δ) ∈ M.velSpace := by
      rw [hvk]; exact M.velSpace.smul_mem _ (Subtype.prop _)
    have hnk : M.massNorm (v (k * Δ)) = b := by
      rw [Retu.retu_speed hreg (by rw [hq0]; exact hyi.1) (by positivity), hv0, hyb]
    refine ⟨(q (k * Δ), ⟨v (k * Δ), hVk⟩), ⟨hnk, hin _ ⟨hk1, hk2⟩ hVk⟩, ?_⟩
    refine Prod.ext hqk (Subtype.ext ?_)
    change (M.massNorm (v (k * Δ)))⁻¹ • v (k * Δ) = _
    rw [hnk, hvk, inv_smul_smul₀ hb.ne']
  -- counting
  have h1 := measure_le_of_visit (hpres _) hU hV' hvisit
  have h2 : M.uliouville V' ≤ m * M.uliouville V := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    rw [Finset.sum_congr rfl fun k _ => (hpres _).measure_preimage hV.nullMeasurableSet,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h3 : ENNReal.ofReal (c * δ) ≤ ENNReal.ofReal (c * δ / 2) := by
    calc _ ≤ _ := hUc
      _ ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ m * ENNReal.ofReal (c * r / (4 * m * C) * (C * (2 * δ / r))) := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
        congr 1
        field_simp
        ring
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  have h5 : 0 < c * δ := by positivity
  linarith

/-! ### The first return -/

theorem wl_no_window_end {x x' : M.LState} (hx : ¬ WlWindow x) {s : ℝ}
    {l : List (M.Contact × ℝ)} (hF : Follows x.1 x.2.1 s l)
    (hend : (x'.1, x'.2.1) = endState x.1 x.2.1 s l) : ¬ WlWindow x' := by
  rintro ⟨s', l', h1, h2⟩
  have e1 : x'.1 = (endState x.1 x.2.1 s l).1 := congrArg Prod.fst hend
  have e2 : x'.2.1 = (endState x.1 x.2.1 s l).2 := congrArg Prod.snd hend
  rw [e1, e2] at h1 h2
  exact hx (wl_window_concat l _ _ _ hF x.2.2 s' l' h1 h2)

theorem wl_no_window_translate [Nonempty ι] {x : M.LState} (hx : ¬ WlWindow x) {h : Conf ι ν}
    (hh : h ∈ M.utranslations) : ¬ WlWindow ((x.1 + h, x.2) : M.LState) := by
  have h1 := wl_no_window_move hx hh one_pos
  rwa [one_smul] at h1

/-- Some point of the hypersurface near `x₁` is carried by an arbitrarily long regular segment to a
state whose translate is a point of the hypersurface near `x₁`. -/
theorem wl_first (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate)
    (hin : SemialgebraicGraphs) (hA : M.Ansatz) {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hcoll : M.CollisionBound N₀ ε₀) {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T)
    {W : Set M.LState} {φ : M.LState → ℝ} (hw : M.IsInsufficiencyWall W φ) {x₁ : M.LState}
    (hx : x₁ ∈ W) (h0 : φ x₁ = 0) {s₀ ρ : ℝ} (hs₀ : 0 < s₀) (hρ : 0 < ρ)
    (hρW : Metric.ball x₁ ρ ⊆ W)
    (hF : ∀ y ∈ Metric.ball x₁ ρ, ∀ u : ℝ, |u| ≤ s₀ → ∀ p : Conf ι ν,
      ‖p - (y.1 + u • y.2.1)‖ < ρ → M.UStrict p) {C : ℝ} (hC : 0 < C)
    (hCx : ∀ x : Conf ι ν, ‖x‖ ≤ C * M.massNorm x) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hrate : ∀ᶠ x in 𝓝 x₁, HasRate φ r₁ x) (R₀ : ℝ) :
    ∃ x ∈ Metric.ball x₁ (ρ / 2), φ x = 0 ∧ ∃ (s : ℝ) (l : List (M.Contact × ℝ)),
      Follows x.1 x.2.1 s l ∧ s₀ < totalTime s l ∧ R₀ < totalTime s l ∧ ∃ x₂ : M.LState,
        (x₂.1, x₂.2.1) = endState x.1 x.2.1 s l ∧ ∃ h ∈ M.utranslations,
          ((x₂.1 + h, x₂.2) : M.LState) ∈ Metric.ball x₁ ρ ∧
            φ ((x₂.1 + h, x₂.2) : M.LState) = 0 := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hK₀ : 0 < 2 * C * (1 + 2 / s₀) := by positivity
  obtain ⟨ε, hε, hε1, hε2⟩ := Excl.excl_small hK₀ hr₁ (half_pos hρ) (half_pos hρ)
  obtain ⟨δ, hδ, y, -, -, -, q, v, hq, R, hR, h, hh, y', hy', hy1, hy2, -, -, x, hxb, hx0, q', v', hq',
    hd'⟩ := wl_return hν hN hM hin hA hε₀ hcoll hT hw hx h0 hr₁ hrate (max s₀ R₀) hε
  have hRs : s₀ < R := (le_max_left _ _).trans_lt hR
  have hRr : R₀ < R := (le_max_right _ _).trans_lt hR
  have hR0 : 0 < R := hs₀.trans hRs
  have hδ0 : 0 < δ := hδ.1
  have hxρ : x ∈ Metric.ball x₁ (ρ / 2) := Metric.ball_subset_ball hε1 hxb
  have hyρ : y' ∈ Metric.ball x₁ (ρ / 2) := Metric.ball_subset_ball hε1 hy'
  have hhalf : Metric.ball x₁ (ρ / 2) ⊆ Metric.ball x₁ ρ := Metric.ball_subset_ball (by linarith)
  have hxW : x ∈ W := hρW (hhalf hxρ)
  have hsum : C * (2 * δ / r₁) + 2 * (C * (2 * δ / r₁)) / s₀ < ρ / 2 := by
    refine lt_of_eq_of_lt ?_ (lt_of_le_of_lt ?_ hε2) (b := 2 * C * (1 + 2 / s₀) * δ / r₁)
    · field_simp
    · have := hδ.2.le
      gcongr
  have hη0 : 0 ≤ C * (2 * δ / r₁) := by positivity
  have hη1 : 0 ≤ 2 * (C * (2 * δ / r₁)) / s₀ := by positivity
  obtain ⟨hst, hd1, hd2⟩ := Excl.excl_state_near hs₀ hF
    (fun t _ => (regularOn_iff _ _ _).1 hq.1 t (mem_univ t))
    (fun t ht => (regularOn_iff _ _ _).1 hq'.1 t ⟨by linarith [ht.1], ht.2⟩) hh (hhalf hyρ) hy1 hy2
    (η := C * (2 * δ / r₁)) (by linarith)
    (fun t ht => (hCx _).trans
      (mul_le_mul_of_nonneg_left (hd' t ⟨by linarith [ht.1], ht.2⟩) hC.le))
  obtain ⟨s, l, hFol, hTot, hEnd⟩ := Excl.excl_word (hw.subset hxW).1 hR0 hq' hst
  have hmem : v' R ∈ M.velSpace := by
    have h1 := Excl.excl_endState_mem hFol x.2.2
    rwa [hEnd] at h1
  have hret : ((q' R + h, ⟨v' R, hmem⟩) : M.LState) ∈ Metric.ball x₁ ρ := by
    have h1 : dist ((q' R + h, ⟨v' R, hmem⟩) : M.LState) y' ≤ _ :=
      Excl.excl_dist hd1 hd2 hη0 hη1
    have h2 := Metric.mem_ball.1 hyρ
    rw [Metric.mem_ball]
    exact (dist_triangle _ y' _).trans_lt (by linarith)
  refine ⟨x, hxρ, hx0, s, l, hFol, by rw [hTot]; exact hRs, by rw [hTot]; exact hRr,
    (q' R, ⟨v' R, hmem⟩), hEnd.symm, h, hh, hret, (wl_zero_iff hw (hρW hret)).2 ?_⟩
  exact wl_no_window_translate (x := (q' R, ⟨v' R, hmem⟩))
    (wl_no_window_end ((wl_zero_iff hw hxW).1 hx0) hFol hEnd.symm) hh

/-! ### The image of the hypersurface at the return -/

/-- After a long time the function of the hypersurface, composed with the inverse of the flow, is much
steeper than the function itself: the image of the hypersurface lies in the hypersurface, so that
the two derivatives are proportional, and the transported conormal has grown. -/
theorem wl_compare [Nonempty ι] {W : Set M.LState} {φ : M.LState → ℝ}
    (hw : M.IsInsufficiencyWall W φ) {n : M.LState → Conf ι ν × Conf ι ν}
    (hn : ∀ x ∈ W, φ x = 0 →
      (n x).1 ∈ M.velSpace ∧ (n x).2 ∈ M.velSpace ∧ M.massInner (n x).1 (n x).2 < 0 ∧
      M.massInner (n x).1 x.2.1 = 0 ∧ M.massInner (n x).2 x.2.1 = 0 ∧
      ∀ ξ : M.LState, fderiv ℝ φ x ξ = M.massInner (n x).1 ξ.1 + M.massInner (n x).2 ξ.2.1)
    {x : M.LState} (hxW : x ∈ W) (h0 : φ x = 0) {s : ℝ} {l : List (M.Contact × ℝ)}
    (hFol : Follows x.1 x.2.1 s l) {x₂ : M.LState}
    (hend : (x₂.1, x₂.2.1) = endState x.1 x.2.1 s l) {h : Conf ι ν} (hh : h ∈ M.utranslations)
    (hret : ((x₂.1 + h, x₂.2) : M.LState) ∈ W) (h0₂ : φ ((x₂.1 + h, x₂.2) : M.LState) = 0)
    {q₀ N₁ Λ : ℝ} (hq₀ : 0 < q₀) (hq : M.massInner (n x).1 (n x).2 ≤ -q₀) (hN₁ : 0 < N₁)
    (hN : M.massInner (n (x₂.1 + h, x₂.2)).1 (n (x₂.1 + h, x₂.2)).1 +
      M.massInner (n (x₂.1 + h, x₂.2)).2 (n (x₂.1 + h, x₂.2)).2 ≤ N₁) (hΛ : 0 < Λ)
    (hlong : (4 * Λ) ^ 2 * N₁ ≤ 2 * totalTime s l * q₀) :
    ∀ O ∈ 𝓝 x, ∀ᶠ y : M.LState in 𝓝 x₂, ∃ x' ∈ O,
      Λ * |φ ((y.1 + h, y.2) : M.LState)| ≤ |φ x'| ∧ ∃ (s' : ℝ) (l' : List (M.Contact × ℝ)),
        Follows x'.1 x'.2.1 s' l' ∧ totalTime s' l' = totalTime s l ∧
          endState x'.1 x'.2.1 s' l' = (y.1, y.2.1) := by
  intro O hO
  obtain ⟨e, U, he, hxU, hUW⟩ :=
    Letr.letr_exists_chart (hw.subset hxW) hFol (hw.isOpen.mem_nhds hxW)
  have hUs := he.2.2.1
  have hl : ∀ x ∈ U, e.symm (e x) = x := fun x h => e.left_inv (hUs h)
  have hUo : IsOpen (e '' U) := he.letr_isOpen_image
  have hT := hFol.totalTime_pos
  obtain rfl : e x = x₂ := he.letr_eq hxU hFol rfl hend
  obtain ⟨s', l', g2, g3, b1, b2, ⟨f, b3, b4⟩, -⟩ := he.2.2.2 x hxU
  obtain ⟨rfl, rfl⟩ := Follows.stab_unique l' _ _ s' s l g2 hFol g3
  have hadd : ∀ y : M.LState, y + ((h, 0) : M.LState) = (y.1 + h, y.2) := fun y =>
    Prod.ext rfl (add_zero _)
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hn x hxW h0
  obtain ⟨d1, d2, d3, -, -, d6⟩ := hn _ hret h0₂
  have hn0 : n x ≠ 0 := by
    intro h1
    rw [h1, Prod.fst_zero, mInner_zero_left] at c3
    exact lt_irrefl _ c3
  obtain ⟨m, m1, m2, m3, m4, m5, m6⟩ := Letr.letr_exists_conormal hFol hn0 c1 c2 c4 c5
  -- the two functions near the end of the segment
  obtain ⟨φ₂, hφ₂def⟩ : ∃ φ₂ : M.LState → ℝ, φ₂ = fun y => φ (e.symm y) := ⟨_, rfl⟩
  obtain ⟨φh, hφhdef⟩ : ∃ φh : M.LState → ℝ, φh = fun y => φ (y + ((h, 0) : M.LState)) := ⟨_, rfl⟩
  have hφx : ContDiffAt ℝ 1 φ x :=
    (hw.smooth.contDiffAt (hw.isOpen.mem_nhds hxW)).of_le (by exact_mod_cast le_top)
  have k0 : HasFDerivAt e (f : M.LState →L[ℝ] M.LState) (e.symm (e x)) := by rwa [hl x hxU]
  have hφ₂ : ContDiffAt ℝ 1 φ₂ (e x) := by
    have k1 : ContDiffAt ℝ 1 e (e.symm (e x)) := by rw [hl x hxU]; exact b2.of_le (by simp)
    have k2 : ContDiffAt ℝ 1 e.symm (e x) := e.contDiffAt_symm (e.map_source (hUs hxU)) k0 k1
    rw [hφ₂def]
    exact ContDiffAt.comp (g := φ) (e x) (by rw [hl x hxU]; exact hφx) k2
  have h0₂' : φ₂ (e x) = 0 := by rw [hφ₂def]; simp only [hl x hxU, h0]
  have hd₂ : ∀ ξ : M.LState, fderiv ℝ φ₂ (e x) ξ =
      M.massInner m.1 ξ.1 + M.massInner m.2 ξ.2.1 := by
    intro ξ
    have hd : DifferentiableAt ℝ φ (e.symm (e x)) := by
      rw [hl x hxU]; exact hφx.differentiableAt one_ne_zero
    have k1 : HasFDerivAt e.symm (f.symm : M.LState →L[ℝ] M.LState) (e x) :=
      e.hasFDerivAt_symm (e.map_source (hUs hxU)) k0
    have k2 := (hd.hasFDerivAt.comp (e x) k1).fderiv
    rw [hφ₂def]
    change fderiv ℝ (φ ∘ e.symm) (e x) ξ = _
    rw [k2, hl x hxU]
    change fderiv ℝ φ x (f.symm ξ) = _
    rw [c6]
    have k3 := m6 ((f.symm ξ).1, (f.symm ξ).2.1)
    rw [← b4, f.apply_symm_apply] at k3
    exact k3.symm
  have hret' : e x + ((h, 0) : M.LState) ∈ W := by rw [hadd]; exact hret
  have hφr : ContDiffAt ℝ 1 φ (e x + ((h, 0) : M.LState)) :=
    (hw.smooth.contDiffAt (hw.isOpen.mem_nhds hret')).of_le (by exact_mod_cast le_top)
  have hφh : ContDiffAt ℝ 1 φh (e x) := by
    rw [hφhdef]
    exact ContDiffAt.comp (g := φ) (e x) hφr (contDiffAt_id.add contDiffAt_const)
  have hdh : ∀ ξ : M.LState, fderiv ℝ φh (e x) ξ =
      M.massInner (n ((e x).1 + h, (e x).2)).1 ξ.1 +
        M.massInner (n ((e x).1 + h, (e x).2)).2 ξ.2.1 := by
    intro ξ
    rw [hφhdef, fderiv_comp_add_right, hadd]
    exact d6 ξ
  -- the image of the hypersurface lies in the hypersurface
  have hcont : Continuous fun y : M.LState => y + ((h, 0) : M.LState) := by fun_prop
  have hz : ∀ᶠ y in 𝓝 (e x), φ₂ y = 0 → φh y = 0 := by
    filter_upwards [hUo.mem_nhds ⟨x, hxU, rfl⟩,
      hcont.continuousAt.eventually (hw.isOpen.mem_nhds hret')] with y hyU hyW hy0
    obtain ⟨x', hx'U, rfl⟩ := hyU
    rw [hφ₂def] at hy0
    simp only [hl x' hx'U] at hy0
    obtain ⟨s', l', g2', -, b1', -⟩ := he.2.2.2 x' hx'U
    rw [hφhdef]
    refine (wl_zero_iff hw hyW).2 ?_
    rw [hadd]
    exact wl_no_window_translate
      (wl_no_window_end ((wl_zero_iff hw (hUW hx'U)).1 hy0) g2' b1') hh
  -- the growth of the conormal
  set G := M.massInner m.1 m.1 + M.massInner m.2 m.2 with hG
  have hGl : 2 * totalTime s' l' * q₀ ≤ G := by
    have h1 := Letr.letr_conormal_growth hFol ⟨c1, c2⟩ ⟨m2, m3⟩ (fun ξ _ _ => m6 ξ)
    have h2 := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2 * totalTime s' l')
    have h3 := mInner_self_nonneg (M := M) (n x).2
    have h4 := mInner_self_nonneg (M := M) m.1
    linarith
  have hG0 : 0 < G := lt_of_lt_of_le (by positivity) hGl
  set ζ : M.LState := (m.1, ⟨m.2, m3⟩) with hζ
  have hζ₂ : fderiv ℝ φ₂ (e x) ζ = G := hd₂ ζ
  have hne : fderiv ℝ φ₂ (e x) ≠ 0 := by
    intro h1
    rw [h1] at hζ₂
    exact hG0.ne hζ₂
  obtain ⟨c, hc⟩ := fderiv_proportional hφ₂ h0₂' hne hφh hz
  have hcG : c ^ 2 * G ≤ N₁ := by
    refine le_trans (le_of_eq ?_) hN
    set k := n ((e x).1 + h, (e x).2) with hk
    have h1 := hdh ζ
    have h2 := hdh (k.1, ⟨k.2, d2⟩)
    rw [hc] at h1 h2
    change c * fderiv ℝ φ₂ (e x) ζ = _ at h1
    change c * fderiv ℝ φ₂ (e x) (k.1, ⟨k.2, d2⟩) = _ at h2
    rw [hζ₂] at h1
    rw [hd₂] at h2
    simp only [hζ] at h1 h2
    rw [mInner_comm k.1 m.1, mInner_comm k.2 m.2] at h1
    rw [← h2, ← h1]
    ring
  have hcΛ : 4 * Λ * |c| ≤ 1 := by
    have h1 : (4 * Λ * |c|) ^ 2 * N₁ ≤ 1 * N₁ := by
      have h2 : (4 * Λ * |c|) ^ 2 * N₁ = c ^ 2 * ((4 * Λ) ^ 2 * N₁) := by
        rw [mul_pow, sq_abs]; ring
      rw [h2, one_mul]
      exact (mul_le_mul_of_nonneg_left (hlong.trans hGl) (sq_nonneg c)).trans hcG
    have h2 := le_of_mul_le_mul_right h1 hN₁
    exact (sq_le_one_iff₀ (by positivity)).1 h2
  -- from a nearby state one reaches the image of the hypersurface along a line
  set e₁ : M.LState := G⁻¹ • ζ with he₁
  have he₁' : fderiv ℝ φ₂ (e x) e₁ = 1 := by
    rw [he₁, map_smul, hζ₂, smul_eq_mul, inv_mul_cancel₀ hG0.ne']
  have he₁h : fderiv ℝ φh (e x) e₁ = c := by
    rw [hc]
    change c * fderiv ℝ φ₂ (e x) e₁ = c
    rw [he₁', mul_one]
  have hline := sing_zero_on_line hφ₂ h0₂' he₁'
  have hst := hφh.hasStrictFDerivAt_fderiv one_ne_zero
  have hε' : 0 < 1 / (4 * Λ * (‖e₁‖ + 1)) := by positivity
  have h1 : ∀ᶠ p : M.LState × M.LState in 𝓝 (e x, e x),
      ‖φh p.1 - φh p.2 - fderiv ℝ φh (e x) (p.1 - p.2)‖ ≤
        1 / (4 * Λ * (‖e₁‖ + 1)) * ‖p.1 - p.2‖ := hst.isLittleO.def hε'
  have h2 : ∀ᶠ p : M.LState × ℝ in 𝓝 (e x, (0 : ℝ)),
      ‖φh p.1 - φh (p.1 + p.2 • e₁) - fderiv ℝ φh (e x) (p.1 - (p.1 + p.2 • e₁))‖ ≤
        1 / (4 * Λ * (‖e₁‖ + 1)) * ‖p.1 - (p.1 + p.2 • e₁)‖ ∧
      (φ₂ (p.1 + p.2 • e₁) = 0 → φh (p.1 + p.2 • e₁) = 0) := by
    have hc1 : Continuous fun p : M.LState × ℝ => (p.1, p.1 + p.2 • e₁) := by fun_prop
    have hc2 : Continuous fun p : M.LState × ℝ => p.1 + p.2 • e₁ := by fun_prop
    exact ((hc1.tendsto' (e x, (0 : ℝ)) (e x, e x) (by simp)).eventually h1).and
      ((hc2.tendsto' (e x, (0 : ℝ)) (e x) (by simp)).eventually hz)
  obtain ⟨κ, hκ, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  have h4 : ∀ᶠ z in 𝓝 (e x), 2 * |φ₂ z| < κ := by
    have hc1 : ContinuousAt (fun z => 2 * |φ₂ z|) (e x) :=
      continuousAt_const.mul hφ₂.continuousAt.abs
    exact hc1.eventually_lt_const (by simp only [h0₂', abs_zero, mul_zero]; exact hκ)
  have h5 : ∀ᶠ y in 𝓝 (e x), e.symm y ∈ O := e.tendsto_symm (hUs hxU) hO
  filter_upwards [hline, h4, h5, Metric.ball_mem_nhds (e x) hκ, hUo.mem_nhds ⟨x, hxU, rfl⟩]
    with z hz1 hz2 hz3 hz4 hz5
  refine ⟨e.symm z, hz3, ?_, ?_⟩
  · obtain ⟨σ, hσ, hσ0⟩ := hz1
    obtain ⟨h6, h7⟩ := h3 (z, σ) (by
      rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt hz4 ?_
      rw [Real.dist_eq, sub_zero]
      exact hσ.trans_lt hz2)
    have h8 := h7 hσ0
    simp only at h6 h8
    have h9 : z - (z + σ • e₁) = -(σ • e₁) := by abel
    rw [h8, h9, sub_zero, map_neg, map_smul, he₁h, norm_neg, norm_smul σ e₁, sub_neg_eq_add,
      Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at h6
    have h10 : 1 / (4 * Λ * (‖e₁‖ + 1)) * (|σ| * ‖e₁‖) ≤ |σ| / (4 * Λ) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ |σ| * (4 * Λ) := by positivity
      nlinarith [norm_nonneg e₁]
    have h11 : |σ * c| ≤ |σ| / (4 * Λ) := by
      rw [abs_mul, le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hcΛ (abs_nonneg σ)
      linarith
    have h12 : |φh z| ≤ |σ| / (4 * Λ) + |σ| / (4 * Λ) := by
      have h13 := abs_sub_abs_le_abs_sub (φh z) (-(σ * c))
      rw [sub_neg_eq_add, abs_neg] at h13
      linarith
    have h13 : Λ * |φh z| ≤ |φ₂ z| := by
      calc Λ * |φh z| ≤ Λ * (|σ| / (4 * Λ) + |σ| / (4 * Λ)) := by gcongr
        _ = |σ| / 2 := by field_simp; ring
        _ ≤ |φ₂ z| := by linarith
    rw [hφhdef, hφ₂def] at h13
    simp only [hadd] at h13
    exact h13
  · obtain ⟨x', hx'U, rfl⟩ := hz5
    rw [hl x' hx'U]
    obtain ⟨s'', l'', g2', g3', b1', -⟩ := he.2.2.2 x' hx'U
    exact ⟨s'', l'', g2', g3', b1'.symm⟩

/-! ### The second return -/

/-- The function of the hypersurface, composed with the inverse of the flow, cannot be too steep at a
return of the hypersurface. -/
theorem wl_second (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate)
    (hin : SemialgebraicGraphs) (hA : M.Ansatz) {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hcoll : M.CollisionBound N₀ ε₀) {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T)
    {W : Set M.LState} {φ : M.LState → ℝ} (hw : M.IsInsufficiencyWall W φ) {x₁ : M.LState}
    {s₀ ρ : ℝ} (hs₀ : 0 < s₀) (hρ : 0 < ρ) (hρW : Metric.ball x₁ ρ ⊆ W)
    (hF : ∀ y ∈ Metric.ball x₁ ρ, ∀ u : ℝ, |u| ≤ s₀ → ∀ p : Conf ι ν,
      ‖p - (y.1 + u • y.2.1)‖ < ρ → M.UStrict p) {C : ℝ} (hC : 0 < C)
    (hCx : ∀ x : Conf ι ν, ‖x‖ ≤ C * M.massNorm x) {K : ℝ≥0}
    (hK : LipschitzOnWith K φ (Metric.ball x₁ ρ)) {x : M.LState}
    (hx : x ∈ Metric.ball x₁ (ρ / 2)) {R : ℝ} (hR : s₀ ≤ R) {x₂ : M.LState} {h : Conf ι ν}
    (hh : h ∈ M.utranslations) (hret : ((x₂.1 + h, x₂.2) : M.LState) ∈ W)
    (h0₂ : φ ((x₂.1 + h, x₂.2) : M.LState) = 0) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hrate : ∀ᶠ y in 𝓝 ((x₂.1 + h, x₂.2) : M.LState), HasRate φ r₁ y) {Λ : ℝ} (hΛ : 0 < Λ)
    (hKΛ : 2 * (K * (2 * C * (1 + 2 / s₀))) < Λ * r₁)
    (hO : ∀ O ∈ 𝓝 x, ∀ᶠ y : M.LState in 𝓝 x₂, ∃ x' ∈ O,
      Λ * |φ ((y.1 + h, y.2) : M.LState)| ≤ |φ x'| ∧ ∃ (s' : ℝ) (l' : List (M.Contact × ℝ)),
        Follows x'.1 x'.2.1 s' l' ∧ totalTime s' l' = R ∧
          endState x'.1 x'.2.1 s' l' = (y.1, y.2.1)) : False := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hR0 : 0 < R := hs₀.trans_le hR
  obtain ⟨κ, hκ, hκ1⟩ := Metric.eventually_nhds_iff_ball.1
    (hO (Metric.ball x₁ (ρ / 2)) (Metric.isOpen_ball.mem_nhds hx))
  obtain ⟨κ', hκ', hκ2⟩ := Metric.isOpen_iff.1 hw.isOpen _ hret
  have hK₀ : 0 < 2 * C * (1 + 2 / s₀) := by positivity
  obtain ⟨ε, hε, hε1, hε2⟩ := Excl.excl_small hK₀ hr₁ (half_pos hρ) (lt_min hκ hκ')
  obtain ⟨δ, hδ, y₂, -, -, -, q, v, hq, R₂, hR₂, h', hh', y', hy', hy1, hy2, hlow, -, x₃, hx₃, h0₃, q',
    v', hq', hd'⟩ := wl_return hν hN hM hin hA hε₀ hcoll hT hw hret h0₂ hr₁ hrate (R + s₀) hε
  have hyκ : ((y'.1 + -h, y'.2) : M.LState) ∈ Metric.ball x₂ κ := by
    have h1 := (Metric.mem_ball.1 hy').trans_le (hε1.trans (min_le_left _ _))
    rw [Prod.dist_eq] at h1
    obtain ⟨h2, h3⟩ := max_lt_iff.1 h1
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt ?_ h3
    have h4 : dist (y'.1 + -h) x₂.1 = dist y'.1 (x₂.1 + h) := by
      rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
    exact h4.trans_lt h2
  obtain ⟨y₄, hy₄, hφ, s, l, hFol, hTot, hEnd⟩ := hκ1 _ hyκ
  simp only [neg_add_cancel_right] at hφ hEnd
  have hδ0 : 0 < δ := hδ.1
  have hhalf : Metric.ball x₁ (ρ / 2) ⊆ Metric.ball x₁ ρ := Metric.ball_subset_ball (by linarith)
  have hy₄W : y₄ ∈ W := hρW (hhalf hy₄)
  have hx₃W : x₃ ∈ W := hκ2 (Metric.ball_subset_ball (hε1.trans (min_le_right _ _)) hx₃)
  have hhk : h' + -h ∈ M.utranslations := add_mem hh' (neg_mem hh)
  obtain ⟨a, ha⟩ : ∃ a, a = R₂ - R := ⟨_, rfl⟩
  have has : s₀ < a := by linarith
  have haR : a ≤ R₂ := by linarith
  -- the state `y₄` lies on the translated orbit, at the time `a`
  obtain ⟨p, w, hreg, hp0, hw0, hpe⟩ := exists_trajectory_of_follows (hw.subset hy₄W).1 hFol
  rw [hTot] at hreg hpe
  rw [hEnd] at hpe
  have hqa : q a + (h' + -h) = y₄.1 ∧ v a = y₄.2.1 := by
    have h1 := Excl.excl_agree isPreconnected_Icc (I := Icc 0 R)
      (q := fun u => q (1 * u + a) + (h' + -h)) (v := fun u => (1 : ℝ) • v (1 * u + a)) (q' := p)
      (v' := w)
      (fun t _ => Letr.letr_regularAt_translation hhk (Letr.letr_regularAt_affine one_pos
        ((regularOn_iff _ _ _).1 hq.1 _ (mem_univ _))))
      ((regularOn_iff _ _ _).1 hreg) (right_mem_Icc.2 hR0.le) (left_mem_Icc.2 hR0.le)
      (by
        have h2 : 1 * R + a = R₂ := by rw [ha]; ring
        simp only [h2]
        rw [← add_assoc, ← hy1]
        exact (congrArg Prod.fst hpe).symm)
      (by
        have h2 : 1 * R + a = R₂ := by rw [ha]; ring
        simp only [h2, one_smul]
        rw [← hy2]
        exact (congrArg Prod.snd hpe).symm)
    simpa [hp0, hw0] using h1
  have hsum : C * (2 * δ / r₁) + 2 * (C * (2 * δ / r₁)) / s₀ = 2 * C * (1 + 2 / s₀) * δ / r₁ := by
    field_simp
  have hsum' : 2 * C * (1 + 2 / s₀) * δ / r₁ < ρ / 2 := by
    refine lt_of_le_of_lt ?_ hε2
    have := hδ.2.le
    gcongr
  have hη0 : 0 ≤ C * (2 * δ / r₁) := by positivity
  have hη1 : 0 ≤ 2 * (C * (2 * δ / r₁)) / s₀ := by positivity
  obtain ⟨hst, hd1, hd2⟩ := Excl.excl_state_near hs₀ hF (a := a)
    (fun t _ => (regularOn_iff _ _ _).1 hq.1 t (mem_univ t))
    (fun t ht => (regularOn_iff _ _ _).1 hq'.1 t ⟨by linarith [ht.1], by linarith [ht.2]⟩) hhk
    (hhalf hy₄) hqa.1.symm hqa.2.symm (η := C * (2 * δ / r₁)) (by linarith)
    (fun t ht => (hCx _).trans
      (mul_le_mul_of_nonneg_left (hd' t ⟨by linarith [ht.1], by linarith [ht.2]⟩) hC.le))
  -- the companion has no sufficient word, and this is carried to the time `a`
  obtain ⟨s', l', hFol', hTot', hEnd'⟩ := Excl.excl_word (hw.subset hx₃W).1 (hs₀.trans has)
    ⟨fun t ht => hq'.1 t ⟨ht.1, ht.2.trans haR⟩, hq'.2⟩ hst
  have hmem : v' a ∈ M.velSpace := by
    have h1 := Excl.excl_endState_mem hFol' x₃.2.2
    rwa [hEnd'] at h1
  obtain ⟨x₅, hx₅⟩ : ∃ x₅ : M.LState, x₅ = (q' a + (h' + -h), ⟨v' a, hmem⟩) := ⟨_, rfl⟩
  have hdist : dist x₅ y₄ ≤ 2 * C * (1 + 2 / s₀) * δ / r₁ := by
    rw [← hsum]
    exact Excl.excl_dist (by rw [hx₅]; exact hd1) (by rw [hx₅]; exact hd2) hη0 hη1
  have hx₅b : x₅ ∈ Metric.ball x₁ ρ := by
    have h2 := Metric.mem_ball.1 hy₄
    rw [Metric.mem_ball]
    exact (dist_triangle _ y₄ _).trans_lt (by linarith)
  have h05 : φ x₅ = 0 := by
    refine (wl_zero_iff hw (hρW hx₅b)).2 ?_
    rw [hx₅]
    exact wl_no_window_translate (x := (q' a, ⟨v' a, hmem⟩))
      (wl_no_window_end ((wl_zero_iff hw hx₃W).1 h0₃) hFol' hEnd'.symm) hhk
  -- the function changes too much
  have h1 := hK.dist_le_mul y₄ (hhalf hy₄) x₅ hx₅b
  rw [h05, dist_zero_right, dist_comm, Real.norm_eq_abs] at h1
  have h2 : Λ * (δ / 2) < K * (2 * C * (1 + 2 / s₀) * δ / r₁) :=
    calc Λ * (δ / 2) < Λ * φ y' := by gcongr
      _ ≤ Λ * |φ y'| := by gcongr; exact le_abs_self _
      _ ≤ |φ y₄| := hφ
      _ ≤ _ := h1.trans (mul_le_mul_of_nonneg_left hdist K.2)
  have h3 : K * (2 * C * (1 + 2 / s₀) * δ / r₁) = K * (2 * C * (1 + 2 / s₀)) * δ / r₁ := by ring
  rw [h3, lt_div_iff₀ hr₁] at h2
  nlinarith [mul_lt_mul_of_pos_right hKΛ hδ0]

/-- The remark after Theorem 7.3: no hypersurface with a negative quadratic form is, in its domain, exactly
the set of the states without a sufficient window in the future. -/
theorem insufficiency_wall_exclusion (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate)
    (hin : SemialgebraicGraphs) (hA : M.Ansatz) {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hcoll : M.CollisionBound N₀ ε₀) {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) :
    ¬ ∃ (W : Set M.LState) (φ : M.LState → ℝ), M.IsInsufficiencyWall W φ := by
  rintro ⟨W, φ, hw⟩
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨x₁, hx, h0⟩ := hw.nonempty
  obtain ⟨n, hnc, hn⟩ := wl_conormal hw
  obtain ⟨q₀, hq₀, N₁, hN₁, hbd⟩ := wl_conormal_bounds hw hnc (fun x hx h0 => (hn x hx h0).2.2.1) hx h0
  obtain ⟨C, hC, hCx⟩ := Excl.excl_norm M
  obtain ⟨s₀, hs₀, η₀, hη₀, hF⟩ := Excl.excl_free_ball (hw.subset hx).1
  have hC1 : ContDiffAt ℝ 1 φ x₁ :=
    (hw.smooth.contDiffAt (hw.isOpen.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  obtain ⟨K, t, ht, hK⟩ := hC1.exists_lipschitzOnWith
  -- the rate near `x₁`
  obtain ⟨c1, c2, c3, -, -, c6⟩ := hn x₁ hx h0
  have hw0 : (n x₁).2 ≠ 0 := by
    intro h
    rw [h, mInner_zero_right] at c3
    exact lt_irrefl _ c3
  have hwn := Comp.comp_massNorm_pos (M := M) hw0
  obtain ⟨r₁, hr₁, hr₁'⟩ : ∃ r₁ > 0,
      r₁ * M.massNorm (n x₁).2 < -M.massInner (n x₁).1 (n x₁).2 := by
    have hneg := neg_pos.2 c3
    refine ⟨-M.massInner (n x₁).1 (n x₁).2 / (2 * M.massNorm (n x₁).2), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hneg hwn]
  have hrate := eventually_hasRate (hw.subset hx) hC1 c1 c2 hw0 c6 hr₁ hr₁'
  -- the ball
  obtain ⟨ρ₁, hρ₁, hρt⟩ := Metric.mem_nhds_iff.1
    (inter_mem (inter_mem ht (hw.isOpen.mem_nhds hx)) (inter_mem hbd hrate))
  have hρ : 0 < min ρ₁ η₀ := lt_min hρ₁ hη₀
  have hsub := (Metric.ball_subset_ball (x := x₁) (min_le_left ρ₁ η₀)).trans hρt
  have hρW : Metric.ball x₁ (min ρ₁ η₀) ⊆ W := fun y hy => (hsub hy).1.2
  have hF' : ∀ y ∈ Metric.ball x₁ (min ρ₁ η₀), ∀ u : ℝ, |u| ≤ s₀ → ∀ p : Conf ι ν,
      ‖p - (y.1 + u • y.2.1)‖ < min ρ₁ η₀ → M.UStrict p := fun y hy u hu p hp =>
    hF y (Metric.ball_subset_ball (min_le_right _ _) hy) u hu p (hp.trans_le (min_le_right _ _))
  obtain ⟨Λ, hΛ, hKΛ⟩ : ∃ Λ > (0 : ℝ), 2 * (K * (2 * C * (1 + 2 / s₀))) < Λ * r₁ := by
    refine ⟨2 * (K * (2 * C * (1 + 2 / s₀))) / r₁ + 1, by positivity, ?_⟩
    rw [add_mul, div_mul_cancel₀ _ hr₁.ne']
    linarith
  obtain ⟨x, hxb, hx0, s, l, hFol, hTs, hTR, x₂, hend, h, hh, hret, h0₂⟩ :=
    wl_first hν hN hM hin hA hε₀ hcoll hT hw hx h0 hs₀ hρ hρW hF' hC hCx hr₁ hrate
      ((4 * Λ) ^ 2 * N₁ / (2 * q₀))
  have hxb' := Metric.ball_subset_ball (half_le_self hρ.le) hxb
  rw [div_lt_iff₀ (by positivity)] at hTR
  have hO := wl_compare hw hn (hρW hxb') hx0 hFol hend hh (hρW hret) h0₂ hq₀ (hsub hxb').2.1.1 hN₁
    (hsub hret).2.1.2 hΛ (by linarith)
  exact wl_second hν hN hM hin hA hε₀ hcoll hT hw hs₀ hρ hρW hF' hC hCx
    (hK.mono fun y hy => (hsub hy).1.1) hxb hTs.le hh (hρW hret) h0₂ hr₁
    (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hret) fun y hy => (hsub hy).2.2) hΛ hKΛ hO

end Wl74

alias insufficiency_wall_exclusion := Wl74.insufficiency_wall_exclusion

end Model

end HardBallsBox
