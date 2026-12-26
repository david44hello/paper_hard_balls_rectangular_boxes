-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.ReductionDefs
public import HardBallsBox.Proofs.RankFamily
public import HardBallsBox.Proofs.FlowMeasure
public import HardBallsBox.Proofs.FlowExists
public import HardBallsBox.Proofs.WallReturn
public import HardBallsBox.Proofs.OutgoingSufficient
public import HardBallsBox.Proofs.AvoidingVolume
public import HardBallsBox.Proofs.AvoidingNull
public import HardBallsBox.Proofs.AnalyticNull
public import HardBallsBox.Proofs.WallTube
public import Mathlib.Dynamics.Ergodic.Conservative

/-!
# Almost every orbit is sufficient in the future and in the past

Outside the slim sets every orbit is rich in one direction of time, and the rich orbits without a
sufficient segment lie in countably many zero sets of analytic functions. So almost every orbit has
a sufficient window. The states with a sufficient window of bounded length form an open set of the
phase space, and by Poincaré recurrence almost every orbit that meets such a set comes back to it at
arbitrarily late and at arbitrarily early times. A common drift and a change of the speed do not
change the contacts, so the result holds for states with an arbitrary total momentum.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

namespace Asuf

/-! ### Windows of bounded length -/

variable (M) in
/-- The position is in the interior, and the state follows a word of total time below `L` whose neutral
space is the line of the velocity. -/
@[expose] def AsufWin (L : ℝ) (q V : Conf ι ν) : Prop :=
  M.UStrict q ∧ ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows q V s l ∧ totalTime s l < L ∧
    Word.neutral (wordOf q V s l) V = Submodule.span ℝ {V}

theorem AsufWin.mono {L L' : ℝ} (h : L ≤ L') {q V : Conf ι ν} (hw : AsufWin M L q V) :
    AsufWin M L' q V := by
  obtain ⟨h0, s, l, h1, h2, h3⟩ := hw
  exact ⟨h0, s, l, h1, h2.trans_le h, h3⟩

/-- A translation of the unfolded torus carries words to words with the same symbols and collision
normals. -/
theorem asuf_follows_translate {h : Conf ι ν} (hh : h ∈ M.utranslations)
    (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ), Follows q V s l →
    ∃ l' : List (M.Contact × ℝ), Follows (q + h) V s l' ∧ totalTime s l' = totalTime s l ∧
      wordOf (q + h) V s l' = wordOf q V s l := by
  obtain ⟨φ, hφ, hrel⟩ := Liou.flo_exists_perm hh
  have hmove : ∀ (q V : Conf ι ν) (u : ℝ), q + h + u • V = q + u • V + h := fun q V u => by abel
  have hstr : ∀ q : Conf ι ν, M.UStrict q → M.UStrict (q + h) := fun q hq c => by
    rw [hrel]; exact hq _
  induction l with
  | nil =>
    rintro q V s ⟨hs, h1⟩
    refine ⟨[], ⟨hs, fun u hu => ?_⟩, rfl, rfl⟩
    rw [hmove]
    exact hstr _ (h1 u hu)
  | cons a l ih =>
    rintro q V s ⟨hs, h1, h2, h3, h4⟩
    obtain ⟨l', h5, h6, h7⟩ := ih _ _ _ h4
    have he : (φ.symm a.1).e = a.1.e := by rw [← hφ, Equiv.apply_symm_apply]
    have hr : ∀ p : Conf ι ν, (φ.symm a.1).rel (p + h) = a.1.rel p := fun p => by
      rw [hrel, Equiv.apply_symm_apply]
    have ho : ∀ p W : Conf ι ν, (φ.symm a.1).out (p + h) W = a.1.out p W := fun p W => by
      rw [Contact.out, Contact.out, hr, he]
    refine ⟨(φ.symm a.1, a.2) :: l', ⟨hs, fun u hu => ?_, ⟨?_, fun c hc => ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    · rw [hmove]; exact hstr _ (h1 u hu)
    · rw [hmove, hr]; exact h2.1
    · rw [hmove, hrel]
      exact h2.2 _ fun h8 => hc (by rw [← h8, Equiv.symm_apply_apply])
    · rw [hmove, hr, he]; exact h3
    · simp only [hmove, ho]; exact h5
    · rw [totalTime_cons, totalTime_cons, h6]
    · rw [wordOf, wordOf]
      simp only [hmove, ho, hr, he, h7]

theorem AsufWin.translate {L : ℝ} {q V h : Conf ι ν} (hh : h ∈ M.utranslations)
    (hw : AsufWin M L q V) : AsufWin M L (q + h) V := by
  obtain ⟨h0, s, l, h1, h2, h3⟩ := hw
  obtain ⟨l', h4, h5, h6⟩ := asuf_follows_translate hh l q V s h1
  exact ⟨(Comp.comp_strict_congr (Comp.comp_uproj_add hh)).2 h0, s, l', h4, by rw [h5]; exact h2,
    by rw [h6]; exact h3⟩

theorem AsufWin.congr_uproj {L : ℝ} {q q' V : Conf ι ν} (h : M.uproj q = M.uproj q')
    (hw : AsufWin M L q V) : AsufWin M L q' V := by
  have hh : -q + q' ∈ M.utranslations := QuotientAddGroup.eq.1 h
  have h1 := hw.translate hh
  rwa [add_neg_cancel_left] at h1

/-- A change of the speed changes only the length of a window. -/
theorem AsufWin.speed [Nonempty ι] {L : ℝ} {q V : Conf ι ν} (hw : AsufWin M L q V) {k : ℝ}
    (hk : 0 < k) : ∃ L' : ℝ, AsufWin M L' q (k • V) := by
  obtain ⟨h0, s, l, h1, -, h3⟩ := hw
  obtain ⟨l', h4, h5⟩ := Avog.follows_speed l q V s h1 hk
  refine ⟨totalTime (k⁻¹ * s) l' + 1, h0, k⁻¹ * s, l', h4, lt_add_one _, ?_⟩
  rw [h5, Avog.neutral_smul _ _ hk.ne', h3, Submodule.span_singleton_smul_eq (IsUnit.mk0 k hk.ne')]

/-- A window that begins at a time of a regular trajectory is a sufficient interval. -/
theorem AsufWin.sufficientOn {L a : ℝ} {q v : ℝ → Conf ι ν} (hw : AsufWin M L (q a) (v a)) :
    ∃ b, b < a + L ∧ M.SufficientOn q v a b := by
  obtain ⟨h0, s, l, h1, h2, h3⟩ := hw
  exact ⟨a + totalTime s l, by linarith, by linarith [h1.totalTime_pos], ((ustrict_iff _).1 h0).2,
    s, l, h1, by ring, h3⟩

theorem asuf_win_of_sufficientOn {q v : ℝ → Conf ι ν} {a b : ℝ} (hreg : M.RegularAt q v a)
    (h : M.SufficientOn q v a b) : AsufWin M (b - a + 1) (q a) (v a) := by
  obtain ⟨-, h0, s, l, h1, h2, h3⟩ := h
  have h4 := (regularOn_iff {a} q v).2 (fun t ht => by rw [mem_singleton_iff.1 ht]; exact hreg)
  exact ⟨(ustrict_iff _).2 ⟨(h4 a rfl).1, h0⟩, s, l, h1, by linarith, h3⟩

/-! ### The states with a window form an open set -/

variable (M) in
/-- The lifted states with a sufficient window of length below `L`. -/
@[expose] def asufDom (L : ℝ) : Set M.LState := {x | x.2 ≠ 0 ∧ AsufWin M L x.1 x.2.1}

theorem asuf_isOpen_dom (L : ℝ) : IsOpen (asufDom M L) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro x ⟨hx0, h0, s, l, hF, hL, hn⟩
  set D := l.map Prod.fst with hD
  set cs : Fin D.length → M.Contact := fun i => D[i] with hcs
  have hl : l.map Prod.fst = List.ofFn cs := List.ofFn_getElem.symm
  have hne : ∀ y : M.LState, y.2 ≠ 0 → y.2.1 ≠ 0 := fun y hy h => hy (Subtype.ext h)
  have hfl : ∀ y : M.LState, Outs.outsFlight M 0 y = (y.1, y.2.1) := fun y => by
    rw [Outs.outsFlight_apply, zero_smul, add_zero]
  obtain ⟨g, hg, hg0⟩ := Outs.outs_rank_test cs 0
  have hw : FollowsWord cs (x.1, x.2.1) := ⟨h0, s, l, hF, hl⟩
  have hgx : g x ≠ 0 := by
    intro h
    have h1 := (hg0 x (by rw [hfl]; exact hw) hx0).1 h
    rw [hfl, Rfam.neutralDim_eq hw hF hl] at h1
    have h2 : Module.finrank ℝ (Word.neutral (wordOf x.1 x.2.1 s l) x.2.1) = 1 := by
      rw [hn, finrank_span_singleton (hne x hx0)]
    exact lt_irrefl _ (h1.trans_eq h2)
  have hc : Continuous fun y : M.LState => ((y.1, y.2.1) : Conf ι ν × Conf ι ν) := by fun_prop
  have h1 : ∀ᶠ y in 𝓝 x, g y ≠ 0 :=
    (hg x ⟨by rw [hfl]; exact hw, hx0⟩).continuousAt.eventually_ne hgx
  have h2 : ∀ᶠ y : M.LState in 𝓝 x, y.2 ≠ 0 :=
    (isOpen_ne_fun continuous_snd continuous_const).mem_nhds hx0
  filter_upwards [h1, h2, hc.continuousAt.eventually (Letr.letr_eventually_follows hF h0)]
    with y hy hy0 hy1
  obtain ⟨hy2, s', l', h3, h4, h5⟩ := hy1
  have hl' : l'.map Prod.fst = List.ofFn cs := h3.trans hl
  have hw' : FollowsWord cs (y.1, y.2.1) := ⟨hy2, s', l', h4, hl'⟩
  have h6 : ¬ 1 < neutralDim cs (y.1, y.2.1) := fun h => hy ((hg0 y (by rw [hfl]; exact hw') hy0).2
    (by rw [hfl]; exact h))
  have h7 : 1 ≤ neutralDim cs (y.1, y.2.1) :=
    Outs.outs_one_le_neutralDim cs y.2.2 (hne y hy0)
  exact ⟨hy0, hy2, s', l', h4, by rw [h5]; exact hL,
    Outs.outs_neutral_eq_span cs (x := (y.1, y.2.1)) y.2.2 (hne y hy0) hw' h4 hl' (by omega)⟩

variable (M) in
/-- The points of the phase space with a sufficient window of length below `L`. -/
@[expose] def asufPts (L : ℝ) : Set M.UPhase := Flex.flexPr '' asufDom M L

theorem asuf_isOpen_pts (L : ℝ) : IsOpen (asufPts M L) :=
  Flex.flexPr_isOpenMap _ (asuf_isOpen_dom L)

/-- The window does not depend on the lift. -/
theorem asuf_win_of_mem {L : ℝ} {z : M.UPhase} (hz : z ∈ asufPts M L) {q V : Conf ι ν}
    (hq : M.uproj q = z.1) (hV : V = z.2.1) : z.2 ≠ 0 ∧ AsufWin M L q V := by
  obtain ⟨x, ⟨hx0, hx⟩, rfl⟩ := hz
  refine ⟨hx0, ?_⟩
  rw [hV]
  exact hx.congr_uproj (q' := q) hq.symm

theorem asuf_mem_pts {L : ℝ} {z : M.UPhase} {q V : Conf ι ν} (hq : M.uproj q = z.1)
    (hV : V = z.2.1) (h0 : z.2 ≠ 0) (hw : AsufWin M L q V) : z ∈ asufPts M L :=
  ⟨(q, z.2), ⟨h0, by rw [hV] at hw; exact hw⟩, Prod.ext hq rfl⟩

theorem asuf_pts_mono {L L' : ℝ} (h : L ≤ L') : asufPts M L ⊆ asufPts M L' :=
  image_mono fun _ hx => ⟨hx.1, hx.2.mono h⟩

/-- A window at some time of an orbit gives a window of bounded integral length at a rational time. -/
theorem asuf_exists_rat {T : ℝ → M.UPhase → M.UPhase} {y : M.UPhase} (hy : Letr.LetrGood T y)
    {a L : ℝ} (h : T a y ∈ asufPts M L) : ∃ (r : ℚ) (n : ℕ), T r y ∈ asufPts M n := by
  obtain ⟨-, q, v, hreg, ht⟩ := hy
  obtain ⟨n, hn⟩ := exists_nat_ge L
  obtain ⟨h0, hw⟩ := asuf_win_of_mem h (ht a).1 (ht a).2
  obtain ⟨-, ε, hε, -, h1, -⟩ := (regularOn_iff _ _ _).1 hreg a trivial
  have hc : Continuous fun u : ℝ => ((q a + (u - a) • v a, (T a y).2) : M.LState) := by fun_prop
  have h2 : ∀ᶠ u : ℝ in 𝓝 a, ((q a + (u - a) • v a, (T a y).2) : M.LState) ∈ asufDom M L := by
    refine hc.continuousAt.eventually ((asuf_isOpen_dom L).mem_nhds ⟨h0, ?_⟩)
    have h3 : q a + (a - a) • v a = q a := by rw [sub_self, zero_smul, add_zero]
    simp only [h3]
    rw [← (ht a).2]
    exact hw
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 h2
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_add_of_pos_right a (lt_min hε hδ))
  have hrε : (r : ℝ) < a + ε := hr2.trans_le (by linarith [min_le_left ε δ])
  have hrδ : (r : ℝ) < a + δ := hr2.trans_le (by linarith [min_le_right ε δ])
  obtain ⟨h4, h5⟩ := h1 r ⟨hr1.le, hrε⟩
  have h6 := h3 (y := (r : ℝ)) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  refine ⟨r, n, asuf_pts_mono hn ⟨_, h6, Prod.ext ?_ (Subtype.ext ?_)⟩⟩
  · change M.uproj (q a + ((r : ℝ) - a) • v a) = _
    rw [← h5, (ht r).1]
  · change (T a y).2.1 = _
    rw [← (ht a).2, ← h4, (ht r).2]

/-! ### Null sets of lifted states -/

theorem asuf_ae_velocity (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) :
    ∀ᵐ y ∂(Measure.addHaar : Measure M.LState), y.2 ≠ 0 := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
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

/-- The velocity is outside a proper subspace. -/
theorem asuf_ae_notMem {H : Submodule ℝ (Conf ι ν)} (hH : H < M.velSpace) :
    ∀ᵐ x ∂(Measure.addHaar : Measure M.LState), x.2.1 ∉ H := by
  obtain ⟨w, hw, hwH⟩ := exists_mem_notMem_of_lt hH
  have h1 : H.comap (M.velSpace.subtype ∘ₗ LinearMap.snd ℝ (Conf ι ν) M.velSpace) ≠ ⊤ := by
    intro h2
    have h3 : (((0 : Conf ι ν), (⟨w, hw⟩ : M.velSpace)) : M.LState) ∈
        H.comap (M.velSpace.subtype ∘ₗ LinearMap.snd ℝ (Conf ι ν) M.velSpace) := by
      rw [h2]; trivial
    exact hwH h3
  have h2 := Measure.addHaar_submodule (Measure.addHaar : Measure M.LState) _ h1
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with x hx h3
  exact hx h3

theorem asuf_ae_exceptional {O : Set M.LState} {g : M.LState → ℝ} (h : IsExceptional O g) :
    ∀ᵐ x ∂(Measure.addHaar : Measure M.LState), ¬ (x ∈ O ∧ g x = 0) :=
  measure_eq_zero_iff_ae_notMem.1 (analytic_zero_null _ h.1 h.2.2.1 h.2.2.2.1)

/-! ### Almost every orbit has a window -/

/-- The speed is constant along a regular trajectory, in both directions of time. -/
theorem asuf_speed {q v : ℝ → Conf ι ν} (hreg : ∀ t, M.RegularAt q v t) (h0 : M.UStrict (q 0))
    {a : ℝ} (ha : M.UStrict (q a)) : M.massNorm (v a) = M.massNorm (v 0) := by
  rcases le_total 0 a with h | h
  · exact Retu.retu_speed hreg h0 h
  · have h1 := Retu.retu_speed (M := M) (q := fun w => q (1 * w + a) + 0)
      (v := fun w => (1 : ℝ) • v (1 * w + a))
      (fun t => Liou.flo_regular_transform one_pos M.utranslations.zero_mem (hreg _))
      (by simpa using ha) (t := -a) (by linarith)
    simpa using h1.symm

/-- Almost every orbit has a sufficient window that begins at a rational time. -/
theorem asuf_ae_window (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) {T : ℝ → M.UPhase → M.UPhase}
    (hT : M.IsUBilliardFlow T) (hslim : M.LiftedSlimness) (hrich : M.RichWordsTheorem) :
    ∀ᵐ y ∂M.uliouville, ∃ (r : ℚ) (n : ℕ), T r y ∈ asufPts M n := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨P, C, hPfin, hPlt, hC, hslim⟩ := hslim
  obtain ⟨O, g, hex, hcov⟩ := Rfam.exists_rank_family (M := M) hν hN hrich
  have hmeas : MeasurableSet {y : M.UPhase | ¬ ∃ (r : ℚ) (n : ℕ), T r y ∈ asufPts M n} := by
    have h1 : {y : M.UPhase | ∃ (r : ℚ) (n : ℕ), T r y ∈ asufPts M n} =
        ⋃ (r : ℚ) (n : ℕ), T r ⁻¹' asufPts M n := by
      ext y; simp
    have h2 : MeasurableSet {y : M.UPhase | ∃ (r : ℚ) (n : ℕ), T r y ∈ asufPts M n} := by
      rw [h1]
      exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun n =>
        (Liou.flo_measurable hT r) (asuf_isOpen_pts _).measurableSet
    exact h2.compl
  rw [ae_iff, uliouville_null_iff (by omega) hN hmeas]
  have key : ∀ᵐ x ∂(Measure.addHaar : Measure M.LState), x ∈ M.interiorStates →
      ∃ (r : ℚ) (n : ℕ), T r (M.toPhase x) ∈ asufPts M n := by
    have hg : ∀ᵐ y ∂M.uliouville, Letr.LetrGood T y := hT.trajectory
    filter_upwards [Comp.comp_ae_lift (by omega) hN hg,
      (ae_ball_iff hPfin.countable).2 fun H hH => asuf_ae_notMem (hPlt H hH).1,
      ae_all_iff.2 fun k => measure_eq_zero_iff_ae_notMem.1 (hC k).2,
      ae_all_iff.2 fun j => asuf_ae_exceptional (hex j)] with x h1 h2 h3 h4 hx
    obtain ⟨q, v, hreg, hq0, hv0, hpr⟩ := Letr.letr_exists_lifted hx.2 (h1 hx)
    have hreg' : M.IsURegularTrajectoryOn univ q v := (regularOn_iff _ _ _).2 fun t _ => hreg t
    have hinit : (q 0, v 0) = (x.1, x.2.1) := by rw [hq0, hv0]
    obtain ⟨a, b, hab⟩ : ∃ a b, M.SufficientOn q v a b := by
      by_contra hno
      obtain ⟨j, hj⟩ := hcov x hx q v hreg' hinit
        ((hslim x hx h2 h3).2 q v hinit (Or.inl hreg')) hno
      exact h4 j hj
    have hk : 0 < M.massNorm x.2.1 := Comp.comp_massNorm_pos fun h => hx.2 (Subtype.ext h)
    obtain ⟨L, hL⟩ := (asuf_win_of_sufficientOn (hreg a) hab).speed (inv_pos.2 hk)
    have hv : (M.massNorm x.2.1)⁻¹ • v a = (T (M.massNorm x.2.1 * a) (M.toPhase x)).2.1 := by
      rw [(hpr a).2, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
    refine asuf_exists_rat (h1 hx) (asuf_mem_pts (hpr a).1 hv (fun h0 => ?_) hL)
    -- the speed is constant along the orbit, so the velocity does not vanish
    have h5 : v a = 0 := by rw [(hpr a).2, h0]; exact smul_zero _
    have h6 := asuf_speed hreg (by rw [hq0]; exact hx.1) hL.1
    rw [h5, hv0] at h6
    rw [← h6] at hk
    simp [massNorm, massInner] at hk
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [key] with x hx h
  exact h.2 (hx h.1)

/-! ### Recurrence -/

theorem asuf_iterate (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {T : ℝ → M.UPhase → M.UPhase}
    (hT : M.IsUBilliardFlow T) (σ : ℝ) :
    ∀ᵐ y ∂M.uliouville, ∀ k : ℕ, (T σ)^[k] y = T (k * σ) y := by
  refine ae_all_iff.2 fun k => ?_
  induction k with
  | zero =>
    filter_upwards [hT.trajectory] with z hz
    rw [Function.iterate_zero, Nat.cast_zero, zero_mul, hz.1]
    rfl
  | succ k ih =>
    filter_upwards [ih, Liou.flo_ae_add hT (Liou.flow_measurePreserving hν hN hT (k * σ)) σ]
      with z h1 h2
    rw [Function.iterate_succ_apply', h1, h2]
    congr 1
    push_cast
    ring

/-- An orbit that meets an open set at the time `r` meets it at infinitely many of the times
`n σ + r`. -/
theorem asuf_recurrence (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {T : ℝ → M.UPhase → M.UPhase}
    (hT : M.IsUBilliardFlow T) (σ r : ℝ) {A : Set M.UPhase} (hA : MeasurableSet A) :
    ∀ᵐ y ∂M.uliouville, T r y ∈ A → ∃ᶠ n : ℕ in atTop, T (n * σ + r) y ∈ A := by
  have hfin : IsFiniteMeasure M.uliouville := by
    constructor
    rw [uliouville, smul_apply, smul_eq_mul]
    exact (ENNReal.inv_mul_le_one _).trans_lt ENNReal.one_lt_top
  have hp := Liou.flow_measurePreserving hν hN hT
  have hAr : MeasurableSet (T r ⁻¹' A) := (hp r).measurable hA
  filter_upwards [(hp σ).conservative.ae_mem_imp_frequently_image_mem hAr.nullMeasurableSet,
    asuf_iterate hν hN hT σ, ae_all_iff.2 fun n : ℕ => Liou.flo_ae_add hT (hp (n * σ)) r]
    with y h1 h2 h3 hy
  refine (h1 hy).mono fun n hn => ?_
  rw [h2 n, mem_preimage, h3 n] at hn
  exact hn

/-! ### Conclusion for the unfolded flow -/

/-- Two-sided slimness implies that almost every orbit is sufficient in the future and in the past. -/
theorem almostSureSufficiency_of_slimness (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (hslim : M.LiftedSlimness)
    (hrich : M.RichWordsTheorem) : AlmostSureSufficiency T := by
  have hrec : ∀ σ : ℝ, ∀ᵐ y ∂M.uliouville, ∀ (r : ℚ) (n : ℕ), T r y ∈ asufPts M n →
      ∃ᶠ k : ℕ in atTop, T (k * σ + r) y ∈ asufPts M n := fun σ =>
    ae_all_iff.2 fun r => ae_all_iff.2 fun n =>
      asuf_recurrence (by omega) hN hT σ r (asuf_isOpen_pts _).measurableSet
  filter_upwards [hT.trajectory, asuf_ae_window hν hN hT hslim hrich, hrec 1, hrec (-1)]
    with y h1 h2 h3 h4
  obtain ⟨-, q, v, hreg, ht⟩ := h1
  obtain ⟨r, n, hr⟩ := h2
  refine ⟨q, v, hreg, ht, ?_, ?_⟩
  · obtain ⟨k₀, hk₀⟩ := exists_nat_gt (-(r : ℝ))
    obtain ⟨k, hk, hk'⟩ := frequently_atTop.1 (h3 r n hr) k₀
    have hkk : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
    obtain ⟨b, -, hb⟩ := (asuf_win_of_mem hk' (ht _).1 (ht _).2).2.sufficientOn
    exact ⟨_, b, by linarith, hb⟩
  · obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((r : ℝ) + n)
    obtain ⟨k, hk, hk'⟩ := frequently_atTop.1 (h4 r n hr) k₀
    have hkk : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
    obtain ⟨b, hb', hb⟩ := (asuf_win_of_mem hk' (ht _).1 (ht _).2).2.sufficientOn
    exact ⟨_, b, by linarith, hb⟩

/-! ### An arbitrary total momentum -/

/-- A common drift keeps the regular times of a trajectory. -/
theorem asuf_regular_drift [Nonempty ι] {q v : ℝ → Conf ι ν} {t : ℝ} (h : M.RegularAt q v t)
    (m : EuclideanSpace ℝ (Fin ν)) :
    M.RegularAt (fun u => q u + u • Avoi.common M m) (fun u => v u + Avoi.common M m) t := by
  obtain ⟨vm, ε, hε, h1, h2, h3⟩ := h
  have hq : Rfam.SameRel M (q t) (q t + t • Avoi.common M m) := by
    rw [← map_smul]; exact Avoi.sameRel_common _ _
  refine ⟨vm + Avoi.common M m, ε, hε, fun u hu => ?_, fun u hu => ?_, ?_⟩
  · obtain ⟨h4, h5⟩ := h1 u hu
    refine ⟨by simp only [h4], ?_⟩
    simp only [h5]
    module
  · obtain ⟨h4, h5⟩ := h2 u hu
    refine ⟨by simp only [h4], ?_⟩
    simp only [h5]
    module
  · rcases h3 with ⟨h4, h5⟩ | ⟨c, h4, h5, h6⟩
    · exact Or.inl ⟨by simp only [h4], hq.ustrict h5⟩
    · refine Or.inr ⟨c, hq.only h4, ?_, ?_⟩
      · rw [← hq.rel c, ← Avoi.sameRel_common vm m c.e]; exact h5
      · simp only [h6]
        rw [Contact.out, Contact.out, ← hq.rel c, refl_apply, refl_apply, map_add,
          Avoi.relVel_common, add_zero]
        abel

/-- The common drift is removed by the projection to the internal velocity. -/
theorem asuf_internal_drift [Nonempty ι] {V : Conf ι ν} (hV : V ∈ M.velSpace)
    (m : EuclideanSpace ℝ (Fin ν)) : M.internalFun (V + Avoi.common M m) = V := by
  have hm : 0 < ∑ i, M.mass i := Finset.sum_pos (fun i _ => M.mass_pos i) Finset.univ_nonempty
  funext i
  ext s
  change (V + Avoi.common M m) i s - (if s ∈ M.box then 0 else
    (∑ j, M.mass j * (V + Avoi.common M m) j s) / ∑ j, M.mass j) = V i s
  simp only [Pi.add_apply, PiLp.add_apply, Avoi.common_apply]
  by_cases hs : s ∈ M.box
  · simp [hs]
  · have h1 : ∑ j, M.mass j * (V j s + m s) = (∑ j, M.mass j) * m s := by
      simp only [mul_add, Finset.sum_add_distrib, hV s hs, zero_add, Finset.sum_mul]
    simp only [hs, ite_false]
    rw [h1, mul_div_cancel_left₀ _ hm.ne']
    ring

/-- A sufficient window of a state without a common drift is a window for each common drift. -/
theorem AsufWin.hasWindow [Nonempty ι] {L : ℝ} {q V : Conf ι ν} (hw : AsufWin M L q V)
    (hV : V ∈ M.velSpace) (c m : EuclideanSpace ℝ (Fin ν)) :
    M.HasWindow (q + Avoi.common M c, V + Avoi.common M m) := by
  obtain ⟨-, s, l, h1, -, h3⟩ := hw
  have hVm := Avoi.sameRel_common (M := M) V m
  obtain ⟨h4, h5⟩ := Rfam.follows_congr l q V _ _ s (Avoi.sameRel_common q c) hVm h1
  refine ⟨s, l, h4, ?_⟩
  simp only
  rw [asuf_internal_drift hV m, ← h5, ← Rfam.neutral_congr _ _ _ hVm, h3]

/-- When almost every orbit is sufficient, then almost every state, with an arbitrary total momentum, has a
sufficient window later on. -/
theorem windowLater_ae (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) {T : ℝ → M.UPhase → M.UPhase}
    (hT : M.IsUBilliardFlow T) (h : AlmostSureSufficiency T) :
    ∀ᵐ x ∂(Measure.addHaar : Measure (Conf ι ν × Conf ι ν)), M.UStrict x.1 → M.WindowLater x := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hg : ∀ᵐ y ∂M.uliouville, Letr.LetrGood T y := hT.trajectory
  filter_upwards [Avoi.ae_restState (Comp.comp_ae_lift (by omega) hN hg),
    Avoi.ae_restState (Comp.comp_ae_lift (by omega) hN h),
    Avoi.ae_restState (asuf_ae_velocity (by omega) hN)] with x h1 h2 h3 hx
  have hy : M.restState x ∈ M.interiorStates := ⟨hx, h3⟩
  set y := M.restState x with hydef
  have hy1 : y.1 = x.1 := rfl
  obtain ⟨m, hm⟩ := Avoi.internal_add_common (M := M) x.2
  have hy2 : x.2 = y.2.1 + Avoi.common M m := hm
  have hk : 0 < M.massNorm y.2.1 := Comp.comp_massNorm_pos fun h => h3 (Subtype.ext h)
  set k := M.massNorm y.2.1 with hkdef
  obtain ⟨q, v, hreg, hq0, hv0, hpr⟩ := Letr.letr_exists_lifted hy.2 (h1 hy)
  obtain ⟨q₁, v₁, hreg₁, ht₁, ⟨a, b, ha, hab⟩, -⟩ := h2 hy
  have hka : k * (a / k) = a := by field_simp
  obtain ⟨hp1, hp2⟩ := hpr (a / k)
  rw [← hkdef, hka] at hp1 hp2
  have hw₁ := asuf_win_of_sufficientOn ((regularOn_iff _ _ _).1 hreg₁ a trivial) hab
  obtain ⟨L, hL⟩ := (hw₁.congr_uproj ((ht₁ a).1.trans hp1.symm)).speed hk
  rw [(ht₁ a).2, ← hp2] at hL
  have hvZ : v (a / k) ∈ M.velSpace := by
    rw [hp2]; exact M.velSpace.smul_mem _ (T a (M.toPhase y)).2.2
  refine ⟨fun u => q u + u • Avoi.common M m, fun u => v u + Avoi.common M m, ⟨?_, ?_⟩, a / k,
    div_pos ha hk, ?_, ?_⟩
  · exact (regularOn_iff _ _ _).2 fun t _ => asuf_regular_drift (hreg t) m
  · refine Prod.ext ?_ ?_
    · simp only [zero_smul, add_zero]
      rw [hq0, hy1]
    · simp only
      rw [hv0, ← hy2]
  · have h5 : M.UStrict (q (a / k) + (a / k) • Avoi.common M m) := by
      rw [← map_smul]
      exact (Avoi.sameRel_common _ _).ustrict hL.1
    exact ((ustrict_iff _).1 h5).2
  · have h6 := hL.hasWindow hvZ ((a / k) • m) m
    rwa [map_smul] at h6

end Asuf

alias almostSureSufficiency_of_slimness := Asuf.almostSureSufficiency_of_slimness
alias windowLater_ae := Asuf.windowLater_ae

end Model

end HardBallsBox
