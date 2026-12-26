-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.ReductionBase
public import HardBallsBox.Proofs.PhaseFolding
public import HardBallsBox.Proofs.FoldTrajectory
public import HardBallsBox.Proofs.SimpleCrossings
public import HardBallsBox.Proofs.HyperbolicDescent
public import HardBallsBox.Proofs.Descent
public import HardBallsBox.Proofs.FoldFactor
public import HardBallsBox.Proofs.PhaseNull
public import HardBallsBox.Proofs.TailAntipodal

/-!
# The hypothesis (H) for the system itself, and the flow of the physical system

The member of the inductive family with all balls and no unfolded axis is the system itself, up to
the labels of the balls, so the hypothesis (H) gives its non-degeneracy and interior points of its
configuration space.

The physical flow is the folded unfolded flow. The reduced configurations project to the unfolded
reduced torus, and folding inverts this projection between the walls. The projection carries null
sets back to null sets, so for almost every physical state the unfolded orbit of the projected state
is a regular trajectory with simple crossings of the folds, and it folds to a regular physical
trajectory. At a wall hit the folded velocity is not the right one, but the wall hits are isolated and
the velocity of the physical trajectory is continuous from the right. So the velocity of the flow is
defined as a limit of folded velocities at later times, which is measurable.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace Model

namespace Phfl

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### The system itself as a member of the inductive family -/

/-- The hypothesis (H) contains the non-degeneracy of the system itself and that its configuration space
has interior points. -/
theorem nondegenerate_of_hypothesisH (hH : M.HypothesisH) (hN : 2 ≤ Fintype.card ι) :
    M.Nondegenerate ∧ (interior M.confSpace).Nonempty := by
  obtain ⟨h1, h2⟩ := hH Finset.univ ∅ (Finset.empty_subset _) (by simpa using hN)
  let e : ι ≃ (Finset.univ : Finset ι) :=
    ⟨fun i => ⟨i, Finset.mem_univ i⟩, fun i => i.1, fun _ => rfl, fun _ => rfl⟩
  have he : StrictMono e := fun i j hij => hij
  have hM : Anti.antiRelabel (M.sub Finset.univ ∅ (Finset.empty_subset _)) e = M := by
    refine Anti.anti_model_ext rfl rfl ?_ ?_
    · change M.box \ ∅ = M.box
      exact Finset.sdiff_empty
    · funext s
      change (if s ∈ (∅ : Finset (Fin ν)) then 2 * (M.len s - 2 * M.radius) else M.len s) = M.len s
      simp
  have h3 := Anti.anti_nondegenerate _ e he h1
  have h4 := (Anti.anti_connected _ e h2).nonempty
  rw [hM] at h3 h4
  exact ⟨h3, h4⟩

/-! ### The section of the folding -/

variable (M) in
/-- A physical state as a state of the unfolded system. -/
noncomputable def phflSection (y : M.Phase) : M.UPhase := (M.redToUnfolded y.1, y.2)

theorem phfl_continuous_section : Continuous (phflSection M) :=
  (M.continuous_redToUnfolded.comp continuous_fst).prodMk continuous_snd

/-- The projection of the reduced configurations to the unfolded torus is nonsingular. -/
theorem phfl_quasi_red : QuasiMeasurePreserving M.redToUnfolded
    (Measure.addHaar : Measure M.Reduced) (Measure.addHaar : Measure M.UReduced) := by
  refine ⟨M.continuous_redToUnfolded.aemeasurable, Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_⟩
  have hm := M.continuous_redToUnfolded.measurable hA
  rw [Measure.map_apply M.continuous_redToUnfolded.measurable hA, quotient_haar_null_iff _ hm]
  exact (quotient_haar_null_iff _ hA).1 h0

/-- Almost every physical configuration is the class of an unfolded one. -/
theorem phfl_quasi_conf : QuasiMeasurePreserving M.redToUnfolded
    ((Measure.addHaar : Measure M.Reduced).restrict M.confSpace)
    ((Measure.addHaar : Measure M.UReduced).restrict M.uconfSpace) := by
  refine phfl_quasi_red.restrict ?_
  rintro _ ⟨q, hq, rfl⟩
  change M.uproj q ∈ M.uconfSpace
  rw [uproj_mem_uconfSpace, ← admissible_foldConf_iff, M.foldConf_of_walls hq.1]
  exact hq

theorem phfl_quasi_section :
    QuasiMeasurePreserving (phflSection M) M.liouville₀ M.uliouville₀ :=
  phfl_quasi_conf.prodMap (QuasiMeasurePreserving.id M.sphereMeasure)

/-- What holds for almost every unfolded state holds for the image of almost every physical state. -/
theorem phfl_ae_section {P : M.UPhase → Prop} (h : ∀ᵐ x ∂M.uliouville, P x) :
    ∀ᵐ y ∂M.liouville, P (phflSection M y) := by
  have h1 : ∀ᵐ x ∂M.uliouville₀, P x := by
    rw [ae_iff] at h ⊢
    exact Brid.uliouville_eq_zero_iff.1 h
  exact Measure.ae_smul_measure (phfl_quasi_section.ae h1) _

theorem phfl_ae_foldCell : ∀ᵐ y ∂M.liouville, y.1 ∈ M.foldCell :=
  Measure.ae_smul_measure (Measure.quasiMeasurePreserving_fst.ae M.ae_mem_foldCell) _

/-- Between the walls folding inverts the section. -/
theorem phfl_fold_section {π : M.UPhase → M.Phase}
    (hπ : ∀ (q : Conf ι ν) (V : M.velSpace), (π (M.uproj q, V)).1 = M.proj (M.foldConf q) ∧
      (π (M.uproj q, V)).2.1 = M.foldVel q V) {y : M.Phase} (hy : y.1 ∈ M.foldCell) :
    π (phflSection M y) = y := by
  obtain ⟨x, V⟩ := y
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hq : ∀ i (s : M.box), 0 < q i s ∧ q i s < M.width s := hy
  obtain ⟨h1, h2⟩ := hπ q V
  refine Prod.ext (h1.trans ?_) (Subtype.ext (h2.trans ?_))
  · rw [M.foldConf_of_walls fun i s hs => ⟨(hq i ⟨s, hs⟩).1.le, (hq i ⟨s, hs⟩).2.le⟩]
  · funext i
    ext s
    by_cases hs : s ∈ M.box
    · rw [M.foldTraj_vel_box q V i hs, foldSign,
        ite_eq_left (even_floor_of_mem_sheet (hq i ⟨s, hs⟩).1 (hq i ⟨s, hs⟩).2), one_mul]
    · rw [M.foldTraj_vel_periodic q V i hs]

/-- Between the walls no ball coordinate is on a fold. -/
theorem phfl_off_folds {q : Conf ι ν} (hq : M.uproj q ∈ M.redToUnfolded '' M.foldCell) (i : ι)
    (s : Fin ν) (hs : s ∈ M.box) (k : ℤ) : q i s ≠ k * M.width s := by
  intro hk
  obtain ⟨x, hx, hxq⟩ := hq
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h1 : -p + q ∈ M.utranslations := QuotientAddGroup.eq.1 hxq
  obtain ⟨m, hm⟩ := Semi.on_fold_add M h1 hs ⟨k, by rwa [add_neg_cancel_left]⟩
  obtain ⟨h2, h3⟩ : 0 < p i s ∧ p i s < M.width s := hx i ⟨s, hs⟩
  have hw := M.width_pos hs
  rw [hm] at h2 h3
  have h4 : (0 : ℝ) < m := pos_of_mul_pos_left h2 hw.le
  have h5 : (m : ℝ) < 1 := lt_of_mul_lt_mul_right (by rwa [one_mul]) hw.le
  have h6 : 0 < m := by exact_mod_cast h4
  have h7 : m < 1 := by exact_mod_cast h5
  omega

/-! ### The folded flow -/

/-- The folded flow, with the velocity taken from the right. -/
noncomputable def phflFlow (π : M.UPhase → M.Phase) (T : ℝ → M.UPhase → M.UPhase) (t : ℝ)
    (y : M.Phase) : M.Phase :=
  ((π (T t (phflSection M y))).1,
    limUnder atTop fun n : ℕ => (π (T (t + 1 / ((n : ℝ) + 1)) (phflSection M y))).2)

theorem phfl_measurable {π : M.UPhase → M.Phase} (hπ : Measurable π)
    {T : ℝ → M.UPhase → M.UPhase} (hT : Measurable fun x : ℝ × M.UPhase => T x.1 x.2) :
    Measurable fun x : ℝ × M.Phase => phflFlow π T x.1 x.2 := by
  have h : ∀ r : ℝ, Measurable fun x : ℝ × M.Phase => π (T (x.1 + r) (phflSection M x.2)) :=
    fun r => hπ.comp (hT.comp ((measurable_fst.add_const r).prodMk
      (phfl_continuous_section.measurable.comp measurable_snd)))
  refine Measurable.prodMk ?_ ?_
  · simpa only [add_zero] using (h 0).fst
  · exact (StronglyMeasurable.limUnder fun n : ℕ =>
      (h (1 / ((n : ℝ) + 1))).snd.stronglyMeasurable).measurable

/-- Shortly after each time a trajectory that crosses the folds with nonzero speed is off the
folds. -/
theorem phfl_eventually_off {q v : ℝ → Conf ι ν} (hq : M.IsURegularTrajectoryOn univ q v) (t : ℝ)
    (h : ∀ i, ∀ s ∈ M.box, (∃ k : ℤ, q t i s = k * M.width s) → v t i s ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, ∀ s ∈ M.box, ∀ k : ℤ, q (t + r) i s ≠ k * M.width s := by
  obtain ⟨-, -, ε, hε, -, hr, -⟩ := hq t (mem_univ _)
  have h3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, ∀ s, s ∈ M.box →
      ¬ ∃ k : ℤ, q t i s + r * v t i s = k * M.width s :=
    eventually_all.2 fun i => eventually_all.2 fun s => by
      by_cases hs : s ∈ M.box
      · filter_upwards [Semi.eventually_off_multiples (M.width_pos hs) (q t i s) (v t i s)
          (h i s hs)] with r hr _ using hr
      · exact Eventually.of_forall fun r h => (hs h).elim
  filter_upwards [h3, Ioo_mem_nhdsGT hε] with r h4 h5 i s hs k hk
  refine h4 i s hs ⟨k, ?_⟩
  rw [← hk, (hr (t + r) ⟨by linarith [h5.1], by linarith [h5.2]⟩).2, add_sub_cancel_left]
  simp only [Pi.add_apply, PiLp.add_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]

/-- The velocity of the folded flow is the velocity of the physical trajectory. -/
theorem phfl_velocity {π : M.UPhase → M.Phase}
    (hπ : ∀ (q : Conf ι ν) (V : M.velSpace), (π (M.uproj q, V)).1 = M.proj (M.foldConf q) ∧
      (π (M.uproj q, V)).2.1 = M.foldVel q V) {T : ℝ → M.UPhase → M.UPhase} {y : M.Phase}
    {q v w : ℝ → Conf ι ν} (hq : M.IsURegularTrajectoryOn univ q v)
    (hqv : ∀ t, M.uproj (q t) = (T t (phflSection M y)).1 ∧ v t = (T t (phflSection M y)).2.1)
    (hcross : ∀ t i, ∀ s ∈ M.box, (∃ k : ℤ, q t i s = k * M.width s) → v t i s ≠ 0)
    (hw : M.IsRegularTrajectoryOn univ (fun t => M.foldConf (q t)) w)
    (hwt : ∀ t, (∀ i, ∀ s ∈ M.box, ∀ k : ℤ, q t i s ≠ k * M.width s) →
      w t = M.foldVel (q t) (v t)) (t : ℝ) :
    w t = (phflFlow π T t y).2.1 := by
  obtain ⟨-, -, ε, hε, -, hr, -⟩ := hw t (mem_univ _)
  have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by
        change (0 : ℝ) < 1 / ((n : ℝ) + 1)
        positivity⟩
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), (π (T (t + r) (phflSection M y))).2.1 = w t := by
    filter_upwards [phfl_eventually_off hq t (hcross t), Ioo_mem_nhdsGT hε] with r h3 h4
    have h5 : T (t + r) (phflSection M y) = (M.uproj (q (t + r)), (T (t + r) (phflSection M y)).2) :=
      Prod.ext (hqv (t + r)).1.symm rfl
    rw [h5, (hπ _ _).2, ← (hqv (t + r)).2, ← hwt _ h3]
    exact (hr (t + r) ⟨by linarith [h4.1], by linarith [h4.2]⟩).1
  have h3 := h1.eventually h2
  obtain ⟨n, hn⟩ := h3.exists
  set W : M.velSpace := (π (T (t + 1 / ((n : ℝ) + 1)) (phflSection M y))).2 with hW
  have h4 : Tendsto (fun n : ℕ => (π (T (t + 1 / ((n : ℝ) + 1)) (phflSection M y))).2) atTop
      (𝓝 W) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h3] with m hm using Subtype.ext (hn.trans hm.symm)
  change w t = (limUnder atTop fun n : ℕ =>
    (π (T (t + 1 / ((n : ℝ) + 1)) (phflSection M y))).2).1
  rw [h4.limUnder_eq, ← hn]

/-- The billiard flow of the physical system exists. -/
theorem exists_billiardFlow (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    (hne : (interior M.confSpace).Nonempty) {T : ℝ → M.UPhase → M.UPhase}
    (hT : M.IsUBilliardFlow T) : ∃ S : ℝ → M.Phase → M.Phase, M.IsBilliardFlow S := by
  obtain ⟨π, hπm, hπ, -, -⟩ := M.exists_phase_folding (by omega) hN hne
  refine ⟨phflFlow π T, phfl_measurable hπm hT.measurable, ?_⟩
  filter_upwards [phfl_ae_section hT.trajectory, phfl_ae_section (M.ae_simple_crossings hT),
    phfl_ae_foldCell] with y hy hsimple hcell
  obtain ⟨hy0, q, v, hq, hqv⟩ := hy
  have h1 : M.uproj (q 0) = (phflSection M y).1 := by rw [(hqv 0).1, hy0]
  have h2 : v 0 = (phflSection M y).2.1 := by rw [(hqv 0).2, hy0]
  have hcr := hsimple q v hq h1 h2
  obtain ⟨w, hw, hwt⟩ := M.regular_of_unfolded isOpen_univ hq fun t _ i s hs hk => hcr t i s hs hk
  have hpos : ∀ t, M.proj (M.foldConf (q t)) = (phflFlow π T t y).1 := by
    intro t
    have h3 : T t (phflSection M y) = (M.uproj (q t), (T t (phflSection M y)).2) :=
      Prod.ext (hqv t).1.symm rfl
    change _ = (π (T t (phflSection M y))).1
    rw [h3, (hπ _ _).1]
  have hvel := phfl_velocity hπ hq hqv (fun t i s hs hk => (hcr t i s hs hk).2.1) hw
    fun t => hwt t (mem_univ t)
  have hfold := phfl_fold_section hπ hcell
  refine ⟨Prod.ext ?_ (Subtype.ext ?_), fun t => M.foldConf (q t), w, hw,
    fun t => ⟨hpos t, hvel t⟩⟩
  · change (π (T 0 (phflSection M y))).1 = y.1
    rw [hy0, hfold]
  · rw [← hvel 0, hwt 0 (mem_univ _) (phfl_off_folds (h1 ▸ mem_image_of_mem _ hcell)), h2]
    have h3 := (hπ (q 0) (phflSection M y).2).2
    rw [← h3, h1]
    exact congrArg (fun x : M.Phase => x.2.1) hfold

end Phfl

alias nondegenerate_of_hypothesisH := Phfl.nondegenerate_of_hypothesisH
alias exists_billiardFlow := Phfl.exists_billiardFlow

end Model

end HardBallsBox
