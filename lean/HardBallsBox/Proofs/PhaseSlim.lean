-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.OrbitInvariance
public import HardBallsBox.Proofs.LocalCodim
public import HardBallsBox.Proofs.Descent

/-!
# Two-sided slimness in the phase space

The slim sets for the lifted states of all speeds give slim sets in the unfolded phase space of
energy `1/2`. This has two steps of the same kind, for the group of the translations of the unfolded
torus and for the group of the changes of speed. Let `C` be a closed set of codimension two. The
points for which a whole neighbourhood of a lift in its orbit under the group lies in `C` form
countably many closed sets of codimension two. By the Baire category theorem on the group, a point
outside of all of them has a lift outside of all the given sets, and the conclusion does not depend
on the lift.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ}

/-- The unfolded phase space of energy `1/2`. -/
abbrev EPhase (M : Model ι ν) : Type _ := {y : M.UPhase // M.kinetic y.2.1 = 1 / 2}

variable {M : Model ι ν}

namespace Phsl

/-! ### The projection of the lifted states -/

/-- The point of the unfolded phase space, with its speed, under a lifted state. -/
@[expose] def down (x : M.LState) : M.UPhase := (M.uproj x.1, x.2)

theorem isOpenQuotientMap_down : IsOpenQuotientMap (down : M.LState → M.UPhase) :=
  QuotientAddGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id

theorem down_eq {x x' : M.LState} (h : down x = down x') :
    -x.1 + x'.1 ∈ M.utranslations ∧ x.2 = x'.2 :=
  ⟨QuotientAddGroup.eq.1 (congrArg (fun y : M.UPhase => y.1) h),
    congrArg (fun y : M.UPhase => y.2) h⟩

theorem down_add {h : Conf ι ν} (hh : h ∈ M.utranslations) (x : M.LState) :
    down ((x.1 + h, x.2) : M.LState) = down x := by
  refine Prod.ext ?_ rfl
  change M.uproj (x.1 + h) = M.uproj x.1
  exact (QuotientAddGroup.eq.2 (by simpa using hh)).symm

/-- The lifted states whose translates by all translations of norm at most `ρ` lie in `C`. -/
@[expose] def core (C : Set M.LState) (ρ : ℝ) : Set M.LState :=
  {x | ∀ h ∈ M.utranslations, ‖h‖ ≤ ρ → ((x.1 + h, x.2) : M.LState) ∈ C}

theorem isClosed_core {C : Set M.LState} (hC : IsClosed C) (ρ : ℝ) : IsClosed (core C ρ) := by
  have h : core C ρ = ⋂ h ∈ M.utranslations, ⋂ _ : ‖h‖ ≤ ρ,
      (fun x : M.LState => ((x.1 + h, x.2) : M.LState)) ⁻¹' C := by
    ext x; simp [core]
  rw [h]
  refine isClosed_biInter fun h _ => isClosed_iInter fun _ => hC.preimage ?_
  fun_prop

/-- The projection of the part of `core C ρ` near `c`. -/
@[expose] noncomputable def shade (C : Set M.LState) (ρ : ℝ) (c : M.LState) : Set M.UPhase :=
  down '' (core C ρ ∩ Metric.closedBall c (ρ / 4))

theorem t2Space_uPhase : T2Space M.UPhase := by
  have h : PolishSpace M.UReduced := Desc.polishSpace_quotient _ cross_isClosed_utranslations
  infer_instance

theorem isClosed_shade {C : Set M.LState} (hC : IsClosed C) (ρ : ℝ) (c : M.LState) :
    IsClosed (shade C ρ c) := by
  have := t2Space_uPhase (M := M)
  have : ProperSpace M.LState := FiniteDimensional.proper ℝ _
  exact (((isCompact_closedBall c (ρ / 4)).inter_left (isClosed_core hC ρ)).image
    isOpenQuotientMap_down.continuous).isClosed

/-- Near `c` the lifts of the points of `shade C ρ c` lie in `C`. -/
theorem mem_of_near {C : Set M.LState} {ρ : ℝ} {c x : M.LState} (hx : x ∈ Metric.ball c (ρ / 2))
    (h : down x ∈ shade C ρ c) : x ∈ C := by
  obtain ⟨x', ⟨h1, h2⟩, h3⟩ := h
  obtain ⟨h4, h5⟩ := down_eq h3
  have h6 : ‖-x'.1 + x.1‖ ≤ ρ := by
    have e1 : ‖x.1 - x'.1‖ ≤ ‖x - x'‖ := _root_.norm_fst_le (x - x')
    have e2 : dist x x' ≤ dist x c + dist x' c := dist_triangle_right _ _ _
    rw [Metric.mem_ball] at hx
    rw [Metric.mem_closedBall] at h2
    rw [dist_eq_norm] at e2
    rw [neg_add_eq_sub]
    have : 0 ≤ dist x' c := dist_nonneg
    linarith
  have h7 := h1 _ h4 h6
  have h8 : ((x'.1 + (-x'.1 + x.1), x'.2) : M.LState) = x := Prod.ext (by simp) h5
  rwa [h8] at h7

theorem isCodimTwo_shade {C : Set M.LState} (hC : M.CodimTwo C) {ρ : ℝ} (hρ : 0 < ρ)
    (c : M.LState) : IsCodimTwo (shade C ρ c) := by
  obtain ⟨hcl, hint, hcon⟩ := hC
  have hD := isClosed_shade hcl ρ c
  have hcont := (isOpenQuotientMap_down (M := M)).continuous
  have hd : Dense Cᶜ := interior_eq_empty_iff_dense_compl.1 hint
  have hnear : ∀ x ∈ core C ρ ∩ Metric.closedBall c (ρ / 4), Metric.ball c (ρ / 2) ∈ 𝓝 x := by
    intro x hx
    refine Metric.isOpen_ball.mem_nhds ?_
    have := Metric.mem_closedBall.1 hx.2
    rw [Metric.mem_ball]; linarith
  have hempty : interior (shade C ρ c) = ∅ := by
    by_contra hne
    obtain ⟨y, hy⟩ : (interior (shade C ρ c)).Nonempty := nonempty_iff_ne_empty.2 hne
    obtain ⟨x, hx, rfl⟩ := interior_subset hy
    have h1 : down ⁻¹' interior (shade C ρ c) ∩ Metric.ball c (ρ / 2) ⊆ interior C :=
      interior_maximal (fun z hz => mem_of_near hz.2 (interior_subset hz.1))
        ((isOpen_interior.preimage hcont).inter Metric.isOpen_ball)
    rw [hint] at h1
    exact h1 ⟨hy, mem_of_mem_nhds (hnear x hx)⟩
  refine ⟨hD, hempty, fun G hG hGc => ?_⟩
  refine Slim.isPreconnected_diff_of_local (interior_eq_empty_iff_dense_compl.1 hempty) hGc ?_
  -- images of small balls
  have key : ∀ (x : M.LState) (O : Set M.LState), O ∈ 𝓝 x → down x ∈ G →
      (∀ r > 0, Metric.ball x r ⊆ O → IsPreconnected (Metric.ball x r \ down ⁻¹' shade C ρ c)) →
      ∃ B, IsOpen B ∧ down x ∈ B ∧ B ⊆ G ∧ IsPreconnected (B \ shade C ρ c) := by
    intro x O hO hxG h
    obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1
      (inter_mem hO ((hG.preimage hcont).mem_nhds hxG))
    refine ⟨down '' Metric.ball x r, isOpenQuotientMap_down.isOpenMap _ Metric.isOpen_ball,
      mem_image_of_mem _ (Metric.mem_ball_self hr), ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact (hrO hz).2
    · rw [← image_sdiff_preimage]
      exact (h r hr (hrO.trans inter_subset_left)).image _ hcont.continuousOn
  intro p hp
  by_cases hpD : p ∈ shade C ρ c
  · obtain ⟨x, hx, rfl⟩ := hpD
    refine key x _ (hnear x hx) hp fun r _ hsub => ?_
    have h1 : Metric.ball x r \ down ⁻¹' shade C ρ c =
        Metric.ball x r \ (down ⁻¹' shade C ρ c ∩ Metric.ball x r) := by
      rw [inter_comm, sdiff_self_inter]
    rw [h1]
    exact locd_isPreconnected_diff_of_subset Metric.isOpen_ball hd
      (fun z hz => mem_of_near (hsub hz.2) hz.1)
      (hcon _ Metric.isOpen_ball (convex_ball x r).isPreconnected)
  · obtain ⟨x, rfl⟩ := isOpenQuotientMap_down.surjective p
    refine key x (down ⁻¹' (shade C ρ c)ᶜ) ((hD.isOpen_compl.preimage hcont).mem_nhds hpD) hp
      fun r _ hsub => ?_
    rw [sdiff_eq_left.2 (disjoint_left.2 fun z hz hz' => hsub hz hz')]
    exact (convex_ball x r).isPreconnected

theorem null_shade {C : Set M.LState} (h0 : (Measure.addHaar : Measure M.LState) C = 0) {ρ : ℝ}
    (hρ : 0 < ρ) (c : M.LState) :
    (Measure.addHaar : Measure M.LState) (down ⁻¹' shade C ρ c) = 0 := by
  refine measure_null_of_locally_null _ fun x hx => ?_
  obtain ⟨x', ⟨h1, h2⟩, h3⟩ := id hx
  obtain ⟨h4, h5⟩ := down_eq h3.symm
  obtain ⟨g, hg⟩ : ∃ g : M.LState, ∀ z, z + g = (z.1 + (-x.1 + x'.1), z.2) :=
    ⟨(-x.1 + x'.1, 0), fun z => Prod.ext rfl (add_zero z.2)⟩
  have hcont : Continuous fun z : M.LState => z + g := continuous_id.add continuous_const
  have hx' : x + g = x' := by
    rw [hg]; exact Prod.ext (add_neg_cancel_left x.1 x'.1) h5
  refine ⟨down ⁻¹' shade C ρ c ∩ (fun z : M.LState => z + g) ⁻¹' Metric.ball c (ρ / 2),
    inter_mem_nhdsWithin _ (hcont.continuousAt.preimage_mem_nhds ?_), ?_⟩
  · rw [hx']
    refine Metric.isOpen_ball.mem_nhds ?_
    have := Metric.mem_closedBall.1 h2
    rw [Metric.mem_ball]; linarith
  · refine measure_mono_null (t := (fun z : M.LState => z + g) ⁻¹' C) ?_ ?_
    · rintro z ⟨hz, hz'⟩
      have h6 : z + g ∈ Metric.ball c (ρ / 2) := hz'
      have h7 : down (z + g) ∈ shade C ρ c := by
        rw [hg, down_add h4]
        exact hz
      have h8 : z + g ∈ C := mem_of_near h6 h7
      exact h8
    · have : MeasurableAdd M.LState :=
        ⟨fun u => (continuous_const.add continuous_id).measurable,
          fun u => (continuous_id.add continuous_const).measurable⟩
      exact (measure_preimage_add_right (Measure.addHaar : Measure M.LState) g C).trans h0

/-- A point of the phase space outside of all the sets `shade` has a lift outside of all the given
closed sets. -/
theorem exists_good_lift {C : ℕ → Set M.LState} (hC : ∀ k, IsClosed (C k)) (q₀ : Conf ι ν)
    (V : M.velSpace) (hx : ∀ (k : ℕ) (ρ : ℚ) (m : ℕ), (0 : ℝ) < ρ →
      down ((q₀, V) : M.LState) ∉ shade (C k) ρ (TopologicalSpace.denseSeq M.LState m)) :
    ∃ h ∈ M.utranslations, ∀ k, ((q₀ + h, V) : M.LState) ∉ C k := by
  by_contra hcon
  push Not at hcon
  have hcl := cross_isClosed_utranslations (M := M)
  have : CompleteSpace M.utranslations := hcl.completeSpace_coe
  have hc : Continuous fun h : M.utranslations => ((q₀ + h.1, V) : M.LState) := by fun_prop
  obtain ⟨k, h₀, hh₀⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun k => {h : M.utranslations | ((q₀ + h.1, V) : M.LState) ∈ C k})
    (fun k => (hC k).preimage hc) (eq_univ_of_forall fun h => mem_iUnion.2 (hcon h.1 h.2))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hh₀)
  obtain ⟨ρ, hρ, hρε⟩ := exists_rat_btwn hε
  obtain ⟨m, hm⟩ := (TopologicalSpace.denseRange_denseSeq M.LState).exists_dist_lt
    ((q₀ + h₀.1, V) : M.LState) (show (0 : ℝ) < ρ / 4 by linarith)
  refine hx k ρ m hρ ⟨(q₀ + h₀.1, V), ⟨fun h hh hn => ?_, Metric.mem_closedBall.2 hm.le⟩,
    down_add h₀.2 (q₀, V)⟩
  have h1 : (⟨h₀.1 + h, M.utranslations.add_mem h₀.2 hh⟩ : M.utranslations) ∈ Metric.ball h₀ ε := by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
    simpa using hn.trans_lt hρε
  have h2 : ((q₀ + (h₀.1 + h), V) : M.LState) ∈ C k := hball h1
  rwa [← add_assoc] at h2

/-! ### The states of energy `1/2` and the cone over them -/

theorem massNorm_unit (x : M.EPhase) : M.massNorm x.1.2.1 = 1 := by
  have h := x.2
  have h1 : M.massInner x.1.2.1 x.1.2.1 = 1 := by unfold kinetic at h; linarith
  rw [massNorm, h1, Real.sqrt_one]

theorem vel_ne_zero (x : M.EPhase) : x.1.2 ≠ 0 := by
  intro h
  have h1 := massNorm_unit x
  rw [h] at h1
  simp [massNorm, massInner] at h1

/-- The state of energy `1/2` with the speed `s`. -/
@[expose] def cone (x : M.EPhase) (s : ℝ) : M.UPhase := (x.1.1, s • x.1.2)

variable (M) in
/-- The state with the velocity normalized. -/
@[expose] noncomputable def unit (y : M.UPhase) : M.UPhase := (y.1, M.toUnitSpeed y.2)

theorem continuous_cone : Continuous fun p : M.EPhase × ℝ => cone p.1 p.2 := by
  unfold cone; fun_prop

theorem unit_cone (x : M.EPhase) {s : ℝ} (hs : 0 < s) : unit M (cone x s) = x.1 := by
  refine Prod.ext rfl ?_
  change M.toUnitSpeed (s • x.1.2) = x.1.2
  rw [Brid.toUnitSpeed_smul hs, toUnitSpeed, massNorm_unit, inv_one, one_smul]

theorem massNorm_cone (x : M.EPhase) {s : ℝ} (hs : 0 < s) : M.massNorm (cone x s).2.1 = s := by
  change M.massNorm (s • x.1.2.1) = s
  rw [Tran.massNorm_smul hs, massNorm_unit, mul_one]

theorem massNorm_pos' {y : M.UPhase} (hy : y.2 ≠ 0) : 0 < M.massNorm y.2.1 :=
  Tran.massNorm_pos fun h => hy (Subtype.ext h)

theorem kinetic_unit {y : M.UPhase} (hy : y.2 ≠ 0) : M.kinetic (unit M y).2.1 = 1 / 2 := by
  have h1 : 0 < M.massInner y.2.1 y.2.1 := mInner_self_pos fun h => hy (Subtype.ext h)
  have h2 : M.massNorm y.2.1 * M.massNorm y.2.1 = M.massInner y.2.1 y.2.1 :=
    Real.mul_self_sqrt h1.le
  have h3 := (massNorm_pos' hy).ne'
  change M.kinetic ((M.massNorm y.2.1)⁻¹ • y.2.1) = 1 / 2
  rw [kinetic, mInner_smul_left, mInner_smul_right, ← h2]
  field_simp

theorem cone_unit {y : M.UPhase} (hy : y.2 ≠ 0) :
    cone ⟨unit M y, kinetic_unit hy⟩ (M.massNorm y.2.1) = y := by
  refine Prod.ext rfl ?_
  change M.massNorm y.2.1 • ((M.massNorm y.2.1)⁻¹ • y.2) = y.2
  exact smul_inv_smul₀ (massNorm_pos' hy).ne' _

theorem continuous_massNorm : Continuous fun y : M.UPhase => M.massNorm y.2.1 := by
  exact Real.continuous_sqrt.comp ((continuous_mInner_self M).comp
    (continuous_subtypeVal.comp continuous_snd))

theorem continuousOn_unit : ContinuousOn (unit M) {y | y.2 ≠ 0} := by
  have h : ContinuousOn (fun y : M.UPhase => (M.massNorm y.2.1)⁻¹) {y | y.2 ≠ 0} :=
    continuous_massNorm.continuousOn.inv₀ fun y hy => (massNorm_pos' hy).ne'
  exact continuous_fst.continuousOn.prodMk (h.smul continuous_snd.continuousOn)

/-- The states over `G` with a speed between `a` and `b`. -/
@[expose] def coneOver (G : Set M.EPhase) (a b : ℝ) : Set M.UPhase :=
  (fun p : M.EPhase × ℝ => cone p.1 p.2) '' G ×ˢ Ioo a b

theorem isPreconnected_coneOver {G : Set M.EPhase} (hG : IsPreconnected G) (a b : ℝ) :
    IsPreconnected (coneOver G a b) :=
  (hG.prod isPreconnected_Ioo).image _ continuous_cone.continuousOn

theorem isOpen_coneOver {G : Set M.EPhase} (hG : IsOpen G) {a b : ℝ} (ha : 0 < a) :
    IsOpen (coneOver G a b) := by
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hG
  have h1 : IsOpen {y : M.UPhase | y.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have h2 := (continuousOn_unit (M := M)).isOpen_inter_preimage h1 hO
  have h3 : IsOpen {y : M.UPhase | M.massNorm y.2.1 ∈ Ioo a b} :=
    isOpen_Ioo.preimage continuous_massNorm
  convert h2.inter h3 using 1
  ext y
  constructor
  · rintro ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩
    have hs0 : 0 < s := ha.trans hs.1
    refine ⟨⟨smul_ne_zero hs0.ne' (vel_ne_zero x), ?_⟩, ?_⟩
    · change unit M (cone x s) ∈ O
      rw [unit_cone x hs0]; exact hx
    · change M.massNorm (cone x s).2.1 ∈ Ioo a b
      rw [massNorm_cone x hs0]; exact hs
  · rintro ⟨⟨hy, hyO⟩, hs⟩
    exact ⟨(⟨unit M y, kinetic_unit hy⟩, M.massNorm y.2.1), ⟨hyO, hs⟩, cone_unit hy⟩

/-! ### The slim sets in the energy surface -/

/-- The states of energy `1/2` that lie in `C` with every speed from `a` to `b`. -/
@[expose] def slimAt (C : Set M.UPhase) (a b : ℝ) : Set M.EPhase :=
  {x | ∀ s ∈ Icc a b, cone x s ∈ C}

theorem isClosed_slimAt {C : Set M.UPhase} (hC : IsClosed C) (a b : ℝ) :
    IsClosed (slimAt C a b) := by
  have h : slimAt C a b = ⋂ s ∈ Icc a b, (fun x : M.EPhase => cone x s) ⁻¹' C := by
    ext x; simp [slimAt]
  rw [h]
  refine isClosed_biInter fun s _ => hC.preimage ?_
  exact continuous_cone.comp (continuous_id.prodMk continuous_const)

theorem exists_speed_of_notMem {C : Set M.UPhase} (hC : IsClosed C) {a b : ℝ} (hab : a < b)
    {x : M.EPhase} (hx : x ∉ slimAt C a b) : ∃ s ∈ Ioo a b, cone x s ∉ C := by
  have h1 : ∃ s ∈ Icc a b, cone x s ∉ C := by
    by_contra h
    push Not at h
    exact hx h
  obtain ⟨s, hs, hsC⟩ := h1
  have h2 : IsOpen {s : ℝ | cone x s ∉ C} :=
    (hC.preimage (continuous_cone.comp (continuous_const.prodMk continuous_id))).isOpen_compl
  rw [← closure_Ioo hab.ne] at hs
  obtain ⟨u, hu1, hu2⟩ := mem_closure_iff.1 hs _ h2 hsC
  exact ⟨u, hu2, hu1⟩

theorem isCodimTwo_slimAt {C : Set M.UPhase} (hC : IsCodimTwo C) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) : IsCodimTwo (slimAt C a b) := by
  obtain ⟨hcl, hint, hcon⟩ := hC
  refine ⟨isClosed_slimAt hcl a b, ?_, fun G hG hGc => ?_⟩
  · by_contra hne
    obtain ⟨x, hx⟩ : (interior (slimAt C a b)).Nonempty := nonempty_iff_ne_empty.2 hne
    obtain ⟨s, hs⟩ := nonempty_Ioo.2 hab
    have h1 : coneOver (interior (slimAt C a b)) a b ⊆ C := by
      rintro _ ⟨⟨y, u⟩, ⟨hy, hu⟩, rfl⟩
      exact interior_subset hy u ⟨hu.1.le, hu.2.le⟩
    have h2 := interior_maximal h1 (isOpen_coneOver isOpen_interior ha)
    rw [hint] at h2
    exact h2 ⟨(x, s), ⟨hx, hs⟩, rfl⟩
  · have h1 := hcon _ (isOpen_coneOver (b := b) hG ha) (isPreconnected_coneOver hGc a b)
    have h2 := h1.image (unit M) (continuousOn_unit.mono (by
      rintro _ ⟨⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩, -⟩
      exact smul_ne_zero (ha.trans hs.1).ne' (vel_ne_zero x)))
    have hind : IsInducing (Subtype.val : M.EPhase → M.UPhase) := ⟨rfl⟩
    refine hind.isPreconnected_image.1 ?_
    convert h2 using 1
    ext y
    constructor
    · rintro ⟨x, ⟨hxG, hx⟩, rfl⟩
      obtain ⟨s, hs, hsC⟩ := exists_speed_of_notMem hcl hab hx
      exact ⟨cone x s, ⟨⟨(x, s), ⟨hxG, hs⟩, rfl⟩, hsC⟩, unit_cone x (ha.trans hs.1)⟩
    · rintro ⟨_, ⟨⟨⟨x, s⟩, ⟨hxG, hs⟩, rfl⟩, hsC⟩, rfl⟩
      exact ⟨x, ⟨hxG, fun h => hsC (h s ⟨hs.1.le, hs.2.le⟩)⟩, (unit_cone x (ha.trans hs.1)).symm⟩

theorem null_slimAt (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {D : Set M.UPhase} (hD : IsClosed D)
    (h0 : (Measure.addHaar : Measure M.LState) (down ⁻¹' D) = 0) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) : M.uliouville (Subtype.val '' slimAt D a b) = 0 := by
  have hS : IsClosed {x : M.UPhase | M.kinetic x.2.1 = 1 / 2} :=
    isClosed_eq (continuous_const.mul ((continuous_mInner_self M).comp
      (continuous_subtypeVal.comp continuous_snd))) continuous_const
  have hB : MeasurableSet (Subtype.val '' slimAt D a b : Set M.UPhase) :=
    (hS.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_slimAt hD a b)).measurableSet
  rw [uliouville_null_iff hν hN hB]
  refine measure_mono_null (t := ⋃ r : {r : ℚ // (0 : ℝ) < r},
    (fun y : M.LState => ((y.1, (r.1 : ℝ) • y.2) : M.LState)) ⁻¹' (down ⁻¹' D)) ?_
    (measure_iUnion_null fun r => ?_)
  · rintro y ⟨⟨-, hy⟩, x, hx, hxy⟩
    have hm : 0 < M.massNorm y.2.1 := massNorm_pos' (y := down y) hy
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (div_lt_div_of_pos_right hab hm)
    have hr0 : (0 : ℝ) < r := (div_pos ha hm).trans hr1
    refine mem_iUnion.2 ⟨⟨r, hr0⟩, ?_⟩
    have h2 := hx (r * M.massNorm y.2.1) ⟨((div_lt_iff₀ hm).1 hr1).le, ((lt_div_iff₀ hm).1 hr2).le⟩
    have h3 : cone x (r * M.massNorm y.2.1) = down ((y.1, (r : ℝ) • y.2) : M.LState) := by
      unfold cone
      rw [hxy]
      refine Prod.ext rfl ?_
      change (r * M.massNorm y.2.1) • ((M.massNorm y.2.1)⁻¹ • y.2) = (r : ℝ) • y.2
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hm.ne', mul_one]
    rw [h3] at h2
    exact h2
  · obtain ⟨f, hf⟩ := Tran.exists_speedEquiv M r.2.ne'
    have h2 := Tran.null_preimage f h0
    convert h2 using 2
    ext y
    change _ ↔ down (f y) ∈ D
    rw [hf]
    rfl

/-- A state of energy `1/2` outside of all the sets `slimAt` has a speed with which it lies outside
of all the given closed sets. -/
theorem exists_good_speed {C : ℕ → Set M.UPhase} (hC : ∀ k, IsClosed (C k)) {x : M.EPhase}
    (hx : ∀ (k : ℕ) (a b : ℚ), (0 : ℝ) < a → (a : ℝ) < b → x ∉ slimAt (C k) a b) :
    ∃ s > (0 : ℝ), ∀ k, cone x s ∉ C k := by
  by_contra hcon
  push Not at hcon
  have hc : Continuous fun s : ℝ => cone x s :=
    continuous_cone.comp (continuous_const.prodMk continuous_id)
  obtain ⟨k, t, ht⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun k => {t : ℝ | cone x (Real.exp t) ∈ C k})
    (fun k => (hC k).preimage (hc.comp Real.continuous_exp))
    (eq_univ_of_forall fun t => mem_iUnion.2 (hcon _ (Real.exp_pos t)))
  have h1 : ∀ᶠ s in 𝓝 (Real.exp t), 0 < s ∧ cone x s ∈ C k := by
    have h2 : Tendsto Real.log (𝓝 (Real.exp t)) (𝓝 t) := by
      have := (Real.continuousAt_log (Real.exp_pos t).ne').tendsto
      rwa [Real.log_exp] at this
    filter_upwards [h2 (mem_interior_iff_mem_nhds.1 ht), lt_mem_nhds (Real.exp_pos t)] with s h3 h4
    refine ⟨h4, ?_⟩
    have h5 : cone x (Real.exp (Real.log s)) ∈ C k := h3
    rwa [Real.exp_log h4] at h5
  obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 h1
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hlu.1
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn hlu.2
  refine hx k a b (hsub ⟨ha1, ha2.trans hlu.2⟩).1 (ha2.trans hb1) fun s hs => ?_
  exact (hsub ⟨ha1.trans_le hs.1, hs.2.trans_lt hb2⟩).2

/-- **Two-sided slimness in the phase space of energy `1/2`**, from the statement for the lifted
states of all speeds. -/
theorem phaseSlimness (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) (h : M.LiftedSlimness) :
    M.TwoSidedSlimness := by
  obtain ⟨P, C, hP, hPH, hC, hgood⟩ := h
  have : Nonempty {ρ : ℚ // (0 : ℝ) < ρ} := ⟨⟨1, by norm_num⟩⟩
  let J := (ℕ × {ρ : ℚ // (0 : ℝ) < ρ} × ℕ) × {p : ℚ × ℚ // (0 : ℝ) < p.1 ∧ (p.1 : ℝ) < p.2}
  have : Nonempty J := ⟨((0, ⟨1, by norm_num⟩, 0), ⟨(1, 2), by norm_num, by norm_num⟩)⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat J
  let D : ℕ × {ρ : ℚ // (0 : ℝ) < ρ} × ℕ → Set M.UPhase := fun j =>
    shade (C j.1) (j.2.1.1 : ℝ) (TopologicalSpace.denseSeq M.LState j.2.2)
  have hD : ∀ j, IsCodimTwo (D j) := fun j => isCodimTwo_shade (hC _).1 j.2.1.2 _
  refine ⟨P, fun j => slimAt (D (f j).1) (f j).2.1.1 (f j).2.1.2, hP, hPH, fun j => ⟨?_, ?_⟩, ?_⟩
  · exact isCodimTwo_slimAt (hD _) (f j).2.2.1 (f j).2.2.2
  · exact null_slimAt hν hN (hD _).1 (null_shade (hC _).2 (f j).1.2.1.2 _) (f j).2.2.1 (f j).2.2.2
  intro y hyC hyP q₀ hq₀ hstr
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ × {ρ : ℚ // (0 : ℝ) < ρ} × ℕ)
  obtain ⟨s, hs, hsD⟩ := exists_good_speed (C := fun i => D (g i)) (x := y) (fun i => (hD _).1) (by
    intro i a b ha hab
    obtain ⟨j, hj⟩ := hf (g i, ⟨(a, b), ha, hab⟩)
    have := hyC j
    simpa only [hj] using this)
  obtain ⟨h, hh, hhC⟩ := exists_good_lift (fun k => (hC k).1.1) q₀ (s • y.1.2) (by
    intro k ρ m hρ hmem
    obtain ⟨i, hi⟩ := hg (k, ⟨ρ, hρ⟩, m)
    refine hsD i ?_
    rw [hi]
    have e1 : down ((q₀, s • y.1.2) : M.LState) = cone y s := Prod.ext hq₀ rfl
    rwa [e1] at hmem)
  have hv0 : y.1.2 ≠ 0 := vel_ne_zero y
  obtain ⟨h1, h2⟩ := hgood (q₀ + h, s • y.1.2)
    ⟨Tran.ustrict_translation hh hstr, smul_ne_zero hs.ne' hv0⟩
    (fun H hH hm => hyP H hH ((H.smul_mem_iff hs.ne').1 hm)) hhC
  constructor
  · have h3 := Msin.msin_atMostOne_smul (inv_pos.2 hs)
      (Inva.atMostOne_translation (M.utranslations.neg_mem hh) h1)
    have h4 : ((q₀ + h + -h, s⁻¹ • s • y.1.2) : M.LState) = (q₀, y.1.2) :=
      Prod.ext (add_neg_cancel_right _ _) (inv_smul_smul₀ hs.ne' _)
    exact h4 ▸ h3
  · intro q v h0 hqv
    obtain ⟨hq0, hv0⟩ := Prod.mk.inj h0
    have h3 := h2 (fun t => q (s * t) + h) (fun t => s • v (s * t))
      (by simp only [mul_zero, hq0, hv0]; rfl) (by
        rcases hqv with hr | ⟨t₀, ht₀⟩
        · refine Or.inl ((regularOn_iff _ _ _).2 fun t _ => ?_)
          exact Tran.regularAt_translation hh
            (Msin.msin_regularAt_scale hs ((regularOn_iff _ _ _).1 hr _ (mem_univ _)))
        · refine Or.inr ⟨s⁻¹ * t₀, Inva.isSingularTrajectory_translation hh
            (Msin.msin_singular_scale hs ?_)⟩
          rwa [mul_inv_cancel_left₀ hs.ne'])
    exact h3.imp
      (fun h4 => Inva.richForward_of_scale hs (Inva.richForward_of_translation hh h4))
      (fun h4 => Inva.richBackward_of_scale hs (Inva.richBackward_of_translation hh h4))

end Phsl

alias twoSidedSlimness_of_lifted := Phsl.phaseSlimness

end Model

end HardBallsBox
