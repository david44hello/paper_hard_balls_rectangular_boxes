-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.TailBase
public import HardBallsBox.Proofs.DistBase
public import HardBallsBox.Proofs.TwoPoint
public import HardBallsBox.Proofs.Counting
public import HardBallsBox.Proofs.PhaseNull
public import HardBallsBox.Proofs.PhaseCompare
public import HardBallsBox.Proofs.FlowMeasure
public import HardBallsBox.Proofs.WallTransport
public import HardBallsBox.Proofs.RankFamily
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-!
# Almost every orbit visits a given open set of positions

The flow is mixing, so for almost every state the position is, up to common translations and
periods, in a small open set at infinitely many of the given times. The common drift is independent
of the internal motion, and for almost every drift the common position is near a given point at
infinitely many of these times.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {ν : ℕ} {M : Model ι ν}

namespace Avoi

open Rfam Tran Liou Brid

/-! ### Mixing along a sequence of times -/

theorem mixing_visits {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T)
    (hmix : MixingFlow M.uliouville T) {O' : Set M.UPhase} (hO' : MeasurableSet O')
    (h0 : M.uliouville O' ≠ 0) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    ∀ᵐ z ∂M.uliouville, ∀ J : ℕ, ∃ j ≥ J, T (t j) z ∈ O' := by
  rw [ae_all_iff]
  intro J
  set A : Set M.UPhase := ⋂ j : ℕ, {z | J ≤ j → T (t j) z ∉ O'} with hA
  have hAm : MeasurableSet A := MeasurableSet.iInter fun j => by
    by_cases hj : J ≤ j
    · simp only [hj, forall_const]
      exact (flo_measurable hT (t j) hO').compl
    · simp [hj]
  have h1 := (hmix A O' hAm hO').comp ht
  have h2 : ∀ᶠ j in atTop, M.uliouville (A ∩ T (t j) ⁻¹' O') = 0 := by
    filter_upwards [eventually_ge_atTop J] with j hj
    have : A ∩ T (t j) ⁻¹' O' = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro z ⟨hz, hz'⟩
      exact mem_iInter.1 hz j hj hz'
    rw [this, measure_empty]
  have h3 : M.uliouville A * M.uliouville O' = 0 :=
    tendsto_nhds_unique h1 ((tendsto_congr' h2).2 tendsto_const_nhds)
  have h4 := (mul_eq_zero.1 h3).resolve_right h0
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h4] with z hz
  by_contra hcon
  push Not at hcon
  exact hz (mem_iInter.2 fun j hj => hcon j hj)

/-- The same for the lifted states, with their own speeds. -/
theorem speed_visits (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {T : ℝ → M.UPhase → M.UPhase}
    (hT : M.IsUBilliardFlow T) (hmix : MixingFlow M.uliouville T) {O' : Set M.UPhase}
    (hO' : MeasurableSet O') (h0 : M.uliouville O' ≠ 0) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    ∀ᵐ y ∂(Measure.addHaar : Measure M.LState), y ∈ M.interiorStates →
      ∀ J : ℕ, ∃ j ≥ J, T (M.massNorm y.2.1 * t j) (M.toPhase y) ∈ O' := by
  let R : M.UPhase → ℝ → Prop := fun z s => 0 < s → ∀ J : ℕ, ∃ j ≥ J, T (s * t j) z ∈ O'
  have hRm : MeasurableSet {p : M.UPhase × ℝ | R p.1 p.2} := by
    have h1 : {p : M.UPhase × ℝ | R p.1 p.2} = {p | 0 < p.2}ᶜ ∪
        ⋂ J : ℕ, ⋃ j : ℕ, {p | j ≥ J ∧ T (p.2 * t j) p.1 ∈ O'} := by
      ext p
      simp only [R, mem_union, mem_compl_iff, mem_ofPred_eq, mem_iInter, mem_iUnion]
      tauto
    rw [h1]
    refine (measurableSet_lt measurable_const measurable_snd).compl.union
      (MeasurableSet.iInter fun J => MeasurableSet.iUnion fun j => ?_)
    by_cases hj : j ≥ J
    · simp only [hj, true_and]
      have h2 : Measurable fun p : M.UPhase × ℝ => T (p.2 * t j) p.1 :=
        hT.measurable.comp ((measurable_snd.mul_const _).prodMk measurable_fst)
      exact h2 hO'
    · simp [hj]
  have h1 : ∀ᵐ z ∂M.uliouville, ∀ᵐ s ∂(volume : Measure ℝ), R z s := by
    rw [Measure.ae_ae_comm hRm]
    refine Eventually.of_forall fun s => ?_
    by_cases hs : 0 < s
    · filter_upwards [mixing_visits hT hmix hO' h0 (ht.const_mul_atTop hs)] with z hz _ using hz
    · exact Eventually.of_forall fun z hz => absurd hz hs
  have h2 := ae_lift hν hN h1
  -- scaling of the speed
  have h3 : ∀ᵐ y ∂(Measure.addHaar : Measure M.LState), ∀ᵐ l ∂(volume : Measure ℝ),
      y ∈ M.interiorStates → R (M.toPhase y) (l * M.massNorm y.2.1) := by
    filter_upwards [h2] with y hy
    by_cases hyi : y ∈ M.interiorStates
    · have hs : M.massNorm y.2.1 ≠ 0 := (massNorm_pos fun h => hyi.2 (Subtype.ext h)).ne'
      have h4 := hy hyi
      rw [ae_iff] at h4 ⊢
      have h5 := Real.volume_preimage_mul_right hs {s | ¬ R (M.toPhase y) s}
      rw [h4, mul_zero] at h5
      refine measure_mono_null (fun l hl => ?_) h5
      simp only [mem_ofPred_eq, Classical.not_imp] at hl
      exact hl.2
    · exact Eventually.of_forall fun l hl => absurd hl hyi
  have hmeas : MeasurableSet {p : M.LState × ℝ |
      p.1 ∈ M.interiorStates → R (M.toPhase p.1) (p.2 * M.massNorm p.1.2.1)} := by
    have h4 : Measurable fun p : M.LState × ℝ => (M.toPhase p.1, p.2 * M.massNorm p.1.2.1) :=
      (measurable_toPhase.comp measurable_fst).prodMk
        (measurable_snd.mul (measurable_massNorm.comp measurable_fst))
    have h5 : {p : M.LState × ℝ |
        p.1 ∈ M.interiorStates → R (M.toPhase p.1) (p.2 * M.massNorm p.1.2.1)} =
        (Prod.fst ⁻¹' M.interiorStates)ᶜ ∪ (fun p : M.LState × ℝ =>
          (M.toPhase p.1, p.2 * M.massNorm p.1.2.1)) ⁻¹' {p | R p.1 p.2} := by
      ext p
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage]
      tauto
    rw [h5]
    exact (measurable_fst isOpen_interiorStates.measurableSet).compl.union (h4 hRm)
  rw [Measure.ae_ae_comm (p := fun (y : M.LState) (l : ℝ) =>
    y ∈ M.interiorStates → R (M.toPhase y) (l * M.massNorm y.2.1)) hmeas] at h3
  obtain ⟨l, hl, hl0⟩ : ∃ l : ℝ, (∀ᵐ y ∂(Measure.addHaar : Measure M.LState),
      y ∈ M.interiorStates → R (M.toPhase y) (l * M.massNorm y.2.1)) ∧ 0 < l := by
    by_contra hcon
    push Not at hcon
    have h4 : volume (Ioi (0 : ℝ)) = 0 := by
      refine measure_mono_null (fun l hl => ?_) (ae_iff.1 h3)
      intro h5
      exact absurd (hcon l h5) (not_le.2 hl)
    simp at h4
  obtain ⟨f, hf⟩ := exists_speedEquiv M (inv_ne_zero hl0.ne')
  filter_upwards [ae_comp f hl] with y hy hyi J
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
    rw [Submodule.coe_smul, massNorm_smul hli, ← mul_assoc, mul_inv_cancel₀ hl0.ne', one_mul]
  simp only [R] at h6
  rw [h7, h8] at h6
  exact h6 (massNorm_pos fun h => hyi.2 (Subtype.ext h)) J

/-! ### Common drifts -/

variable (M) in
/-- The common translation of all balls by the vector `b` along the axes without walls. -/
@[expose] noncomputable def common : EuclideanSpace ℝ (Fin ν) →L[ℝ] Conf ι ν :=
  LinearMap.toContinuousLinearMap
    { toFun := fun b _ => WithLp.toLp 2 fun s => if s ∈ M.box then 0 else b s
      map_add' := fun b b' => by
        funext i
        ext s
        by_cases hs : s ∈ M.box <;> simp [hs]
      map_smul' := fun a b => by
        funext i
        ext s
        by_cases hs : s ∈ M.box <;> simp [hs] }

theorem common_apply (b : EuclideanSpace ℝ (Fin ν)) (i : ι) (s : Fin ν) :
    common M b i s = if s ∈ M.box then 0 else b s := rfl

theorem relVel_common (e : M.Symbol) (b : EuclideanSpace ℝ (Fin ν)) : e.relVel (common M b) = 0 := by
  ext s
  rw [relVel_apply, common_apply, common_apply]
  by_cases hs : s ∈ M.box
  · simp [hs]
  · simp [hs, e.parity s hs]

theorem sameRel_common (V : Conf ι ν) (b : EuclideanSpace ℝ (Fin ν)) :
    SameRel M V (V + common M b) := fun e => by
  rw [map_add, relVel_common, add_zero]

/-- A common drift changes the state along the orbit only by the drift. -/
theorem endState_common (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ)
    (c d : EuclideanSpace ℝ (Fin ν)), endState (q + common M c) (V + common M d) s l =
      ((endState q V s l).1 + common M (c + totalTime s l • d), (endState q V s l).2 + common M d) := by
  induction l with
  | nil =>
    intro q V s c d
    simp only [endState, stab_totalTime_nil, map_add, map_smul, smul_add]
    ext1
    · simp only
      abel
    · rfl
  | cons a l ih =>
    intro q V s c d
    have h1 : q + common M c + s • (V + common M d) = q + s • V + common M (c + s • d) := by
      rw [map_add, map_smul, smul_add]
      abel
    have h2 : a.1.out (q + s • V + common M (c + s • d)) (V + common M d) =
        a.1.out (q + s • V) V + common M d := by
      rw [Contact.out, Contact.out, ← (sameRel_common (q + s • V) (c + s • d)).rel a.1, refl_apply,
        refl_apply, map_add, relVel_common, add_zero]
      abel
    rw [endState, h1, h2, ih, totalTime_cons]
    simp only [endState]
    rw [add_assoc c, ← add_smul]

theorem internal_add_common (V : Conf ι ν) :
    ∃ m : EuclideanSpace ℝ (Fin ν), V = (M.internal V).1 + common M m := by
  refine ⟨WithLp.toLp 2 fun s => (∑ j, M.mass j * V j s) / ∑ j, M.mass j, ?_⟩
  funext i
  ext s
  change V i s = (V i s - if s ∈ M.box then 0 else (∑ j, M.mass j * V j s) / ∑ j, M.mass j) +
    common M _ i s
  rw [common_apply]
  by_cases hs : s ∈ M.box <;> simp [hs]

variable (M) in
/-- The removal of the common drift as a linear map. -/
@[expose] noncomputable def restLin : (Conf ι ν × Conf ι ν) →ₗ[ℝ] M.LState where
  toFun x := M.restState x
  map_add' x y := by
    refine Prod.ext rfl (Subtype.ext ?_)
    funext i
    ext s
    change (x.2 + y.2) i s - _ = (x.2 i s - _) + (y.2 i s - _)
    by_cases hs : s ∈ M.box
    · simp [hs]
    · simp only [hs, if_false, Prod.snd_add, Pi.add_apply, PiLp.add_apply, mul_add,
        Finset.sum_add_distrib, add_div]
      ring
  map_smul' c x := by
    refine Prod.ext rfl (Subtype.ext ?_)
    funext i
    ext s
    change (c • x.2) i s - _ = c * (x.2 i s - _)
    by_cases hs : s ∈ M.box
    · simp [hs]
    · simp only [hs, if_false, Prod.smul_snd, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
        mul_left_comm _ c, ← Finset.mul_sum, mul_div_assoc]
      ring

theorem restLin_surjective : Function.Surjective (restLin M) := by
  intro y
  refine ⟨(y.1, y.2.1), Prod.ext rfl (Subtype.ext ?_)⟩
  funext i
  ext s
  change y.2.1 i s - (if s ∈ M.box then 0 else (∑ j, M.mass j * y.2.1 j s) / ∑ j, M.mass j) = _
  by_cases hs : s ∈ M.box
  · simp [hs]
  · have h := y.2.2 s hs
    simp only [hs, if_false]
    rw [h, zero_div, sub_zero]

theorem ae_restState {P : M.LState → Prop} (h : ∀ᵐ y ∂(Measure.addHaar : Measure M.LState), P y) :
    ∀ᵐ x ∂(Measure.addHaar : Measure (Conf ι ν × Conf ι ν)), P (M.restState x) := by
  obtain ⟨c, -, hc⟩ := (restLin M).exists_map_addHaar_eq_smul_addHaar
    (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) (Measure.addHaar : Measure M.LState)
    restLin_surjective
  have h1 : ∀ᵐ y ∂((Measure.addHaar : Measure (Conf ι ν × Conf ι ν)).map (restLin M)), P y := by
    rw [hc]
    exact Measure.smul_absolutelyContinuous.ae_le h
  exact ae_of_ae_map (LinearMap.continuous_of_finiteDimensional _).aemeasurable h1

/-! ### Visits of the positions -/

/-- The states whose orbit is regular up to the time `u` and has its position in `O` then. -/
@[expose] def visit (M : Model ι ν) (O : Set (Conf ι ν)) (u : ℝ) : Set (Conf ι ν × Conf ι ν) :=
  {x | x ∈ M.regularTo u ∧ x.1 + (twoPoint M u x).2 ∈ O}

theorem isOpen_visit {O : Set (Conf ι ν)} (hO : IsOpen O) {u : ℝ} (hu : 0 < u) :
    IsOpen (visit M O u) := by
  obtain ⟨h1, h2, -⟩ := twoPoint_props (M := M) hu
  have h3 : ContinuousOn (fun x : Conf ι ν × Conf ι ν => x.1 + (twoPoint M u x).2) (M.regularTo u) :=
    continuousOn_fst.add h2.continuousOn.snd
  exact h3.isOpen_inter_preimage h1 hO

theorem visit_of_follows {O : Set (Conf ι ν)} {x : Conf ι ν × Conf ι ν} (hx : M.UStrict x.1) {s : ℝ}
    {l : List (M.Contact × ℝ)} (hF : Follows x.1 x.2 s l) :
    x ∈ visit M O (totalTime s l) ↔ (endState x.1 x.2 s l).1 ∈ O := by
  rw [visit, mem_ofPred_eq, Twop.twoPoint_eq hF]
  simp only [add_sub_cancel]
  exact ⟨fun h => h.2, fun h => ⟨⟨hx, s, l, hF, rfl⟩, h⟩⟩

theorem mem_of_visit {O : Set (Conf ι ν)} {x : Conf ι ν × Conf ι ν} {u t : ℝ} (hut : u ≤ t)
    (h : x ∈ visit M O u) {q v : ℝ → Conf ι ν} (hq : M.OrbitOf (Icc 0 t) q v x) : q u ∈ O := by
  obtain ⟨⟨hx, s, l, hF, rfl⟩, h2⟩ := h
  have h3 := (visit_of_follows hx hF).1 ⟨⟨hx, s, l, hF, rfl⟩, h2⟩
  obtain ⟨h4, h5⟩ := hq
  subst h5
  rwa [hF.stab_endState_eq (fun τ hτ => h4 τ ⟨hτ.1, hτ.2.trans hut⟩) hx] at h3

/-- The lattice part and the common part of a translation of the unfolded torus. -/
theorem translation_split {h : Conf ι ν} (hh : h ∈ M.utranslations) :
    ∃ (n : ι → Fin ν → ℤ) (c : EuclideanSpace ℝ (Fin ν)),
      h = (fun i => M.shiftVec (n i)) + common M c := by
  obtain ⟨h1, h2⟩ := hh
  choose! n1 hn1 using h1
  choose! c hc using h2
  choose! n2 hn2 using hc
  classical
  refine ⟨fun i s => if s ∈ M.box then n1 s i else n2 s i, WithLp.toLp 2 c, ?_⟩
  funext i
  ext s
  change h i s = ((if s ∈ M.box then n1 s i else n2 s i : ℤ) : ℝ) * M.period s + common M _ i s
  rw [common_apply, period]
  by_cases hs : s ∈ M.box
  · simp only [hs, if_true, add_zero]
    exact hn1 s hs i
  · simp only [hs, if_false]
    rw [hn2 s hs i]
    ring

theorem exists_velocity (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) : ∃ w : M.velSpace, w ≠ 0 := by
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (lt_of_lt_of_le one_lt_two hN)
  let e : M.Symbol := ⟨i, j, fun _ => 1, hij, fun _ _ => rfl⟩
  let s₀ : Fin ν := ⟨0, hν⟩
  refine ⟨⟨e.gen s₀, gen_mem_velSpace e s₀⟩, fun h => ?_⟩
  have h1 : e.gen s₀ = 0 := congrArg Subtype.val h
  have h2 := mInner_gen e (Pi.single i (EuclideanSpace.single s₀ (1 : ℝ)) : Conf ι ν) s₀
  rw [h1, mInner_zero_right] at h2
  simp [e, hij.symm] at h2

/-- For almost every state the position is in `O` at infinitely many times of the sequence. -/
theorem ae_visit (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {T : ℝ → M.UPhase → M.UPhase}
    (hT : M.IsUBilliardFlow T) (hmix : MixingFlow M.uliouville T) {O : Set (Conf ι ν)}
    (hO : IsOpen O) (hinv : M.LatticeInvariant O) (hne : ∃ q ∈ O, M.UStrict q) {u : ℕ → ℝ}
    (hu0 : ∀ j, 0 < u j) (hu : Tendsto u atTop atTop) (J : ℕ) :
    ∀ᵐ x ∂(Measure.addHaar : Measure (Conf ι ν × Conf ι ν)),
      M.UStrict x.1 → ∃ j ≥ J, x ∈ visit M O (u j) := by
  obtain ⟨p₀, hp₀, hp₀s⟩ := hne
  have hstrict : IsOpen {q : Conf ι ν | M.UStrict q} := by
    have := isOpen_avoid (M := M) ∅
    simpa [UStrict] using this
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO p₀ hp₀
  -- a small open set of strict positions
  set D₀ : Set (Conf ι ν) := Metric.ball p₀ (δ / 2) ∩ {q | M.UStrict q} with hD₀
  have hD₀o : IsOpen D₀ := Metric.isOpen_ball.inter hstrict
  have hD₀p : p₀ ∈ D₀ := ⟨Metric.mem_ball_self (half_pos hδ), hp₀s⟩
  have hopenmap : IsOpenMap M.uproj := QuotientAddGroup.isOpenMap_coe
  set O' : Set M.UPhase := {z | z.1 ∈ M.uproj '' D₀} with hO'
  have hO'm : MeasurableSet O' := measurable_fst (hopenmap _ hD₀o).measurableSet
  have hO'0 : M.uliouville O' ≠ 0 := by
    intro h0
    -- a nonzero velocity
    obtain ⟨w, hw⟩ := exists_velocity (M := M) hν hN
    set Y : Set M.LState := {y | y.1 ∈ D₀ ∧ y.2 ≠ 0} ∩ Metric.ball (p₀, w) 1 with hY
    have hYo : IsOpen Y := ((hD₀o.preimage continuous_fst).inter
      (isOpen_ne.preimage continuous_snd)).inter Metric.isOpen_ball
    have hYi : Y ⊆ M.interiorStates := fun y hy => ⟨hy.1.1.2, hy.1.2⟩
    obtain ⟨C, hC, hle⟩ := (Phco.phase_compare hν hN).2 Y hYo.measurableSet
      (Metric.isBounded_ball.subset inter_subset_right) hYi
    have h1 := hle O' hO'm
    rw [h0, mul_zero, nonpos_iff_eq_zero] at h1
    have h2 : Y ∩ M.toPhase ⁻¹' O' = Y := inter_eq_left.2 fun y hy => ⟨y.1, hy.1.1, rfl⟩
    rw [h2] at h1
    exact (hYo.measure_pos (Measure.addHaar : Measure M.LState)
      ⟨(p₀, w), ⟨hD₀p, hw⟩, Metric.mem_ball_self one_pos⟩).ne' h1
  -- the visits of the internal motion
  have hgood : ∀ᵐ y ∂(Measure.addHaar : Measure M.LState), y ∈ M.interiorStates →
      Good T (M.toPhase y) := ae_lift hν hN hT.trajectory
  have hvis := speed_visits hν hN hT hmix hO'm hO'0 hu
  have hnz : ∀ᵐ y ∂(Measure.addHaar : Measure M.LState), y.2 ≠ 0 := by
    have h1 : LinearMap.ker (LinearMap.snd ℝ (Conf ι ν) M.velSpace) ≠ ⊤ := by
      intro h2
      obtain ⟨w, hw⟩ := exists_velocity (M := M) hν hN
      have h3 : ((0, w) : M.LState) ∈ LinearMap.ker (LinearMap.snd ℝ (Conf ι ν) M.velSpace) := by
        rw [h2]
        trivial
      exact hw (LinearMap.mem_ker.1 h3)
    have h2 := Measure.addHaar_submodule (Measure.addHaar : Measure M.LState) _ h1
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with y hy h0
    exact hy (LinearMap.mem_ker.2 h0)
  -- the set of the claim is measurable, and by Fubini a drift may be added
  set S : Set (Conf ι ν × Conf ι ν) := {x | M.UStrict x.1 → ∃ j ≥ J, x ∈ visit M O (u j)} with hS
  have hSm : MeasurableSet S := by
    have h1 : S = (Prod.fst ⁻¹' {q : Conf ι ν | M.UStrict q})ᶜ ∪
        ⋃ j : ℕ, {x | j ≥ J ∧ x ∈ visit M O (u j)} := by
      ext x
      simp only [hS, mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, mem_iUnion]
      tauto
    rw [h1]
    refine (measurable_fst hstrict.measurableSet).compl.union (MeasurableSet.iUnion fun j => ?_)
    by_cases hj : j ≥ J
    · simp only [hj, true_and]
      exact (isOpen_visit hO (hu0 j)).measurableSet
    · simp [hj]
  have hdrift : ∀ᵐ x ∂(Measure.addHaar : Measure (Conf ι ν × Conf ι ν)),
      ∀ᵐ b ∂(volume : Measure (EuclideanSpace ℝ (Fin ν))), (x.1, x.2 + common M b) ∈ S := by
    filter_upwards [ae_restState hgood, ae_restState hvis, ae_restState hnz] with x h1 h2 h3
    by_cases hx : M.UStrict x.1
    swap
    · exact Eventually.of_forall fun b hb => absurd hb hx
    have hyi : M.restState x ∈ M.interiorStates := ⟨hx, h3⟩
    set y := M.restState x with hy
    obtain ⟨q, v, hreg, hq0, hv0, hproj⟩ := exists_lifted h3 (h1 hyi)
    obtain ⟨m, hm⟩ := internal_add_common (M := M) x.2
    -- the times at which the internal position is near `p₀`
    have hfreq : ∃ᶠ j in atTop, ∃ (p : Conf ι ν) (n : ι → Fin ν → ℤ) (c : EuclideanSpace ℝ (Fin ν)),
        p ∈ D₀ ∧ q (u j) = p + ((fun i => M.shiftVec (n i)) + common M c) := by
      rw [frequently_atTop]
      intro J'
      obtain ⟨j, hj, hj'⟩ := h2 hyi J'
      refine ⟨j, hj, ?_⟩
      obtain ⟨p, hp, hp'⟩ := hj'
      rw [← (hproj (u j)).1] at hp'
      have h4 : -p + q (u j) ∈ M.utranslations := QuotientAddGroup.eq.1 hp'
      obtain ⟨n, c, hnc⟩ := translation_split h4
      refine ⟨p, n, c, hp, ?_⟩
      rw [← hnc]
      abel
    obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop hfreq
    choose p n c hp hpc using hP
    -- a small common translation keeps the position in `O`
    obtain ⟨ρ, hρ, hsmall⟩ : ∃ ρ > (0 : ℝ), ∀ z : EuclideanSpace ℝ (Fin ν), ‖z‖ < ρ →
        ‖common M z‖ < δ / 2 := by
      have h4 : ContinuousAt (common M) 0 := (common M).continuous.continuousAt
      obtain ⟨ρ, hρ, h5⟩ := Metric.continuousAt_iff.1 h4 (δ / 2) (half_pos hδ)
      refine ⟨ρ, hρ, fun z hz => ?_⟩
      have := h5 (x := z) (by rwa [dist_zero_right])
      rwa [map_zero, dist_zero_right] at this
    have hper : ∀ s, 0 < M.period s := period_pos
    have hnull := drifts_null hper hρ 0 c (hu.comp hφ.tendsto_atTop)
    have hae : ∀ᵐ b ∂(volume : Measure (EuclideanSpace ℝ (Fin ν))), ∃ᶠ i in atTop,
        ∃ k : Fin ν → ℤ, ‖c i + u (φ i) • (m + b) - WithLp.toLp 2 (fun s => k s * M.period s)‖ < ρ := by
      have h4 : ∀ᵐ b ∂(volume : Measure (EuclideanSpace ℝ (Fin ν))), ∃ᶠ i in atTop,
          ∃ k : Fin ν → ℤ, ‖c i + u (φ i) • b - WithLp.toLp 2 (fun s => k s * M.period s)‖ < ρ := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with b hb
        rw [Filter.Frequently]
        intro h5
        refine hb (h5.mono fun i hi k => ?_)
        push Not at hi
        rw [sub_zero]
        exact hi k
      exact (measurePreserving_add_left volume m).quasiMeasurePreserving.ae h4
    filter_upwards [hae] with b hb _
    obtain ⟨i, ⟨k, hk⟩, hiJ⟩ := (hb.and_eventually (eventually_ge_atTop J)).exists
    refine ⟨φ i, le_trans hiJ (hφ.id_le i), ?_⟩
    -- the word of the internal motion up to this time
    have hstr : M.UStrict (q (u (φ i))) := by
      rw [hpc i, ← add_assoc]
      refine (sameRel_common _ _).ustrict (ustrict_translation ?_ (hp i).2)
      refine ⟨fun s hs a => ⟨n i a s, ?_⟩, fun s hs => ⟨0, fun a => ⟨n i a s, ?_⟩⟩⟩
      · change (n i a s : ℝ) * M.period s = _
        rw [period, if_pos hs]
      · change (n i a s : ℝ) * M.period s = _
        rw [period, if_neg hs, zero_add]
    have hq0s : M.UStrict (q 0) := by rw [hq0]; exact hx
    obtain ⟨s, l, -, hF, hsT, hend, -⟩ := exists_follows_of_regular (hu0 (φ i))
      ((regularOn_iff _ _ _).2 fun τ _ => hreg τ) ((ustrict_iff _).1 hq0s).2
      ((ustrict_iff _).1 hstr).2
    rw [hq0, hv0] at hF hend
    have hV : x.2 + common M b = y.2.1 + common M (m + b) := by
      have h4 : x.2 = y.2.1 + common M m := hm
      rw [h4, map_add, add_assoc]
    have hq' : x.1 = y.1 + common M 0 := by rw [map_zero, add_zero]; rfl
    have hF' : Follows x.1 (x.2 + common M b) s l := by
      rw [hV]
      exact (follows_congr l _ _ _ _ s (fun _ => rfl) (sameRel_common _ _) hF).1
    rw [← hsT]
    rw [visit_of_follows (x := (x.1, x.2 + common M b)) hx hF']
    simp only
    rw [hV, hq', endState_common, hend, hsT, zero_add]
    simp only
    rw [hpc i]
    -- the position is near `p₀`, up to periods
    set z : EuclideanSpace ℝ (Fin ν) :=
      c i + u (φ i) • (m + b) - WithLp.toLp 2 (fun s => k s * M.period s) with hz
    have h5 : p i + common M z ∈ O := by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm]
      have h6 : p i + common M z - p₀ = (p i - p₀) + common M z := by abel
      have h7 : ‖p i - p₀‖ < δ / 2 := by
        rw [← dist_eq_norm]
        exact (hp i).1
      rw [h6]
      linarith [norm_add_le (p i - p₀) (common M z), hsmall z hk]
    classical
    have h6 := hinv (fun a s => n i a s + if s ∈ M.box then 0 else k s) _ h5
    have h7 : (fun a => (p i + common M z) a +
        M.shiftVec (fun s => n i a s + if s ∈ M.box then 0 else k s)) =
        p i + ((fun a => M.shiftVec (n i a)) + common M (c i)) + common M (u (φ i) • (m + b)) := by
      funext a
      ext s
      change p i a s + common M z a s + ((n i a s + if s ∈ M.box then 0 else k s : ℤ) : ℝ) *
        M.period s = p i a s + ((n i a s : ℝ) * M.period s + common M (c i) a s) +
          common M (u (φ i) • (m + b)) a s
      rw [common_apply, common_apply, common_apply]
      by_cases hs : s ∈ M.box
      · simp [hs]
      · simp only [hs, if_false]
        have h8 : z s = c i s + (u (φ i) • (m + b)) s - k s * M.period s := rfl
        rw [h8]
        push_cast
        ring
    rw [h7] at h6
    exact h6
  have hmeas : MeasurableSet {w : (Conf ι ν × Conf ι ν) × EuclideanSpace ℝ (Fin ν) |
      (w.1.1, w.1.2 + common M w.2) ∈ S} := by
    have h1 : Continuous fun w : (Conf ι ν × Conf ι ν) × EuclideanSpace ℝ (Fin ν) =>
        (w.1.1, w.1.2 + common M w.2) := by fun_prop
    exact h1.measurable hSm
  rw [Measure.ae_ae_comm (p := fun (x : Conf ι ν × Conf ι ν) (b : EuclideanSpace ℝ (Fin ν)) =>
    (x.1, x.2 + common M b) ∈ S) hmeas] at hdrift
  obtain ⟨b, hb⟩ := hdrift.exists
  have h1 := (measurePreserving_add_right (Measure.addHaar : Measure (Conf ι ν × Conf ι ν))
    ((0 : Conf ι ν), -common M b)).quasiMeasurePreserving.ae hb
  filter_upwards [h1] with x hx
  have h2 : ((x + ((0 : Conf ι ν), -common M b)).1,
      (x + ((0 : Conf ι ν), -common M b)).2 + common M b) = x := by
    ext1 <;> simp
  rw [h2] at hx
  exact hx

/-- An increasing choice of times. -/
theorem exists_times {Θ : Set ℝ} (hΘ : ∀ a, ∃ u ∈ Θ, a < u) (a : ℝ) :
    ∃ u : ℕ → ℝ, (∀ j, u j ∈ Θ ∧ a < u j ∧ 0 < u j) ∧ Tendsto u atTop atTop := by
  choose f hf hf' using hΘ
  refine ⟨fun j => f (max (max a 0) j), fun j => ⟨hf _, ?_, ?_⟩, ?_⟩
  · exact ((le_max_left a 0).trans (le_max_left _ _)).trans_lt (hf' _)
  · exact ((le_max_right a 0).trans (le_max_left _ _)).trans_lt (hf' _)
  · exact tendsto_atTop_mono (fun j => (le_max_right _ _).trans (hf' _).le)
      tendsto_natCast_atTop_atTop

theorem avoiding_small (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {T : ℝ → M.UPhase → M.UPhase}
    (hT : M.IsUBilliardFlow T) (hmix : MixingFlow M.uliouville T) {O : Set (Conf ι ν)}
    (hO : IsOpen O) (hinv : M.LatticeInvariant O) (hne : ∃ q ∈ O, M.UStrict q) {Θ : Set ℝ}
    (hΘ : ∀ a, ∃ u ∈ Θ, a < u) (B a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, (Measure.addHaar : Measure (Conf ι ν × Conf ι ν))
      {x ∈ Metric.closedBall 0 B | M.UStrict x.1 ∧ ∃ q v, M.OrbitOf (Icc 0 t) q v x ∧
        ∀ u ∈ Θ, a < u → u < t → q u ∉ O} ≤ ENNReal.ofReal δ := by
  obtain ⟨u, hu, hut⟩ := exists_times hΘ a
  have hstrict : IsOpen {q : Conf ι ν | M.UStrict q} := by
    have := isOpen_avoid (M := M) ∅
    simpa [UStrict] using this
  set F : ℕ → Set (Conf ι ν × Conf ι ν) := fun n => Metric.closedBall 0 B ∩
    (Prod.fst ⁻¹' {q : Conf ι ν | M.UStrict q} ∩ ⋂ j : ℕ, {x | j < n → x ∉ visit M O (u j)}) with hF
  have hFm : ∀ n, MeasurableSet (F n) := fun n => by
    refine Metric.isClosed_closedBall.measurableSet.inter ((measurable_fst hstrict.measurableSet).inter
      (MeasurableSet.iInter fun j => ?_))
    by_cases hj : j < n
    · simp only [hj, forall_const]
      exact (isOpen_visit hO (hu j).2.2).measurableSet.compl
    · simp [hj]
  have hanti : Antitone F := fun n n' hnn x hx =>
    ⟨hx.1, hx.2.1, mem_iInter.2 fun j hj => mem_iInter.1 hx.2.2 j (hj.trans_le hnn)⟩
  have hlim := tendsto_measure_iInter_atTop
    (μ := (Measure.addHaar : Measure (Conf ι ν × Conf ι ν))) (fun n => (hFm n).nullMeasurableSet)
    hanti ⟨0, ((measure_mono inter_subset_left).trans_lt
      (isCompact_closedBall _ _).measure_lt_top).ne⟩
  have hzero : (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) (⋂ n, F n) = 0 := by
    have h1 := ae_visit hν hN hT hmix hO hinv hne (fun j => (hu j).2.2) hut 0
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h1)
    intro h2
    obtain ⟨j, -, hj⟩ := h2 (mem_iInter.1 hx 0).2.1
    exact mem_iInter.1 (mem_iInter.1 hx (j + 1)).2.2 j (Nat.lt_succ_self j) hj
  rw [hzero] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (Iic_mem_nhds (ENNReal.ofReal_pos.2 hδ))).exists
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, ∀ j < n, u j < t₀ := by
    refine ⟨∑ j ∈ Finset.range n, u j + 1, fun j hj => ?_⟩
    have := Finset.single_le_sum (f := u) (fun j _ => (hu j).2.2.le) (Finset.mem_range.2 hj)
    linarith
  refine ⟨t₀, fun t ht => (measure_mono ?_).trans hn⟩
  rintro x ⟨hxB, hxs, q, v, hq, havoid⟩
  refine ⟨hxB, hxs, mem_iInter.2 fun j hj hvis => ?_⟩
  have hjt : u j < t := (ht₀ j hj).trans_le ht
  exact havoid (u j) (hu j).1 (hu j).2.1 hjt (mem_of_visit hjt.le hvis hq)

theorem avoiding_volume_null (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T)
    (hmix : MixingFlow M.uliouville T) {O : Set (Conf ι ν)} (hO : IsOpen O)
    (hinv : M.LatticeInvariant O) (hne : ∃ q ∈ O, M.UStrict q) {Θ : Set ℝ}
    (hΘ : ∀ a, ∃ u ∈ Θ, a < u) :
    (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) {x | M.UStrict x.1 ∧
      ∃ q v, M.OrbitOf (Ici 0) q v x ∧ ∃ a : ℝ, ∀ u ∈ Θ, a < u → q u ∉ O} = 0 := by
  have h1 : ∀ᵐ x ∂(Measure.addHaar : Measure (Conf ι ν × Conf ι ν)), ∀ N : ℕ, M.UStrict x.1 →
      ∃ u ∈ Θ, (N : ℝ) < u ∧ x ∈ visit M O u := by
    rw [ae_all_iff]
    intro N
    obtain ⟨u, hu, hut⟩ := exists_times hΘ N
    filter_upwards [ae_visit hν hN hT hmix hO hinv hne (fun j => (hu j).2.2) hut 0] with x hx hxs
    obtain ⟨j, -, hj⟩ := hx hxs
    exact ⟨u j, (hu j).1, (hu j).2.1, hj⟩
  refine measure_mono_null ?_ (ae_iff.1 h1)
  rintro x ⟨hxs, q, v, hq, a, ha⟩ hcon
  obtain ⟨N, hN'⟩ := exists_nat_gt a
  obtain ⟨u, hu, hNu, hvis⟩ := hcon N hxs
  exact ha u hu (hN'.trans hNu) (mem_of_visit le_rfl hvis ⟨fun τ hτ => hq.1 τ hτ.1, hq.2⟩)

end Avoi

alias avoiding_small := Avoi.avoiding_small
alias avoiding_volume_null := Avoi.avoiding_volume_null

end Model

end HardBallsBox
