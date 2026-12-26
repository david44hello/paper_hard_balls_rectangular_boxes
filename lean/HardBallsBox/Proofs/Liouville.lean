-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.Mass
public import HardBallsBox.Proofs.Connected

/-!
# The normalized Liouville measure and the uniqueness of the billiard flow

The reduced configuration space is compact, the normalized Liouville measure is a probability
measure carried by the phase space, and a regular billiard trajectory is determined by its reduced
initial state, so that two billiard flows agree at every time at almost every phase point.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace Model

variable {ι : Type*} [Fintype ι] {ν : ℕ} (M : Model ι ν)

/-! ### Compactness of the configuration space -/

omit [Fintype ι] in
theorem continuous_ball_coord (i : ι) (s : Fin ν) : Continuous fun q : Conf ι ν => q i s := by
  fun_prop

omit [Fintype ι] in
theorem isClosed_admissible : IsClosed {q : Conf ι ν | M.Admissible q} := by
  have h : {q : Conf ι ν | M.Admissible q} =
      (⋂ i, ⋂ s, ⋂ _ : s ∈ M.box, {q : Conf ι ν | 0 ≤ q i s ∧ q i s ≤ M.width s}) ∩
      ⋂ i, ⋂ j, ⋂ _ : i ≠ j, ⋂ n, ⋂ _ : M.IsShift n,
        {q : Conf ι ν | 2 * M.radius ≤ ‖M.rel q i j n‖} := by
    ext q
    simp only [Admissible, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [h]
  refine IsClosed.inter
    (isClosed_iInter fun i => isClosed_iInter fun s => isClosed_iInter fun _ => ?_)
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_iInter fun n => isClosed_iInter fun _ =>
        isClosed_le continuous_const (M.continuous_rel i j n).norm)
  exact (isClosed_le continuous_const (continuous_ball_coord i s)).inter
    (isClosed_le (continuous_ball_coord i s) continuous_const)

omit [Fintype ι] in
/-- Every admissible class has a representative with all coordinates in `[0, L_s]`. -/
theorem exists_bounded_representative {q : Conf ι ν} (hq : M.Admissible q) :
    ∃ p, M.Admissible p ∧ (∀ i s, p i s ∈ Icc 0 (M.len s)) ∧ M.proj p = M.proj q := by
  classical
  set h : Conf ι ν := fun i => WithLp.toLp 2 fun s =>
    if s ∈ M.box then 0 else -(⌊q i s / M.len s⌋ * M.len s) with hh
  have hmem : h ∈ M.translations := by
    refine ⟨fun s hs i => by simp [hh, hs], fun s hs => ⟨0, fun i => ⟨-⌊q i s / M.len s⌋, ?_⟩⟩⟩
    simp [hh, hs]
  refine ⟨q + h, M.admissible_add_translation hmem hq, fun i s => ?_, ?_⟩
  · by_cases hs : s ∈ M.box
    · have h1 := hq.1 i s hs
      have h2 := M.radius_pos
      have h3 : (q + h) i s = q i s := by simp [hh, hs]
      rw [h3]
      refine ⟨h1.1, h1.2.trans ?_⟩
      unfold width
      linarith
    · have h3 : (q + h) i s = q i s - ⌊q i s / M.len s⌋ * M.len s := by
        simp [hh, hs, sub_eq_add_neg]
      rw [h3]
      exact ⟨Int.sub_floor_div_mul_nonneg _ (M.len_pos s),
        (Int.sub_floor_div_mul_lt _ (M.len_pos s)).le⟩
  · refine QuotientAddGroup.eq.2 ?_
    have : -(q + h) + q = -h := by abel
    rw [this]
    exact neg_mem hmem

omit [Fintype ι] in
theorem isCompact_image_admissible : IsCompact M.confSpace := by
  set K : Set (Conf ι ν) := {q | M.Admissible q} ∩ {q | ∀ i s, q i s ∈ Icc 0 (M.len s)} with hK
  have hbox : IsClosed {q : Conf ι ν | ∀ i s, q i s ∈ Icc 0 (M.len s)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun s =>
      isClosed_Icc.preimage (continuous_ball_coord i s)
  have hB : IsCompact (Set.pi univ fun _ : ι => Set.pi univ fun s => Icc 0 (M.len s)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hc : Continuous fun x : ι → Fin ν → ℝ => (fun i => WithLp.toLp 2 (x i) : Conf ι ν) := by
    fun_prop
  have hKc : IsCompact K := by
    refine (hB.image hc).of_isClosed_subset (M.isClosed_admissible.inter hbox) fun q hq => ?_
    exact ⟨fun i s => q i s, fun i _ s _ => hq.2 i s, rfl⟩
  have himg : M.confSpace = M.proj '' K := by
    apply Subset.antisymm
    · rintro _ ⟨q, hq, rfl⟩
      obtain ⟨p, hp, hp', hpq⟩ := M.exists_bounded_representative hq
      exact ⟨p, ⟨hp, hp'⟩, hpq⟩
    · exact image_mono inter_subset_left
  rw [himg]
  exact hKc.image QuotientAddGroup.continuous_mk

/-! ### The translations form a closed subgroup -/

omit [Fintype ι] in
theorem isClosed_translations : IsClosed (M.translations : Set (Conf ι ν)) := by
  have h : (M.translations : Set (Conf ι ν)) =
      (⋂ s, ⋂ _ : s ∈ M.box, ⋂ i, {h : Conf ι ν | h i s = 0}) ∩
      ⋂ s, ⋂ _ : s ∉ M.box, ⋂ i, ⋂ j,
        {h : Conf ι ν | (h i s - h j s) / M.len s ∈ range ((↑) : ℤ → ℝ)} := by
    ext h
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, mem_range, SetLike.mem_coe]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨h0, fun s hs i j => ?_⟩
      obtain ⟨c, hc⟩ := h1 s hs
      obtain ⟨a, ha⟩ := hc i
      obtain ⟨b, hb⟩ := hc j
      refine ⟨a - b, ?_⟩
      rw [ha, hb, eq_div_iff (M.len_pos s).ne']
      push_cast
      ring
    · rintro ⟨h0, h1⟩
      refine ⟨h0, fun s hs => ?_⟩
      rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
      · exact ⟨0, fun i => (hι.false i).elim⟩
      · refine ⟨h i₀ s, fun i => ?_⟩
        obtain ⟨n, hn⟩ := h1 s hs i i₀
        refine ⟨n, ?_⟩
        rw [eq_div_iff (M.len_pos s).ne'] at hn
        linarith
  rw [h]
  refine IsClosed.inter
    (isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_iInter fun i =>
      isClosed_eq (continuous_ball_coord i s) continuous_const)
    (isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_iInter fun i =>
      isClosed_iInter fun j => ?_)
  exact Int.isClosedEmbedding_coe_real.isClosed_range.preimage
    (((continuous_ball_coord i s).sub (continuous_ball_coord j s)).div_const _)

omit [Fintype ι] in
theorem measurableSet_confSpace: MeasurableSet M.confSpace := by
  have := M.isClosed_translations
  exact M.isCompact_image_admissible.isClosed.measurableSet

/-! ### The measure on the velocity sphere -/

theorem continuous_mInner_self : Continuous fun v : Conf ι ν => M.massInner v v := by
  unfold massInner
  fun_prop

theorem continuous_kinetic : Continuous fun v : M.velSpace => M.kinetic v.1 :=
  continuous_const.mul (M.continuous_mInner_self.comp continuous_subtypeVal)

theorem mInner_smul_self (c : ℝ) (v : Conf ι ν) :
    M.massInner (c • v) (c • v) = c ^ 2 * M.massInner v v := by
  classical
  rw [mInner_smul_left, mInner_smul_right]
  ring

/-- A nonzero vector divided by its mass norm is a unit vector. -/
theorem mInner_normalize {g : Conf ι ν} (hg : g ≠ 0) :
    M.massInner ((M.massNorm g)⁻¹ • g) ((M.massNorm g)⁻¹ • g) = 1 := by
  classical
  have h := mInner_self_pos (M := M) hg
  rw [mInner_smul_self, massNorm, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

theorem measurable_toUnitSpeed : Measurable M.toUnitSpeed := by
  have h : Measurable fun v : M.velSpace => (M.massNorm v.1)⁻¹ :=
    ((M.continuous_mInner_self.comp continuous_subtypeVal).sqrt.measurable).inv
  exact h.smul measurable_id

theorem kinetic_toUnitSpeed {v : M.velSpace} (hv : 0 < M.kinetic v.1) :
    M.kinetic (M.toUnitSpeed v).1 = 1 / 2 := by
  have h0 : v.1 ≠ 0 := by
    intro h
    rw [h] at hv
    simp [kinetic, massInner] at hv
  have h1 := M.mInner_normalize h0
  change (1 / 2 : ℝ) * M.massInner ((M.massNorm v.1)⁻¹ • v.1) ((M.massNorm v.1)⁻¹ • v.1) = 1 / 2
  rw [h1, mul_one]

theorem measurableSet_shell :
    MeasurableSet {v : M.velSpace | 0 < M.kinetic v.1 ∧ M.kinetic v.1 ≤ 1 / 2} :=
  (measurableSet_lt measurable_const M.continuous_kinetic.measurable).inter
    (measurableSet_le M.continuous_kinetic.measurable measurable_const)

theorem sphereMeasure_univ : M.sphereMeasure univ =
    (Measure.addHaar : Measure M.velSpace) {v | 0 < M.kinetic v.1 ∧ M.kinetic v.1 ≤ 1 / 2} := by
  rw [sphereMeasure, Measure.map_apply M.measurable_toUnitSpeed MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ]

/-- Velocities of energy at most `1/2` are bounded. -/
theorem shell_subset_closedBall :
    {v : M.velSpace | 0 < M.kinetic v.1 ∧ M.kinetic v.1 ≤ 1 / 2} ⊆
      Metric.closedBall 0 (1 + ∑ i, (M.mass i)⁻¹) := by
  rintro v ⟨-, hv⟩
  have hsum : 0 ≤ ∑ i, (M.mass i)⁻¹ :=
    Finset.sum_nonneg fun i _ => (inv_pos.2 (M.mass_pos i)).le
  rw [mem_closedBall_zero_iff, ← Submodule.norm_coe,pi_norm_le_iff_of_nonneg (by linarith)]
  intro i
  have h1 : M.mass i * inner ℝ (v.1 i) (v.1 i) ≤ M.massInner v.1 v.1 :=
    Finset.single_le_sum (f := fun i => M.mass i * inner ℝ (v.1 i) (v.1 i))
      (fun j _ => mul_nonneg (M.mass_pos j).le real_inner_self_nonneg) (Finset.mem_univ i)
  have h2 : (M.mass i)⁻¹ ≤ ∑ i, (M.mass i)⁻¹ :=
    Finset.single_le_sum (f := fun i => (M.mass i)⁻¹)
      (fun j _ => (inv_pos.2 (M.mass_pos j)).le) (Finset.mem_univ i)
  have h3 : M.massInner v.1 v.1 ≤ 1 := by
    unfold kinetic at hv
    linarith
  rw [real_inner_self_eq_norm_sq] at h1
  have h4 : ‖v.1 i‖ ^ 2 ≤ (M.mass i)⁻¹ := by
    rw [← one_div, le_div_iff₀ (M.mass_pos i)]
    linarith
  refine le_of_sq_le_sq ?_ (by linarith)
  nlinarith

theorem sphereMeasure_univ_lt_top : M.sphereMeasure univ < ⊤ := by
  rw [sphereMeasure_univ]
  exact (measure_mono M.shell_subset_closedBall).trans_lt
    (isCompact_closedBall _ _).measure_lt_top

instance : IsFiniteMeasure M.sphereMeasure := ⟨M.sphereMeasure_univ_lt_top⟩

theorem sphereMeasure_univ_ne_zero (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) :
    M.sphereMeasure univ ≠ 0 := by
  classical
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card ι by omega)
  let e : M.Symbol := ⟨i, j, fun _ => 1, hij, fun _ _ => rfl⟩
  let s : Fin ν := ⟨0, by omega⟩
  let w : M.velSpace := ⟨e.gen s, gen_mem_velSpace e s⟩
  have hw : w.1 ≠ 0 := gen_ne_zero e s
  have hopen : IsOpen {v : M.velSpace | 0 < M.kinetic v.1 ∧ M.kinetic v.1 < 1 / 2} :=
    (isOpen_lt continuous_const M.continuous_kinetic).inter
      (isOpen_lt M.continuous_kinetic continuous_const)
  have hne : {v : M.velSpace | 0 < M.kinetic v.1 ∧ M.kinetic v.1 < 1 / 2}.Nonempty := by
    refine ⟨(1 / 2 : ℝ) • M.toUnitSpeed w, ?_⟩
    have h1 : M.massInner (M.toUnitSpeed w).1 (M.toUnitSpeed w).1 = 1 := M.mInner_normalize hw
    have h2 : M.kinetic ((1 / 2 : ℝ) • M.toUnitSpeed w).1 = 1 / 8 := by
      change (1 / 2 : ℝ) * M.massInner ((1 / 2 : ℝ) • (M.toUnitSpeed w).1)
        ((1 / 2 : ℝ) • (M.toUnitSpeed w).1) = 1 / 8
      rw [mInner_smul_self, h1]
      norm_num
    rw [mem_ofPred_eq, h2]
    norm_num
  rw [sphereMeasure_univ]
  refine ((hopen.measure_pos _ hne).trans_le (measure_mono ?_)).ne'
  exact fun v hv => ⟨hv.1, hv.2.le⟩

theorem sphereMeasure_kinetic_ne : M.sphereMeasure {v | M.kinetic v.1 ≠ 1 / 2} = 0 := by
  have hm : MeasurableSet {v : M.velSpace | M.kinetic v.1 ≠ 1 / 2} :=
    (measurableSet_eq_fun M.continuous_kinetic.measurable measurable_const).compl
  rw [sphereMeasure, Measure.map_apply M.measurable_toUnitSpeed hm,
    Measure.restrict_apply (M.measurable_toUnitSpeed hm)]
  convert measure_empty (μ := (Measure.addHaar : Measure M.velSpace))
  rw [Set.eq_empty_iff_forall_notMem]
  rintro v ⟨h1, h2, -⟩
  exact h1 (M.kinetic_toUnitSpeed h2)

/-! ### Translated trajectories -/

omit [Fintype ι] in
/-- A translation permutes the constraints: an active pair changes its lattice shift, and the
gradients stay the same. -/
theorem exists_constraint_equiv [LinearOrder ι] {h : Conf ι ν} (hh : h ∈ M.translations) :
    ∃ φ : Constraint ι ν ≃ Constraint ι ν, ∀ q c,
      (M.Active (q + h) c ↔ M.Active q (φ c)) ∧ M.grad (q + h) c = M.grad q (φ c) := by
  obtain ⟨h0, h1⟩ := hh
  have h2 : ∀ i j s, ∃ k : ℤ, h i s - h j s = k * M.len s ∧ (s ∈ M.box → k = 0) := by
    intro i j s
    by_cases hs : s ∈ M.box
    · exact ⟨0, by simp [h0 s hs i, h0 s hs j], fun _ => rfl⟩
    · obtain ⟨c, hc⟩ := h1 s hs
      obtain ⟨a, ha⟩ := hc i
      obtain ⟨b, hb⟩ := hc j
      exact ⟨a - b, by rw [ha, hb]; push_cast; ring, fun h => (hs h).elim⟩
  choose k hk hk0 using h2
  have h3 : ∀ q i j n, M.rel (q + h) i j n = M.rel q i j (n - k i j) := by
    intro q i j n
    ext s
    have := hk i j s
    simp only [rel_apply, Pi.add_apply, PiLp.add_apply, Pi.sub_apply]
    push_cast
    linear_combination this
  have h4 : ∀ i j n, M.IsShift n ↔ M.IsShift (n - k i j) := by
    intro i j n
    refine forall₂_congr fun s hs => ?_
    simp [hk0 i j s hs]
  refine ⟨⟨fun c => match c with
      | .lowerWall i s => .lowerWall i s
      | .upperWall i s => .upperWall i s
      | .pair i j n => .pair i j (n - k i j),
    fun c => match c with
      | .lowerWall i s => .lowerWall i s
      | .upperWall i s => .upperWall i s
      | .pair i j n => .pair i j (n + k i j), ?_, ?_⟩, ?_⟩
  · rintro (⟨i, s⟩ | ⟨i, s⟩ | ⟨i, j, n⟩) <;> simp
  · rintro (⟨i, s⟩ | ⟨i, s⟩ | ⟨i, j, n⟩) <;> simp
  · rintro q (⟨i, s⟩ | ⟨i, s⟩ | ⟨i, j, n⟩)
    · refine ⟨and_congr_right fun hs => ?_, rfl⟩
      simp [h0 s hs i]
    · refine ⟨and_congr_right fun hs => ?_, rfl⟩
      simp [h0 s hs i]
    · refine ⟨?_, ?_⟩
      · change (i < j ∧ M.IsShift n ∧ ‖M.rel (q + h) i j n‖ = _) ↔
          (i < j ∧ M.IsShift (n - k i j) ∧ ‖M.rel q i j (n - k i j)‖ = _)
        rw [h3, ← h4]
      · change M.grad (q + h) (.pair i j n) = M.grad q (.pair i j (n - k i j))
        simp only [grad, h3]

variable {M} in
/-- A translation carries regular trajectories to regular trajectories. -/
theorem IsRegularTrajectory.add_translation [LinearOrder ι] {q v : ℝ → Conf ι ν}
    (hq : M.IsRegularTrajectory q v) {h : Conf ι ν} (hh : h ∈ M.translations) :
    M.IsRegularTrajectory (fun t => q t + h) v := by
  obtain ⟨φ, hφ⟩ := M.exists_constraint_equiv hh
  intro t ht
  obtain ⟨hadm, vm, ε, hε, hl, hr, hcase⟩ := hq t ht
  refine ⟨M.admissible_add_translation hh hadm, vm, ε, hε,
    fun u hu => ⟨(hl u hu).1, ?_⟩, fun u hu => ⟨(hr u hu).1, ?_⟩, ?_⟩
  · change q u + h = q t + h + (u - t) • vm
    rw [(hl u hu).2]; abel
  · change q u + h = q t + h + (u - t) • v t
    rw [(hr u hu).2]; abel
  · rcases hcase with ⟨hv, hno⟩ | ⟨c, hc, hneg, hrefl⟩
    · exact Or.inl ⟨hv, fun c hc => hno (φ c) ((hφ (q t) c).1.1 hc)⟩
    · have hn : M.normal (q t + h) (φ.symm c) = M.normal (q t) c := by
        unfold normal
        rw [(hφ (q t) (φ.symm c)).2, φ.apply_symm_apply]
      refine Or.inr ⟨φ.symm c, fun c' => ?_, ?_, ?_⟩
      · rw [(hφ (q t) c').1, hc, φ.eq_symm_apply]
      · rw [hn]; exact hneg
      · rw [hn]; exact hrefl

/-! ### Uniqueness of regular trajectories -/

/-- The reflection in the normal of a constraint is an involution. -/
theorem reflect_reflect [DecidableEq ι] (q : Conf ι ν) (c : Constraint ι ν) (v : Conf ι ν) :
    M.reflect (M.normal q c) (M.reflect (M.normal q c) v) = v := by
  by_cases hg : M.grad q c = 0
  · have h0 : M.normal q c = 0 := by rw [normal, hg, smul_zero]
    simp [reflect, h0]
  · have h1 : M.massInner (M.normal q c) (M.normal q c) = 1 := M.mInner_normalize hg
    generalize M.normal q c = e at h1
    unfold reflect
    rw [mInner_sub_left, mInner_smul_left, h1, sub_sub, ← add_smul]
    have : 2 * M.massInner v e + 2 * (M.massInner v e - 2 * M.massInner v e * 1) = 0 := by ring
    rw [this, zero_smul, sub_zero]

/-- The incoming velocity `a` and the outgoing velocity `b` at the position `p`. -/
def Passage [LinearOrder ι] (p a b : Conf ι ν) : Prop :=
  (b = a ∧ ∀ c, ¬ M.Active p c) ∨
    ∃ c, (∀ c', M.Active p c' ↔ c' = c) ∧ M.massInner a (M.normal p c) < 0 ∧
      b = M.reflect (M.normal p c) a

variable {M} in
/-- At a given position the incoming and the outgoing velocity determine each other. -/
theorem Passage.eq_iff [LinearOrder ι] {p a b a' b' : Conf ι ν} (h : M.Passage p a b)
    (h' : M.Passage p a' b') : a = a' ↔ b = b' := by
  rcases h with ⟨h1, h2⟩ | ⟨c, hc, -, h2⟩ <;> rcases h' with ⟨h1', h2'⟩ | ⟨c', hc', -, h2'⟩
  · rw [h1, h1']
  · exact (h2 c' ((hc' c').2 rfl)).elim
  · exact (h2' c ((hc c).2 rfl)).elim
  · obtain rfl : c' = c := (hc c').1 ((hc' c').2 rfl)
    rw [h2, h2']
    refine ⟨fun h => by rw [h], fun h => ?_⟩
    rw [← M.reflect_reflect p c' a, h, M.reflect_reflect]

variable {M} in
/-- Around every time, two regular trajectories agree everywhere or nowhere. -/
theorem IsRegularTrajectory.local_unique [LinearOrder ι] {q v q' v' : ℝ → Conf ι ν}
    (h : M.IsRegularTrajectory q v) (h' : M.IsRegularTrajectory q' v') (t : ℝ) :
    ∃ ε > 0, ∀ u ∈ Ioo (t - ε) (t + ε),
      (q u = q' u ∧ v u = v' u) ↔ (q t = q' t ∧ v t = v' t) := by
  obtain ⟨-, a, ε, hε, hl, hr, hc⟩ := h t (mem_univ t)
  obtain ⟨-, a', ε', hε', hl', hr', hc'⟩ := h' t (mem_univ t)
  have key : q t = q' t → (a = a' ↔ v t = v' t) := by
    intro hqt
    have h1 : M.Passage (q t) a (v t) := hc
    have h2 : M.Passage (q t) a' (v' t) := by rw [hqt]; exact hc'
    exact h1.eq_iff h2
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

variable {M} in
/-- A regular trajectory is determined by its state at time `0`. -/
theorem IsRegularTrajectory.unique [LinearOrder ι] {q v q' v' : ℝ → Conf ι ν}
    (h : M.IsRegularTrajectory q v) (h' : M.IsRegularTrajectory q' v')
    (hq : q 0 = q' 0) (hv : v 0 = v' 0) (t : ℝ) : q t = q' t ∧ v t = v' t := by
  set A : Set ℝ := {t | q t = q' t ∧ v t = v' t} with hA
  have hnhds : ∀ t, ∀ᶠ u in 𝓝 t, u ∈ A ↔ t ∈ A := by
    intro t
    obtain ⟨ε, hε, h1⟩ := h.local_unique h' t
    filter_upwards [Ioo_mem_nhds (show t - ε < t by linarith) (show t < t + ε by linarith)]
      with u hu using h1 u hu
  have hopen : IsOpen A := isOpen_iff_mem_nhds.2 fun t ht => by
    filter_upwards [hnhds t] with u hu using hu.2 ht
  have hclosed : IsClosed A := isOpen_compl_iff.1 <| isOpen_iff_mem_nhds.2 fun t ht => by
    filter_upwards [hnhds t] with u hu using fun hu' => ht (hu.1 hu')
  have huniv : A = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, hq, hv⟩
  have : t ∈ A := huniv ▸ mem_univ t
  exact this

end Model

variable {ι : Type*} [Fintype ι] {ν : ℕ} (M : Model ι ν)

/-- The reduced configuration space is compact. -/
theorem isCompact_confSpace : IsCompact M.confSpace := M.isCompact_image_admissible

/-- When the configuration space has a nonempty interior and there are at least two balls in
dimension at least two, the normalized Liouville measure is a probability measure. -/
theorem isProbabilityMeasure_liouville (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    (hne : (interior M.confSpace).Nonempty) : IsProbabilityMeasure M.liouville := by
  have h1 : M.liouville₀ univ =
      (Measure.addHaar : Measure M.Reduced) M.confSpace * M.sphereMeasure univ := by
    rw [Model.liouville₀, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ]
  have h2 : (Measure.addHaar : Measure M.Reduced) M.confSpace ≠ 0 :=
    ((isOpen_interior.measure_pos _ hne).trans_le (measure_mono interior_subset)).ne'
  have h3 : (Measure.addHaar : Measure M.Reduced) M.confSpace ≠ ⊤ :=
    M.isCompact_image_admissible.measure_lt_top.ne
  constructor
  rw [Model.liouville, smul_apply, smul_eq_mul]
  refine ENNReal.inv_mul_cancel ?_ ?_
  · rw [h1]
    exact mul_ne_zero h2 (M.sphereMeasure_univ_ne_zero (by omega) hN)
  · rw [h1]
    exact ENNReal.mul_ne_top h3 M.sphereMeasure_univ_lt_top.ne

/-- The Liouville measure is carried by the phase space. -/
theorem liouville_compl_phaseSpace : M.liouville M.phaseSpaceᶜ = 0 := by
  have hsub : M.phaseSpaceᶜ ⊆ (M.confSpaceᶜ ×ˢ (univ : Set M.velSpace)) ∪
      ((univ : Set M.Reduced) ×ˢ {v : M.velSpace | M.kinetic v.1 ≠ 1 / 2}) := by
    intro x hx
    by_cases h1 : x.1 ∈ M.confSpace
    · exact Or.inr ⟨mem_univ _, fun h2 => hx ⟨h1, h2⟩⟩
    · exact Or.inl ⟨h1, mem_univ _⟩
  have h0 : M.liouville₀ M.phaseSpaceᶜ = 0 := by
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Model.liouville₀, Measure.prod_prod,
        Measure.restrict_apply M.measurableSet_confSpace.compl, compl_inter_self, measure_empty,
        zero_mul]
    · rw [Model.liouville₀, Measure.prod_prod, M.sphereMeasure_kinetic_ne, mul_zero]
  rw [Model.liouville, smul_apply, h0, smul_zero]

/-- Two billiard flows agree at every time at almost every phase point. -/
theorem IsBilliardFlow.ae_eq [LinearOrder ι] {S S' : ℝ → M.Phase → M.Phase}
    (hS : M.IsBilliardFlow S) (hS' : M.IsBilliardFlow S') :
    ∀ᵐ x ∂M.liouville, ∀ t, S t x = S' t x := by
  filter_upwards [hS.trajectory, hS'.trajectory] with x hx hx' t
  obtain ⟨h0, q, v, hq, hqv⟩ := hx
  obtain ⟨h0', q', v', hq', hqv'⟩ := hx'
  have h1 : M.proj (q 0) = M.proj (q' 0) := by rw [(hqv 0).1, (hqv' 0).1, h0, h0']
  have h2 : v 0 = v' 0 := by rw [(hqv 0).2, (hqv' 0).2, h0, h0']
  have hh : -q 0 + q' 0 ∈ M.translations := QuotientAddGroup.eq.1 h1
  obtain ⟨h3, h4⟩ := (hq.add_translation hh).unique hq' (by abel) h2 t
  refine Prod.ext ?_ (Subtype.ext ?_)
  · rw [← (hqv t).1, ← (hqv' t).1]
    refine QuotientAddGroup.eq.2 ?_
    have : -q t + q' t = -q 0 + q' 0 := by rw [← h3]; abel
    rw [this]
    exact hh
  · rw [← (hqv t).2, ← (hqv' t).2, h4]

end HardBallsBox
