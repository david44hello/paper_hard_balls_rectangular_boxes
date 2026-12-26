-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.TailBase
public import HardBallsBox.Proofs.PhaseFolding
public import HardBallsBox.Proofs.FoldTrajectory
public import HardBallsBox.Proofs.FoldFactor
public import HardBallsBox.Proofs.SimpleCrossings
public import HardBallsBox.Proofs.PhaseNull
public import HardBallsBox.Proofs.Coercivity
public import HardBallsBox.Proofs.Liouville

/-!
# Descent of complete hyperbolicity to the physical flow

Near a position off the folds the folding map is a translation followed by a change of signs, which
is an isometry. Along a trajectory with simple transverse wall crossings away from the collisions
all nearby trajectories have the same property up to a fixed time: the positions are Lipschitz
functions of the time and the states at free times depend continuously on the initial state, so
that this follows from the compactness of the time interval. Hence the nearby trajectories fold to
regular physical ones, and the derivative of the physical flow is the tangent map of the unfolded
flow between two changes of signs. It has the same norm on every vector. Negative times are reduced
to positive ones by time reversal. Finally the folding map has a section over the open cell, which
carries null sets back to null sets.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace Model

namespace Hypd

/-- A measurable set of a product is null exactly when almost all slices over the second factor
are. -/
theorem hypd_prod_null_symm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {κ : Measure β} [SFinite μ] [SFinite κ] {E : Set (α × β)} (hE : MeasurableSet E) :
    μ.prod κ E = 0 ↔ ∀ᵐ y ∂κ, μ ((fun x => (x, y)) ⁻¹' E) = 0 := by
  rw [Measure.prod_apply_symm hE, lintegral_eq_zero_iff (measurable_measure_prodMk_right hE)]
  rfl

section Lifted

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### Folding near a position off the folds -/

/-- No ball coordinate on an axis with walls is on a fold. -/
def OffFolds (M : Model ι ν) (p : Conf ι ν) : Prop :=
  ∀ i, ∀ s ∈ M.box, ∀ k : ℤ, p i s ≠ k * M.width s

/-- At the time `u` at most one ball coordinate is on a fold, and then no contact is active and the
fold is crossed with nonzero speed. -/
def SimpleAt (M : Model ι ν) (q v : ℝ → Conf ι ν) (u : ℝ) : Prop :=
  ∀ i, ∀ s ∈ M.box, (∃ k : ℤ, q u i s = k * M.width s) →
    M.IsFree q u ∧ v u i s ≠ 0 ∧
      ∀ i', ∀ s' ∈ M.box, (∃ k : ℤ, q u i' s' = k * M.width s') → i' = i ∧ s' = s

theorem OffFolds.simpleAt {q v : ℝ → Conf ι ν} {u : ℝ} (h : OffFolds M (q u)) :
    SimpleAt M q v u := fun i s hs ⟨k, hk⟩ => (h i s hs k hk).elim

theorem isOpen_offFolds : IsOpen {p | OffFolds M p} := by
  have h : {p | OffFolds M p} = ⋂ i, ⋂ s, ⋂ _ : s ∈ M.box,
      {p : Conf ι ν | ∃ k : ℤ, p i s = k * M.width s}ᶜ := by
    ext p; simp [OffFolds]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun s =>
    isOpen_iInter_of_finite fun hs =>
      ((Semi.isClosed_multiples (M.width_pos hs)).preimage (continuous_ball_coord i s)).isOpen_compl

theorem fold_local {a : ℝ} (ha : 0 < a) {x₀ : ℝ} (h : ∀ k : ℤ, x₀ ≠ k * a) :
    ∀ᶠ x in 𝓝 x₀, foldSign a x = foldSign a x₀ ∧
      fold a x = fold a x₀ + foldSign a x₀ * (x - x₀) := by
  have h1 : (⌊x₀ / a⌋ : ℝ) * a ≤ x₀ := (le_div_iff₀ ha).1 (Int.floor_le _)
  have h2 : x₀ < (⌊x₀ / a⌋ + 1) * a := (div_lt_iff₀ ha).1 (Int.lt_floor_add_one _)
  have h3 : (⌊x₀ / a⌋ : ℝ) * a < x₀ := lt_of_le_of_ne h1 (Ne.symm (h _))
  filter_upwards [Ioo_mem_nhds h3 h2] with x hx
  have h4 := foldTraj_sign_cell ha _ hx.1.le hx.2
  have h5 := foldTraj_sign_cell ha _ h1 h2
  refine ⟨by rw [h4, h5], ?_⟩
  rw [h5, foldTraj_cell _ hx.1.le hx.2.le, foldTraj_cell _ h1 h2.le]
  ring

/-- Near a position off the folds the signs of the sheet are constant and folding is affine. -/
theorem foldConf_local {p₀ : Conf ι ν} (h : OffFolds M p₀) :
    ∀ᶠ p in 𝓝 p₀, (∀ V, M.foldVel p V = M.foldVel p₀ V) ∧
      M.foldConf p = M.foldConf p₀ + M.foldVel p₀ (p - p₀) := by
  have h1 : ∀ᶠ p : Conf ι ν in 𝓝 p₀, ∀ i, ∀ s, s ∈ M.box →
      foldSign (M.width s) (p i s) = foldSign (M.width s) (p₀ i s) ∧
      fold (M.width s) (p i s) = fold (M.width s) (p₀ i s) +
        foldSign (M.width s) (p₀ i s) * (p i s - p₀ i s) := by
    refine eventually_all.2 fun i => eventually_all.2 fun s => ?_
    by_cases hs : s ∈ M.box
    · filter_upwards [(continuous_ball_coord i s).continuousAt.eventually
        (fold_local (M.width_pos hs) (h i s hs))] with p hp _ using hp
    · exact Eventually.of_forall fun _ h => (hs h).elim
  filter_upwards [h1] with p hp
  constructor
  · intro V; funext i; ext s
    by_cases hs : s ∈ M.box
    · rw [foldTraj_vel_box _ _ _ _ hs, foldTraj_vel_box _ _ _ _ hs, (hp i s hs).1]
    · rw [foldTraj_vel_periodic _ _ _ _ hs, foldTraj_vel_periodic _ _ _ _ hs]
  · funext i; ext s
    rw [Pi.add_apply, PiLp.add_apply]
    by_cases hs : s ∈ M.box
    · rw [foldTraj_vel_box _ _ _ _ hs, foldConf_box _ _ _ hs, foldConf_box _ _ _ hs,
        (hp i s hs).2]
      rfl
    · rw [foldTraj_vel_periodic _ _ _ _ hs, foldConf_periodic _ _ _ hs,
        foldConf_periodic _ _ _ hs]
      simp

/-- The change of signs of positions and velocities on the sheet of `p`. -/
noncomputable def foldD (M : Model ι ν) (p : Conf ι ν) :
    (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν) :=
  (LinearMap.toContinuousLinearMap (M.liftSigns p).flip).prodMap
    (LinearMap.toContinuousLinearMap (M.liftSigns p).flip)

theorem foldD_apply (p : Conf ι ν) (x : Conf ι ν × Conf ι ν) :
    foldD M p x = (M.foldVel p x.1, M.foldVel p x.2) := by
  rw [foldVel_eq_flip, foldVel_eq_flip]; rfl

theorem foldVel_foldVel (p V : Conf ι ν) : M.foldVel p (M.foldVel p V) = V := by
  rw [foldVel_eq_flip, foldVel_eq_flip, FoldSigns.flip_flip]

theorem norm_foldVel (p V : Conf ι ν) : ‖M.foldVel p V‖ = ‖V‖ := by
  have h : ∀ i, ‖M.foldVel p V i‖₊ = ‖V i‖₊ := fun i => by
    refine NNReal.eq ?_
    rw [coe_nnNorm, coe_nnNorm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s ∈ M.box
    · rw [foldTraj_vel_box _ _ _ _ hs, norm_mul, foldSign]
      split_ifs <;> simp
    · rw [foldTraj_vel_periodic _ _ _ _ hs]
  rw [Pi.norm_def, Pi.norm_def]
  simp only [h]

theorem norm_foldD (p : Conf ι ν) (x : Conf ι ν × Conf ι ν) : ‖foldD M p x‖ = ‖x‖ := by
  rw [foldD_apply, Prod.norm_def, Prod.norm_def, norm_foldVel, norm_foldVel]

/-! ### Regular trajectories: continuity, energy, free flights -/

theorem continuousAt_of_regularAt {q v : ℝ → Conf ι ν} {t : ℝ} (h : M.RegularAt q v t) :
    ContinuousAt q t := by
  obtain ⟨vm, ε, hε, h1, h2, -⟩ := h
  have hc : ∀ V : Conf ι ν, Tendsto (fun u : ℝ => q t + (u - t) • V) (𝓝 t) (𝓝 (q t)) := by
    intro V
    have h3 : Continuous fun u : ℝ => q t + (u - t) • V := by fun_prop
    simpa using h3.tendsto t
  rw [continuousAt_iff_continuous_left'_right']
  constructor
  · refine ((hc vm).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (sub_lt_self t hε)] with u hu using (h1 u hu).2.symm
  · refine ((hc (v t)).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right t hε)] with u hu
      using (h2 u ⟨hu.1.le, hu.2⟩).2.symm

theorem hasDerivWithinAt_of_regularAt {q v : ℝ → Conf ι ν} {t : ℝ} (h : M.RegularAt q v t) :
    HasDerivWithinAt q (v t) (Ici t) t := by
  obtain ⟨vm, ε, hε, -, h2, -⟩ := h
  have h3 : HasDerivWithinAt (fun u : ℝ => q t + (u - t) • v t) (v t) (Ici t) t := by
    have h4 := (((hasDerivAt_id t).sub_const t).smul_const (v t)).const_add (q t)
    rw [one_smul] at h4
    exact h4.hasDerivWithinAt
  refine h3.congr_of_eventuallyEq ?_ (by simp)
  filter_upwards [Ico_mem_nhdsGE (lt_add_of_pos_right t hε)] with u hu using (h2 u hu).2

theorem energy_const {q v : ℝ → Conf ι ν} {T : ℝ} (h : M.IsURegularTrajectoryOn (Icc 0 T) q v) :
    ∀ t ∈ Icc 0 T, M.massInner (v t) (v t) = M.massInner (v 0) (v 0) := by
  refine trajectory_induction h (P := fun t => M.massInner (v t) (v t) = M.massInner (v 0) (v 0))
    rfl ?_
  rintro s x - - - - (h | ⟨e, h⟩) h1
  · rw [h]; exact h1
  · rw [← h1]; exact (isKick_of_collision h).energy

theorem dist_le {q v : ℝ → Conf ι ν} {T : ℝ} (h : M.IsURegularTrajectoryOn (Icc 0 T) q v) {K : ℝ}
    (hK : ∀ x : Conf ι ν, M.massInner x x ≤ M.massInner (v 0) (v 0) → ‖x‖ ≤ K) {a u : ℝ}
    (ha : 0 ≤ a) (hau : a ≤ u) (hu : u ≤ T) : ‖q u - q a‖ ≤ K * (u - a) := by
  have hR := (regularOn_iff _ _ _).1 h
  refine norm_image_sub_le_of_norm_deriv_right_le_segment (f := q) (f' := v) (a := a) (b := u)
    (fun x hx => (continuousAt_of_regularAt (hR x ⟨ha.trans hx.1, hx.2.trans hu⟩)).continuousWithinAt)
    (fun x hx => hasDerivWithinAt_of_regularAt (hR x ⟨ha.trans hx.1, hx.2.le.trans hu⟩))
    (fun x hx => hK _ (energy_const h x ⟨ha.trans hx.1, hx.2.le.trans hu⟩).le) u ⟨hau, le_rfl⟩

/-- A common bound for the velocities of all trajectories that start with nearly the same
velocity. -/
theorem exists_speed_bound (V₀ : Conf ι ν) : ∃ K > 0, ∀ᶠ V in 𝓝 V₀, ∀ x : Conf ι ν,
    M.massInner x x ≤ M.massInner V V → ‖x‖ ≤ K := by
  obtain ⟨C, hC, hCx⟩ := stab_norm_sq_le M
  have h0 := mInner_self_nonneg (M := M) V₀
  refine ⟨√(C * (M.massInner V₀ V₀ + 1)), by positivity, ?_⟩
  filter_upwards [M.continuous_mInner_self.continuousAt.eventually
    (gt_mem_nhds (lt_add_one (M.massInner V₀ V₀)))] with V hV x hx
  refine Real.le_sqrt_of_sq_le ((hCx x).trans ?_)
  exact mul_le_mul_of_nonneg_left (hx.trans hV.le) hC.le

/-- A trajectory follows the free flight from a free time on, as long as this touches nothing. -/
theorem free_follow {q v : ℝ → Conf ι ν} {T a r : ℝ} (h : M.IsURegularTrajectoryOn (Icc 0 T) q v)
    (ha : 0 ≤ a) (hr : 0 < r) (har : a + r ≤ T)
    (hf : ∀ u ∈ Icc 0 r, M.UStrict (q a + u • v a)) :
    q (a + r) = q a + r • v a ∧ v (a + r) = v a := by
  have h1 : M.IsURegularTrajectoryOn (Icc 0 r) (shift q a) (shift v a) := by
    intro x hx
    obtain ⟨h1, vm, ε, hε, h2, h3, h4⟩ := h (a + x) ⟨add_nonneg ha hx.1, by linarith [hx.2]⟩
    refine ⟨h1, vm, ε, hε, fun u hu => ?_, fun u hu => ?_, h4⟩
    · obtain ⟨h5, h6⟩ := h2 (a + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      exact ⟨h5, h6.trans (by rw [add_sub_add_left_eq_sub]; rfl)⟩
    · obtain ⟨h5, h6⟩ := h3 (a + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      exact ⟨h5, h6.trans (by rw [add_sub_add_left_eq_sub]; rfl)⟩
  have hF : Follows (shift q a 0) (shift v a 0) r ([] : List (M.Contact × ℝ)) := by
    rw [stab_shift_zero, stab_shift_zero]
    exact ⟨hr, fun u hu => hf u ⟨hu.1.le, hu.2⟩⟩
  have h2 := hF.stab_endState_eq (by rwa [stab_totalTime_nil]) (by
    rw [stab_shift_zero]; simpa using hf 0 ⟨le_rfl, hr.le⟩)
  rw [stab_shift_zero, stab_shift_zero, stab_totalTime_nil] at h2
  exact ⟨(congrArg Prod.fst h2).symm, (congrArg Prod.snd h2).symm⟩

/-! ### Nearby states -/

/-- The state at a free time is a function of the initial state, and its derivative is the tangent
map. -/
theorem state_eventually {q v : ℝ → Conf ι ν} {T a : ℝ}
    (hreg : M.IsURegularTrajectoryOn (Icc 0 T) q v) (h0 : M.UStrict (q 0)) (ha : 0 < a)
    (haT : a ≤ T) (hs : M.UStrict (q a)) :
    ∃ (A : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν))
      (F : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν), M.IsTangent q v a A ∧
      HasFDerivAt F (LinearMap.toContinuousLinearMap A) (q 0, v 0) ∧ F (q 0, v 0) = (q a, v a) ∧
      ∀ᶠ y in 𝓝 (q 0, v 0), ∀ q' v' : ℝ → Conf ι ν, M.IsURegularTrajectoryOn (Icc 0 T) q' v' →
        (q' 0, v' 0) = y → (q' a, v' a) = F y := by
  obtain ⟨s, l, -, hF, hT, hE, -⟩ := exists_follows_of_regular ha
    (fun t ht => hreg t ⟨ht.1, ht.2.trans haT⟩) ((ustrict_iff _).1 h0).2 ((ustrict_iff _).1 hs).2
  obtain ⟨F, hd, hF0, hev⟩ := follows_persist_strict hF h0
  refine ⟨_, F, ⟨s, l, hF, hT, rfl⟩, hd, hF0.trans hE, ?_⟩
  filter_upwards [hev] with y hy0 q' v' hr hx
  obtain ⟨hy, s', l', -, hF', hT', hE'⟩ := hy0
  subst hx
  have h1 := hF'.stab_endState_eq (q := q') (v := v')
    (by rw [hT', hT]; exact fun t ht => hr t ⟨ht.1, ht.2.trans haT⟩) hy
  rw [hT', hT] at h1
  exact h1.symm.trans hE'

theorem state_near {q v : ℝ → Conf ι ν} {T a : ℝ}
    (hreg : M.IsURegularTrajectoryOn (Icc 0 T) q v) (h0 : M.UStrict (q 0)) (ha : 0 ≤ a)
    (haT : a ≤ T) (hs : M.UStrict (q a)) {O : Set (Conf ι ν × Conf ι ν)} (hO : O ∈ 𝓝 (q a, v a)) :
    ∀ᶠ y in 𝓝 (q 0, v 0), ∀ q' v' : ℝ → Conf ι ν, M.IsURegularTrajectoryOn (Icc 0 T) q' v' →
      (q' 0, v' 0) = y → (q' a, v' a) ∈ O := by
  rcases ha.eq_or_lt with rfl | ha
  · filter_upwards [hO] with y hy q' v' _ h
    rwa [h]
  obtain ⟨A, F, -, hd, hF0, hev⟩ := state_eventually hreg h0 ha haT hs
  have h1 : Tendsto F (𝓝 (q 0, v 0)) (𝓝 (q a, v a)) := by
    rw [← hF0]; exact hd.continuousAt.tendsto
  filter_upwards [hev, h1.eventually hO] with y hy hy' q' v' hr h
  rw [hy q' v' hr h]; exact hy'

theorem exists_nearby {q v : ℝ → Conf ι ν} {T : ℝ} (hreg : M.IsURegularTrajectoryOn (Icc 0 T) q v)
    (h0 : M.UStrict (q 0)) (hT : 0 < T) (hs : M.UStrict (q T)) :
    ∀ᶠ y in 𝓝 (q 0, v 0), ∃ q' v' : ℝ → Conf ι ν, M.IsURegularTrajectoryOn (Icc 0 T) q' v' ∧
      (q' 0, v' 0) = y := by
  obtain ⟨s, l, -, hF, hTT, -, -⟩ := exists_follows_of_regular hT hreg
    ((ustrict_iff _).1 h0).2 ((ustrict_iff _).1 hs).2
  obtain ⟨F, -, -, hev⟩ := follows_persist_strict hF h0
  filter_upwards [hev] with y hy0
  obtain ⟨hy, s', l', -, hF', hT', -⟩ := hy0
  obtain ⟨q', v', h1, h2, h3, -⟩ := exists_trajectory_of_follows hy hF'
  rw [hT', hTT] at h1
  exact ⟨q', v', h1, by rw [h2, h3]⟩

/-! ### Simple crossings of nearby trajectories -/

theorem near_off {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Ici 0) q v)
    (h0 : M.UStrict (q 0)) {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ < T) (hf : OffFolds M (q τ)) :
    ∀ᶠ w : (Conf ι ν × Conf ι ν) × ℝ in 𝓝 (q 0, v 0) ×ˢ 𝓝 τ, 0 ≤ w.2 → ∀ q' v' : ℝ → Conf ι ν,
      M.IsURegularTrajectoryOn (Icc 0 T) q' v' → (q' 0, v' 0) = w.1 → OffFolds M (q' w.2) := by
  have hregT : M.IsURegularTrajectoryOn (Icc 0 T) q v := fun t ht => hreg t ht.1
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (isOpen_offFolds (M := M)) (q τ) hf
  obtain ⟨K, hK, hKev⟩ := exists_speed_bound (M := M) (v 0)
  set η := ρ / (8 * K) with hη
  have hη0 : 0 < η := by positivity
  have hKη : K * η = ρ / 8 := by rw [hη]; field_simp
  obtain ⟨a, ha0, haτ, haη, has, hcase⟩ : ∃ a, 0 ≤ a ∧ a ≤ τ ∧ τ - a < η ∧ M.UStrict (q a) ∧
      ∀ᶠ u in 𝓝 τ, 0 ≤ u → a ≤ u := by
    rcases hτ.eq_or_lt with h | h
    · exact ⟨0, le_rfl, hτ, by rw [← h]; simpa using hη0, h0, Eventually.of_forall fun _ h => h⟩
    · obtain ⟨a, ha, haf⟩ := stab_exists_free_between hreg (le_max_left 0 (τ - η))
        (max_lt h (sub_lt_self τ hη0))
      have ha0 : 0 ≤ a := (le_max_left _ _).trans ha.1.le
      refine ⟨a, ha0, ha.2.le, by linarith [(le_max_right 0 (τ - η)).trans_lt ha.1],
        haf.stab_strict hreg ha0, ?_⟩
      filter_upwards [lt_mem_nhds ha.2] with u hu _ using hu.le
  have h1 := state_near hregT h0 ha0 (haτ.trans hτT.le) has
    (O := {z | dist z.1 (q a) < ρ / 4})
    ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using by positivity))
  have h2 : ∀ᶠ y : Conf ι ν × Conf ι ν in 𝓝 (q 0, v 0), ∀ x : Conf ι ν,
      M.massInner x x ≤ M.massInner y.2 y.2 → ‖x‖ ≤ K :=
    (continuous_snd.tendsto (q 0, v 0)).eventually hKev
  filter_upwards [(h1.and h2).prod_inl (𝓝 τ), (hcase.and ((gt_mem_nhds hτT).and
    (gt_mem_nhds (lt_add_of_pos_right τ hη0)))).prod_inr (𝓝 (q 0, v 0))]
    with w ⟨w1, w2⟩ ⟨w3, w4, w5⟩ hw0 q' v' hr hx
  have hau := w3 hw0
  have e1 : dist (q' a) (q a) < ρ / 4 := w1 q' v' hr hx
  have e2 := dist_le hr (K := K) (by rw [← hx] at w2; exact w2) ha0 hau w4.le
  have e3 := dist_le hregT (K := K) hKev.self_of_nhds ha0 haτ hτT.le
  have e4 : K * (w.2 - a) ≤ K * (2 * η) := mul_le_mul_of_nonneg_left (by linarith) hK.le
  have e5 : K * (τ - a) ≤ K * η := mul_le_mul_of_nonneg_left haη.le hK.le
  refine hball ?_
  rw [Metric.mem_ball]
  rw [← dist_eq_norm] at e2 e3
  have e6 := dist_triangle4 (q' w.2) (q' a) (q a) (q τ)
  rw [dist_comm (q a) (q τ)] at e6
  linarith

theorem near_fold {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Ici 0) q v)
    (h0 : M.UStrict (q 0)) {τ T : ℝ} (hτ : 0 < τ) (hτT : τ < T) {i : ι} {s : Fin ν}
    (hs : s ∈ M.box) (hk : ∃ k : ℤ, q τ i s = k * M.width s) (h : SimpleAt M q v τ) :
    ∀ᶠ w : (Conf ι ν × Conf ι ν) × ℝ in 𝓝 (q 0, v 0) ×ˢ 𝓝 τ, ∀ q' v' : ℝ → Conf ι ν,
      M.IsURegularTrajectoryOn (Icc 0 T) q' v' → (q' 0, v' 0) = w.1 → SimpleAt M q' v' w.2 := by
  have hregT : M.IsURegularTrajectoryOn (Icc 0 T) q v := fun t ht => hreg t ht.1
  obtain ⟨hfree, hne, hone⟩ := h i s hs hk
  have hst : M.UStrict (q τ) := hfree.stab_strict hreg hτ.le
  obtain ⟨vm, ε, hε, hl, -, hcase⟩ := (regularOn_iff _ _ _).1 hreg τ hτ.le
  have hvm : vm = v τ := by
    rcases hcase with ⟨h1, -⟩ | ⟨c, hc, -⟩
    · exact h1.symm
    · exact absurd hst (stab_not_strict hc)
  subst hvm
  -- a free flight around the time `τ`
  have hline : Continuous fun u : ℝ => q τ + u • v τ := by fun_prop
  have h1 : ∀ᶠ u : ℝ in 𝓝 0, M.UStrict (q τ + u • v τ) :=
    hline.continuousAt.eventually ((Brid.isOpen_uStrict M).mem_nhds (by simpa using hst))
  obtain ⟨δ₀, hδ₀, h2⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, δ < ε ∧ δ < δ₀ ∧ δ < τ ∧ δ < T - τ := by
    obtain ⟨δ, h3, h4⟩ := exists_between (lt_min (lt_min hε hδ₀) (lt_min hτ (sub_pos.2 hτT)))
    simp only [lt_min_iff] at h4
    exact ⟨δ, h3, h4.1.1, h4.1.2, h4.2.1, h4.2.2⟩
  obtain ⟨hδε, hδδ, hδτ, hδT⟩ := hδ'
  obtain ⟨hva, hqa⟩ := hl (τ - δ) ⟨by linarith, by linarith⟩
  set a := τ - δ with ha
  have ha0 : 0 < a := by linarith
  have hfl : ∀ u ∈ Icc 0 (2 * δ), M.UStrict (q a + u • v a) := by
    intro u hu
    have h3 : q a + u • v a = q τ + (u - δ) • v τ := by rw [hqa, hva, ha]; module
    rw [h3]
    refine h2 ?_
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hu.1, hu.2]
  have hsa : M.UStrict (q a) := by simpa using hfl 0 ⟨le_rfl, by linarith⟩
  have h3 : ∀ᶠ z in 𝓝 (q a, v a), ∀ u ∈ Icc 0 (2 * δ), M.UStrict (z.1 + u • z.2) := by
    have h4 := eventually_flight (M := M) ∅ (q₀ := q a) (V₀ := v a) (s₀ := 2 * δ) (by linarith)
      fun u hu c _ => hfl u hu c
    have h5 : Continuous fun x : Conf ι ν × Conf ι ν => (x, 2 * δ) := by fun_prop
    filter_upwards [h5.continuousAt.eventually h4] with x hx u hu c
    exact hx u hu c (notMem_empty c)
  -- the condition at `τ` is an open condition on the state
  have h4 : ∀ᶠ x : Conf ι ν × Conf ι ν in 𝓝 (q τ, v τ), x.2 i s ≠ 0 ∧
      ∀ i' s', s' ∈ M.box → ¬ (i' = i ∧ s' = s) → ¬ ∃ k : ℤ, x.1 i' s' = k * M.width s' := by
    refine Filter.Eventually.and ?_ (eventually_all.2 fun i' => eventually_all.2 fun s' => ?_)
    · exact (((continuous_ball_coord i s).comp continuous_snd).tendsto (q τ, v τ)).eventually_ne hne
    · by_cases hs' : s' ∈ M.box
      · by_cases his : i' = i ∧ s' = s
        · exact Eventually.of_forall fun _ _ h => (h his).elim
        · have h5 : q τ i' s' ∈ {x : ℝ | ∃ k : ℤ, x = k * M.width s'}ᶜ := fun h5 =>
            his (hone i' s' hs' h5)
          filter_upwards [(((continuous_ball_coord i' s').comp continuous_fst).tendsto
            (q τ, v τ)).eventually ((Semi.isClosed_multiples
              (M.width_pos hs')).isOpen_compl.mem_nhds h5)] with x hx _ _ using hx
      · exact Eventually.of_forall fun _ h => (hs' h).elim
  have h5 : ∀ᶠ z : (Conf ι ν × Conf ι ν) × ℝ in 𝓝 (q a, v a) ×ˢ 𝓝 τ, z.1.2 i s ≠ 0 ∧
      ∀ i' s', s' ∈ M.box → ¬ (i' = i ∧ s' = s) →
        ¬ ∃ k : ℤ, (z.1.1 + (z.2 - a) • z.1.2) i' s' = k * M.width s' := by
    have h6 : Continuous fun z : (Conf ι ν × Conf ι ν) × ℝ =>
        ((z.1.1 + (z.2 - a) • z.1.2, z.1.2) : Conf ι ν × Conf ι ν) := by fun_prop
    have h7 := h6.tendsto ((q a, v a), τ)
    have h8 : q a + (τ - a) • v a = q τ := by rw [hqa, hva, ha]; module
    simp only [h8] at h7
    rw [nhds_prod_eq] at h7
    exact h7.eventually (by rw [hva]; exact h4)
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 h5
  have h6 := state_near hregT h0 ha0.le (by linarith) hsa (O := {z | pa z ∧ ∀ u ∈ Icc 0 (2 * δ),
    M.UStrict (z.1 + u • z.2)}) (hpa.and h3)
  filter_upwards [h6.prod_inl (𝓝 τ), (hpb.and (Ioo_mem_nhds (show a < τ by linarith)
    (show τ < a + 2 * δ by linarith))).prod_inr (𝓝 (q 0, v 0))] with w w1 ⟨w2, w3⟩ q' v' hr hx
  obtain ⟨e1, e2⟩ := w1 q' v' hr hx
  obtain ⟨e3, e4⟩ := free_follow hr ha0.le (r := w.2 - a) (by linarith [w3.1])
    (by linarith [w3.2]) fun u hu => e2 u ⟨hu.1, by linarith [hu.2, w3.2]⟩
  have e5 := e2 (w.2 - a) ⟨by linarith [w3.1], by linarith [w3.2]⟩
  rw [← e3] at e5
  rw [add_sub_cancel] at e3 e4 e5
  obtain ⟨e6, e7⟩ := hab e1 w2
  simp only at e6 e7
  rw [← e3] at e7
  rw [← e4] at e6
  have e8 : ∀ i', ∀ s' ∈ M.box, (∃ k : ℤ, q' w.2 i' s' = k * M.width s') → i' = i ∧ s' = s := by
    intro i' s' hs' hk'
    by_contra hcon
    exact e7 i' s' hs' hcon hk'
  intro i₁ s₁ hs₁ hk₁
  obtain ⟨rfl, rfl⟩ := e8 i₁ s₁ hs₁ hk₁
  exact ⟨((ustrict_iff _).1 e5).2, e6, e8⟩

/-- Simple crossings persist for nearby trajectories, up to a fixed time. -/
theorem nearby_simple {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Ici 0) q v)
    (h0 : M.UStrict (q 0)) (hf0 : OffFolds M (q 0)) {t T : ℝ} (htT : t < T)
    (hsimple : ∀ u ∈ Icc 0 t, SimpleAt M q v u) :
    ∀ᶠ y in 𝓝 (q 0, v 0), ∀ q' v' : ℝ → Conf ι ν, M.IsURegularTrajectoryOn (Icc 0 T) q' v' →
      (q' 0, v' 0) = y → ∀ u ∈ Icc 0 t, SimpleAt M q' v' u := by
  have key : ∀ τ ∈ Icc 0 t, ∀ᶠ w : (Conf ι ν × Conf ι ν) × ℝ in 𝓝 (q 0, v 0) ×ˢ 𝓝 τ,
      0 ≤ w.2 → ∀ q' v' : ℝ → Conf ι ν, M.IsURegularTrajectoryOn (Icc 0 T) q' v' →
        (q' 0, v' 0) = w.1 → SimpleAt M q' v' w.2 := by
    intro τ hτ
    by_cases hf : OffFolds M (q τ)
    · filter_upwards [near_off hreg h0 hτ.1 (hτ.2.trans_lt htT) hf] with w hw h1 q' v' hr hx
      exact (hw h1 q' v' hr hx).simpleAt
    · unfold OffFolds at hf
      push Not at hf
      obtain ⟨i, s, hs, k, hk⟩ := hf
      have hτ0 : 0 < τ := by
        refine lt_of_le_of_ne hτ.1 fun h => ?_
        rw [← h] at hk
        exact hf0 i s hs k hk
      filter_upwards [near_fold hreg h0 hτ0 (hτ.2.trans_lt htT) hs ⟨k, hk⟩ (hsimple τ hτ)]
        with w hw _ using hw
  have h2 := isCompact_Icc.mem_prod_nhdsSet_of_forall key
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 h2
  filter_upwards [hpa] with a ha q' v' hr hxa u hu
  exact hab ha (subset_of_mem_nhdsSet hpb hu) hu.1 q' v' hr hxa

/-- A trajectory that starts at an interior position off the folds is regular and off the folds
for a short time in the past, too. -/
theorem exists_left {q v : ℝ → Conf ι ν} (h : M.RegularAt q v 0) (h0 : M.UStrict (q 0))
    (hf0 : OffFolds M (q 0)) :
    ∃ δ > 0, ∀ u ∈ Ioo (-δ) 0, M.RegularAt q v u ∧ OffFolds M (q u) := by
  have hc := continuousAt_of_regularAt h
  obtain ⟨vm, ε, hε, hl, -, -⟩ := h
  have h1 : ∀ᶠ u in 𝓝 (0 : ℝ), M.UStrict (q u) ∧ OffFolds M (q u) :=
    (hc.eventually ((Brid.isOpen_uStrict M).mem_nhds h0)).and
      (hc.eventually (isOpen_offFolds.mem_nhds hf0))
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have h3 : ∀ u ∈ Ioo (-min ε δ) 0, M.UStrict (q u) ∧ OffFolds M (q u) := fun u hu => h2 (by
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hu.1, hu.2, min_le_right ε δ])
  refine ⟨min ε δ, lt_min hε hδ, fun u hu => ⟨?_, (h3 u hu).2⟩⟩
  have hle := min_le_left ε δ
  obtain ⟨h4, h5⟩ := hl u ⟨by linarith [hu.1], hu.2⟩
  refine ⟨vm, min (u + ε) (-u), lt_min (by linarith [hu.1]) (by linarith [hu.2]),
    fun x hx => ?_, fun x hx => ?_, Or.inl ⟨h4, (h3 u hu).1⟩⟩
  · obtain ⟨h6, h7⟩ := hl x ⟨by linarith [hx.1, min_le_left (u + ε) (-u)], by
      linarith [hx.2, hu.2]⟩
    exact ⟨h6, by rw [h7, h5]; module⟩
  · obtain ⟨h6, h7⟩ := hl x ⟨by linarith [hx.1, hu.1], by
      linarith [hx.2, min_le_right (u + ε) (-u)]⟩
    exact ⟨by rw [h6, h4], by rw [h7, h5, h4]; module⟩

/-! ### The derivative of the physical flow at positive times -/

/-- The states near the folded state have regular physical trajectories. The state at the time `t`
is a function of the initial state, and its derivative is the tangent map of the unfolded flow
between two changes of signs. No constraint is active at both ends. -/
theorem physical_nearby {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn univ q v)
    (h0 : M.UStrict (q 0)) (hf0 : OffFolds M (q 0)) (hsimple : ∀ u, SimpleAt M q v u) {t : ℝ}
    (ht : 0 < t) (hst : M.UStrict (q t)) (hft : OffFolds M (q t)) :
    ∃ A, M.IsTangent q v t A ∧ ∃ F : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν,
      HasFDerivAt F ((foldD M (q t)).comp ((LinearMap.toContinuousLinearMap A).comp
        (foldD M (q 0)))) (M.foldConf (q 0), M.foldVel (q 0) (v 0)) ∧
      ∀ᶠ y in 𝓝 (M.foldConf (q 0), M.foldVel (q 0) (v 0)), ∃ q' w' : ℝ → Conf ι ν,
        M.IsRegularTrajectoryOn (Icc 0 t) q' w' ∧ (q' 0, w' 0) = y ∧ (q' t, w' t) = F y ∧
        (∀ c, ¬ M.Active (q' 0) c) ∧ ∀ c, ¬ M.Active (q' t) c := by
  have hregI : M.IsURegularTrajectoryOn (Ici 0) q v := fun u _ => hreg u trivial
  obtain ⟨T, hT, hTf⟩ := stab_exists_free_between hregI ht.le (lt_add_one t)
  have hT0 : 0 < T := ht.trans hT.1
  have hsT : M.UStrict (q T) := hTf.stab_strict hregI hT0.le
  have hregT : M.IsURegularTrajectoryOn (Icc 0 T) q v := fun u _ => hreg u trivial
  obtain ⟨t₁, ht₁, ht₁T⟩ := exists_between hT.1
  obtain ⟨A, F₀, hA, hd, hF0, hev⟩ := state_eventually hregT h0 ht hT.1.le hst
  refine ⟨A, hA, ?_⟩
  -- the passage from the physical to the unfolded initial state
  set c₀ : Conf ι ν × Conf ι ν := (q 0 - M.foldVel (q 0) (M.foldConf (q 0)), 0) with hc₀
  set c₁ : Conf ι ν × Conf ι ν := (M.foldConf (q t) - M.foldVel (q t) (q t), 0) with hc₁
  set b : Conf ι ν × Conf ι ν := (M.foldConf (q 0), M.foldVel (q 0) (v 0)) with hb
  have hsub : ∀ p x y : Conf ι ν, M.foldVel p (x - y) = M.foldVel p x - M.foldVel p y :=
    M.foldTraj_vel_sub
  have hΨ : ∀ y, c₀ + foldD M (q 0) y =
      (q 0 + M.foldVel (q 0) (y.1 - M.foldConf (q 0)), M.foldVel (q 0) y.2) := by
    intro y
    rw [foldD_apply, hc₀, hsub]
    exact Prod.ext (by simp only [Prod.fst_add]; abel) (by simp only [Prod.snd_add, zero_add])
  have hΨb : c₀ + foldD M (q 0) b = (q 0, v 0) := by
    rw [hΨ, hb]
    simp only [sub_self, foldVel_foldVel]
    rw [show M.foldVel (q 0) 0 = 0 by simpa using M.foldTraj_vel_smul (q 0) 0 0, add_zero]
  have hdΨ : HasFDerivAt (fun y => c₀ + foldD M (q 0) y) (foldD M (q 0)) b :=
    (foldD M (q 0)).hasFDerivAt.const_add c₀
  have hd1 : HasFDerivAt (fun y => F₀ (c₀ + foldD M (q 0) y))
      ((LinearMap.toContinuousLinearMap A).comp (foldD M (q 0))) b :=
    HasFDerivAt.comp b (by rw [hΨb]; exact hd) hdΨ
  refine ⟨fun y => c₁ + foldD M (q t) (F₀ (c₀ + foldD M (q 0) y)),
    ((foldD M (q t)).hasFDerivAt.comp b hd1).const_add c₁, ?_⟩
  have hlimΨ : Tendsto (fun y => c₀ + foldD M (q 0) y) (𝓝 b) (𝓝 (q 0, v 0)) := by
    have := hdΨ.continuousAt.tendsto
    rwa [hΨb] at this
  -- what holds for the nearby unfolded states
  have hopen : ∀ p : Conf ι ν, M.UStrict p → OffFolds M p → ∀ᶠ p' in 𝓝 p,
      (M.UStrict p' ∧ OffFolds M p') ∧ (∀ V, M.foldVel p' V = M.foldVel p V) ∧
        M.foldConf p' = M.foldConf p + M.foldVel p (p' - p) := fun p hp hp' =>
    (((Brid.isOpen_uStrict M).eventually_mem hp).and (isOpen_offFolds.eventually_mem hp')).and
      (foldConf_local hp')
  have hn0 := state_near hregT h0 le_rfl hT0.le h0
    (((continuous_fst.tendsto (q 0, v 0)).eventually (hopen _ h0 hf0)))
  have hnt := state_near hregT h0 ht.le hT.1.le hst
    (((continuous_fst.tendsto (q t, v t)).eventually (hopen _ hst hft)))
  filter_upwards [hlimΨ.eventually (exists_nearby hregT h0 hT0 hsT), hlimΨ.eventually hev,
    hlimΨ.eventually (nearby_simple hregI h0 hf0 ht₁T fun u _ => hsimple u),
    hlimΨ.eventually hn0, hlimΨ.eventually hnt] with y y1 y2 y3 y4 y5
  obtain ⟨q', v', hr, hx⟩ := y1
  have hs' := y3 q' v' hr hx
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := y4 q' v' hr hx
  obtain ⟨⟨f1, f2⟩, f3, f4⟩ := y5 q' v' hr hx
  have g1 := y2 q' v' hr hx
  have hR := (regularOn_iff _ _ _).1 hr
  obtain ⟨δ, hδ, hleft⟩ := exists_left (hR 0 ⟨le_rfl, hT0.le⟩) e1 e2
  have hrI : M.IsURegularTrajectoryOn (Ioo (-δ) t₁) q' v' := by
    refine (regularOn_iff _ _ _).2 fun u hu => ?_
    rcases lt_or_ge u 0 with h | h
    · exact (hleft u ⟨hu.1, h⟩).1
    · exact hR u ⟨h, hu.2.le.trans ht₁T.le⟩
  obtain ⟨w', hw', hw't⟩ := M.regular_of_unfolded isOpen_Ioo hrI fun u hu => by
    rcases lt_or_ge u 0 with h | h
    · exact (hleft u ⟨hu.1, h⟩).2.simpleAt
    · exact hs' u ⟨h, hu.2.le⟩
  have hI : Icc 0 t ⊆ Ioo (-δ) t₁ := fun u hu => ⟨by linarith [hu.1], hu.2.trans_lt ht₁⟩
  rw [hΨ] at hx
  have hx1 : q' 0 = q 0 + M.foldVel (q 0) (y.1 - M.foldConf (q 0)) := congrArg Prod.fst hx
  have hx2 : v' 0 = M.foldVel (q 0) y.2 := congrArg Prod.snd hx
  refine ⟨fun u => M.foldConf (q' u), w', fun u hu => hw' u (hI hu), ?_, ?_,
    M.foldTraj_free ((ustrict_iff _).1 e1).1 ((ustrict_iff _).1 e1).2 e2,
    M.foldTraj_free ((ustrict_iff _).1 f1).1 ((ustrict_iff _).1 f1).2 f2⟩
  · refine Prod.ext ?_ ?_
    · simp only
      rw [e4, hx1, add_sub_cancel_left, foldVel_foldVel, add_sub_cancel]
    · simp only
      rw [hw't 0 (hI ⟨le_rfl, ht.le⟩) e2, e3, hx2, foldVel_foldVel]
  · rw [← g1, foldD_apply, hc₁]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add]
      rw [f4, hsub]; abel
    · simp only [Prod.snd_add, zero_add]
      rw [hw't t (hI ⟨ht.le, le_rfl⟩) f2, f3]

/-! ### Time reversal of physical trajectories -/

theorem reflect_facts {p : Conf ι ν} {c : Constraint ι ν} {V : Conf ι ν}
    (h : M.massInner V (M.normal p c) < 0) :
    M.massInner (-M.reflect (M.normal p c) V) (M.normal p c) < 0 ∧
      -V = M.reflect (M.normal p c) (-M.reflect (M.normal p c) V) := by
  have h1 := reflect_reflect (M := M) p c V
  have hneg : ∀ x n : Conf ι ν, M.massInner (-x) n = -M.massInner x n := fun x n => by
    have := mInner_smul_left (M := M) (-1) x n
    rw [neg_one_smul] at this
    rw [this]; ring
  set n := M.normal p c with hn
  have hn0 : n ≠ 0 := by
    intro h2
    rw [h2, mInner_zero_right] at h
    exact lt_irrefl _ h
  have h2 : (M.massInner V n + M.massInner (M.reflect n V) n) • n = 0 := by
    have h3 : M.reflect n (M.reflect n V) = V - (2 * M.massInner V n) • n -
        (2 * M.massInner (M.reflect n V) n) • n := rfl
    rw [h3] at h1
    have h4 : (2 : ℝ) • ((M.massInner V n + M.massInner (M.reflect n V) n) • n) =
        V - (V - (2 * M.massInner V n) • n - (2 * M.massInner (M.reflect n V) n) • n) := by module
    rw [h1, sub_self] at h4
    exact (smul_eq_zero.1 h4).resolve_left two_ne_zero
  have h3 := (smul_eq_zero.1 h2).resolve_right hn0
  refine ⟨by rw [hneg]; linarith, ?_⟩
  have h4 : M.reflect n (-M.reflect n V) = -M.reflect n (M.reflect n V) := by
    unfold reflect
    rw [hneg]; module
  rw [h4, h1]

/-- The reversed physical trajectory, with the velocities made right-continuous, is regular. At the
times without an active constraint its velocity is the negative one. -/
theorem physical_reverse {I : Set ℝ} {q w : ℝ → Conf ι ν} (h : M.IsRegularTrajectoryOn I q w) :
    ∃ w' : ℝ → Conf ι ν, M.IsRegularTrajectoryOn {u | -u ∈ I} (fun u => q (-u)) w' ∧
      ∀ u, -u ∈ I → (∀ c, ¬ M.Active (q (-u)) c) → w' u = -w (-u) := by
  classical
  -- the left limit of the velocity
  set L : ℝ → Conf ι ν := fun t => limUnder (𝓝[<] t) w with hL
  have hlim : ∀ {t a : ℝ} {W : Conf ι ν}, a < t → (∀ u ∈ Ioo a t, w u = W) → L t = W := by
    intro t a W ha h1
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT ha] with u hu using (h1 u hu).symm
  refine ⟨fun u => -L (-u), fun t ht => ?_, fun t ht hfree => ?_⟩
  · obtain ⟨hadm, vm, ε, hε, h1, h2, h3⟩ := h (-t) ht
    have hLt : L (-t) = vm := hlim (sub_lt_self _ hε) fun u hu => (h1 u hu).1
    refine ⟨hadm, -w (-t), ε, hε, fun u hu => ⟨?_, ?_⟩, fun u hu => ?_, ?_⟩
    · have h4 : L (-u) = w (-t) := hlim (a := -t) (by linarith [hu.2]) fun x hx =>
        (h2 x ⟨hx.1.le, by linarith [hx.2, hu.1]⟩).1
      simp only [h4]
    · simp only
      rw [(h2 (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).2]; module
    · rcases hu.1.eq_or_lt with rfl | hu1
      · exact ⟨rfl, by simp⟩
      have h4 : L (-u) = vm := hlim (a := -t - ε) (by linarith [hu.2]) fun x hx =>
        (h1 x ⟨hx.1, by linarith [hx.2]⟩).1
      refine ⟨by simp only [h4, hLt], ?_⟩
      simp only
      rw [(h1 (-u) ⟨by linarith [hu.2], by linarith⟩).2, hLt]; module
    · simp only [hLt]
      rcases h3 with ⟨h3, h4⟩ | ⟨c, h3, h4, h5⟩
      · exact Or.inl ⟨by rw [h3], h4⟩
      · obtain ⟨h6, h7⟩ := reflect_facts h4
        exact Or.inr ⟨c, h3, by rw [h5]; exact h6, by rw [h5]; exact h7⟩
  · obtain ⟨-, vm, ε, hε, h1, -, h3⟩ := h (-t) ht
    have hLt : L (-t) = vm := hlim (sub_lt_self _ hε) fun u hu => (h1 u hu).1
    simp only [hLt]
    rcases h3 with ⟨h3, -⟩ | ⟨c, h3, -⟩
    · rw [h3]
    · exact (hfree c ((h3 c).2 rfl)).elim

/-! ### The exceptional times -/

/-- The times without contact and without a coordinate on a fold. -/
def goodTimes (M : Model ι ν) (q : ℝ → Conf ι ν) : Set ℝ := {t | M.UStrict (q t) ∧ OffFolds M (q t)}

theorem ray_off {q₀ V : Conf ι ν}
    (h : ∀ i, ∀ s ∈ M.box, (∃ k : ℤ, q₀ i s = k * M.width s) → V i s ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), OffFolds M (q₀ + r • V) := by
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, ∀ s, s ∈ M.box →
      ¬ ∃ k : ℤ, q₀ i s + r * V i s = k * M.width s := by
    refine eventually_all.2 fun i => eventually_all.2 fun s => ?_
    by_cases hs : s ∈ M.box
    · filter_upwards [Semi.eventually_off_multiples (M.width_pos hs) (q₀ i s) (V i s) (h i s hs)]
        with r hr _ using hr
    · exact Eventually.of_forall fun _ h => (hs h).elim
  filter_upwards [h1] with r hr i s hs k hk
  exact hr i s hs ⟨k, hk⟩

/-- Around every time all other times are good. -/
theorem exists_good_nhds {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn univ q v)
    (hsimple : ∀ u, SimpleAt M q v u) (t : ℝ) :
    ∃ U ∈ 𝓝 t, ∀ u ∈ U, u ≠ t → u ∈ goodTimes M q := by
  have hR := fun u => (regularOn_iff _ _ _).1 hreg u trivial
  obtain ⟨vm, ε, hε, h1, h2, h3⟩ := hR t
  have hr := ray_off (M := M) (q₀ := q t) (V := v t) fun i s hs hk => (hsimple t i s hs hk).2.1
  have hl := ray_off (M := M) (q₀ := q t) (V := -vm) fun i s hs hk => by
    obtain ⟨h4, h5, -⟩ := hsimple t i s hs hk
    rcases h3 with ⟨h3, -⟩ | ⟨c, h3, -⟩
    · rw [h3] at h5
      simpa using h5
    · exact (h4 _ _ ((c.uactive_iff _).2 h3.1)).elim
  obtain ⟨δ₁, hδ₁, hr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hr
  obtain ⟨δ₂, hδ₂, hl⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hl
  have hδ₁ : 0 < δ₁ := hδ₁
  have hδ₂ : 0 < δ₂ := hδ₂
  refine ⟨Ioo (t - min ε δ₂) (t + min ε δ₁), Ioo_mem_nhds (sub_lt_self t (lt_min hε hδ₂))
    (lt_add_of_pos_right t (lt_min hε hδ₁)), fun u hu hne => ?_⟩
  have e1 := min_le_left ε δ₁
  have e2 := min_le_right ε δ₁
  have e3 := min_le_left ε δ₂
  have e4 := min_le_right ε δ₂
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨h4, h5⟩ := h1 u ⟨by linarith [hu.1], h⟩
    refine ⟨(hR u).strict (a := t - ε) (by linarith [hu.1]) fun x hx => ?_, ?_⟩
    · rw [(h1 x ⟨hx.1, hx.2.trans h⟩).1, h4]
    · have h6 : OffFolds M (q t + (t - u) • -vm) := hl ⟨sub_pos.2 h, by linarith [hu.1]⟩
      rwa [show q u = q t + (t - u) • -vm by rw [h5]; module]
  · obtain ⟨h4, h5⟩ := h2 u ⟨h.le, by linarith [hu.2]⟩
    refine ⟨(hR u).strict (a := t) h fun x hx => ?_, ?_⟩
    · rw [(h2 x ⟨hx.1.le, by linarith [hx.2, hu.2]⟩).1, h4]
    · have h6 : OffFolds M (q t + (u - t) • v t) := hr ⟨sub_pos.2 h, by linarith [hu.2]⟩
      rwa [h5]

theorem finite_bad {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn univ q v)
    (hsimple : ∀ u, SimpleAt M q v u) (a b : ℝ) : ((goodTimes M q)ᶜ ∩ Icc a b).Finite := by
  choose U hU hUg using exists_good_nhds hreg hsimple
  obtain ⟨S, -, hS⟩ := isCompact_Icc.elim_nhds_subcover (s := Icc a b) U fun t _ => hU t
  refine S.finite_toSet.subset fun u hu => ?_
  obtain ⟨t, htS, hut⟩ := mem_iUnion₂.1 (hS hu.2)
  by_contra hne
  exact hu.1 (hUg t u hut fun h => hne (by rw [h]; exact htS))

/-! ### The derivatives of the physical flow at all good times -/

theorem flowDerivative_pos {q v w : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn univ q v)
    (h0 : 0 ∈ goodTimes M q) (hsimple : ∀ u, SimpleAt M q v u)
    (hw0 : w 0 = M.foldVel (q 0) (v 0)) {t : ℝ} (ht : 0 < t) (hgt : t ∈ goodTimes M q) :
    ∃ A, M.IsFlowDerivative (fun u => M.foldConf (q u)) w t A ∧ ∃ A', M.IsTangent q v t A' ∧
      ∀ ξ, ‖A ξ‖ = ‖A' (foldD M (q 0) ξ)‖ := by
  obtain ⟨A', hA', F, hd, hev⟩ := physical_nearby hreg h0.1 h0.2 hsimple ht hgt.1 hgt.2
  refine ⟨_, ⟨F, by rw [hw0]; exact hd, ?_⟩, A', hA', fun ξ => ?_⟩
  · rw [hw0, uIcc_of_le ht.le]
    filter_upwards [hev] with y hy
    obtain ⟨q', w', h1, h2, h3, -⟩ := hy
    exact ⟨q', w', h1, h2, h3⟩
  · rw [ContinuousLinearMap.comp_apply, norm_foldD]; rfl

theorem flowDerivative_neg {q v w : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn univ q v)
    (h0 : 0 ∈ goodTimes M q) (hsimple : ∀ u, SimpleAt M q v u)
    (hw0 : w 0 = M.foldVel (q 0) (v 0)) {t : ℝ} (ht : t < 0) (hgt : t ∈ goodTimes M q) :
    ∃ A, M.IsFlowDerivative (fun u => M.foldConf (q u)) w t A := by
  obtain ⟨v', hv', hv't⟩ := exists_crossReversed fun u => (regularOn_iff _ _ _).1 hreg u trivial
  have hreg' : M.IsURegularTrajectoryOn univ (fun u => q (-u)) v' :=
    (regularOn_iff _ _ _).2 fun u _ => hv' u
  have hsimple' : ∀ u, SimpleAt M (fun u => q (-u)) v' u := by
    intro u i s hs hk
    obtain ⟨h1, h2, h3⟩ := hsimple (-u) i s hs hk
    refine ⟨h1, ?_, h3⟩
    rw [hv't u ((ustrict_iff _).2 ⟨(hreg (-u) trivial).1, h1⟩)]
    simpa using h2
  have hv0 : v' 0 = -v 0 := by
    rw [hv't 0 (by simpa using h0.1), neg_zero]
  obtain ⟨A', -, F, hd, hev⟩ := physical_nearby hreg' (by simpa using h0.1)
    (by simpa using h0.2) hsimple' (t := -t) (by linarith)
    (by simpa using hgt.1) (by simpa using hgt.2)
  simp only [neg_zero, hv0, foldTraj_vel_neg] at hd hev
  -- the reversal of states
  set R : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν) :=
    (ContinuousLinearMap.fst ℝ _ _).prod (-ContinuousLinearMap.snd ℝ _ _) with hR
  have hRa : ∀ x, R x = (x.1, -x.2) := fun x => rfl
  have hRb : R (M.foldConf (q 0), w 0) = (M.foldConf (q 0), -M.foldVel (q 0) (v 0)) := by
    rw [hRa, hw0]
  refine ⟨_, fun y => R (F (R y)), (R.hasFDerivAt.comp _
    (HasFDerivAt.comp _ (by rw [hRb]; exact hd) R.hasFDerivAt)), ?_⟩
  have hlim : Tendsto R (𝓝 (M.foldConf (q 0), w 0))
      (𝓝 (M.foldConf (q 0), -M.foldVel (q 0) (v 0))) := by
    rw [← hRb]; exact R.continuous.tendsto _
  filter_upwards [hlim.eventually hev] with y hy
  obtain ⟨q', w', h1, h2, h3, h4, h5⟩ := hy
  obtain ⟨w'', h6, h7⟩ := physical_reverse h1
  refine ⟨fun u => q' (-u), w'', fun u hu => h6 u ?_, ?_, ?_⟩
  · rw [uIcc_of_ge ht.le] at hu
    exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  · have h8 : w'' 0 = -w' 0 := by
      rw [h7 0 (by simpa using ht.le) (by simpa using h4), neg_zero]
    rw [hRa] at h2
    have h9 : q' 0 = y.1 := congrArg Prod.fst h2
    have h10 : w' 0 = -y.2 := congrArg Prod.snd h2
    exact Prod.ext (by simpa using h9) (by rw [h8, h10, neg_neg])
  · rw [← h3, hRa, h7 t ⟨by linarith, le_rfl⟩ h5]

theorem flowDerivative_zero {q v w : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn univ q v)
    (h0 : 0 ∈ goodTimes M q) (hsimple : ∀ u, SimpleAt M q v u)
    (hw0 : w 0 = M.foldVel (q 0) (v 0)) :
    M.IsFlowDerivative (fun u => M.foldConf (q u)) w 0 (ContinuousLinearMap.id ℝ _) := by
  obtain ⟨U, hU, hUg⟩ := exists_good_nhds hreg hsimple 0
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
  have ht : 0 < δ / 2 := half_pos hδ
  have hg : δ / 2 ∈ goodTimes M q := hUg _ (hδU (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]; linarith)) ht.ne'
  obtain ⟨A', -, F, -, hev⟩ := physical_nearby hreg h0.1 h0.2 hsimple ht hg.1 hg.2
  refine ⟨id, hasFDerivAt_id _, ?_⟩
  rw [hw0]
  filter_upwards [hev] with y hy
  obtain ⟨q', w', h1, h2, -⟩ := hy
  refine ⟨q', w', fun u hu => h1 u ?_, h2, h2⟩
  rw [uIcc_self, mem_singleton_iff] at hu
  rw [hu]; exact ⟨le_rfl, ht.le⟩

/-- The physical flow has a derivative along the folded trajectory at all good times, and at positive
times it stretches every vector as the tangent map of the unfolded flow does. -/
theorem exists_physical_derivatives {q v w : ℝ → Conf ι ν}
    (hreg : M.IsURegularTrajectoryOn univ q v) (h0 : 0 ∈ goodTimes M q)
    (hsimple : ∀ u, SimpleAt M q v u) (hw0 : w 0 = M.foldVel (q 0) (v 0)) :
    ∃ A : ℝ → (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν),
      (∀ t ∈ goodTimes M q, M.IsFlowDerivative (fun u => M.foldConf (q u)) w t (A t)) ∧
      ∀ t ∈ goodTimes M q, 0 < t → ∃ A', M.IsTangent q v t A' ∧
        ∀ ξ, ‖A t ξ‖ = ‖A' (foldD M (q 0) ξ)‖ := by
  have key : ∀ t, ∃ A : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν), t ∈ goodTimes M q →
      M.IsFlowDerivative (fun u => M.foldConf (q u)) w t A ∧ (0 < t → ∃ A', M.IsTangent q v t A' ∧
        ∀ ξ, ‖A ξ‖ = ‖A' (foldD M (q 0) ξ)‖) := by
    intro t
    by_cases hg : t ∈ goodTimes M q
    swap
    · exact ⟨0, fun h => (hg h).elim⟩
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · obtain ⟨A, hA⟩ := flowDerivative_neg hreg h0 hsimple hw0 ht hg
      exact ⟨A, fun _ => ⟨hA, fun h => (lt_asymm h ht).elim⟩⟩
    · exact ⟨_, fun _ => ⟨flowDerivative_zero hreg h0 hsimple hw0, fun h => (lt_irrefl _ h).elim⟩⟩
    · obtain ⟨A, hA, hA'⟩ := flowDerivative_pos hreg h0 hsimple hw0 ht hg
      exact ⟨A, fun _ => ⟨hA, fun _ => hA'⟩⟩
  choose A hA using key
  exact ⟨A, fun t ht => (hA t ht).1, fun t ht => (hA t ht).2⟩

/-! ### Null sets under the section over the open cell -/

/-- Almost every state of the unfolded phase space has its position in the interior. -/
theorem ae_interior (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) :
    ∀ᵐ x ∂M.uliouville, x.1 ∈ interior M.uconfSpace := by
  have hm : MeasurableSet {x : M.UPhase | ¬ x.1 ∈ interior M.uconfSpace} :=
    (measurable_fst isOpen_interior.measurableSet).compl
  rw [ae_iff, uliouville_null_iff hν hN hm]
  have h : M.interiorStates ∩ M.toPhase ⁻¹' {x : M.UPhase | ¬ x.1 ∈ interior M.uconfSpace} = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => hx.2 ?_
    exact M.uproj_mem_interior.2 ((uAvoids_iff_uStrict M _).2 hx.1.1)
  rw [h, measure_empty]

/-- A property of almost all unfolded states holds for almost all physical states, lifted to the
sheet over the open cell. -/
theorem ae_descend {P : M.UPhase → Prop} (h : ∀ᵐ x ∂M.uliouville, P x) :
    ∀ᵐ y ∂M.liouville, y.1 ∈ M.foldCell ∧ P (M.redToUnfolded y.1, y.2) := by
  have hcell : ∀ᵐ y ∂M.liouville, y.1 ∈ M.foldCell :=
    Measure.ae_smul_measure (Measure.quasiMeasurePreserving_fst.ae M.ae_mem_foldCell) _
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hφ : Measurable fun y : M.Phase => ((M.redToUnfolded y.1, y.2) : M.UPhase) :=
    (M.continuous_redToUnfolded.measurable.comp measurable_fst).prodMk measurable_snd
  have hcm : MeasurableSet {y : M.Phase | y.1 ∈ M.foldCell} :=
    measurable_fst M.isOpen_foldCell.measurableSet
  have hQm : MeasurableSet M.uconfSpace := Brid.measurableSet_uconfSpace M
  obtain ⟨c, hc0, -, hc⟩ := M.exists_haar_eq_unfoldedCellMeasure
  have h1 : M.liouville₀ ({y : M.Phase | y.1 ∈ M.foldCell} ∩
      (fun y : M.Phase => ((M.redToUnfolded y.1, y.2) : M.UPhase)) ⁻¹' N) = 0 := by
    have h2 := Brid.uliouville_eq_zero_iff.1 hN0
    rw [uliouville₀, hypd_prod_null_symm hNm] at h2
    rw [liouville₀, hypd_prod_null_symm (hcm.inter (hφ hNm))]
    filter_upwards [h2] with V hV
    have hNV : MeasurableSet ((fun x : M.UReduced => ((x, V) : M.UPhase)) ⁻¹' N) :=
      measurable_prodMk_right hNm
    have hV' : ((Measure.addHaar : Measure M.UReduced).restrict M.uconfSpace)
        ((fun x : M.UReduced => ((x, V) : M.UPhase)) ⁻¹' N) = 0 := hV
    rw [Measure.restrict_apply hNV, hc, smul_apply, smul_eq_mul, mul_eq_zero] at hV'
    have hV2 := hV'.resolve_left hc0
    rw [M.unfoldedCellMeasure_apply (hNV.inter hQm)] at hV2
    change ((Measure.addHaar : Measure M.Reduced).restrict M.confSpace)
      ((fun x : M.Reduced => ((x, V) : M.Phase)) ⁻¹' _) = 0
    rw [Measure.restrict_apply (measurable_prodMk_right (hcm.inter (hφ hNm)))]
    refine measure_mono_null ?_ hV2
    rintro x ⟨⟨hx1, hx2⟩, hx3⟩
    refine ⟨⟨hx2, ?_⟩, M.foldCell_subset_unfoldedCell hx1⟩
    obtain ⟨p, hp, rfl⟩ := hx3
    change M.uproj p ∈ M.uconfSpace
    rw [M.uproj_mem_uconfSpace, ← admissible_foldConf_iff, M.foldConf_of_walls hp.1]
    exact hp
  have h2 : ∀ᵐ y ∂M.liouville, y ∉ {y : M.Phase | y.1 ∈ M.foldCell} ∩
      (fun y : M.Phase => ((M.redToUnfolded y.1, y.2) : M.UPhase)) ⁻¹' N := by
    refine Measure.ae_smul_measure ?_ _
    exact measure_eq_zero_iff_ae_notMem.1 h1
  filter_upwards [hcell, h2] with y hy1 hy2
  refine ⟨hy1, ?_⟩
  by_contra hcon
  exact hy2 ⟨hy1, hN hcon⟩

end Lifted

/-! ### The descent -/

section Descent

variable {ι : Type} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

set_option linter.unusedVariables false in
/-- Complete hyperbolicity descends from the unfolded to the physical flow. -/
theorem hyperbolic_descend (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    (hne : (interior M.confSpace).Nonempty) {T : ℝ → M.UPhase → M.UPhase}
    (hT : M.IsUBilliardFlow T) {S : ℝ → M.Phase → M.Phase} (hS : M.IsBilliardFlow S)
    (h : UCompletelyHyperbolic T) : M.CompletelyHyperbolic S := by
  have hall := ae_descend ((h.and (hT.trajectory.and (M.ae_simple_crossings hT))).and
    (ae_interior (M := M) (by omega) hN))
  unfold CompletelyHyperbolic
  filter_upwards [hall, hS.trajectory] with y hy hyS
  obtain ⟨hcell, ⟨⟨q, v, hreg, hqT, hχ⟩, ⟨hT0, -⟩, hcross⟩, hint⟩ := hy
  obtain ⟨hS0, q', v', hreg', hqS⟩ := hyS
  obtain ⟨x, V⟩ := y
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hp : ∀ i (s : M.box), 0 < p i s ∧ p i s < M.width s := hcell
  -- the initial state of the unfolded trajectory
  have hq0 : M.uproj (q 0) = M.uproj p := by rw [(hqT 0).1, hT0]; rfl
  have hv0 : v 0 = V.1 := by rw [(hqT 0).2, hT0]
  have hpq : -p + q 0 ∈ M.utranslations := QuotientAddGroup.eq.1 hq0.symm
  have hst : M.UStrict (q 0) := by
    have h1 : M.uproj (q 0) ∈ interior M.uconfSpace := by rw [hq0]; exact hint
    exact (uAvoids_iff_uStrict M _).1 (M.uproj_mem_interior.1 h1)
  have hpoff : OffFolds M p := by
    intro i s hs k hk
    have h1 := hp i ⟨s, hs⟩
    have ha := M.width_pos hs
    simp only at h1
    rw [hk] at h1
    have h2 : (0 : ℝ) < k := by
      by_contra hcon
      nlinarith [h1.1, not_lt.1 hcon]
    have h3 : (k : ℝ) < 1 := by
      by_contra hcon
      nlinarith [h1.2, not_lt.1 hcon]
    have h4 : (0 : ℤ) < k := by exact_mod_cast h2
    have h5 : k < (1 : ℤ) := by exact_mod_cast h3
    omega
  have hoff : OffFolds M (q 0) := by
    intro i s hs k hk
    obtain ⟨k', hk'⟩ := Semi.on_fold_add M hpq hs (q := p) (i := i)
      ⟨k, by rw [add_neg_cancel_left]; exact hk⟩
    exact hpoff i s hs k' hk'
  have hsign : ∀ W, M.foldVel (q 0) W = W := by
    intro W
    have h1 : M.liftSigns p = fun _ => 1 := by
      have h2 := M.liftSigns_flip (fun _ => 1) hp
      have h3 : FoldSigns.flip (M := M) (fun _ => 1) p = p := by
        funext i; ext s
        rw [FoldSigns.flip_apply, FoldSigns.val]
        split_ifs <;> simp
      rwa [h3] at h2
    rw [foldVel_eq_flip, ← M.liftSigns_translation p (q 0) hpq, h1]
    funext i; ext s
    rw [FoldSigns.flip_apply, FoldSigns.val]
    split_ifs <;> simp
  have hsimple : ∀ u, SimpleAt M q v u := fun u i s hs hk =>
    hcross q v hreg hq0 hv0 u i s hs hk
  have hgood : (0 : ℝ) ∈ goodTimes M q := ⟨hst, hoff⟩
  -- the folded trajectory is the physical one
  obtain ⟨w, hw, hwt⟩ := M.regular_of_unfolded isOpen_univ hreg fun u _ => hsimple u
  have hw0 : w 0 = M.foldVel (q 0) (v 0) := hwt 0 trivial hoff
  have hwv : w 0 = v 0 := by rw [hw0, hsign]
  have hfold : M.foldConf p = p := M.foldConf_of_walls fun i s hs =>
    ⟨(hp i ⟨s, hs⟩).1.le, (hp i ⟨s, hs⟩).2.le⟩
  have hh : -M.foldConf (q 0) + q' 0 ∈ M.translations := by
    have h1 : -p + M.foldConf (q 0) ∈ M.translations := by
      have := M.foldConf_translation p (q 0) hpq
      rwa [hfold] at this
    have h2 : -p + q' 0 ∈ M.translations := by
      refine QuotientAddGroup.eq.1 ?_
      change M.proj p = M.proj (q' 0)
      rw [(hqS 0).1, hS0]
    have h3 := M.translations.sub_mem h2 h1
    convert h3 using 1
    abel
  have hw' : M.IsRegularTrajectory (fun u => M.foldConf (q u)) w := hw
  have hsame := (hw'.add_translation hh).unique hreg' (by abel)
    (by rw [hwv, hv0, (hqS 0).2, hS0])
  obtain ⟨A, hA, hA'⟩ := exists_physical_derivatives hreg hgood hsimple hw0
  refine ⟨fun u => M.foldConf (q u), w, hw', fun t => ⟨?_, ?_⟩, A, goodTimes M q,
    finite_bad hreg hsimple, hA, fun ξ hξ1 hξ2 hξ3 hξ4 hξ => ?_⟩
  · rw [← (hqS t).1]
    refine QuotientAddGroup.eq.2 ?_
    have h5 : -M.foldConf (q t) + q' t = -M.foldConf (q 0) + q' 0 := by
      rw [← (hsame t).1]; abel
    rw [h5]; exact hh
  · rw [← (hqS t).2, (hsame t).2]
  rw [hwv] at hξ3 hξ4
  obtain ⟨χ, hχ0, hlim⟩ := hχ ξ hξ1 hξ2 hξ3 hξ4 hξ
  refine ⟨χ, hχ0, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨t₁, ht₁⟩ := hlim ε hε
  filter_upwards [mem_inf_of_left (Ioi_mem_atTop (max t₁ 0)),
    mem_inf_of_right (mem_principal_self (goodTimes M q))] with t ht hgt
  obtain ⟨A', hAt, hnorm⟩ := hA' t hgt ((le_max_right _ _).trans_lt ht)
  have h6 : foldD M (q 0) ξ = ξ := by rw [foldD_apply, hsign, hsign]
  rw [Real.dist_eq, hnorm ξ, h6]
  exact ht₁ t ((le_max_left _ _).trans_lt ht) A' hAt

end Descent

end Hypd

alias hyperbolic_descend := Hypd.hyperbolic_descend

end Model

end HardBallsBox
