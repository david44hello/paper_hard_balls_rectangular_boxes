-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Top
public import HardBallsBox.Proofs.FlowMeasure
public import HardBallsBox.Proofs.FlowExists
public import HardBallsBox.Proofs.FoldFactor
public import HardBallsBox.Proofs.GrazingHits

/-!
# The displacement of one ball along the unfolded flow

The position of a regular trajectory is the integral of its velocity, so the displacement of one ball
is the integral of its velocity along the flow. This gives a jointly measurable function on the phase
space, which is a cocycle over the flow by the uniqueness of regular trajectories. The reversal of the
velocities preserves the Liouville measure and conjugates the flow to its inverse: the reversed
trajectory carries the left limits of the velocity, and these are the velocities themselves at a given
time for almost every state, since the flow preserves the measure and almost no state is in contact.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

/-! ### Piecewise affine curves -/

section Curve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Around every time the curve `f` is affine on both sides, and `g` is its velocity, continuous from the
right. -/
@[expose] def DispCurve (f g : ℝ → E) : Prop :=
  ∀ t, ∃ w : E, ∃ ε > (0 : ℝ), (∀ u ∈ Ioo (t - ε) t, g u = w ∧ f u = f t + (u - t) • w) ∧
    ∀ u ∈ Ico t (t + ε), g u = g t ∧ f u = f t + (u - t) • g t

theorem disp_hasDerivWithinAt {f : ℝ → E} {t : ℝ} {w : E} {s S : Set ℝ} (hS : S ∈ 𝓝[s] t)
    (h : ∀ u ∈ S, f u = f t + (u - t) • w) : HasDerivWithinAt f w s t := by
  have h1 : HasDerivAt (fun u : ℝ => f t + (u - t) • w) w t := by
    simpa using (((hasDerivAt_id t).sub_const t).smul_const w).const_add (f t)
  refine h1.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp)
  filter_upwards [hS] with u hu using h u hu

theorem DispCurve.right {f g : ℝ → E} (h : DispCurve f g) (t : ℝ) :
    HasDerivWithinAt f (g t) (Ioi t) t := by
  obtain ⟨w, ε, hε, -, h2⟩ := h t
  exact disp_hasDerivWithinAt (Ioo_mem_nhdsGT (lt_add_of_pos_right t hε))
    fun u hu => (h2 u ⟨hu.1.le, hu.2⟩).2

theorem DispCurve.continuous {f g : ℝ → E} (h : DispCurve f g) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, (h.right t).continuousWithinAt⟩
  obtain ⟨w, ε, hε, h1, -⟩ := h t
  exact (disp_hasDerivWithinAt (w := w) (Ioo_mem_nhdsLT (sub_lt_self t hε))
    fun u hu => (h1 u hu).2).continuousWithinAt

theorem DispCurve.locallyIntegrable {f g : ℝ → E} (h : DispCurve f g) :
    LocallyIntegrable g (volume : Measure ℝ) := by
  intro t
  obtain ⟨w, ε, hε, h1, h2⟩ := h t
  refine ⟨Ioo (t - ε) (t + ε), Ioo_mem_nhds (sub_lt_self t hε) (lt_add_of_pos_right t hε), ?_⟩
  have h3 : IntegrableOn g (Ioo (t - ε) t) :=
    (integrableOn_const (C := w) (by simp)).congr_fun (fun u hu => (h1 u hu).1.symm)
      measurableSet_Ioo
  have h4 : IntegrableOn g (Ico t (t + ε)) :=
    (integrableOn_const (C := g t) (by simp)).congr_fun (fun u hu => (h2 u hu).1.symm)
      measurableSet_Ico
  rw [← Ioo_union_Ico_eq_Ioo (sub_lt_self t hε) (lt_add_of_pos_right t hε).le]
  exact h3.union h4

/-- The curve is the integral of its velocity. -/
theorem DispCurve.integral_eq [CompleteSpace E] {f g : ℝ → E} (h : DispCurve f g) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, g s = f t - f 0 :=
  intervalIntegral.integral_eq_sub_of_hasDeriv_right h.continuous.continuousOn
    (fun x _ => h.right x) ((h.locallyIntegrable.integrableOn_isCompact isCompact_uIcc).intervalIntegrable)

/-- An integral over a variable interval is jointly measurable; it is written over a fixed interval. -/
theorem disp_measurable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {X : Type*}
    [MeasurableSpace X] {g : ℝ → X → E} (hg : Measurable fun p : ℝ × X => g p.1 p.2) :
    Measurable fun p : ℝ × X => ∫ s in (0 : ℝ)..p.1, g s p.2 := by
  have h1 : (fun p : ℝ × X => ∫ s in (0 : ℝ)..p.1, g s p.2) =
      fun p => p.1 • ∫ u in Ioc (0 : ℝ) 1, g (u * p.1) p.2 := by
    funext p
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.smul_integral_comp_mul_right (fun s => g s p.2) p.1, zero_mul, one_mul]
  have h2 : Measurable fun y : (ℝ × X) × ℝ => g (y.2 * y.1.1) y.1.2 :=
    hg.comp ((measurable_snd.mul (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst))
  have h3 : StronglyMeasurable fun p : ℝ × X => ∫ u in Ioc (0 : ℝ) 1, g (u * p.1) p.2 :=
    h2.stronglyMeasurable.integral_prod_right'
  rw [h1]
  exact measurable_fst.smul h3.measurable

end Curve

namespace Model

section Displacement

variable {κ : Type*} [Fintype κ] {ν : ℕ} {N : Model κ ν}

/-! ### Reversal of the velocities -/

theorem disp_toUnitSpeed_neg (v : N.velSpace) : N.toUnitSpeed (-v) = -N.toUnitSpeed v := by
  have h1 : N.massNorm (-v : N.velSpace).1 = N.massNorm v.1 := by
    simp [massNorm, massInner]
  rw [toUnitSpeed, h1, smul_neg, toUnitSpeed]

theorem disp_kinetic_neg (v : N.velSpace) : N.kinetic (-v : N.velSpace).1 = N.kinetic v.1 := by
  simp [kinetic, massInner]

/-- The uniform measure on the velocity sphere is invariant under the reversal. -/
theorem disp_neg_sphereMeasure :
    MeasurePreserving (fun v : N.velSpace => -v) N.sphereMeasure N.sphereMeasure := by
  set S : Set N.velSpace := {v | 0 < N.kinetic v.1 ∧ N.kinetic v.1 ≤ 1 / 2} with hS
  have h1 : (fun v : N.velSpace => -v) ⁻¹' S = S := by
    ext v
    simp only [hS, mem_preimage, mem_ofPred_eq, disp_kinetic_neg]
  have h2 : MeasurePreserving (fun v : N.velSpace => -v)
      ((Measure.addHaar : Measure N.velSpace).restrict S)
      ((Measure.addHaar : Measure N.velSpace).restrict S) := by
    have h3 := (Measure.measurePreserving_neg (Measure.addHaar : Measure N.velSpace)).restrict_preimage
      (s := S) N.measurableSet_shell
    rwa [show (Neg.neg : N.velSpace → N.velSpace) ⁻¹' S = S from h1] at h3
  refine ⟨measurable_neg, ?_⟩
  rw [sphereMeasure, Measure.map_map measurable_neg N.measurable_toUnitSpeed]
  have h4 : (fun v : N.velSpace => -v) ∘ N.toUnitSpeed = N.toUnitSpeed ∘ fun v => -v := by
    funext v
    exact (disp_toUnitSpeed_neg v).symm
  rw [h4, ← Measure.map_map N.measurable_toUnitSpeed measurable_neg, h2.map_eq]

/-- The reversal of the velocities preserves the Liouville measure. -/
theorem disp_neg_uliouville :
    MeasurePreserving (fun z : N.UPhase => (z.1, -z.2)) N.uliouville N.uliouville := by
  have : IsFiniteMeasure N.sphereMeasure := ⟨N.sphereMeasure_univ_lt_top⟩
  have h1 : MeasurePreserving (fun z : N.UPhase => (z.1, -z.2)) N.uliouville₀ N.uliouville₀ :=
    (MeasurePreserving.id _).prod disp_neg_sphereMeasure
  exact h1.smul_measure _

/-! ### Trajectories through almost every state -/

variable [LinearOrder κ]

omit [Fintype κ] in
/-- One ball of a regular trajectory moves on a piecewise affine curve. -/
theorem disp_curve {q v : ℝ → Conf κ ν} (h : ∀ t, N.RegularAt q v t) (k₀ : κ) :
    DispCurve (fun t => q t k₀) fun t => v t k₀ := by
  intro t
  obtain ⟨w, ε, hε, h1, h2, -⟩ := h t
  refine ⟨w k₀, ε, hε, fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨h3, h4⟩ := h1 u hu
    simp only [h3, h4, Pi.add_apply, Pi.smul_apply, and_self]
  · obtain ⟨h3, h4⟩ := h2 u hu
    simp only [h3, h4, Pi.add_apply, Pi.smul_apply, and_self]

/-- The flow follows the trajectory `(q, v)` of the state `z`. -/
@[expose] def DispFollows (T : ℝ → N.UPhase → N.UPhase) (z : N.UPhase) (q v : ℝ → Conf κ ν) : Prop :=
  Flex.FlexOrbit z q v ∧ ∀ t, N.uproj (q t) = (T t z).1 ∧ v t = (T t z).2.1

/-- The state has a regular trajectory, and the flow follows it. -/
@[expose] def DispGood (T : ℝ → N.UPhase → N.UPhase) (z : N.UPhase) : Prop :=
  ∃ q v, DispFollows T z q v

theorem disp_ae_good {T : ℝ → N.UPhase → N.UPhase} (hT : N.IsUBilliardFlow T) :
    ∀ᵐ z ∂N.uliouville, DispGood T z := by
  filter_upwards [hT.trajectory] with z hz
  obtain ⟨h0, q, v, hreg, h⟩ := hz
  exact ⟨q, v, ⟨fun t => (regularOn_iff _ _ _).1 hreg t trivial, by rw [(h 0).1, h0],
    by rw [(h 0).2, h0]⟩, h⟩

/-- Every regular trajectory through a good state is followed by the flow. -/
theorem DispGood.follows {T : ℝ → N.UPhase → N.UPhase} {z : N.UPhase} (hz : DispGood T z)
    {q v : ℝ → Conf κ ν} (h : Flex.FlexOrbit z q v) : DispFollows T z q v := by
  obtain ⟨q₁, v₁, h₁, h₂⟩ := hz
  refine ⟨h, fun t => ?_⟩
  obtain ⟨h3, h4⟩ := h.unique h₁ t
  exact ⟨h3.trans (h₂ t).1, h4.trans (h₂ t).2⟩

/-- The trajectory of a later state is the shifted trajectory. -/
theorem DispFollows.shift {T : ℝ → N.UPhase → N.UPhase} {z : N.UPhase} {q v : ℝ → Conf κ ν}
    (h : DispFollows T z q v) (s : ℝ) :
    Flex.FlexOrbit (T s z) (fun t => q (t + s)) fun t => v (t + s) := by
  refine ⟨fun t => ?_, ?_, ?_⟩
  · exact (regularOn_iff _ _ _).1 (Semi.uregular_shift_time
      ((regularOn_iff _ _ _).2 fun τ _ => h.1.1 τ) s) t trivial
  · simp only [zero_add]; exact (h.2 s).1
  · simp only [zero_add]; exact (h.2 s).2

/-- The trajectory of the reversed state is the reversed trajectory. -/
theorem DispFollows.reverse {T : ℝ → N.UPhase → N.UPhase} {z : N.UPhase} {q v : ℝ → Conf κ ν}
    (h : DispFollows T z q v) (h0 : N.UStrict (q 0)) :
    Flex.FlexOrbit ((z.1, -z.2) : N.UPhase) (fun t => q (-t)) fun t => -Flex.flexLeft v (-t) := by
  refine ⟨fun t => ?_, ?_, ?_⟩
  · simpa only [neg_neg] using (Flex.flex_reverse (h.1.1 (-t))).1
  · simp only [neg_zero]; exact h.1.2.1
  · simp only [neg_zero]
    rw [(Flex.flex_reverse (h.1.1 0)).2 h0, h.1.2.2]
    rfl

/-! ### The displacement -/

/-- The displacement of the ball `k₀` during the time `t`: the integral of its velocity along the flow. -/
@[expose] noncomputable def dispFun (T : ℝ → N.UPhase → N.UPhase) (k₀ : κ) (t : ℝ) (z : N.UPhase) :
    EuclideanSpace ℝ (Fin ν) :=
  ∫ s in (0 : ℝ)..t, (T s z).2.1 k₀

theorem disp_fun_measurable {T : ℝ → N.UPhase → N.UPhase} (hT : N.IsUBilliardFlow T) (k₀ : κ) :
    Measurable fun p : ℝ × N.UPhase => dispFun T k₀ p.1 p.2 :=
  disp_measurable (g := fun s z => (T s z).2.1 k₀)
    ((measurable_pi_apply k₀).comp (measurable_subtypeVal.comp (measurable_snd.comp hT.measurable)))

/-- Along a trajectory that the flow follows the integral is the displacement. -/
theorem DispFollows.dispFun_eq {T : ℝ → N.UPhase → N.UPhase} {z : N.UPhase} {q v : ℝ → Conf κ ν}
    (h : DispFollows T z q v) (k₀ : κ) (t : ℝ) : dispFun T k₀ t z = q t k₀ - q 0 k₀ := by
  rw [← (disp_curve h.1.1 k₀).integral_eq t, dispFun]
  simp only [(h.2 _).2]

/-- The displacement of one ball along the unfolded flow, as a function of the point of the phase space,
and the reversal of the velocities. -/
theorem exists_displacement {κ : Type*} [Fintype κ] [LinearOrder κ] {ν : ℕ} {N : Model κ ν}
    (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card κ) {T : ℝ → N.UPhase → N.UPhase}
    (hT : N.IsUBilliardFlow T) (k₀ : κ) :
    (∀ t, MeasurePreserving (T t) N.uliouville N.uliouville) ∧
      (∀ s t, ∀ᵐ z ∂N.uliouville, T (s + t) z = T t (T s z)) ∧
      MeasurePreserving (fun z : N.UPhase => (z.1, -z.2)) N.uliouville N.uliouville ∧
      (∀ t, ∀ᵐ z ∂N.uliouville, T t (z.1, -z.2) = ((T (-t) z).1, -(T (-t) z).2)) ∧
      ∃ D : ℝ → N.UPhase → EuclideanSpace ℝ (Fin ν),
        Measurable (fun p : ℝ × N.UPhase => D p.1 p.2) ∧
        (∀ s t, ∀ᵐ z ∂N.uliouville, D (s + t) z = D s z + D t (T s z)) ∧
        (∀ t, ∀ᵐ z ∂N.uliouville, D t (z.1, -z.2) = D (-t) z) ∧
        ∀ᵐ z ∂N.uliouville, ∀ q v : ℝ → Conf κ ν, N.IsURegularTrajectoryOn univ q v →
          N.uproj (q 0) = z.1 → v 0 = z.2.1 → ∀ t, D t z = q t k₀ - q 0 k₀ := by
  have hmp : ∀ t, MeasurePreserving (T t) N.uliouville N.uliouville :=
    fun t => Liou.flow_measurePreserving hν hN hT t
  have hgood := disp_ae_good hT
  have hstrict := Graz.graz_ae_strict (M := N) hν hN
  have hrev := disp_neg_uliouville (N := N)
  refine ⟨hmp, fun s t => ?_, hrev, fun t => ?_, dispFun T k₀, disp_fun_measurable hT k₀,
    fun s t => ?_, fun t => ?_, ?_⟩
  · filter_upwards [Liou.flo_ae_add hT (hmp s) t] with z hz using hz.symm
  · filter_upwards [hgood, hrev.quasiMeasurePreserving.ae hgood, hstrict,
      (hmp (-t)).quasiMeasurePreserving.ae hstrict] with z h1 h2 h3 h4
    obtain ⟨q, v, h⟩ := h1
    have h5 : N.UStrict (q 0) := (Comp.comp_strict_iff_mem _).2 (by rw [h.1.2.1]; exact h3)
    have h6 : N.UStrict (q (-t)) := (Comp.comp_strict_iff_mem _).2 (by rw [(h.2 _).1]; exact h4)
    obtain ⟨h7, h8⟩ := (h2.follows (h.reverse h5)).2 t
    refine Prod.ext (h7.symm.trans (h.2 (-t)).1) (Subtype.ext ?_)
    refine h8.symm.trans ?_
    change -Flex.flexLeft v (-t) = -(T (-t) z).2.1
    rw [(Flex.flex_reverse (h.1.1 (-t))).2 h6, (h.2 (-t)).2]
  · filter_upwards [hgood, (hmp s).quasiMeasurePreserving.ae hgood] with z h1 h2
    obtain ⟨q, v, h⟩ := h1
    rw [h.dispFun_eq, h.dispFun_eq, (h2.follows (h.shift s)).dispFun_eq, zero_add, add_comm t s]
    abel
  · filter_upwards [hgood, hrev.quasiMeasurePreserving.ae hgood, hstrict] with z h1 h2 h3
    obtain ⟨q, v, h⟩ := h1
    have h5 : N.UStrict (q 0) := (Comp.comp_strict_iff_mem _).2 (by rw [h.1.2.1]; exact h3)
    rw [h.dispFun_eq, (h2.follows (h.reverse h5)).dispFun_eq, neg_zero]
  · filter_upwards [hgood] with z hz q v hreg hq hv t
    exact (hz.follows ⟨fun τ => (regularOn_iff _ _ _).1 hreg τ trivial, hq, hv⟩).dispFun_eq k₀ t

end Displacement

end Model

end HardBallsBox
