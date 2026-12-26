-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.PhaseNull
public import HardBallsBox.Proofs.Components
public import HardBallsBox.Proofs.BaireWall
public import HardBallsBox.Proofs.PhysicalChart
public import HardBallsBox.Proofs.Folding
public import HardBallsBox.Proofs.Liouville

/-!
# Time reversal and transport of walls

A lifted state of any nonzero speed has a regular trajectory that covers the trajectory of the flow,
with the time multiplied by the speed. Hence an invariant set contains almost every state that
follows a word together with the end state of the word; since the set is invariant for each fixed
time only, the time that depends on the speed is reached by Fubini's theorem on the rays. For a fixed
time almost no trajectory is in a collision, by Fubini's theorem along the first free flight, so
that the flow is reversible almost everywhere and the reversal of an invariant set is invariant.

The end state of a word for a fixed total time is an analytic function of the initial state, a local
diffeomorphism that commutes with the flow direction. Walls are carried by it to walls. The
transposed inverse of its derivative on conormals has a closed form, `(z, w) ↦ (b, -a)` with
`(a, b)` the image of `(-w, z)`, because the tangent map is symplectic.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal ContDiff

namespace Model

namespace Tran

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### Translations, changes of time and time reversal of regular trajectories -/

/-- The relative projection of a translation of the unfolded torus is a lattice vector. -/
theorem relVel_translation {h : Conf ι ν} (hh : h ∈ M.utranslations) (e : M.Symbol) :
    ∃ k : Fin ν → ℤ, e.relVel h = M.shiftVec k := by
  have key : ∀ s, ∃ k : ℤ, e.relVel h s = k * M.period s := by
    intro s
    by_cases hs : s ∈ M.box
    · obtain ⟨a, ha⟩ := hh.1 s hs e.i
      obtain ⟨b, hb⟩ := hh.1 s hs e.j
      refine ⟨a - (e.ε s : ℤ) * b, ?_⟩
      rw [relVel_apply, ha, hb, period, ite_eq_left hs]
      push_cast; ring
    · obtain ⟨d, hd⟩ := hh.2 s hs
      obtain ⟨a, ha⟩ := hd e.i
      obtain ⟨b, hb⟩ := hd e.j
      refine ⟨a - b, ?_⟩
      rw [relVel_apply, ha, hb, period, ite_eq_right hs, e.parity s hs]
      push_cast; ring
  choose k hk using key
  exact ⟨k, by ext s; exact hk s⟩

/-- A translation of the unfolded torus permutes the contacts. -/
theorem exists_contact_perm {h : Conf ι ν} (hh : h ∈ M.utranslations) :
    ∃ f : M.Contact ≃ M.Contact, ∀ c q, (f c).e = c.e ∧ c.rel (q + h) = (f c).rel q := by
  choose k hk using relVel_translation (M := M) hh
  refine ⟨⟨fun c => ⟨c.e, c.n - k c.e, c.lt⟩, fun c => ⟨c.e, c.n + k c.e, c.lt⟩, fun c => ?_,
    fun c => ?_⟩, fun c q => ⟨rfl, ?_⟩⟩
  · exact Contact.ext' rfl (by simp)
  · exact Contact.ext' rfl (by simp)
  · change c.e.relVel (q + h) - M.shiftVec c.n = c.e.relVel q - M.shiftVec (c.n - k c.e)
    rw [map_add, hk]
    ext s
    simp [shiftVec]
    ring

theorem ustrict_translation {h : Conf ι ν} (hh : h ∈ M.utranslations) {q : Conf ι ν}
    (hq : M.UStrict q) : M.UStrict (q + h) := by
  obtain ⟨f, hf⟩ := exists_contact_perm (M := M) hh
  intro c
  rw [(hf c q).2]
  exact hq _

theorem out_smul (c : M.Contact) (q V : Conf ι ν) (x : ℝ) : c.out q (x • V) = x • c.out q V :=
  map_smul _ _ _

theorem out_neg (c : M.Contact) (q V : Conf ι ν) : c.out q (-V) = -c.out q V := map_neg _ _

/-- A translation of a regular trajectory is regular. -/
theorem regularAt_translation {h : Conf ι ν} (hh : h ∈ M.utranslations) {q v : ℝ → Conf ι ν}
    {t : ℝ} (H : M.RegularAt q v t) : M.RegularAt (fun u => q u + h) v t := by
  obtain ⟨vm, ε, hε, h1, h2, h3⟩ := H
  refine ⟨vm, ε, hε, fun u hu => ⟨(h1 u hu).1, ?_⟩, fun u hu => ⟨(h2 u hu).1, ?_⟩, ?_⟩
  · simp only [(h1 u hu).2]; abel
  · simp only [(h2 u hu).2]; abel
  rcases h3 with ⟨h3, h4⟩ | ⟨c, h3, h4, h5⟩
  · exact Or.inl ⟨h3, ustrict_translation hh h4⟩
  obtain ⟨f, hf⟩ := exists_contact_perm (M := M) hh
  have hr : (f.symm c).rel (q t + h) = c.rel (q t) := by
    rw [(hf _ _).2, Equiv.apply_symm_apply]
  have he : (f.symm c).e = c.e := by
    have := (hf (f.symm c) 0).1
    rwa [Equiv.apply_symm_apply, eq_comm] at this
  refine Or.inr ⟨f.symm c, ⟨by rw [hr]; exact h3.1, fun c' hc' => ?_⟩, ?_, ?_⟩
  · rw [(hf c' _).2]
    exact h3.2 _ fun h0 => hc' (by rw [← h0, Equiv.symm_apply_apply])
  · rw [hr, he]; exact h4
  · rw [Contact.out, hr, he]; exact h5

/-- A positive affine change of time of a regular trajectory is regular. -/
theorem regularAt_affine {q v : ℝ → Conf ι ν} {x a t : ℝ} (hx : 0 < x)
    (H : M.RegularAt q v (x * t + a)) :
    M.RegularAt (fun u => q (x * u + a)) (fun u => x • v (x * u + a)) t := by
  obtain ⟨vm, ε, hε, h1, h2, h3⟩ := H
  have hx' : x * (ε / x) = ε := by field_simp
  refine ⟨x • vm, ε / x, by positivity, fun u hu => ?_, fun u hu => ?_, ?_⟩
  · have hu' : x * u + a ∈ Ioo (x * t + a - ε) (x * t + a) := by
      have g1 := mul_lt_mul_of_pos_left hu.1 hx
      have g2 := mul_lt_mul_of_pos_left hu.2 hx
      constructor <;> nlinarith
    obtain ⟨g1, g2⟩ := h1 _ hu'
    refine ⟨by simp only [g1], ?_⟩
    simp only [g2]; module
  · have hu' : x * u + a ∈ Ico (x * t + a) (x * t + a + ε) := by
      have g1 := mul_le_mul_of_nonneg_left hu.1 hx.le
      have g2 := mul_lt_mul_of_pos_left hu.2 hx
      constructor <;> nlinarith
    obtain ⟨g1, g2⟩ := h2 _ hu'
    refine ⟨by simp only [g1], ?_⟩
    simp only [g2]; module
  · rcases h3 with ⟨h3, h4⟩ | ⟨c, h3, h4, h5⟩
    · exact Or.inl ⟨by simp only [h3], h4⟩
    · refine Or.inr ⟨c, h3, ?_, ?_⟩
      · rw [map_smul, real_inner_smul_right]
        exact mul_neg_of_pos_of_neg hx h4
      · simp only [h5, out_smul]

/-- Near every time a regular trajectory touches nothing, except possibly at that time. -/
theorem RegularAt.eventually_strict {q v : ℝ → Conf ι ν} (H : ∀ t, M.RegularAt q v t) (t : ℝ) :
    ∃ ε > 0, ∀ u, |u - t| < ε → u ≠ t → M.UStrict (q u) := by
  obtain ⟨vm, ε, hε, h1, h2, -⟩ := H t
  refine ⟨ε, hε, fun u hu hne => ?_⟩
  rw [abs_lt] at hu
  rcases lt_or_gt_of_ne hne with h | h
  · refine (H u).strict (a := t - ε) (by linarith) fun w hw => ?_
    rw [(h1 w ⟨hw.1, hw.2.trans h⟩).1, (h1 u ⟨by linarith, h⟩).1]
  · refine (H u).strict (a := t) h fun w hw => ?_
    rw [(h2 w ⟨hw.1.le, by linarith [hw.2]⟩).1, (h2 u ⟨h.le, by linarith⟩).1]

/-- **Time reversal.** The reversed trajectory, with the velocities made right-continuous, is
regular. At the times when nothing is touched its velocity is the negative one. -/
theorem exists_reversed {q v : ℝ → Conf ι ν} (H : ∀ t, M.RegularAt q v t) :
    ∃ w : ℝ → Conf ι ν, (∀ t, M.RegularAt (fun u => q (-u)) w t) ∧
      ∀ t, M.UStrict (q (-t)) → w t = -v (-t) := by
  choose vl ε hε hl hr hc using H
  -- the left velocity on the two sides of a time
  have hL : ∀ t, ∀ u ∈ Ioo (t - ε t) t, vl u = vl t := by
    intro t u hu
    obtain ⟨w, hw1, hw2⟩ := exists_between (max_lt hu.1 (sub_lt_self u (hε u)))
    rw [← (hl u w ⟨(le_max_right _ _).trans_lt hw1, hw2⟩).1,
      (hl t w ⟨(le_max_left _ _).trans_lt hw1, hw2.trans hu.2⟩).1]
  have hR : ∀ t, ∀ u ∈ Ioo t (t + ε t), vl u = v t := by
    intro t u hu
    obtain ⟨w, hw1, hw2⟩ := exists_between (max_lt hu.1 (sub_lt_self u (hε u)))
    rw [← (hl u w ⟨(le_max_right _ _).trans_lt hw1, hw2⟩).1,
      (hr t w ⟨((le_max_left _ _).trans_lt hw1).le, hw2.trans hu.2⟩).1]
  refine ⟨fun u => -vl (-u), fun t => ⟨-v (-t), ε (-t), hε _, fun u hu => ⟨?_, ?_⟩,
    fun u hu => ⟨?_, ?_⟩, ?_⟩, fun t ht => ?_⟩
  · simp only [hR (-t) (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩]
  · simp only [(hr (-t) (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).2]; module
  · rcases hu.1.eq_or_lt with rfl | h
    · rfl
    · simp only [hL (-t) (-u) ⟨by linarith [hu.2], by linarith⟩]
  · rcases hu.1.eq_or_lt with rfl | h
    · simp
    · simp only [(hl (-t) (-u) ⟨by linarith [hu.2], by linarith⟩).2]; module
  · rcases hc (-t) with ⟨h3, h4⟩ | ⟨c, h3, h4, h5⟩
    · exact Or.inl ⟨by simp only [h3], h4⟩
    · refine Or.inr ⟨c, h3, ?_, ?_⟩
      · rw [map_neg, inner_neg_right, h5, c.inner_rel_out _ _ h3.1]
        simpa using h4
      · simp only [h5, out_neg, out_out c _ _ h3.1]
  · rcases hc (-t) with ⟨h3, -⟩ | ⟨c, h3, -, -⟩
    · simp only [h3]
    · exact absurd ht (stab_not_strict h3)

/-! ### The flow and the regular trajectories -/

/-- The states of the unfolded phase space with a regular trajectory that the flow follows. -/
@[expose] def Good (T : ℝ → M.UPhase → M.UPhase) (y : M.UPhase) : Prop :=
  T 0 y = y ∧ ∃ q v : ℝ → Conf ι ν, M.IsURegularTrajectoryOn univ q v ∧
    ∀ t, M.uproj (q t) = (T t y).1 ∧ v t = (T t y).2.1

theorem massNorm_pos {x : Conf ι ν} (hx : x ≠ 0) : 0 < M.massNorm x :=
  Real.sqrt_pos.2 (mInner_self_pos hx)

theorem massNorm_smul {x : ℝ} (hx : 0 < x) (V : Conf ι ν) :
    M.massNorm (x • V) = x * M.massNorm V := by
  rw [massNorm, mInner_smul_self, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le, massNorm]

theorem toUnitSpeed_smul {x : ℝ} (hx : 0 < x) (v : M.velSpace) :
    M.toUnitSpeed (x • v) = M.toUnitSpeed v := by
  have h : M.massNorm (x • v).1 = x * M.massNorm v.1 := massNorm_smul hx v.1
  rw [toUnitSpeed, h, toUnitSpeed, smul_smul]
  congr 1
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hx.ne', mul_one]

/-- The lifted trajectory of a state, with its own speed. -/
theorem exists_lifted {T : ℝ → M.UPhase → M.UPhase} {x : M.LState} (hx : x.2 ≠ 0)
    (hg : Good T (M.toPhase x)) : ∃ q v : ℝ → Conf ι ν, (∀ t, M.RegularAt q v t) ∧
      q 0 = x.1 ∧ v 0 = x.2.1 ∧ ∀ t, M.uproj (q t) = (T (M.massNorm x.2.1 * t) (M.toPhase x)).1 ∧
        v t = M.massNorm x.2.1 • (T (M.massNorm x.2.1 * t) (M.toPhase x)).2.1 := by
  obtain ⟨h0, q, v, hreg, ht⟩ := hg
  have hreg' := fun t => (regularOn_iff _ _ _).1 hreg t (mem_univ t)
  have hV : 0 < M.massNorm x.2.1 := massNorm_pos fun h => hx (Subtype.ext h)
  have h1 : M.uproj (q 0) = M.uproj x.1 := by rw [(ht 0).1, h0]; rfl
  have h2 : -q 0 + x.1 ∈ M.utranslations := QuotientAddGroup.eq.1 h1
  have h3 : v 0 = (M.massNorm x.2.1)⁻¹ • x.2.1 := by rw [(ht 0).2, h0]; rfl
  refine ⟨fun u => q (M.massNorm x.2.1 * u + 0) + (-q 0 + x.1),
    fun u => M.massNorm x.2.1 • v (M.massNorm x.2.1 * u + 0), fun t => ?_, ?_, ?_,
    fun t => ⟨?_, ?_⟩⟩
  · exact regularAt_translation h2 (regularAt_affine hV (hreg' _))
  · simp
  · simp [h3, smul_smul, hV.ne']
  · simp only [add_zero, ← (ht _).1]
    exact (QuotientAddGroup.eq.2 (by simpa using h2)).symm
  · simp only [add_zero, (ht _).2]

/-- The end of a word keeps the mass norm of the velocity. -/
theorem endState_massInner (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → M.massInner (endState q V s l).2 (endState q V s l).2 = M.massInner V V := by
  induction l with
  | nil => intro q V s _; rfl
  | cons a l ih =>
    rintro q V s ⟨-, -, h1, -, h2⟩
    rw [endState, ih _ _ _ h2, mInner_out _ _ _ _ h1.1]

/-- A lifted state that follows a word is carried by the flow to the end of the word. -/
theorem flow_follows {T : ℝ → M.UPhase → M.UPhase} {x x' : M.LState} (hx : x ∈ M.interiorStates)
    (hg : Good T (M.toPhase x)) {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows x.1 x.2.1 s l)
    (hx' : endState x.1 x.2.1 s l = (x'.1, x'.2.1)) :
    T (M.massNorm x.2.1 * totalTime s l) (M.toPhase x) = M.toPhase x' := by
  obtain ⟨q, v, hreg, h0, h1, h2⟩ := exists_lifted hx.2 hg
  have hV : 0 < M.massNorm x.2.1 := massNorm_pos fun h => hx.2 (Subtype.ext h)
  have h3 : endState (q 0) (v 0) s l = (q (totalTime s l), v (totalTime s l)) :=
    Follows.stab_endState_eq ((regularOn_iff _ _ _).2 fun t _ => hreg t) (by rw [h0]; exact hx.1)
      (by rw [h0, h1]; exact hF)
  rw [h0, h1, hx'] at h3
  have h4 : M.massNorm x'.2.1 = M.massNorm x.2.1 := by
    have := endState_massInner l _ _ _ hF
    rw [hx'] at this
    exact congrArg Real.sqrt this
  have h5 : x'.1 = q (totalTime s l) := congrArg Prod.fst h3
  have h6 : x'.2.1 = v (totalTime s l) := congrArg Prod.snd h3
  refine Prod.ext ?_ (Subtype.ext ?_)
  · rw [← (h2 _).1, ← h5]; rfl
  · change _ = (M.massNorm x'.2.1)⁻¹ • x'.2.1
    rw [h4, h6, (h2 _).2, smul_smul, inv_mul_cancel₀ hV.ne', one_smul]

/-! ### Linear changes of the lifted states and null sets -/

theorem isOpen_interiorStates : IsOpen M.interiorStates := by
  have h := isOpen_avoid (M := M) ∅
  have h1 : IsOpen {q : Conf ι ν | M.UStrict q} := by simpa [UStrict] using h
  exact (h1.preimage continuous_fst).inter (isOpen_ne_fun continuous_snd continuous_const)

theorem exists_revEquiv (M : Model ι ν) : ∃ f : M.LState ≃L[ℝ] M.LState, ∀ x, f x = rev x := by
  refine ⟨(ContinuousLinearEquiv.refl ℝ (Conf ι ν)).prodCongr (ContinuousLinearEquiv.neg ℝ),
    fun x => rfl⟩

theorem exists_speedEquiv (M : Model ι ν) {a : ℝ} (ha : a ≠ 0) :
    ∃ f : M.LState ≃L[ℝ] M.LState, ∀ x, f x = (x.1, a • x.2) := by
  refine ⟨(ContinuousLinearEquiv.refl ℝ (Conf ι ν)).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 a ha)), fun x => rfl⟩

theorem exists_flightEquiv (M : Model ι ν) (a : ℝ) :
    ∃ f : M.LState ≃L[ℝ] M.LState, ∀ x, f x = (x.1 + a • x.2.1, x.2) := by
  let g : ℝ → M.LState →L[ℝ] M.LState := fun a =>
    (ContinuousLinearMap.fst ℝ (Conf ι ν) M.velSpace +
      a • M.velSpace.subtypeL.comp (ContinuousLinearMap.snd ℝ (Conf ι ν) M.velSpace)).prod
      (ContinuousLinearMap.snd ℝ (Conf ι ν) M.velSpace)
  have hg : ∀ a x, g a x = (x.1 + a • x.2.1, x.2) := fun a x => rfl
  have hgg : ∀ a, (g a).comp (g (-a)) = ContinuousLinearMap.id ℝ M.LState := fun a =>
    ContinuousLinearMap.ext fun x => by
      change g a (g (-a) x) = x
      rw [hg, hg]; refine Prod.ext ?_ rfl; simp only; module
  exact ⟨ContinuousLinearEquiv.ofContinuousLinearMap (g a) (g (-a)) (hgg a)
    (by simpa using hgg (-a)), fun x => rfl⟩

theorem null_preimage (f : M.LState ≃L[ℝ] M.LState) {S : Set M.LState}
    (h : (Measure.addHaar : Measure M.LState) S = 0) :
    (Measure.addHaar : Measure M.LState) (f ⁻¹' S) = 0 := by
  rw [Measure.addHaar_preimage_continuousLinearEquiv, h, mul_zero]

theorem ae_comp (f : M.LState ≃L[ℝ] M.LState) {P : M.LState → Prop}
    (h : ∀ᵐ x ∂(Measure.addHaar : Measure M.LState), P x) :
    ∀ᵐ x ∂(Measure.addHaar : Measure M.LState), P (f x) :=
  ae_iff.2 (null_preimage f (ae_iff.1 h))

/-- A property of almost all points of the phase space holds for almost all lifted states. -/
theorem ae_lift (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {P : M.UPhase → Prop}
    (h : ∀ᵐ y ∂M.uliouville, P y) : ∀ᵐ x ∂(Measure.addHaar : Measure M.LState),
      x ∈ M.interiorStates → P (M.toPhase x) := by
  have h1 : M.uliouville (toMeasurable M.uliouville {y | ¬ P y}) = 0 := by
    rw [measure_toMeasurable]; exact ae_iff.1 h
  have h2 := (uliouville_null_iff hν hN (measurableSet_toMeasurable _ _)).1 h1
  refine ae_iff.2 (measure_mono_null (fun x hx => ?_) h2)
  obtain ⟨h3, h4⟩ := Classical.not_imp.1 hx
  exact ⟨h3, subset_toMeasurable _ _ h4⟩

/-- A measurable property that holds for almost all lifted states holds for almost all points of the
phase space. -/
theorem ae_of_lift (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {P : M.UPhase → Prop}
    (hP : MeasurableSet {y | P y}) (h : ∀ᵐ x ∂(Measure.addHaar : Measure M.LState),
      x ∈ M.interiorStates → P (M.toPhase x)) : ∀ᵐ y ∂M.uliouville, P y := by
  refine ae_iff.2 ((uliouville_null_iff hν hN hP.compl).2 (measure_mono_null (fun x hx => ?_)
    (ae_iff.1 h)))
  exact Classical.not_imp.2 ⟨hx.1, hx.2⟩

theorem measurable_massNorm : Measurable fun x : M.LState => M.massNorm x.2.1 :=
  Real.continuous_sqrt.measurable.comp ((continuous_mInner_self M).comp
    (continuous_subtypeVal.comp continuous_snd)).measurable

theorem measurable_flow {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (t : ℝ) :
    Measurable (T t) := hT.measurable.comp (measurable_const.prodMk measurable_id)

/-- An invariant set is invariant also for times that depend on the speed. -/
theorem ae_invariant_speed {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (hν : 1 ≤ ν)
    (hN : 2 ≤ Fintype.card ι) {E : Set M.UPhase} (hE : IsInvariant T E) {τ : ℝ} (hτ : τ ≠ 0) :
    ∀ᵐ x ∂(Measure.addHaar : Measure M.LState), x ∈ M.interiorStates →
      (T (M.massNorm x.2.1 * τ) (M.toPhase x) ∈ E ↔ M.toPhase x ∈ E) := by
  have hI : MeasurableSet M.interiorStates := isOpen_interiorStates.measurableSet
  have hP := measurable_toPhase (M := M)
  have h1 : ∀ t, ∀ᵐ x ∂(Measure.addHaar : Measure M.LState), x ∈ M.interiorStates →
      (T t (M.toPhase x) ∈ E ↔ M.toPhase x ∈ E) := fun t =>
    ae_lift hν hN (hE.2 t).mem_iff
  have hS : MeasurableSet {p : ℝ × M.LState | p.2 ∈ M.interiorStates →
      (T p.1 (M.toPhase p.2) ∈ E ↔ M.toPhase p.2 ∈ E)} := by
    refine measurableSet_setOfPred.2 (Measurable.imp (measurable_snd hI).mem (Measurable.iff ?_ ?_))
    · exact (hT.measurable.comp (measurable_fst.prodMk (hP.comp measurable_snd)) hE.1).mem
    · exact ((hP.comp measurable_snd) hE.1).mem
  have h2 := (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) hS).1 (ae_of_all _ h1)
  have h3 : ∀ᵐ x ∂(Measure.addHaar : Measure M.LState), ∀ᵐ a ∂(volume : Measure ℝ), 0 < a →
      ((x.1, a • x.2) : M.LState) ∈ M.interiorStates →
      (T (M.massNorm (a • x.2).1 * τ) (M.toPhase (x.1, a • x.2)) ∈ E ↔
        M.toPhase (x.1, a • x.2) ∈ E) := by
    filter_upwards [h2] with x hx
    by_cases hxi : x ∈ M.interiorStates
    · have hV : 0 < M.massNorm x.2.1 := massNorm_pos fun h => hxi.2 (Subtype.ext h)
      have h4 := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
        (mul_ne_zero hV.ne' hτ)).ae hx
      filter_upwards [h4] with a ha ha0 _
      have e1 : M.toPhase (x.1, a • x.2) = M.toPhase x := Prod.ext rfl (toUnitSpeed_smul ha0 _)
      have e2 : M.massNorm (a • x.2).1 * τ = (M.massNorm x.2.1 * τ) • a := by
        rw [show (a • x.2).1 = a • x.2.1 from rfl, massNorm_smul ha0, smul_eq_mul]; ring
      rw [e1, e2]
      exact ha hxi
    · filter_upwards with a _ hmem
      exact absurd ⟨hmem.1, fun h => hmem.2 (by simp [h])⟩ hxi
  have hS' : MeasurableSet {p : ℝ × M.LState | 0 < p.1 →
      ((p.2.1, p.1 • p.2.2) : M.LState) ∈ M.interiorStates →
      (T (M.massNorm (p.1 • p.2.2).1 * τ) (M.toPhase (p.2.1, p.1 • p.2.2)) ∈ E ↔
        M.toPhase (p.2.1, p.1 • p.2.2) ∈ E)} := by
    have hm : Measurable fun p : ℝ × M.LState => ((p.2.1, p.1 • p.2.2) : M.LState) := by
      have : Continuous fun p : ℝ × M.LState => ((p.2.1, p.1 • p.2.2) : M.LState) := by fun_prop
      exact this.measurable
    refine measurableSet_setOfPred.2 (Measurable.imp (measurable_fst measurableSet_Ioi).mem
      (Measurable.imp (hm hI).mem (Measurable.iff ?_ ?_)))
    · exact (hT.measurable.comp (((measurable_massNorm.comp hm).mul_const τ).prodMk
        (hP.comp hm)) hE.1).mem
    · exact ((hP.comp hm) hE.1).mem
  have h4 := (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) hS').2 h3
  have h5 : ∃ᵐ a ∂(volume : Measure ℝ), 0 < a := by
    rw [frequently_ae_iff]
    change volume (Ioi (0 : ℝ)) ≠ 0
    simp
  obtain ⟨a, ha, h6⟩ := (h5.and_eventually h4).exists
  obtain ⟨f, hf⟩ := exists_speedEquiv M (inv_ne_zero ha.ne')
  filter_upwards [ae_comp f h6] with x hx
  have h7 := hx ha
  rw [hf] at h7
  simpa only [smul_inv_smul₀ ha.ne'] using h7

/-- For an invariant set, almost all states that follow a word of a fixed total time and their end
states belong to the set at the same time. -/
theorem ae_follows {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (hν : 1 ≤ ν)
    (hN : 2 ≤ Fintype.card ι) {E : Set M.UPhase} (hE : IsInvariant T E) {τ : ℝ} (hτ : τ ≠ 0) :
    ∀ᵐ x ∂(Measure.addHaar : Measure M.LState), x ∈ M.interiorStates → ∀ (x' : M.LState) (s : ℝ)
      (l : List (M.Contact × ℝ)), Follows x.1 x.2.1 s l → totalTime s l = τ →
      endState x.1 x.2.1 s l = (x'.1, x'.2.1) → (M.toPhase x' ∈ E ↔ M.toPhase x ∈ E) := by
  have hg : ∀ᵐ y ∂M.uliouville, Good T y := hT.trajectory
  filter_upwards [ae_invariant_speed hT hν hN hE hτ, ae_lift hν hN hg] with x h1 h2 hx x' s l hF hs
    hx'
  rw [← flow_follows hx (h2 hx) hF hx', hs]
  exact h1 hx

/-! ### At a fixed time almost no trajectory has a collision -/

theorem ae_flight {P : M.LState → Prop} (h : ∀ᵐ x ∂(Measure.addHaar : Measure M.LState), P x) :
    ∀ᵐ x ∂(Measure.addHaar : Measure M.LState), ∀ᵐ a ∂(volume : Measure ℝ),
      P (x.1 + a • x.2.1, x.2) := by
  set A := toMeasurable (Measure.addHaar : Measure M.LState) {x | ¬ P x} with hA
  have h1 : ∀ᵐ x ∂(Measure.addHaar : Measure M.LState), x ∉ A := by
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    rw [hA, measure_toMeasurable]; exact ae_iff.1 h
  have hm : Continuous fun p : ℝ × M.LState => ((p.2.1 + p.1 • p.2.2.1, p.2.2) : M.LState) := by
    fun_prop
  have h2 : MeasurableSet {p : ℝ × M.LState | ((p.2.1 + p.1 • p.2.2.1, p.2.2) : M.LState) ∉ A} :=
    (hm.measurable (measurableSet_toMeasurable _ _)).compl
  have h3 := (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) h2).1 (ae_of_all _ fun a => by
    obtain ⟨f, hf⟩ := exists_flightEquiv M a
    filter_upwards [ae_comp f h1] with x hx
    rwa [hf] at hx)
  filter_upwards [h3] with x hx
  filter_upwards [hx] with a ha
  by_contra h4
  exact ha (subset_toMeasurable _ _ h4)

theorem ae_of_ae_flight {P : M.LState → Prop} (hP : MeasurableSet {x | P x})
    (h : ∀ᵐ x ∂(Measure.addHaar : Measure M.LState), ∀ᵐ a ∂(volume : Measure ℝ),
      P (x.1 + a • x.2.1, x.2)) : ∀ᵐ x ∂(Measure.addHaar : Measure M.LState), P x := by
  have hm : Continuous fun p : ℝ × M.LState => ((p.2.1 + p.1 • p.2.2.1, p.2.2) : M.LState) := by
    fun_prop
  have h1 : MeasurableSet {p : ℝ × M.LState | P (p.2.1 + p.1 • p.2.2.1, p.2.2)} :=
    hm.measurable hP
  obtain ⟨a, ha⟩ := ((Measure.ae_ae_comm (μ := (volume : Measure ℝ)) h1).2 h).exists
  obtain ⟨f, hf⟩ := exists_flightEquiv M (-a)
  filter_upwards [ae_comp f ha] with x hx
  rw [hf] at hx
  simpa using hx

/-- For a fixed time almost no trajectory is in a collision at this time. -/
theorem ae_free {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (hν : 1 ≤ ν)
    (hN : 2 ≤ Fintype.card ι) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ y ∂M.uliouville, (T t y).1 ∈ interior M.uconfSpace := by
  have hI : MeasurableSet M.interiorStates := isOpen_interiorStates.measurableSet
  have hm : MeasurableSet {y : M.UPhase | (T t y).1 ∈ interior M.uconfSpace} :=
    (measurable_fst.comp (measurable_flow hT t)) isOpen_interior.measurableSet
  have hg : ∀ᵐ y ∂M.uliouville, Good T y := hT.trajectory
  refine ae_of_lift hν hN hm (ae_of_ae_flight (measurableSet_setOfPred.2
    (Measurable.imp hI.mem (measurable_toPhase hm).mem)) ?_)
  filter_upwards [ae_flight (ae_lift hν hN hg)] with x hx
  refine ae_iff.2 (measure_null_of_locally_null _ fun a₀ ha₀ => ?_)
  obtain ⟨hi, -⟩ := Classical.not_imp.1 ha₀
  have hV : 0 < M.massNorm x.2.1 := massNorm_pos fun h => hi.2 (Subtype.ext h)
  have hc : Continuous fun a : ℝ => x.1 + a • x.2.1 := by fun_prop
  have h1 : ∀ᶠ a : ℝ in 𝓝 a₀, M.UStrict (x.1 + a • x.2.1) := by
    have h2 : IsOpen {q : Conf ι ν | M.UStrict q} := by
      simpa [UStrict] using isOpen_avoid (M := M) ∅
    exact hc.continuousAt.eventually (h2.mem_nhds hi.1)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  -- a good state a little before
  obtain ⟨b, hb, hgb⟩ : ∃ b ∈ Ioo (a₀ - δ) a₀, Good T (M.toPhase (x.1 + b • x.2.1, x.2)) := by
    have h3 : ∃ᵐ b ∂(volume : Measure ℝ), b ∈ Ioo (a₀ - δ) a₀ := by
      rw [frequently_ae_iff]
      change volume (Ioo (a₀ - δ) a₀) ≠ 0
      simp [hδ]
    obtain ⟨b, hb, h4⟩ := (h3.and_eventually hx).exists
    exact ⟨b, hb, h4 ⟨h2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hb.1, hb.2]),
      hi.2⟩⟩
  obtain ⟨q, v, hreg, hq0, hv0, hqT⟩ :=
    exists_lifted (x := (x.1 + b • x.2.1, x.2)) hi.2 hgb
  simp only at hq0 hv0 hqT
  obtain ⟨ε, hε, h5⟩ := RegularAt.eventually_strict hreg (t / M.massNorm x.2.1 + (a₀ - b))
  refine ⟨_, inter_mem_nhdsWithin _ (Metric.ball_mem_nhds a₀ (lt_min hε (sub_pos.2 hb.2))), ?_⟩
  refine measure_mono_null (t := {a₀} ∪ {a | ¬ ((x.1 + a • x.2.1, x.2) ∈ M.interiorStates →
    Good T (M.toPhase (x.1 + a • x.2.1, x.2)))}) ?_
    (measure_union_null (measure_singleton _) (ae_iff.1 hx))
  rintro a ⟨ha, ha'⟩
  by_cases haa : a = a₀
  · exact Or.inl haa
  right
  intro hga
  obtain ⟨hai, hn⟩ := Classical.not_imp.1 ha
  rw [Metric.mem_ball, Real.dist_eq, lt_min_iff] at ha'
  have hba : 0 < a - b := by have := (abs_lt.1 ha'.2).1; linarith
  obtain ⟨q', v', hreg', hq0', hv0', hqT'⟩ :=
    exists_lifted (x := (x.1 + a • x.2.1, x.2)) hai.2 (hga hai)
  simp only at hq0' hv0' hqT'
  -- the free flight between the two states
  have hF : Follows (q 0) (v 0) (a - b) ([] : List (M.Contact × ℝ)) := by
    rw [hq0, hv0]
    refine ⟨hba, fun u hu => ?_⟩
    rw [add_assoc, ← add_smul]
    refine h2 ?_
    have := (abs_lt.1 ha'.2)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2, hb.1]
  have h6 := Follows.stab_endState_eq ((regularOn_iff _ _ _).2 fun t _ => hreg t)
    (by rw [hq0]; exact h2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hb.1, hb.2])) hF
  rw [stab_totalTime_nil, endState, hq0, hv0] at h6
  have h6a : x.1 + b • x.2.1 + (a - b) • x.2.1 = q (a - b) := congrArg Prod.fst h6
  have h6b : x.2.1 = v (a - b) := congrArg Prod.snd h6
  have h7 := stab_regular_unique (T := t / M.massNorm x.2.1) (fun τ _ => hreg' τ)
    (fun τ _ => regularAt_affine (a := a - b) one_pos (hreg _))
    (by
      simp only [mul_zero, zero_add]
      rw [hq0', ← h6a]; module)
    (by
      simp only [mul_zero, zero_add, one_smul]
      rw [hv0', ← h6b]) _ (right_mem_Icc.2 (by positivity))
  have h8 : M.UStrict (q' (t / M.massNorm x.2.1)) := by
    rw [h7.1]
    refine h5 _ ?_ ?_
    · rw [show 1 * (t / M.massNorm x.2.1) + (a - b) - (t / M.massNorm x.2.1 + (a₀ - b)) = a - a₀ by
        ring]
      exact ha'.1
    · intro h9
      exact haa (by linarith)
  refine hn ?_
  have h9 := (hqT' (t / M.massNorm x.2.1)).1
  rw [mul_div_cancel₀ _ hV.ne'] at h9
  rw [← h9]
  exact (uproj_mem_interior M).2 ((uAvoids_iff_uStrict M _).2 h8)

/-! ### Time reversal of walls -/

/-- Time reversal on the unfolded phase space. -/
@[expose] def rphase (y : M.UPhase) : M.UPhase := (y.1, -y.2)

theorem measurable_rphase : Measurable (rphase (M := M)) :=
  measurable_fst.prodMk measurable_snd.neg

theorem rphase_rphase (y : M.UPhase) : rphase (rphase y) = y := Prod.ext rfl (neg_neg _)

theorem rev_rev (x : M.LState) : rev (rev x) = x := Prod.ext rfl (neg_neg _)

theorem massNorm_neg (V : Conf ι ν) : M.massNorm (-V) = M.massNorm V := by
  rw [massNorm, stab_neg_left, stab_neg_right, neg_neg, massNorm]

theorem toPhase_rev (x : M.LState) : M.toPhase (rev x) = rphase (M.toPhase x) := by
  refine Prod.ext rfl ?_
  change M.toUnitSpeed (-x.2) = -M.toUnitSpeed x.2
  have h : M.massNorm (-x.2).1 = M.massNorm x.2.1 := massNorm_neg _
  rw [toUnitSpeed, h, toUnitSpeed, smul_neg]

theorem rev_mem {x : M.LState} : rev x ∈ M.interiorStates ↔ x ∈ M.interiorStates :=
  and_congr Iff.rfl neg_ne_zero

theorem null_rev {S : Set M.LState} (h : (Measure.addHaar : Measure M.LState) S = 0) :
    (Measure.addHaar : Measure M.LState) (rev ⁻¹' S) = 0 := by
  obtain ⟨f, hf⟩ := exists_revEquiv M
  have h1 := null_preimage f h
  rwa [show (f : M.LState → M.LState) = rev from funext hf] at h1

/-- Time reversal preserves the null sets of the phase space. -/
theorem ae_rphase (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {P : M.UPhase → Prop}
    (h : ∀ᵐ y ∂M.uliouville, P y) : ∀ᵐ y ∂M.uliouville, P (rphase y) := by
  set A := toMeasurable M.uliouville {y | ¬ P y} with hA
  have h1 : ∀ᵐ y ∂M.uliouville, y ∉ A := by
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    rw [hA, measure_toMeasurable]; exact ae_iff.1 h
  obtain ⟨f, hf⟩ := exists_revEquiv M
  have h2 : ∀ᵐ y ∂M.uliouville, rphase y ∉ A := by
    refine ae_of_lift hν hN (measurable_rphase (measurableSet_toMeasurable _ _)).compl ?_
    filter_upwards [ae_comp f (ae_lift hν hN h1)] with x hx hxi
    rw [hf, toPhase_rev] at hx
    exact hx (rev_mem.2 hxi)
  filter_upwards [h2] with y hy
  by_contra h4
  exact hy (subset_toMeasurable _ _ h4)

/-- The flow of the reversed state is the reversed flow, off the collision times. -/
theorem flow_rphase {T : ℝ → M.UPhase → M.UPhase} {y : M.UPhase} (hy : Good T y)
    (hy' : Good T (rphase y)) (h0 : y.1 ∈ interior M.uconfSpace) {t : ℝ} (ht : 0 ≤ t)
    (h1 : (T t y).1 ∈ interior M.uconfSpace) : T (-t) (rphase y) = rphase (T t y) := by
  obtain ⟨hy0, q, v, hreg, hq⟩ := hy
  obtain ⟨hy0', q', v', hreg', hq'⟩ := hy'
  have hstrict : ∀ p : Conf ι ν, M.uproj p ∈ interior M.uconfSpace → M.UStrict p := fun p hp =>
    (uAvoids_iff_uStrict M p).1 ((uproj_mem_interior M).1 hp)
  obtain ⟨w, hw1, hw2⟩ := exists_reversed fun t => (regularOn_iff _ _ _).1 hreg' t (mem_univ t)
  have e0 : M.uproj (q' 0) = y.1 := by rw [(hq' 0).1, hy0']; rfl
  have e1 : M.uproj (q 0) = y.1 := by rw [(hq 0).1, hy0]
  have hh : -q' 0 + q 0 ∈ M.utranslations := QuotientAddGroup.eq.1 (e0.trans e1.symm)
  have h2 : w 0 = v 0 := by
    rw [hw2 0 (hstrict _ (by rw [neg_zero, e0]; exact h0)), neg_zero, (hq' 0).2, hy0', (hq 0).2,
      hy0]
    exact neg_neg _
  obtain ⟨h3, h4⟩ := stab_regular_unique (T := t) (fun τ _ => regularAt_translation hh (hw1 τ))
    (fun τ _ => (regularOn_iff _ _ _).1 hreg τ (mem_univ τ)) (by simp) h2 t (right_mem_Icc.2 ht)
  have h5 : M.uproj (q' (-t)) = M.uproj (q t) := by
    rw [← h3]; exact QuotientAddGroup.eq.2 (by simpa using hh)
  have h6 : w t = -v' (-t) := hw2 t (hstrict _ (by rw [h5, (hq t).1]; exact h1))
  refine Prod.ext ?_ (Subtype.ext ?_)
  · rw [← (hq' (-t)).1, h5, (hq t).1]; rfl
  · rw [← (hq' (-t)).2]
    change _ = -(T t y).2.1
    rw [← (hq t).2, ← h4, h6, neg_neg]

theorem ae_flow_rphase {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (hν : 1 ≤ ν)
    (hN : 2 ≤ Fintype.card ι) (t : ℝ) :
    ∀ᵐ y ∂M.uliouville, T (-t) (rphase y) = rphase (T t y) := by
  have hg : ∀ᵐ y ∂M.uliouville, Good T y := hT.trajectory
  have key : ∀ t, 0 ≤ t → ∀ᵐ y ∂M.uliouville, T (-t) (rphase y) = rphase (T t y) := by
    intro t ht
    filter_upwards [hg, ae_rphase hν hN hg, ae_free hT hν hN le_rfl, ae_free hT hν hN ht]
      with y h1 h2 h3 h4
    exact flow_rphase h1 h2 (by rwa [h1.1] at h3) ht h4
  rcases le_total 0 t with ht | ht
  · exact key t ht
  · filter_upwards [ae_rphase hν hN (key (-t) (neg_nonneg.2 ht))] with y hy
    rw [rphase_rphase, neg_neg] at hy
    rw [hy, rphase_rphase]

/-- The reversal of an invariant set is invariant. -/
theorem isInvariant_rphase {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (hν : 1 ≤ ν)
    (hN : 2 ≤ Fintype.card ι) {E : Set M.UPhase} (hE : IsInvariant T E) :
    IsInvariant T (rphase ⁻¹' E) := by
  refine ⟨measurable_rphase hE.1, fun t => eventuallyEqSet_iff.2 ?_⟩
  filter_upwards [ae_flow_rphase hT hν hN t, ae_rphase hν hN (hE.2 (-t)).mem_iff] with y h1 h2
  rw [mem_preimage, mem_preimage, mem_preimage, ← h1]
  exact h2

theorem oneComponent_rev {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (hν : 1 ≤ ν)
    (hN : 2 ≤ Fintype.card ι) {O : Set M.LState} (hO : OneComponent T O) :
    OneComponent T (rev ⁻¹' O) := by
  intro E hE
  have h1 : ∀ x : M.LState, M.toPhase (rev x) ∈ rphase ⁻¹' E ↔ M.toPhase x ∈ E := fun x => by
    rw [mem_preimage, toPhase_rev, rphase_rphase]
  refine (hO _ (isInvariant_rphase hT hν hN hE)).imp (fun h => ?_) (fun h => ?_)
  · refine measure_mono_null (fun x hx => ?_) (null_rev h)
    exact ⟨hx.1, (h1 x).2 hx.2⟩
  · refine measure_mono_null (fun x hx => ?_) (null_rev h)
    exact ⟨hx.1, fun h2 => hx.2 ((h1 x).1 h2)⟩

/-- The time reversal of a wall is a wall. -/
theorem IsWall.reverse {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (hν : 1 ≤ ν)
    (hN : 2 ≤ Fintype.card ι) {W : Set M.LState} {φ : M.LState → ℝ}
    {n : M.LState → Conf ι ν × Conf ι ν} (hw : IsWall T W φ n) :
    IsWall T (rev ⁻¹' W) (fun x => φ (rev x)) (fun x => ((n (rev x)).1, -(n (rev x)).2)) := by
  obtain ⟨f, hf⟩ := exists_revEquiv M
  have hf' : (f : M.LState → M.LState) = rev := funext hf
  have hcont : Continuous (rev (M := M)) := hf' ▸ f.continuous
  have h1 : ∀ E : Set M.UPhase, ∀ x : M.LState,
      M.toPhase (rev x) ∈ E ↔ M.toPhase x ∈ rphase ⁻¹' E := fun E x => by
    rw [mem_preimage, toPhase_rev]
  refine ⟨hw.isOpen.preimage hcont, fun x hx => rev_mem.1 (hw.subset hx), ?_, ?_, fun x hx h0 => ?_,
    fun x hx h0 => ?_, ?_, oneComponent_rev hT hν hN hw.positive_side,
    oneComponent_rev hT hν hN hw.negative_side⟩
  · have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (rev (M := M)) := hf' ▸ f.contDiff
    exact hw.smooth.comp h2.contDiffOn fun x hx => hx
  · obtain ⟨x, hx, h0⟩ := hw.nonempty
    exact ⟨rev x, by rwa [mem_preimage, rev_rev], by rwa [rev_rev]⟩
  · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hw.conormal (rev x) hx h0
    have hV : (rev x).2.1 = -x.2.1 := rfl
    rw [hV, stab_neg_right, neg_eq_zero] at g4 g5
    refine ⟨fun h => g1 ?_, g2, neg_mem g3, g4, by simp only [stab_neg_left, g5, neg_zero],
      fun ξ => ?_⟩
    · obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h
      exact Prod.ext h3 (neg_eq_zero.1 h4)
    · have hd : DifferentiableAt ℝ φ (rev x) :=
        (hw.smooth.contDiffAt (hw.isOpen.mem_nhds hx)).differentiableAt (by simp)
      have h3 : HasFDerivAt (fun x => φ (rev x))
          ((fderiv ℝ φ (rev x)).comp (f : M.LState →L[ℝ] M.LState)) x := by
        have h4 : HasFDerivAt (rev (M := M)) (f : M.LState →L[ℝ] M.LState) x :=
          hf' ▸ f.hasFDerivAt
        exact hd.hasFDerivAt.comp x h4
      rw [h3.fderiv]
      change fderiv ℝ φ (rev x) (f ξ) = _
      rw [hf, g6]
      change M.massInner _ ξ.1 + M.massInner _ (-ξ.2.1) = _
      rw [stab_neg_right, stab_neg_left]
  · have h2 := hw.flow_invariant (rev x) hx h0
    have h3 : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg (G := ℝ)).tendsto 0
    filter_upwards [h3.eventually h2] with t ht
    have h4 : (((rev x).1 + -t • (rev x).2.1, (rev x).2) : M.LState) =
        rev (x.1 + t • x.2.1, x.2) := by
      refine Prod.ext ?_ rfl
      change x.1 + -t • -x.2.1 = x.1 + t • x.2.1
      module
    rwa [h4] at ht
  · obtain ⟨E, hE, h2, h3⟩ := hw.separates
    refine ⟨rphase ⁻¹' E, isInvariant_rphase hT hν hN hE, ?_, ?_⟩
    · refine measure_mono_null (fun x hx => ?_) (null_rev h2)
      exact ⟨hx.1, fun h4 => hx.2 ((h1 E x).1 h4)⟩
    · refine measure_mono_null (fun x hx => ?_) (null_rev h3)
      exact ⟨hx.1, (h1 E x).2 hx.2⟩

/-! ### The end state as an analytic function of the initial state -/

/-- The state at the time `t` after the hits of the contacts of a list. -/
@[expose] noncomputable def endMap :
    List M.Contact → (Conf ι ν × Conf ι ν) × ℝ → Conf ι ν × Conf ι ν
  | [], p => (p.1.1 + p.2 • p.1.2, p.1.2)
  | c :: cs, p => endMap cs (c.hitState p.1, p.2 - c.hitTime p.1)

/-- Along a word the end state is the value of this function, which is analytic there. -/
theorem endMap_follows (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ), Follows q V s l →
    endMap (l.map Prod.fst) ((q, V), totalTime s l) = endState q V s l ∧
      ContDiffAt ℝ ω (endMap (l.map Prod.fst)) ((q, V), totalTime s l) := by
  induction l with
  | nil =>
    intro q V s _
    refine ⟨by simp [endMap, endState, totalTime], ?_⟩
    have h1 : ContDiff ℝ ω fun p : (Conf ι ν × Conf ι ν) × ℝ => (p.1.1 + p.2 • p.1.2, p.1.2) := by
      fun_prop
    exact h1.contDiffAt
  | cons a l ih =>
    rintro q V s ⟨-, -, h1, h2, h3⟩
    obtain ⟨g1, g2⟩ := ih _ _ _ h3
    have h4 := Phys.hitState_eq h1.1 h2
    have h5 : a.1.hitTime (q, V) = s := a.1.hitTime_eq h1.1 h2
    have h6 : (a.1.hitState (q, V), totalTime s (a :: l) - a.1.hitTime (q, V)) =
        ((q + s • V, a.1.out (q + s • V) V), totalTime a.2 l) := by
      rw [h4, h5, totalTime_cons, add_sub_cancel_left]
    refine ⟨?_, ?_⟩
    · change endMap (l.map Prod.fst) (a.1.hitState (q, V), totalTime s (a :: l) -
        a.1.hitTime (q, V)) = _
      rw [h6, g1]; rfl
    · have h7 : ContDiffAt ℝ ω a.1.hitTime (q, V) :=
        Phys.contDiffAt_hitTime a.1 (by rw [h5]; exact h1.1) (by rw [h5]; exact h2)
      have h8 : ContDiffAt ℝ ω a.1.hitState (q, V) :=
        Phys.contDiffAt_hitState a.1 (by rw [h5]; exact h1.1) (by rw [h5]; exact h2)
      have h9 : ContDiffAt ℝ ω (fun p : (Conf ι ν × Conf ι ν) × ℝ =>
          (a.1.hitState p.1, p.2 - a.1.hitTime p.1)) ((q, V), totalTime s (a :: l)) := by
        have e1 : ContDiffAt ℝ ω (fun p : (Conf ι ν × Conf ι ν) × ℝ => a.1.hitState p.1)
            ((q, V), totalTime s (a :: l)) :=
          ContDiffAt.comp (g := a.1.hitState) _ h8 contDiffAt_fst
        have e2 : ContDiffAt ℝ ω (fun p : (Conf ι ν × Conf ι ν) × ℝ => a.1.hitTime p.1)
            ((q, V), totalTime s (a :: l)) :=
          ContDiffAt.comp (g := a.1.hitTime) _ h7 contDiffAt_fst
        exact e1.prodMk (contDiffAt_snd.sub e2)
      refine ContDiffAt.comp (g := endMap (l.map Prod.fst)) _ ?_ h9
      rw [h6]; exact g2

theorem endMap_mem (cs : List M.Contact) : ∀ p : (Conf ι ν × Conf ι ν) × ℝ, p.1.2 ∈ M.velSpace →
    (endMap cs p).2 ∈ M.velSpace := by
  induction cs with
  | nil => intro p hp; exact hp
  | cons c cs ih => intro p hp; exact ih _ (out_mem c _ hp)

/-- The derivative of the end state for a fixed total time is the tangent map. -/
theorem hasFDerivAt_endMap {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)}
    (hF : Follows q V s l) (h0 : M.UStrict q) :
    HasFDerivAt (fun z : Conf ι ν × Conf ι ν => endMap (l.map Prod.fst) (z, totalTime s l))
      (LinearMap.toContinuousLinearMap (tangentMap q V s l)) (q, V) := by
  obtain ⟨F, h1, -, h2⟩ := follows_persist_strict hF h0
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [h2] with z hz
  obtain ⟨-, s', l', h3, h4, h5, h6⟩ := hz
  rw [← h6, ← h5, ← h3]
  exact (endMap_follows l' z.1 z.2 s' h4).1

/-- Nearby states follow the same contacts over the same total time. -/
theorem eventually_follows {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)}
    (hF : Follows q V s l) (h0 : M.UStrict q) :
    ∀ᶠ z : Conf ι ν × Conf ι ν in 𝓝 (q, V), M.UStrict z.1 ∧ ∃ s' l',
      l'.map Prod.fst = l.map Prod.fst ∧ Follows z.1 z.2 s' l' ∧
      totalTime s' l' = totalTime s l := by
  obtain ⟨F, -, -, h2⟩ := follows_persist_strict hF h0
  filter_upwards [h2] with z hz
  obtain ⟨g, s', l', h3, h4, h5, -⟩ := hz
  exact ⟨g, s', l', h3, h4, h5⟩

theorem ustrict_isOpen : IsOpen {q : Conf ι ν | M.UStrict q} := by
  have h := isOpen_avoid (M := M) ∅
  simpa [UStrict] using h

/-- The last flight can be changed a little. -/
theorem eventually_longer (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ), Follows q V s l →
    ∀ᶠ t : ℝ in 𝓝 0, ∃ s' l', l'.map Prod.fst = l.map Prod.fst ∧ Follows q V s' l' ∧
      totalTime s' l' = totalTime s l + t ∧
      endState q V s' l' = ((endState q V s l).1 + t • (endState q V s l).2, (endState q V s l).2) ∧
      (l ≠ [] → s' = s) := by
  induction l with
  | nil =>
    rintro q V s ⟨hs, h1⟩
    have hc : Continuous fun t : ℝ => q + (s + t) • V := by fun_prop
    have h2 : ∀ᶠ t : ℝ in 𝓝 0, M.UStrict (q + (s + t) • V) :=
      hc.continuousAt.eventually (ustrict_isOpen.mem_nhds (by simpa using h1 s ⟨hs, le_rfl⟩))
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 h2
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hε hs)] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, lt_min_iff, abs_lt, abs_lt] at ht
    refine ⟨s + t, [], rfl, ⟨by linarith [ht.2.1], fun u hu => ?_⟩, by simp [totalTime], ?_,
      fun h => absurd rfl h⟩
    · rcases le_or_gt u s with h | h
      · exact h1 u ⟨hu.1, h⟩
      · have := h3 (y := u - s) (by
          rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hu.2, ht.1.2])
        simpa using this
    · simp only [endState]
      refine Prod.ext ?_ rfl
      simp only; module
  | cons a l ih =>
    rintro q V s ⟨hs, h1, h2, h3, h4⟩
    filter_upwards [ih _ _ _ h4] with t ht
    obtain ⟨s', l', g1, g2, g3, g4, -⟩ := ht
    refine ⟨s, (a.1, s') :: l', by simp [g1], ⟨hs, h1, h2, h3, g2⟩, ?_, g4, fun _ => rfl⟩
    rw [totalTime_cons, totalTime_cons, g3]; ring

/-- The start can be moved a little along the first flight, by an amount that does not depend on the
word. -/
theorem exists_moved {q : Conf ι ν} (V : Conf ι ν) (h0 : M.UStrict q) : ∃ ε > 0, ∀ t : ℝ, |t| < ε →
    ∀ (s : ℝ) (l : List (M.Contact × ℝ)), Follows q V s l → t < s →
      Follows (q + t • V) V (s - t) l ∧ endState (q + t • V) V (s - t) l = endState q V s l := by
  have hc : Continuous fun t : ℝ => q + t • V := by fun_prop
  have h2 : ∀ᶠ t : ℝ in 𝓝 0, M.UStrict (q + t • V) :=
    hc.continuousAt.eventually (ustrict_isOpen.mem_nhds (by simpa using h0))
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨ε, hε, fun t ht s l hF hts => ?_⟩
  rw [abs_lt] at ht
  have e1 : q + t • V + (s - t) • V = q + s • V := by module
  have e2 : ∀ u : ℝ, q + t • V + u • V = q + (t + u) • V := fun u => by module
  have h4 : ∀ u : ℝ, 0 < u → t + u ≤ 0 → M.UStrict (q + (t + u) • V) := fun u hu hu' =>
    h3 (by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [ht.1])
  cases l with
  | nil =>
    refine ⟨⟨by linarith, fun u hu => ?_⟩, by rw [endState, endState, e1]⟩
    rw [e2]
    rcases le_or_gt (t + u) 0 with h | h
    · exact h4 u hu.1 h
    · exact hF.2 _ ⟨h, by linarith [hu.2]⟩
  | cons a l =>
    obtain ⟨-, g1, g2, g3, g4⟩ := hF
    refine ⟨⟨by linarith, fun u hu => ?_, ?_, ?_, ?_⟩, by rw [endState, endState, e1]⟩
    · rw [e2]
      rcases le_or_gt (t + u) 0 with h | h
      · exact h4 u hu.1 h
      · exact g1 _ ⟨h, by linarith [hu.2]⟩
    all_goals rwa [e1]

/-- The flow direction commutes with the end state for a fixed total time. -/
theorem endMap_flow {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows q V s l)
    (h0 : M.UStrict q) : ∀ᶠ t : ℝ in 𝓝 0,
      endMap (l.map Prod.fst) ((q + t • V, V), totalTime s l) =
        ((endState q V s l).1 + t • (endState q V s l).2, (endState q V s l).2) := by
  obtain ⟨ε, hε, h1⟩ := exists_moved V h0
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hε hF.pos), eventually_longer l q V s hF]
    with t ht h2
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, lt_min_iff] at ht
  obtain ⟨s', l', g1, g2, g3, g4, g5⟩ := h2
  have hts : t < s' := by
    rcases eq_or_ne l [] with rfl | hl
    · have h3 : l' = [] := by simpa using g1
      subst h3
      rw [stab_totalTime_nil, stab_totalTime_nil] at g3
      linarith [hF.pos]
    · rw [g5 hl]; exact (le_abs_self t).trans_lt ht.2
  obtain ⟨k1, k2⟩ := h1 t ht.1 s' l' g2 hts
  have h5 : totalTime (s' - t) l' = totalTime s l := by
    have : totalTime (s' - t) l' = totalTime s' l' - t := by simp only [totalTime]; ring
    rw [this, g3]; ring
  have h6 := (endMap_follows l' _ _ _ k1).1
  rw [g1, h5, k2, g4] at h6
  exact h6

/-- The change of the speed along a segment: the variation `(0, V)` becomes `(τ V', V')`. -/
theorem tangentMap_speed (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s x : ℝ),
    Follows q V s l → tangentMap q V s l (x • V, V) =
      ((x + totalTime s l) • (endState q V s l).2, (endState q V s l).2) := by
  induction l with
  | nil =>
    intro q V s x _
    rw [tangentMap_nil, freeMap_apply, stab_totalTime_nil, ← add_smul]; rfl
  | cons a l ih =>
    rintro q V s x ⟨-, -, -, h1, h2⟩
    have h3 : a.1.kick (q + s • V) V (x • V + s • V) = 0 := by
      rw [← add_smul, map_smul, Phys.kick_flow _ _ _ h1.ne, smul_zero]
    have h4 : a.1.out (q + s • V) (x • V + s • V) = (x + s) • a.1.out (q + s • V) V := by
      rw [← add_smul]; exact map_smul _ _ _
    rw [tangentMap_cons, h3, h4, add_zero, ih _ _ _ _ h2, totalTime_cons, add_assoc]; rfl

/-! ### Transport of walls along a word -/

/-- The conormal `(z, w)` is carried to `(b, -a)`, where `(a, b)` is the image of `(-w, z)` under the
tangent map: this is the transposed inverse, because the tangent map is symplectic. -/
theorem exists_conormal {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows q V s l)
    {n : Conf ι ν × Conf ι ν} (hn : n ≠ 0) (h1 : n.1 ∈ M.velSpace) (h2 : n.2 ∈ M.velSpace)
    (h3 : M.massInner n.1 V = 0) (h4 : M.massInner n.2 V = 0) :
    ∃ m : Conf ι ν × Conf ι ν, m ≠ 0 ∧ m.1 ∈ M.velSpace ∧ m.2 ∈ M.velSpace ∧
      M.massInner m.1 (endState q V s l).2 = 0 ∧ M.massInner m.2 (endState q V s l).2 = 0 ∧
      ∀ ξ : Conf ι ν × Conf ι ν, M.massInner m.1 (tangentMap q V s l ξ).1 +
        M.massInner m.2 (tangentMap q V s l ξ).2 = M.massInner n.1 ξ.1 + M.massInner n.2 ξ.2 := by
  have key : ∀ ξ : Conf ι ν × Conf ι ν,
      M.massInner (tangentMap q V s l (-n.2, n.1)).2 (tangentMap q V s l ξ).1 +
        M.massInner (-(tangentMap q V s l (-n.2, n.1)).1) (tangentMap q V s l ξ).2 =
      M.massInner n.1 ξ.1 + M.massInner n.2 ξ.2 := by
    intro ξ
    have h := tangentMap_symplectic l q V s hF ξ (-n.2, n.1)
    simp only [stab_neg_right] at h
    rw [stab_neg_left, mInner_comm (tangentMap q V s l (-n.2, n.1)).2,
      mInner_comm (tangentMap q V s l (-n.2, n.1)).1, mInner_comm n.1, mInner_comm n.2]
    linarith
  obtain ⟨m1, m2⟩ := tangentMap_mem l q V s (-n.2, n.1) (neg_mem h2) h1
  have k1 : M.massInner (tangentMap q V s l (-n.2, n.1)).2 (endState q V s l).2 = 0 := by
    have h := key (V, 0)
    rw [tangentMap_flow l q V s hF, h3] at h
    simpa using h
  refine ⟨((tangentMap q V s l (-n.2, n.1)).2, -(tangentMap q V s l (-n.2, n.1)).1), fun h => ?_,
    m2, neg_mem m1, k1, ?_, key⟩
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h
    have h5 := key n
    simp only at e1 e2
    rw [e1, e2] at h5
    simp only [Prod.fst_zero, Prod.snd_zero, mInner_zero_left, add_zero] at h5
    have h6 := mInner_self_nonneg (M := M) n.1
    have h7 := mInner_self_nonneg (M := M) n.2
    exact hn (Prod.ext (mInner_self_eq_zero.1 (by linarith)) (mInner_self_eq_zero.1 (by linarith)))
  · have h := key ((0 : ℝ) • V, V)
    rw [tangentMap_speed l q V s 0 hF, h4, zero_smul, mInner_zero_right] at h
    simp only [mInner_smul_right, k1, mul_zero, zero_add, add_zero] at h
    exact h

theorem tangentMap_snd_mem (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ)
    (ξ : Conf ι ν × Conf ι ν), ξ.2 ∈ M.velSpace → (tangentMap q V s l ξ).2 ∈ M.velSpace := by
  induction l with
  | nil => intro q V s ξ h; exact h
  | cons a l ih =>
    rintro q V s ⟨p, w⟩ h
    rw [tangentMap_cons]
    exact ih _ _ _ _ (add_mem (out_mem _ _ h) (kick_mem _ _ _ _))

/-- The end state of a word for a fixed total time, as a map of the lifted states: near every state
that follows the contacts it is an analytic local diffeomorphism, and it commutes with the flow
direction. -/
theorem exists_transportMap (cs : List M.Contact) (τ : ℝ) : ∃ Φ : M.LState → M.LState,
    ∀ (x : M.LState) (s : ℝ) (l : List (M.Contact × ℝ)), M.UStrict x.1 → l.map Prod.fst = cs →
      Follows x.1 x.2.1 s l → totalTime s l = τ →
      ((Φ x).1, (Φ x).2.1) = endState x.1 x.2.1 s l ∧ ContDiffAt ℝ ω Φ x ∧
      (∃ f : M.LState ≃L[ℝ] M.LState, HasFDerivAt Φ (f : M.LState →L[ℝ] M.LState) x ∧
        ∀ ξ : M.LState, ((f ξ).1, (f ξ).2.1) = tangentMap x.1 x.2.1 s l (ξ.1, ξ.2.1)) ∧
      ∀ᶠ t : ℝ in 𝓝 0, Φ (x.1 + t • x.2.1, x.2) = ((Φ x).1 + t • (Φ x).2.1, (Φ x).2) := by
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective M.velSpace.subtype
    M.velSpace.ker_subtype
  have hP1 : ∀ v : M.velSpace, P v.1 = v := fun v => LinearMap.congr_fun hP v
  have hP2 : ∀ w ∈ M.velSpace, (P w).1 = w := fun w hw => congrArg Subtype.val (hP1 ⟨w, hw⟩)
  -- the inclusion of the lifted states and a linear retraction
  let j : M.LState →L[ℝ] Conf ι ν × Conf ι ν :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      (M.velSpace.subtypeL.comp (ContinuousLinearMap.snd ℝ (Conf ι ν) M.velSpace))
  let g : Conf ι ν × Conf ι ν →L[ℝ] M.LState :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((LinearMap.toContinuousLinearMap P).comp (ContinuousLinearMap.snd ℝ _ _))
  have hj : ∀ x : M.LState, j x = (x.1, x.2.1) := fun x => rfl
  have hg : ∀ z : Conf ι ν × Conf ι ν, z.2 ∈ M.velSpace → ((g z).1, (g z).2.1) = z := fun z hz =>
    Prod.ext rfl (hP2 _ hz)
  have hg' : ∀ z z' : Conf ι ν × Conf ι ν, z.2 ∈ M.velSpace → z = z' →
      ((g z).1, (g z).2.1) = z' := fun z z' h h' => (hg z h).trans h'
  refine ⟨fun x => g (endMap cs (j x, τ)), ?_⟩
  rintro x s l h0 rfl hF rfl
  obtain ⟨h1, h2⟩ := endMap_follows l _ _ _ hF
  have hmem : (endState x.1 x.2.1 s l).2 ∈ M.velSpace := by
    rw [← h1]; exact endMap_mem _ _ x.2.2
  have hend : ((g (endMap (l.map Prod.fst) (j x, totalTime s l))).1,
      (g (endMap (l.map Prod.fst) (j x, totalTime s l))).2.1) = endState x.1 x.2.1 s l :=
    hg' _ _ (endMap_mem _ _ x.2.2) h1
  refine ⟨hend, ?_, ?_, ?_⟩
  · have h3 : ContDiffAt ℝ ω (fun x : M.LState => (j x, totalTime s l)) x :=
      j.contDiff.contDiffAt.prodMk contDiffAt_const
    exact g.contDiff.contDiffAt.comp x
      (ContDiffAt.comp (g := endMap (l.map Prod.fst)) x h2 h3)
  · set A := tangentMap x.1 x.2.1 s l with hA
    let D : M.LState →L[ℝ] M.LState := g.comp ((LinearMap.toContinuousLinearMap A).comp j)
    have hD : ∀ ξ : M.LState, ((D ξ).1, (D ξ).2.1) = A (ξ.1, ξ.2.1) := fun ξ =>
      hg _ (tangentMap_snd_mem l _ _ _ _ ξ.2.2)
    have hinj : Function.Injective (D : M.LState →ₗ[ℝ] M.LState) := by
      intro ξ η h
      have h3 : D ξ = D η := h
      have h4 : A (ξ.1, ξ.2.1) = A (η.1, η.2.1) := by rw [← hD, ← hD, h3]
      have h5 := tangentMap_injective hF h4
      exact Prod.ext (Prod.ext_iff.1 h5).1 (Subtype.ext (Prod.ext_iff.1 h5).2)
    let f :=
      (LinearEquiv.ofInjectiveEndo (D : M.LState →ₗ[ℝ] M.LState) hinj).toContinuousLinearEquiv
    have hf : ∀ ξ, f ξ = D ξ := fun ξ => rfl
    refine ⟨f, ?_, fun ξ => by rw [hf]; exact hD ξ⟩
    have h3 : HasFDerivAt (fun x : M.LState => g (endMap (l.map Prod.fst) (j x, totalTime s l))) D
        x := by
      have h4 := hasFDerivAt_endMap hF h0
      exact (g.hasFDerivAt.comp x (HasFDerivAt.comp (g := fun z : Conf ι ν × Conf ι ν =>
        endMap (l.map Prod.fst) (z, totalTime s l)) x h4 j.hasFDerivAt))
    exact h3.congr_fderiv (ContinuousLinearMap.ext fun ξ => (hf ξ).symm)
  · filter_upwards [endMap_flow hF h0] with t ht
    have h3 : endMap (l.map Prod.fst) (j (x.1 + t • x.2.1, x.2), totalTime s l) =
        ((endState x.1 x.2.1 s l).1 + t • (endState x.1 x.2.1 s l).2,
          (endState x.1 x.2.1 s l).2) := ht
    have h4 := hg' _ _ (by rw [h3]; exact hmem) h3
    rw [← hend] at h4
    exact Prod.ext (Prod.ext_iff.1 h4).1 (Subtype.ext (Prod.ext_iff.1 h4).2)

theorem isInvariant_compl {T : ℝ → M.UPhase → M.UPhase} {E : Set M.UPhase} (hE : IsInvariant T E) :
    IsInvariant T Eᶜ := ⟨hE.1.compl, fun t => (hE.2 t).compl⟩

/-- A wall is carried to a wall by a regular segment of the flow, and its conormal by the transposed
inverse of the derivative. -/
theorem IsWall.transport {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (hν : 1 ≤ ν)
    (hN : 2 ≤ Fintype.card ι) {W : Set M.LState} {φ : M.LState → ℝ}
    {n : M.LState → Conf ι ν × Conf ι ν} (hw : IsWall T W φ n) {x₀ : M.LState} (hx : x₀ ∈ W)
    (h0 : φ x₀ = 0) {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows x₀.1 x₀.2.1 s l) :
    ∃ W' φ' n', IsWall T W' φ' n' ∧ ∃ x' ∈ W', φ' x' = 0 ∧
      (x'.1, x'.2.1) = endState x₀.1 x₀.2.1 s l ∧
      ∀ ξ : Conf ι ν × Conf ι ν, ξ.1 ∈ M.velSpace → ξ.2 ∈ M.velSpace →
        M.massInner (n' x').1 (tangentMap x₀.1 x₀.2.1 s l ξ).1 +
          M.massInner (n' x').2 (tangentMap x₀.1 x₀.2.1 s l ξ).2 =
        M.massInner (n x₀).1 ξ.1 + M.massInner (n x₀).2 ξ.2 := by
  have hi := hw.subset hx
  obtain ⟨Φ, hΦ⟩ := exists_transportMap (l.map Prod.fst) (totalTime s l)
  obtain ⟨a1, a2, ⟨f₀, a3, -⟩, -⟩ := hΦ x₀ s l hi.1 rfl hF rfl
  set e := a2.toOpenPartialHomeomorph Φ a3 (by simp) with he
  have heΦ : (e : M.LState → M.LState) = Φ := rfl
  have hx₀e : x₀ ∈ e.source := a2.mem_toOpenPartialHomeomorph_source a3 (by simp)
  -- a neighbourhood of states that follow the same contacts
  have hj : Continuous fun x : M.LState => ((x.1, x.2.1) : Conf ι ν × Conf ι ν) := by fun_prop
  have h1 : ∀ᶠ x : M.LState in 𝓝 x₀, M.UStrict x.1 ∧ ∃ s' l',
      l'.map Prod.fst = l.map Prod.fst ∧ Follows x.1 x.2.1 s' l' ∧
      totalTime s' l' = totalTime s l :=
    hj.continuousAt.eventually (eventually_follows hF hi.1)
  obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.1 (inter_mem (inter_mem (hw.isOpen.mem_nhds hx)
    (e.open_source.mem_nhds hx₀e)) h1)
  have hUW : U ⊆ W := fun x h => (hU h).1.1
  have hUs : U ⊆ e.source := fun x h => (hU h).1.2
  have hUf : ∀ x ∈ U, ∃ s' l', l'.map Prod.fst = l.map Prod.fst ∧ Follows x.1 x.2.1 s' l' ∧
      totalTime s' l' = totalTime s l := fun x h => (hU h).2.2
  have hUi : ∀ x ∈ U, x ∈ M.interiorStates := fun x h => hw.subset (hUW h)
  set W' : Set M.LState := e.target ∩ e.symm ⁻¹' U with hW'
  have hW'o : IsOpen W' := e.isOpen_inter_preimage_symm hUo
  have hΨ : ∀ x' ∈ W', Φ (e.symm x') = x' := fun x' h => e.right_inv h.1
  have hsymm : ∀ x' ∈ W', ContDiffAt ℝ ω e.symm x' := by
    intro x' h
    obtain ⟨s', l', g1, g2, g3⟩ := hUf _ h.2
    obtain ⟨-, b2, ⟨f, b3, -⟩, -⟩ := hΦ _ s' l' (hUi _ h.2).1 g1 g2 g3
    exact e.contDiffAt_symm h.1 b3 b2
  have hmaps : MapsTo e.symm W' W := fun x' h => hUW h.2
  -- null sets
  have hnull : ∀ (O : Set M.LState) (E : Set M.UPhase), IsInvariant T E →
      (Measure.addHaar : Measure M.LState) ((W ∩ O) ∩ M.toPhase ⁻¹' E) = 0 →
      (Measure.addHaar : Measure M.LState) ((W' ∩ e.symm ⁻¹' O) ∩ M.toPhase ⁻¹' E) = 0 := by
    intro O E hE hO
    have k1 := ae_iff.1 (ae_follows hT hν hN hE hF.totalTime_pos.ne')
    have k2 : (Measure.addHaar : Measure M.LState) ((U ∩ O) ∩ {x | M.toPhase (Φ x) ∈ E}) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (measure_union_null hO k1)
      by_cases k3 : M.toPhase x ∈ E
      · exact Or.inl ⟨⟨hUW hx.1.1, hx.1.2⟩, k3⟩
      · refine Or.inr fun k4 => k3 ?_
        obtain ⟨s', l', g1, g2, g3⟩ := hUf _ hx.1.1
        exact (k4 (hUi _ hx.1.1) (Φ x) s' l' g2 g3
          (hΦ _ s' l' (hUi _ hx.1.1).1 g1 g2 g3).1.symm).1 hx.2
    refine measure_mono_null (fun x' hx' => ?_)
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ (f := Φ) ?_ k2)
    · refine ⟨e.symm x', ⟨⟨hx'.1.1.2, hx'.1.2⟩, ?_⟩, hΨ _ hx'.1.1⟩
      change M.toPhase (Φ (e.symm x')) ∈ E
      rw [hΨ _ hx'.1.1]; exact hx'.2
    · intro x hx
      obtain ⟨s', l', g1, g2, g3⟩ := hUf _ hx.1.1
      obtain ⟨-, -, ⟨f, b3, -⟩, -⟩ := hΦ _ s' l' (hUi _ hx.1.1).1 g1 g2 g3
      exact b3.differentiableAt.differentiableWithinAt
  have hnull' : ∀ (O : Set M.LState) (E : Set M.UPhase), IsInvariant T E →
      (Measure.addHaar : Measure M.LState) ((W ∩ O) \ M.toPhase ⁻¹' E) = 0 →
      (Measure.addHaar : Measure M.LState) ((W' ∩ e.symm ⁻¹' O) \ M.toPhase ⁻¹' E) = 0 :=
    fun O E hE hO => hnull O Eᶜ (isInvariant_compl hE) hO
  have hone : ∀ O : Set M.LState, OneComponent T (W ∩ O) → OneComponent T (W' ∩ e.symm ⁻¹' O) :=
    fun O hO E hE => (hO E hE).imp (hnull O E hE) (hnull' O E hE)
  -- the conormals
  have hcon : ∀ x' ∈ W', φ (e.symm x') = 0 → ∃ m : Conf ι ν × Conf ι ν,
      (m ≠ 0 ∧ m.1 ∈ M.velSpace ∧ m.2 ∈ M.velSpace ∧ M.massInner m.1 x'.2.1 = 0 ∧
        M.massInner m.2 x'.2.1 = 0 ∧ ∀ ξ : M.LState, fderiv ℝ (fun x' => φ (e.symm x')) x' ξ =
          M.massInner m.1 ξ.1 + M.massInner m.2 ξ.2.1) ∧
      ∀ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows (e.symm x').1 (e.symm x').2.1 s' l' →
        totalTime s' l' = totalTime s l →
        ∀ ξ : Conf ι ν × Conf ι ν,
          M.massInner m.1 (tangentMap (e.symm x').1 (e.symm x').2.1 s' l' ξ).1 +
            M.massInner m.2 (tangentMap (e.symm x').1 (e.symm x').2.1 s' l' ξ).2 =
          M.massInner (n (e.symm x')).1 ξ.1 + M.massInner (n (e.symm x')).2 ξ.2 := by
    intro x' h hz
    obtain ⟨s', l', g1, g2, g3⟩ := hUf _ h.2
    obtain ⟨b1, b2, ⟨f, b3, b4⟩, -⟩ := hΦ _ s' l' (hUi _ h.2).1 g1 g2 g3
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hw.conormal _ (hUW h.2) hz
    obtain ⟨m, m1, m2, m3, m4, m5, m6⟩ := exists_conormal g2 c1 c2 c3 c4 c5
    rw [hΨ _ h] at b1
    rw [← b1] at m4 m5
    refine ⟨m, ⟨m1, m2, m3, m4, m5, fun ξ => ?_⟩, fun s'' l'' g2' g3' => ?_⟩
    · have hd : DifferentiableAt ℝ φ (e.symm x') :=
        (hw.smooth.contDiffAt (hw.isOpen.mem_nhds (hUW h.2))).differentiableAt (by simp)
      have k1 : HasFDerivAt e.symm (f.symm : M.LState →L[ℝ] M.LState) x' :=
        e.hasFDerivAt_symm h.1 b3
      have k2 := (hd.hasFDerivAt.comp x' k1).fderiv
      change fderiv ℝ (φ ∘ e.symm) x' ξ = _
      rw [k2]
      change fderiv ℝ φ (e.symm x') (f.symm ξ) = _
      rw [c6]
      have k3 := m6 ((f.symm ξ).1, (f.symm ξ).2.1)
      rw [← b4, f.apply_symm_apply] at k3
      exact k3.symm
    · obtain ⟨rfl, rfl⟩ := Follows.stab_unique l' _ _ s' s'' l'' g2 g2' (g3.trans g3'.symm)
      exact m6
  choose! n' hn' using hcon
  have hx' : Φ x₀ ∈ W' := by
    refine ⟨e.map_source hx₀e, ?_⟩
    rw [mem_preimage, show e.symm (Φ x₀) = x₀ from e.left_inv hx₀e]; exact hxU
  have hx'' : e.symm (Φ x₀) = x₀ := e.left_inv hx₀e
  have hz' : φ (e.symm (Φ x₀)) = 0 := by rw [hx'', h0]
  refine ⟨W', fun x' => φ (e.symm x'), n', ⟨hW'o, ?_, ?_, ⟨Φ x₀, hx', hz'⟩,
    fun x' h hz => (hn' x' h hz).1, ?_, ?_, hone _ hw.positive_side, hone _ hw.negative_side⟩,
    Φ x₀, hx', hz', a1, ?_⟩
  · intro x' h
    obtain ⟨s', l', g1, g2, g3⟩ := hUf _ h.2
    have b1 := (hΦ _ s' l' (hUi _ h.2).1 g1 g2 g3).1
    rw [hΨ _ h] at b1
    refine ⟨?_, fun h2 => ?_⟩
    · have := Follows.stab_strict_end l' _ _ _ g2
      rw [← b1] at this; exact this
    · have h3 := endState_massInner l' _ _ _ g2
      rw [← b1] at h3
      simp only [h2, Submodule.coe_zero, mInner_zero_left] at h3
      exact (hUi _ h.2).2 (Subtype.ext (mInner_self_eq_zero.1 h3.symm))
  · exact hw.smooth.comp (fun x' h => ((hsymm x' h).of_le le_top).contDiffWithinAt) hmaps
  · intro x' h hz
    obtain ⟨s', l', g1, g2, g3⟩ := hUf _ h.2
    have b4 := (hΦ _ s' l' (hUi _ h.2).1 g1 g2 g3).2.2.2
    have hc : Continuous fun t : ℝ => (((e.symm x').1 + t • (e.symm x').2.1, (e.symm x').2) :
        M.LState) := by fun_prop
    have k1 : ∀ᶠ t : ℝ in 𝓝 0,
        (((e.symm x').1 + t • (e.symm x').2.1, (e.symm x').2) : M.LState) ∈ U :=
      hc.continuousAt.eventually (hUo.mem_nhds (by simpa using h.2))
    filter_upwards [b4, k1, hw.flow_invariant _ (hUW h.2) hz] with t t1 t2 t3
    rw [hΨ _ h] at t1
    rw [← t1, show e.symm (Φ _) = _ from e.left_inv (hUs t2)]
    exact t3
  · obtain ⟨E, hE, k1, k2⟩ := hw.separates
    exact ⟨E, hE, hnull' _ E hE k1, hnull _ E hE k2⟩
  · intro ξ _ _
    have k1 := (hn' (Φ x₀) hx' hz').2
    rw [hx''] at k1
    exact k1 s l hF rfl ξ

end Tran

alias IsWall.reverse := Tran.IsWall.reverse
alias IsWall.transport := Tran.IsWall.transport

end Model

end HardBallsBox
