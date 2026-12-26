-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.PhaseNull
public import HardBallsBox.Proofs.Folding
public import HardBallsBox.Proofs.Liouville
public import HardBallsBox.Proofs.Trajectory

/-!
# Open connected sets of locally ergodic states

For an invariant set `E` every locally ergodic state has a neighbourhood that meets the lift of `E`,
or the lift of its complement, in a null set. These two alternatives define disjoint open sets of
states, so one of them is empty on a connected set, and the Lindelöf property gives one component.

Local ergodicity is carried along by homeomorphisms that preserve null sets and under which almost
every state keeps its membership in the lift of every invariant set. For a free flight over the time
`t` the unfolded flow runs for the time `t ‖V‖`, which depends on the speed. By Fubini's theorem on
the rays `c ↦ (q, c V)` the invariance holds for these variable times, too.

In a chamber the two alternatives are invariant under the translations that are divided out, so they
descend to open sets of the product of the interior of the unfolded configuration space and the set
of nonzero velocities of the chamber. This set of velocities is connected when `𝒵` has dimension at
least two.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace Model

namespace Comp

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### Null sets near a state -/

/-- Some neighbourhood of the state meets `A` in a null set. -/
@[expose] def NullAt (A : Set M.LState) (x : M.LState) : Prop :=
  ∃ O, IsOpen O ∧ x ∈ O ∧ (Measure.addHaar : Measure M.LState) (O ∩ A) = 0

theorem comp_isOpen_nullAt (A : Set M.LState) : IsOpen {x | NullAt A x} := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨O, hO, hx, h⟩
  exact ⟨O, fun y hy => ⟨O, hO, hy, h⟩, hO, hx⟩

theorem comp_nullAt_disjoint {A : Set M.LState} {x : M.LState} (h : NullAt A x)
    (h' : NullAt Aᶜ x) : False := by
  obtain ⟨O, hO, hx, h⟩ := h
  obtain ⟨O', hO', hx', h'⟩ := h'
  have h1 : (Measure.addHaar : Measure M.LState) (O ∩ O') = 0 := by
    refine measure_mono_null (t := (O ∩ A) ∪ (O' ∩ Aᶜ)) ?_ (measure_union_null h h')
    rintro y ⟨hy, hy'⟩
    by_cases hA : y ∈ A
    · exact Or.inl ⟨hy, hA⟩
    · exact Or.inr ⟨hy', hA⟩
  exact ((hO.inter hO').measure_pos _ ⟨x, hx, hx'⟩).ne' h1

theorem comp_null_of_nullAt {A S : Set M.LState} (h : ∀ x ∈ S, NullAt A x) :
    (Measure.addHaar : Measure M.LState) (S ∩ A) = 0 := by
  refine measure_null_of_locally_null _ fun x hx => ?_
  obtain ⟨O, hO, hxO, h0⟩ := h x hx.1
  refine ⟨O ∩ A, ?_, h0⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO)] with y hy hyO
  exact ⟨hyO, hy.2⟩

theorem comp_nullAt_or {T : ℝ → M.UPhase → M.UPhase} {x : M.LState} (h : LocallyErgodic T x)
    {E : Set M.UPhase} (hE : IsInvariant T E) :
    NullAt (M.toPhase ⁻¹' E) x ∨ NullAt (M.toPhase ⁻¹' E)ᶜ x := by
  obtain ⟨O, hO, hx, -, hc⟩ := h
  rcases hc E hE with h | h
  · exact Or.inl ⟨O, hO, hx, h⟩
  · exact Or.inr ⟨O, hO, hx, by rwa [← sdiff_eq]⟩

set_option linter.unusedVariables false in
/-- An open connected set of locally ergodic states belongs to a single component. -/
theorem oneComponent_of_locallyErgodic {T : ℝ → M.UPhase → M.UPhase} {G : Set M.LState}
    (hG : IsOpen G) (hc : IsPreconnected G) (h : ∀ x ∈ G, LocallyErgodic T x) :
    OneComponent T G := by
  intro E hE
  rcases isPreconnected_iff_subset_of_disjoint.1 hc _ _
    (comp_isOpen_nullAt (M.toPhase ⁻¹' E)) (comp_isOpen_nullAt (M.toPhase ⁻¹' E)ᶜ)
    (fun x hx => comp_nullAt_or (h x hx) hE)
    (eq_empty_of_forall_notMem fun x hx => comp_nullAt_disjoint hx.2.1 hx.2.2) with h1 | h1
  · exact Or.inl (comp_null_of_nullAt h1)
  · right
    rw [sdiff_eq]
    exact comp_null_of_nullAt h1

/-! ### Interior states -/

theorem comp_isOpen_strict : IsOpen {q : Conf ι ν | M.UStrict q} := by
  have h := M.isOpen_uAvoids
  simpa only [uAvoids_iff_uStrict] using h

theorem comp_isOpen_interiorStates : IsOpen M.interiorStates :=
  (comp_isOpen_strict.preimage continuous_fst).inter
    ((isOpen_compl_singleton (x := (0 : M.velSpace))).preimage continuous_snd)

theorem comp_strict_iff_mem (q : Conf ι ν) :
    M.UStrict q ↔ M.uproj q ∈ interior M.uconfSpace := by
  rw [← uAvoids_iff_uStrict, uproj_mem_interior]

theorem comp_strict_congr {p q : Conf ι ν} (h : M.uproj p = M.uproj q) :
    M.UStrict p ↔ M.UStrict q := by
  rw [comp_strict_iff_mem, comp_strict_iff_mem, h]

theorem comp_uproj_add {q h : Conf ι ν} (hh : h ∈ M.utranslations) :
    M.uproj (q + h) = M.uproj q := by
  refine (QuotientAddGroup.eq.2 ?_).symm
  simpa using hh

theorem comp_massNorm_pos {V : Conf ι ν} (hV : V ≠ 0) : 0 < M.massNorm V := by
  exact Real.sqrt_pos.2 (mInner_self_pos hV)

theorem comp_massNorm_smul {c : ℝ} (hc : 0 < c) (V : Conf ι ν) :
    M.massNorm (c • V) = c * M.massNorm V := by
  rw [massNorm, mInner_smul_self, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, massNorm]

theorem comp_toUnitSpeed_smul {c : ℝ} (hc : 0 < c) (V : M.velSpace) :
    M.toUnitSpeed (c • V) = M.toUnitSpeed V := by
  have h : M.massNorm (c • V).1 = c * M.massNorm V.1 := comp_massNorm_smul hc V.1
  rw [toUnitSpeed, h, toUnitSpeed, smul_smul]
  congr 1
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

theorem comp_continuous_massNorm : Continuous fun x : M.LState => M.massNorm x.2.1 := by
  exact (M.continuous_mInner_self.comp (continuous_subtypeVal.comp continuous_snd)).sqrt

/-! ### Carrying local ergodicity along a homeomorphism -/

theorem comp_measurableAdd : MeasurableAdd M.LState where
  measurable_const_add _ := (continuous_const.add continuous_id).measurable
  measurable_add_const _ := (continuous_id.add continuous_const).measurable

theorem comp_mono {T : ℝ → M.UPhase → M.UPhase} {O O' : Set M.LState} (h : OneComponent T O)
    (hO : O' ⊆ O) : OneComponent T O' := fun E hE =>
  (h E hE).imp (measure_mono_null (inter_subset_inter_left _ hO))
    (measure_mono_null (sdiff_subset_sdiff_left hO))

/-- A homeomorphism `Φ` with the inverse `Ψ`, which preserves null sets, carries local ergodicity
along when almost every state keeps its membership in the lift of every invariant set. -/
theorem comp_carry {T : ℝ → M.UPhase → M.UPhase} {x : M.LState} {O : Set M.LState} (hO : IsOpen O)
    (hx : x ∈ O) (hc : OneComponent T O) {Φ Ψ : M.LState → M.LState} (hΨ : Continuous Ψ)
    (hq : QuasiMeasurePreserving Ψ (Measure.addHaar : Measure M.LState) Measure.addHaar)
    (h1 : ∀ y, Ψ (Φ y) = y) (h2 : ∀ y, Φ (Ψ y) = y) (hint : ∀ y ∈ O, Φ y ∈ M.interiorStates)
    (hE : ∀ E, IsInvariant T E → ∀ᵐ y ∂(Measure.addHaar : Measure M.LState), y ∈ O →
      (M.toPhase (Φ y) ∈ E ↔ M.toPhase y ∈ E)) : LocallyErgodic T (Φ x) := by
  refine ⟨Ψ ⁻¹' O, hO.preimage hΨ, by rwa [mem_preimage, h1], fun y hy => ?_, fun E hinv => ?_⟩
  · have := hint _ hy
    rwa [h2] at this
  have h3 := hq.ae (hE E hinv)
  refine (hc E hinv).imp (fun h => ?_) fun h => ?_
  · have h4 := hq.ae (measure_eq_zero_iff_ae_notMem.1 h)
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h3, h4] with y h3 h4 h5
    rw [h2] at h3
    exact h4 ⟨h5.1, (h3 h5.1).1 h5.2⟩
  · have h4 := hq.ae (measure_eq_zero_iff_ae_notMem.1 h)
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h3, h4] with y h3 h4 h5
    rw [h2] at h3
    exact h4 ⟨h5.1, fun h6 => h5.2 ((h3 h5.1).2 h6)⟩

theorem comp_quasi (L : M.LState ≃ₗ[ℝ] M.LState) :
    QuasiMeasurePreserving L (Measure.addHaar : Measure M.LState) Measure.addHaar :=
  Measure.LinearMap.quasiMeasurePreserving _ L.toLinearMap (LinearEquiv.isUnit_det' L).ne_zero

theorem comp_continuous (L : M.LState ≃ₗ[ℝ] M.LState) : Continuous L :=
  L.toLinearMap.continuous_of_finiteDimensional

variable (M) in
/-- The change of the speed `(q, V) ↦ (q, c V)`. -/
@[expose] noncomputable def compScale (c : ℝ) (hc : c ≠ 0) : M.LState ≃ₗ[ℝ] M.LState :=
  LinearEquiv.prodCongr (LinearEquiv.refl ℝ _) (LinearEquiv.smulOfNeZero ℝ _ c hc)

theorem compScale_apply (c : ℝ) (hc : c ≠ 0) (x : M.LState) :
    compScale M c hc x = (x.1, c • x.2) := rfl

variable (M) in
/-- The free flight `(q, V) ↦ (q + t V, V)`. -/
@[expose] noncomputable def compShear (t : ℝ) : M.LState ≃ₗ[ℝ] M.LState where
  toFun x := (x.1 + t • x.2.1, x.2)
  invFun x := (x.1 - t • x.2.1, x.2)
  map_add' x y := by
    refine Prod.ext ?_ rfl
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, smul_add]
    abel
  map_smul' c x := by
    refine Prod.ext ?_ rfl
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, smul_add, RingHom.id_apply]
    rw [smul_comm t c]
  left_inv x := by simp
  right_inv x := by simp

theorem compShear_apply (t : ℝ) (x : M.LState) :
    compShear M t x = (x.1 + t • x.2.1, x.2) := rfl

/-! ### The flow along free flights -/

/-- A regular trajectory whose initial free flight touches nothing follows this flight. -/
theorem comp_flight {q v : ℝ → Conf ι ν} (h : M.IsURegularTrajectoryOn univ q v) {r : ℝ}
    (hs : ∀ u ∈ uIcc 0 r, M.UStrict (q 0 + u • v 0)) : q r = q 0 + r • v 0 ∧ v r = v 0 := by
  have h1 := (regularOn_iff univ q v).1 h
  have key : (q 0 = q 0 + (0 : ℝ) • v 0 ∧ v 0 = v 0) ↔ (q r = q 0 + r • v 0 ∧ v r = v 0) := by
    refine isPreconnected_uIcc.induction₂ (s := uIcc 0 r)
      (fun a b => (q a = q 0 + a • v 0 ∧ v a = v 0) ↔ (q b = q 0 + b • v 0 ∧ v b = v 0))
      (fun a ha => ?_) (fun a b c _ _ _ => Iff.trans) (fun a b _ _ => Iff.symm)
      left_mem_uIcc right_mem_uIcc
    obtain ⟨vm, ε, hε, hl, hr, hcase⟩ := h1 a trivial
    have hstay : q a = q 0 + a • v 0 → v a = vm := by
      intro h2
      have hst : M.UStrict (q a) := by rw [h2]; exact hs a ha
      rcases hcase with h3 | ⟨c, h3, -⟩
      · exact h3.1
      · exact absurd h3.1 (hst c).ne'
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    filter_upwards [Ioo_mem_nhds (sub_lt_self a hε) (lt_add_of_pos_right a hε)] with b hb
    rcases lt_or_ge b a with hba | hba
    · obtain ⟨h2, h3⟩ := hl b ⟨hb.1, hba⟩
      constructor
      · rintro ⟨h4, h5⟩
        have h6 : vm = v 0 := (hstay h4).symm.trans h5
        refine ⟨?_, h2.trans h6⟩
        rw [h3, h6]
        nth_rewrite 1 [h4]
        module
      · rintro ⟨h4, h5⟩
        have h6 : vm = v 0 := h2.symm.trans h5
        have h7 : q a = q 0 + a • v 0 := by
          have h8 : q a = q b - (b - a) • vm := by rw [h3]; module
          rw [h8, h6]
          nth_rewrite 1 [h4]
          module
        exact ⟨h7, (hstay h7).trans h6⟩
    · obtain ⟨h2, h3⟩ := hr b ⟨hba, hb.2⟩
      constructor
      · rintro ⟨h4, h5⟩
        refine ⟨?_, h2.trans h5⟩
        rw [h3, h5]
        nth_rewrite 1 [h4]
        module
      · rintro ⟨h4, h5⟩
        have h6 : v a = v 0 := h2.symm.trans h5
        refine ⟨?_, h6⟩
        have h8 : q a = q b - (b - a) • v a := by rw [h3]; module
        rw [h8, h6]
        nth_rewrite 1 [h4]
        module
  exact key.1 ⟨by rw [zero_smul, add_zero], rfl⟩

/-- A property of almost every point of the unfolded phase space holds for almost every interior
state. -/
theorem comp_ae_lift (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {P : M.UPhase → Prop}
    (h : ∀ᵐ x ∂M.uliouville, P x) :
    ∀ᵐ y ∂(Measure.addHaar : Measure M.LState), y ∈ M.interiorStates → P (M.toPhase y) := by
  have h1 : M.uliouville (toMeasurable M.uliouville {x | ¬ P x}) = 0 := by
    rw [measure_toMeasurable]
    exact h
  have h2 := (uliouville_null_iff hν hN (measurableSet_toMeasurable _ _)).1 h1
  rw [ae_iff]
  refine measure_mono_null (fun y hy => ?_) h2
  obtain ⟨h3, h4⟩ := Classical.not_imp.1 hy
  exact ⟨h3, subset_toMeasurable _ _ h4⟩

/-- For almost every interior state the flow is the free flight as long as nothing is touched. -/
theorem comp_flow_free {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (hν : 1 ≤ ν)
    (hN : 2 ≤ Fintype.card ι) (t : ℝ) :
    ∀ᵐ y ∂(Measure.addHaar : Measure M.LState), y ∈ M.interiorStates →
      (∀ u ∈ uIcc 0 t, M.UStrict (y.1 + u • y.2.1)) →
      M.toPhase (y.1 + t • y.2.1, y.2) = T (t * M.massNorm y.2.1) (M.toPhase y) := by
  filter_upwards [comp_ae_lift hν hN hT.trajectory] with y h1 hy hs
  obtain ⟨h0, q, v, hreg, h2⟩ := h1 hy
  have hV : y.2.1 ≠ 0 := fun h => hy.2 (Subtype.ext h)
  have hpos : 0 < M.massNorm y.2.1 := comp_massNorm_pos hV
  have hq0 : M.uproj (q 0) = M.uproj y.1 := by rw [(h2 0).1, h0]; rfl
  have hv0 : v 0 = (M.massNorm y.2.1)⁻¹ • y.2.1 := by rw [(h2 0).2, h0]; rfl
  have h3 : ∀ u : ℝ, M.uproj (q 0 + u • v 0) =
      M.uproj (y.1 + (u * (M.massNorm y.2.1)⁻¹) • y.2.1) := by
    intro u
    rw [hv0, smul_smul]
    change M.uproj (q 0) + M.uproj _ = M.uproj y.1 + M.uproj _
    rw [hq0]
  have h4 := comp_flight hreg (r := t * M.massNorm y.2.1) fun u hu => by
    rw [comp_strict_congr (h3 u)]
    refine hs _ ?_
    rw [mem_uIcc] at hu ⊢
    rcases hu with hu | hu
    · exact Or.inl ⟨mul_nonneg hu.1 (inv_pos.2 hpos).le, (mul_inv_le_iff₀ hpos).2 hu.2⟩
    · exact Or.inr ⟨(le_mul_inv_iff₀ hpos).2 hu.1,
        mul_nonpos_of_nonpos_of_nonneg hu.2 (inv_pos.2 hpos).le⟩
  refine Prod.ext ?_ (Subtype.ext ?_)
  · rw [← (h2 _).1, h4.1, h3, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
    rfl
  · rw [← (h2 _).2, h4.2, hv0]
    rfl

/-- Invariance holds for almost every state also when the time is proportional to the speed. -/
theorem comp_variable_time {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (hν : 1 ≤ ν)
    (hN : 2 ≤ Fintype.card ι) {E : Set M.UPhase} (hE : IsInvariant T E) {t : ℝ} (ht : t ≠ 0) :
    ∀ᵐ y ∂(Measure.addHaar : Measure M.LState), y ∈ M.interiorStates →
      (T (t * M.massNorm y.2.1) (M.toPhase y) ∈ E ↔ M.toPhase y ∈ E) := by
  have hmeas := measurable_toPhase (M := M)
  have hcont := comp_continuous_massNorm (M := M)
  let Q : ℝ → M.LState → Prop := fun r y =>
    y ∈ M.interiorStates → (T r (M.toPhase y) ∈ E ↔ M.toPhase y ∈ E)
  have hQ : MeasurableSet {p : ℝ × M.LState | Q p.1 p.2} := by
    have h1 : MeasurableSet {p : ℝ × M.LState | T p.1 (M.toPhase p.2) ∈ E} :=
      (hT.measurable.comp (measurable_fst.prodMk (hmeas.comp measurable_snd))) hE.1
    have h2 : MeasurableSet {p : ℝ × M.LState | M.toPhase p.2 ∈ E} :=
      (hmeas.comp measurable_snd) hE.1
    have h3 : MeasurableSet {p : ℝ × M.LState | p.2 ∈ M.interiorStates} :=
      measurable_snd comp_isOpen_interiorStates.measurableSet
    exact measurableSet_setOfPred.2 ((measurableSet_setOfPred.1 h3).imp
      ((measurableSet_setOfPred.1 h1).iff (measurableSet_setOfPred.1 h2)))
  have h1 : ∀ r, ∀ᵐ y ∂(Measure.addHaar : Measure M.LState), Q r y := fun r =>
    comp_ae_lift hν hN (P := fun x => T r x ∈ E ↔ x ∈ E) (hE.2 r).mem_iff
  have h2 : ∀ᵐ y ∂(Measure.addHaar : Measure M.LState), ∀ᵐ r ∂(volume : Measure ℝ), Q r y :=
    (Measure.ae_ae_comm hQ).1 (ae_of_all _ h1)
  let R : M.LState → Prop := fun y => Q (t * M.massNorm y.2.1) y
  have hR : MeasurableSet {y | R y} :=
    ((measurable_const.mul hcont.measurable).prodMk measurable_id) hQ
  have h3 : ∀ᵐ y ∂(Measure.addHaar : Measure M.LState), ∀ᵐ c ∂(volume : Measure ℝ),
      0 < c → R (y.1, c • y.2) := by
    filter_upwards [h2] with y hy
    by_cases hV : y.2 = 0
    · refine ae_of_all _ fun c _ hint => absurd ?_ hint.2
      rw [hV, smul_zero]
    have hpos : 0 < M.massNorm y.2.1 := comp_massNorm_pos fun h => hV (Subtype.ext h)
    filter_upwards [(Measure.quasiMeasurePreserving_smul volume
      (mul_ne_zero ht hpos.ne')).ae hy] with c hc hc0 hint
    have h4 : t * M.massNorm (c • y.2).1 = (t * M.massNorm y.2.1) • c := by
      have h5 : M.massNorm (c • y.2).1 = c * M.massNorm y.2.1 := comp_massNorm_smul hc0 _
      rw [h5, smul_eq_mul]
      ring
    have h5 : M.toPhase (y.1, c • y.2) = M.toPhase y :=
      Prod.ext rfl (comp_toUnitSpeed_smul hc0 y.2)
    change T (t * M.massNorm (c • y.2).1) (M.toPhase (y.1, c • y.2)) ∈ E ↔ _
    rw [h4, h5]
    exact hc ⟨hint.1, hV⟩
  have hR' : MeasurableSet {p : M.LState × ℝ | 0 < p.2 → R (p.1.1, p.2 • p.1.2)} := by
    have h4 : MeasurableSet {p : M.LState × ℝ | 0 < p.2} := measurable_snd measurableSet_Ioi
    have h5 : Continuous fun p : M.LState × ℝ => ((p.1.1, p.2 • p.1.2) : M.LState) := by fun_prop
    have h6 : MeasurableSet {p : M.LState × ℝ | R (p.1.1, p.2 • p.1.2)} := h5.measurable hR
    exact measurableSet_setOfPred.2 ((measurableSet_setOfPred.1 h4).imp (measurableSet_setOfPred.1 h6))
  have h4 : ∀ᵐ c ∂(volume : Measure ℝ), ∀ᵐ y ∂(Measure.addHaar : Measure M.LState),
      0 < c → R (y.1, c • y.2) :=
    (Measure.ae_ae_comm (p := fun (y : M.LState) (c : ℝ) => 0 < c → R (y.1, c • y.2)) hR').1 h3
  obtain ⟨c, hc, h5⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (μ := (volume : Measure ℝ)) (s := Ioi 0) (by simp) (ae_restrict_of_ae h4)
  have hc0 : c ≠ 0 := ne_of_gt hc
  filter_upwards [(comp_quasi (compScale M c⁻¹ (inv_ne_zero hc0))).ae h5] with y hy
  have h6 := hy hc
  rwa [compScale_apply, smul_smul, mul_inv_cancel₀ hc0, one_smul] at h6

theorem comp_flight_nhds {x : M.LState} {t : ℝ}
    (h : ∀ u ∈ uIcc 0 t, M.UStrict (x.1 + u • x.2.1)) :
    ∀ᶠ y : M.LState in 𝓝 x, ∀ u ∈ uIcc 0 t, M.UStrict (y.1 + u • y.2.1) := by
  refine isCompact_uIcc.eventually_forall_of_forall_eventually
    (P := fun (y : M.LState) (u : ℝ) => M.UStrict (y.1 + u • y.2.1)) fun u hu => ?_
  have hc : Continuous fun z : M.LState × ℝ => z.1.1 + z.2 • z.1.2.1 := by fun_prop
  exact hc.continuousAt.eventually (comp_isOpen_strict.mem_nhds (h u hu))

/-- Local ergodicity is invariant under free flights in the interior, changes of the speed and the
translations that are divided out. -/
theorem locallyErgodic_invariant {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T)
    (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {x : M.LState} (hx : LocallyErgodic T x) :
    (∀ t : ℝ, (∀ u ∈ uIcc 0 t, M.UStrict (x.1 + u • x.2.1)) →
      LocallyErgodic T (x.1 + t • x.2.1, x.2)) ∧
    (∀ c > (0 : ℝ), LocallyErgodic T (x.1, c • x.2)) ∧
    ∀ h ∈ M.utranslations, LocallyErgodic T (x.1 + h, x.2) := by
  obtain ⟨O, hO, hxO, hOi, hc⟩ := hx
  refine ⟨fun t ht => ?_, fun c hc0 => ?_, fun h hh => ?_⟩
  · rcases eq_or_ne t 0 with rfl | ht0
    · rw [zero_smul, add_zero]
      exact ⟨O, hO, hxO, hOi, hc⟩
    obtain ⟨O', hsub, hO', hxO'⟩ := mem_nhds_iff.1 (comp_flight_nhds ht)
    refine comp_carry (hO.inter hO') ⟨hxO, hxO'⟩ (comp_mono hc inter_subset_left)
      (Φ := compShear M t) (comp_continuous (compShear M t).symm)
      (comp_quasi (compShear M t).symm) (LinearEquiv.symm_apply_apply _)
      (LinearEquiv.apply_symm_apply _) (fun y hy => ?_) fun E hE => ?_
    · exact ⟨hsub hy.2 t right_mem_uIcc, (hOi hy.1).2⟩
    · filter_upwards [comp_flow_free hT hν hN t, comp_variable_time hT hν hN hE ht0]
        with y h1 h2 hy
      rw [compShear_apply, h1 (hOi hy.1) (hsub hy.2)]
      exact h2 (hOi hy.1)
  · refine comp_carry hO hxO hc
      (Φ := compScale M c hc0.ne') (comp_continuous (compScale M c hc0.ne').symm)
      (comp_quasi (compScale M c hc0.ne').symm) (LinearEquiv.symm_apply_apply _)
      (LinearEquiv.apply_symm_apply _) (fun y hy => ?_) fun E hE => ?_
    · exact ⟨(hOi hy).1, smul_ne_zero hc0.ne' (hOi hy).2⟩
    · refine ae_of_all _ fun y _ => ?_
      have h1 : M.toPhase (compScale M c hc0.ne' y) = M.toPhase y :=
        Prod.ext rfl (comp_toUnitSpeed_smul hc0 y.2)
      rw [h1]
  · have := comp_measurableAdd (M := M)
    have h0 : ∀ y : M.LState, y + (h, 0) = (y.1 + h, y.2) := fun y =>
      Prod.ext rfl (add_zero _)
    rw [← h0]
    refine comp_carry hO hxO hc (Φ := fun y => y + (h, 0)) (Ψ := fun y => y + -(h, 0))
      (by fun_prop) (measurePreserving_add_right _ _).quasiMeasurePreserving
      (fun y => add_neg_cancel_right _ _) (fun y => neg_add_cancel_right _ _)
      (fun y hy => ?_) fun E hE => ?_
    · rw [h0]
      exact ⟨(comp_strict_congr (comp_uproj_add hh)).2 (hOi hy).1, (hOi hy).2⟩
    · refine ae_of_all _ fun y _ => ?_
      have h1 : M.toPhase (y + (h, 0)) = M.toPhase y := by
        rw [h0]
        exact Prod.ext (comp_uproj_add hh) rfl
      rw [h1]

/-! ### Chambers -/

/-- The alternatives are invariant under the translations that are divided out. -/
theorem comp_nullAt_translate {E : Set M.UPhase} {x y : M.LState}
    (h1 : M.uproj x.1 = M.uproj y.1) (h2 : x.2 = y.2) (h : NullAt (M.toPhase ⁻¹' E) x) :
    NullAt (M.toPhase ⁻¹' E) y := by
  obtain ⟨O, hO, hx, h0⟩ := h
  have := comp_measurableAdd (M := M)
  have hd : -(-x.1 + y.1) ∈ M.utranslations := neg_mem (QuotientAddGroup.eq.1 h1)
  set d : M.LState := (-(-x.1 + y.1), 0) with hdef
  have h3 : ∀ z : M.LState, M.toPhase (z + d) = M.toPhase z := fun z =>
    Prod.ext (comp_uproj_add hd) (congrArg M.toUnitSpeed (add_zero z.2))
  have h4 : y + d = x := Prod.ext (by simp [hdef]) (by simp [hdef, h2])
  refine ⟨(fun z => z + d) ⁻¹' O, hO.preimage (by fun_prop), ?_, ?_⟩
  · rwa [mem_preimage, h4]
  · have h5 : (fun z => z + d) ⁻¹' O ∩ M.toPhase ⁻¹' E =
        (fun z => z + d) ⁻¹' (O ∩ M.toPhase ⁻¹' E) := by
      ext z
      simp only [mem_inter_iff, mem_preimage, h3]
    rw [h5, measure_preimage_add_right, h0]

/-- An open connected set of a normed space of dimension at least two stays connected without the
origin. -/
theorem comp_preconnected_diff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hF : 1 < Module.rank ℝ F) {D : Set F} (hD : IsOpen D) (hc : IsPreconnected D) :
    IsPreconnected (D \ {0}) := by
  by_cases h0 : (0 : F) ∈ D
  swap
  · rwa [sdiff_singleton_eq_self h0]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hD 0 h0
  have hP : IsPreconnected (Metric.ball (0 : F) ε \ {0}) := by
    have h1 := (isConnected_compl_singleton_of_one_lt_rank hF (0 : F)).isPreconnected
    have h2 : ∀ x : F, 0 < 1 + ‖x‖ := fun x => by positivity
    have h3 : Continuous fun x : F => (ε / (1 + ‖x‖)) • x :=
      (continuous_const.div (by fun_prop) fun x => (h2 x).ne').smul continuous_id
    convert h1.image _ h3.continuousOn using 1
    ext y
    constructor
    · rintro ⟨hy, hy0⟩
      rw [Metric.mem_ball, dist_zero_right] at hy
      have h4 : 0 < ε - ‖y‖ := by linarith
      have h5 : ‖(ε - ‖y‖)⁻¹ • y‖ = (ε - ‖y‖)⁻¹ * ‖y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 h4).le]
      refine ⟨(ε - ‖y‖)⁻¹ • y, smul_ne_zero (inv_pos.2 h4).ne' hy0, ?_⟩
      change (ε / (1 + ‖(ε - ‖y‖)⁻¹ • y‖)) • (ε - ‖y‖)⁻¹ • y = y
      rw [h5, smul_smul]
      have h6 : ε / (1 + (ε - ‖y‖)⁻¹ * ‖y‖) * (ε - ‖y‖)⁻¹ = 1 := by
        have h7 : 1 + (ε - ‖y‖)⁻¹ * ‖y‖ = ε * (ε - ‖y‖)⁻¹ := by
          field_simp
          ring
        rw [h7]
        field_simp
      rw [h6, one_smul]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, smul_ne_zero (div_pos hε (h2 x)).ne' hx⟩
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (div_pos hε (h2 x)).le,
        div_mul_eq_mul_div, div_lt_iff₀ (h2 x)]
      nlinarith
  have key : ∀ u v : Set F, IsOpen u → IsOpen v → D \ {0} ⊆ u ∪ v →
      (D \ {0} ∩ u).Nonempty → (D \ {0} ∩ v).Nonempty → Metric.ball (0 : F) ε \ {0} ⊆ u →
      (D \ {0} ∩ (u ∩ v)).Nonempty := by
    intro u v hu hv huv hune hvne hsub
    obtain ⟨z, hzD, hz1, hz2⟩ := hc (u ∪ Metric.ball 0 ε) (v \ {0})
      (hu.union Metric.isOpen_ball) (hv.sdiff isClosed_singleton)
      (fun x hx => by
        by_cases hx0 : x = 0
        · exact Or.inl (Or.inr (by rw [hx0]; exact Metric.mem_ball_self hε))
        · exact (huv ⟨hx, hx0⟩).imp Or.inl fun h => ⟨h, hx0⟩)
      (hune.mono fun x (hx : x ∈ D \ {0} ∩ u) => ⟨hx.1.1, Or.inl hx.2⟩)
      (hvne.mono fun x (hx : x ∈ D \ {0} ∩ v) => ⟨hx.1.1, hx.2, hx.1.2⟩)
    exact ⟨z, ⟨hzD, hz2.2⟩, hz1.elim id fun h => hsub ⟨h, hz2.2⟩, hz2.1⟩
  intro u v hu hv huv hune hvne
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  have hsub : Metric.ball (0 : F) ε \ {0} ⊆ D \ {0} := sdiff_subset_sdiff_left hball
  rcases isPreconnected_iff_subset_of_disjoint.1 hP u v hu hv (hsub.trans huv)
    (subset_empty_iff.1 ((inter_subset_inter_left _ hsub).trans hempty.subset)) with h | h
  · exact (key u v hu hv huv hune hvne h).ne_empty hempty
  · refine (key v u hv hu (by rwa [union_comm]) hvne hune h).ne_empty ?_
    rwa [inter_comm v u]

theorem comp_one_lt_rank (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) :
    1 < Module.rank ℝ M.velSpace := by
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card ι by omega)
  let e : M.Symbol := ⟨i, j, fun _ => 1, hij, fun _ _ => rfl⟩
  let s₀ : Fin ν := ⟨0, by omega⟩
  let s₁ : Fin ν := ⟨1, by omega⟩
  have h01 : s₀ ≠ s₁ := by simp [s₀, s₁]
  have hm : (M.mass i)⁻¹ ≠ 0 := inv_ne_zero (M.mass_pos i).ne'
  have hval : ∀ s s' : Fin ν, e.gen s i s' = (M.mass i)⁻¹ * if s' = s then 1 else 0 := by
    intro s s'
    simp [e, Symbol.gen, hij, PiLp.single_apply]
  have hli : LinearIndependent ℝ ![(⟨e.gen s₀, gen_mem_velSpace e s₀⟩ : M.velSpace),
      ⟨e.gen s₁, gen_mem_velSpace e s₁⟩] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h1 : ∀ s, a * e.gen s₀ i s + b * e.gen s₁ i s = 0 := fun s =>
      congrArg (fun w : M.velSpace => w.1 i s) hab
    have h2 := h1 s₀
    have h3 := h1 s₁
    rw [hval, hval] at h2 h3
    simp only [h01, h01.symm, ite_true, ite_false, mul_zero, mul_one, add_zero, zero_add,
      mul_eq_zero, hm, or_false] at h2 h3
    exact ⟨h2, h3⟩
  have h2 := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at h2
  exact_mod_cast Module.lt_rank_of_lt_finrank (R := ℝ) (M := M.velSpace) (n := 1) (by omega)

/-- The general form: only the nonzero velocities of the chamber need to be connected. -/
theorem oneComponent_chamber_of_diff {T : ℝ → M.UPhase → M.UPhase}
    (hconn : IsPreconnected (interior M.uconfSpace)) {D : Set M.velSpace}
    (hDc : IsPreconnected (D \ {0}))
    (h : ∀ x ∈ M.interiorStates, x.2 ∈ D → LocallyErgodic T x) :
    OneComponent T {x ∈ M.interiorStates | x.2 ∈ D} := by
  intro E hE
  set p : M.LState → M.UReduced × M.velSpace := Prod.map M.uproj id with hp
  have hopen : IsOpenMap p :=
    (QuotientAddGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).isOpenMap
  set A : Set M.LState := M.toPhase ⁻¹' E with hA
  have hinv : ∀ x y, p x = p y → NullAt A x → NullAt A y := fun x y hxy =>
    comp_nullAt_translate (Prod.ext_iff.1 hxy).1 (Prod.ext_iff.1 hxy).2
  have hinv' : ∀ x y, p x = p y → NullAt Aᶜ x → NullAt Aᶜ y := fun x y hxy =>
    comp_nullAt_translate (E := Eᶜ) (Prod.ext_iff.1 hxy).1 (Prod.ext_iff.1 hxy).2
  have hmem : ∀ x : M.LState, p x ∈ interior M.uconfSpace ×ˢ (D \ {0}) ↔
      x ∈ M.interiorStates ∧ x.2 ∈ D := by
    intro x
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨(comp_strict_iff_mem _).2 h1, h3⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨(comp_strict_iff_mem _).1 h1, h3, h2⟩
  have hsurj : ∀ k : M.UReduced × M.velSpace, ∃ x, p x = k := by
    rintro ⟨a, V⟩
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective a
    exact ⟨(q, V), rfl⟩
  rcases isPreconnected_iff_subset_of_disjoint.1 (hconn.prod hDc) (p '' {x | NullAt A x})
    (p '' {x | NullAt Aᶜ x}) (hopen _ (comp_isOpen_nullAt A)) (hopen _ (comp_isOpen_nullAt Aᶜ))
    (fun k hk => by
      obtain ⟨x, rfl⟩ := hsurj k
      obtain ⟨h1, h2⟩ := (hmem x).1 hk
      exact (comp_nullAt_or (h x h1 h2) hE).imp (fun h => ⟨x, h, rfl⟩) fun h => ⟨x, h, rfl⟩)
    (eq_empty_of_forall_notMem fun k hk => by
      obtain ⟨-, ⟨x, hx, hxk⟩, y, hy, hyk⟩ := hk
      exact comp_nullAt_disjoint hx (hinv' y x (hyk.trans hxk.symm) hy)) with h1 | h1
  · left
    refine comp_null_of_nullAt fun x hx => ?_
    obtain ⟨y, hy, hyx⟩ := h1 ((hmem x).2 hx)
    exact hinv y x hyx hy
  · right
    rw [sdiff_eq]
    refine comp_null_of_nullAt fun x hx => ?_
    obtain ⟨y, hy, hyx⟩ := h1 ((hmem x).2 hx)
    exact hinv' y x hyx hy

/-- A velocity chamber of locally ergodic states belongs to one component, when the interior of the
unfolded configuration space is connected. -/
theorem oneComponent_chamber (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    {T : ℝ → M.UPhase → M.UPhase}
    (hconn : IsConnected (interior M.uconfSpace)) {D : Set M.velSpace} (hD : IsOpen D)
    (hDc : IsPreconnected D) (h : ∀ x ∈ M.interiorStates, x.2 ∈ D → LocallyErgodic T x) :
    OneComponent T {x ∈ M.interiorStates | x.2 ∈ D} :=
  oneComponent_chamber_of_diff hconn.isPreconnected
    (comp_preconnected_diff (comp_one_lt_rank hν hN) hD hDc) h

end Comp

alias oneComponent_of_locallyErgodic := Comp.oneComponent_of_locallyErgodic
alias locallyErgodic_invariant := Comp.locallyErgodic_invariant
alias oneComponent_chamber := Comp.oneComponent_chamber

end Model

end HardBallsBox
