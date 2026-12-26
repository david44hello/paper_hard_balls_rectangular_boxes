-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.WallBase
public import HardBallsBox.Proofs.TubeMeasure
public import HardBallsBox.Proofs.PhaseCompare
public import HardBallsBox.Proofs.FlowMeasure
public import HardBallsBox.Proofs.WallReturn
public import HardBallsBox.Proofs.Companions
public import HardBallsBox.Proofs.FreeInterval
public import HardBallsBox.Proofs.SingularNull
public import HardBallsBox.Proofs.SingularGraphs
public import HardBallsBox.Proofs.Components
public import HardBallsBox.Proofs.WallTransport
public import HardBallsBox.Proofs.PhaseNull

/-!
# The tube around the singular states and the return with a companion

The states near a singular state and near a state that is not locally ergodic have a volume that is
small compared with the distance. If no orbit that returns to a thin layer over the wall had a
companion on the wall, almost every orbit from the layer would visit this small tube before its
first return, at one of the sampling times. Counting the visits, the layer would be smaller than
its lower bound.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

namespace Retu

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### The volume near the singular states -/

/-- The volume of the states that are near a state running into a singularity soon and near a state that
is not locally ergodic. -/
theorem singular_tube (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate)
    (hin : SemialgebraicGraphs) (hA : M.Ansatz) {T : ℝ → M.UPhase → M.UPhase}
    (hT : M.IsUBilliardFlow T) (hloc : LocalErgodicity T) (N : ℕ) {ℓ₀ ℓ₁ : ℝ} (hℓ : 0 < ℓ₀)
    (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₀ > (0 : ℝ), ∀ ρ ∈ Ioo 0 ρ₀, (Measure.addHaar : Measure M.LState)
      {x ∈ Metric.closedBall 0 B | (∃ s ∈ M.singularSoon N ℓ₀ ℓ₁, dist x s ≤ ρ) ∧
        ∃ f ∈ M.interiorStates, ¬ LocallyErgodic T f ∧ dist x f ≤ ρ} ≤ ENNReal.ofReal (ε * ρ) := by
  obtain ⟨S, k, hk, hS1, hS2, hS3, hS4, m, L, e, g, hg, hSg⟩ :=
    singularSoon_graphs (M := M) hν hN hin hT N (ℓ₁ := ℓ₁) hℓ (B + 1)
  set F : Set M.LState := {f ∈ M.interiorStates | ¬ LocallyErgodic T f} with hF
  have h0 : μH[(k : ℝ)] (closure S ∩ closure F) = 0 := by
    have h1 := singularSoon_null hν hN hM hA hT hloc N ℓ₀ ℓ₁
    rw [hk, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h1
    refine measure_mono_null
      (t := (closure S \ S) ∪ {x ∈ M.singularSoon N ℓ₀ ℓ₁ | ¬ LocallyErgodic T x}) ?_
      (measure_union_null hS4 h1)
    rintro x ⟨hx, hxF⟩
    by_cases hxS : x ∈ S
    · refine Or.inr ⟨hS2 hxS, fun hl => ?_⟩
      obtain ⟨O, hO, hxO, hOi, hc⟩ := hl
      obtain ⟨f, hfO, hfF⟩ := mem_closure_iff.1 hxF O hO hxO
      exact hfF.2 ⟨O, hO, hfO, hOi, hc⟩
    · exact Or.inl ⟨hx, hxS⟩
  obtain ⟨ρ₀, hρ₀, h2⟩ := tube_small Measure.addHaar hS3 e g hg hSg h0 hε
  refine ⟨min ρ₀ 1, lt_min hρ₀ one_pos, fun ρ hρ =>
    (measure_mono ?_).trans (h2 ρ ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩)⟩
  rintro x ⟨hxB, ⟨s, hs, hxs⟩, f, hf, hfl, hxf⟩
  refine ⟨⟨s, hS1 ⟨hs, ?_⟩, hxs⟩, f, ⟨hf, hfl⟩, hxf⟩
  rw [Metric.mem_closedBall] at hxB ⊢
  linarith [dist_triangle_left s 0 x, hρ.2.trans_le (min_le_right ρ₀ 1)]

/-! ### Translations and changes of the speed -/

theorem retu_ends_translate {h : Conf ι ν} (hh : h ∈ M.utranslations)
    (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ), EndsSingular q V s l →
    ∃ l' : List (M.Contact × ℝ), EndsSingular (q + h) V s l' ∧
      l'.map Prod.snd = l.map Prod.snd := by
  obtain ⟨f, hf⟩ := Tran.exists_contact_perm hh
  have hstr : ∀ q, M.UStrict q → M.UStrict (q + h) := fun q => Tran.ustrict_translation hh
  have hrel : ∀ c q, (f.symm c).rel (q + h) = c.rel q := fun c q => by
    rw [(hf (f.symm c) q).2, f.apply_symm_apply]
  have he : ∀ c, (f.symm c).e = c.e := fun c => by
    rw [← (hf (f.symm c) 0).1, f.apply_symm_apply]
  induction l with
  | nil =>
    rintro q V s ⟨h1, h2, ⟨c, hc⟩, h4⟩
    refine ⟨[], ⟨h1, fun u hu => ?_, ⟨f.symm c, ?_⟩, ?_⟩, rfl⟩
    · rw [add_right_comm]; exact hstr _ (h2 u hu)
    · rw [add_right_comm, hrel]; exact hc
    · rintro ⟨c', h5, h6⟩
      rw [add_right_comm] at h5 h6
      refine h4 ⟨f c', ⟨by rw [← (hf _ _).2]; exact h5.1, fun d hd => ?_⟩, ?_⟩
      · have h7 := h5.2 (f.symm d) fun h7 => hd (by rw [← h7, f.apply_symm_apply])
        rwa [hrel] at h7
      · rw [← (hf _ _).2, (hf c' q).1]; exact h6
  | cons a l ih =>
    rintro q V s ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨l', h6, h7⟩ := ih _ _ _ h5
    refine ⟨(f.symm a.1, a.2) :: l', ⟨h1, fun u hu => ?_, ⟨?_, fun d hd => ?_⟩, ?_, ?_⟩,
      by simp [h7]⟩
    · rw [add_right_comm]; exact hstr _ (h2 u hu)
    · rw [add_right_comm, hrel]; exact h3.1
    · rw [add_right_comm, (hf d _).2]
      exact h3.2 (f d) fun h8 => hd (by rw [← h8, f.symm_apply_apply])
    · rw [add_right_comm, hrel, he]; exact h4
    · have h8 : (f.symm a.1).out (q + h + s • V) V = a.1.out (q + s • V) V := by
        rw [add_right_comm, Contact.out, hrel, he, Contact.out]
      change EndsSingular (q + h + s • V) ((f.symm a.1).out (q + h + s • V) V) a.2 l'
      rw [h8, add_right_comm]
      exact h6

theorem retu_ends_scale {a : ℝ} (ha : 0 < a) (l : List (M.Contact × ℝ)) :
    ∀ (q V : Conf ι ν) (s : ℝ), EndsSingular q V s l →
      EndsSingular q (a • V) (a⁻¹ * s) (l.map fun p => (p.1, a⁻¹ * p.2)) := by
  have h0 : ∀ (s : ℝ) (V : Conf ι ν), (a⁻¹ * s) • a • V = s • V := fun s V => by
    rw [smul_smul, mul_right_comm, inv_mul_cancel₀ ha.ne', one_mul]
  have hfree : ∀ (q V : Conf ι ν) (s : ℝ), (∀ u ∈ Ioo 0 s, M.UStrict (q + u • V)) →
      ∀ u ∈ Ioo 0 (a⁻¹ * s), M.UStrict (q + u • a • V) := fun q V s h u hu => by
    rw [smul_smul]
    refine h _ ⟨mul_pos hu.1 ha, ?_⟩
    have h1 := mul_lt_mul_of_pos_right hu.2 ha
    rwa [mul_right_comm, inv_mul_cancel₀ ha.ne', one_mul] at h1
  induction l with
  | nil =>
    rintro q V s ⟨h1, h2, h3, h4⟩
    refine ⟨mul_pos (inv_pos.2 ha) h1, hfree q V s h2, ?_, ?_⟩
    · rw [h0]; exact h3
    · rintro ⟨c, h5, h6⟩
      rw [h0] at h5 h6
      refine h4 ⟨c, h5, ?_⟩
      rw [map_smul, real_inner_smul_right] at h6
      by_contra h7
      exact absurd h6 (not_lt.2 (mul_nonneg ha.le (not_lt.1 h7)))
  | cons b l ih =>
    rintro q V s ⟨h1, h2, h3, h4, h5⟩
    refine ⟨mul_pos (inv_pos.2 ha) h1, hfree q V s h2, ?_, ?_, ?_⟩
    · rw [h0]; exact h3
    · rw [h0, map_smul, real_inner_smul_right]
      exact mul_neg_of_pos_of_neg ha h4
    · have h6 := ih _ _ _ h5
      rw [← Tran.out_smul] at h6
      change EndsSingular (q + (a⁻¹ * s) • a • V) (b.1.out (q + (a⁻¹ * s) • a • V) (a • V))
        (a⁻¹ * b.2) (l.map fun p => (p.1, a⁻¹ * p.2))
      rw [h0]
      exact h6

/-- The set of the states that run into a singularity soon is invariant under the translations that
are divided out and under changes of the speed. -/
theorem retu_singularSoon_move {N : ℕ} {ℓ₀ ℓ₁ : ℝ} {x : M.LState}
    (hx : x ∈ M.singularSoon N ℓ₀ ℓ₁) {h : Conf ι ν} (hh : h ∈ M.utranslations) {a : ℝ}
    (ha : 0 < a) : ((x.1 + h, a • x.2) : M.LState) ∈ M.singularSoon N ℓ₀ ℓ₁ := by
  obtain ⟨⟨h1, h2⟩, s, l, h3, h4, h5, h6⟩ := hx
  obtain ⟨l', h7, h8⟩ := retu_ends_translate hh l _ _ _ h3
  have h9 : M.massNorm (a • x.2).1 = a * M.massNorm x.2.1 := Comp.comp_massNorm_smul ha _
  have h10 : l'.length = l.length := by simpa using congrArg List.length h8
  have h11 : totalTime s l' = totalTime s l := by rw [totalTime, h8, totalTime]
  have h12 : totalTime (a⁻¹ * s) (l'.map fun p => (p.1, a⁻¹ * p.2)) = a⁻¹ * totalTime s l' := by
    simp only [totalTime, List.map_map, Function.comp_def, List.sum_map_mul_left, mul_add]
  refine ⟨⟨Tran.ustrict_translation hh h1, smul_ne_zero ha.ne' h2⟩, a⁻¹ * s,
    l'.map fun p => (p.1, a⁻¹ * p.2), retu_ends_scale ha l' _ _ _ h7, ?_, ?_, ?_⟩
  · rw [List.length_map, h10]; exact h4
  · change ℓ₀ ≤ a⁻¹ * s * M.massNorm (a • x.2).1
    rw [h9]
    calc ℓ₀ ≤ s * M.massNorm x.2.1 := h5
      _ = _ := by field_simp
  · change totalTime _ _ * M.massNorm (a • x.2).1 ≤ ℓ₁
    rw [h9, h12, h11]
    calc _ = totalTime s l * M.massNorm x.2.1 := by field_simp
      _ ≤ ℓ₁ := h6

/-- The set of the interior states that are not locally ergodic is invariant, too. -/
theorem retu_not_ergodic_move (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) {x : M.LState}
    (hx : x ∈ M.interiorStates) (hl : ¬ LocallyErgodic T x) {h : Conf ι ν}
    (hh : h ∈ M.utranslations) {a : ℝ} (ha : 0 < a) :
    ((x.1 + h, a • x.2) : M.LState) ∈ M.interiorStates ∧
      ¬ LocallyErgodic T ((x.1 + h, a • x.2) : M.LState) := by
  refine ⟨⟨Tran.ustrict_translation hh hx.1, smul_ne_zero ha.ne' hx.2⟩, fun h1 => hl ?_⟩
  have h2 := (locallyErgodic_invariant hT hν hN h1).2.1 a⁻¹ (inv_pos.2 ha)
  have h3 := (locallyErgodic_invariant hT hν hN h2).2.2 (-h) (neg_mem hh)
  simpa [smul_smul, ha.ne'] using h3

/-! ### The states of one speed near the tube, in the phase space -/

/-- The states within the distance `d` of a state that runs into a singularity soon and of an interior
state that is not locally ergodic. -/
@[expose] def retuNear (T : ℝ → M.UPhase → M.UPhase) (N : ℕ) (ℓ₀ ℓ₁ d : ℝ) : Set M.LState :=
  {x | (∃ s ∈ M.singularSoon N ℓ₀ ℓ₁, dist x s < d) ∧
    ∃ f ∈ M.interiorStates, ¬ LocallyErgodic T f ∧ dist x f < d}

theorem retu_isOpen_near (T : ℝ → M.UPhase → M.UPhase) (N : ℕ) (ℓ₀ ℓ₁ d : ℝ) :
    IsOpen (retuNear T N ℓ₀ ℓ₁ d) := by
  have h : ∀ A : Set M.LState, IsOpen {x : M.LState | ∃ s ∈ A, dist x s < d} := fun A => by
    have h1 : {x : M.LState | ∃ s ∈ A, dist x s < d} = ⋃ s ∈ A, Metric.ball s d := by
      ext x; simp
    rw [h1]
    exact isOpen_biUnion fun s _ => Metric.isOpen_ball
  have h2 : retuNear T N ℓ₀ ℓ₁ d = {x : M.LState | ∃ s ∈ M.singularSoon N ℓ₀ ℓ₁, dist x s < d} ∩
      {x : M.LState | ∃ s ∈ {f ∈ M.interiorStates | ¬ LocallyErgodic T f}, dist x s < d} := by
    ext x
    constructor
    · rintro ⟨h3, f, hf, hl, hd⟩
      exact ⟨h3, f, ⟨hf, hl⟩, hd⟩
    · rintro ⟨h3, f, ⟨hf, hl⟩, hd⟩
      exact ⟨h3, f, hf, hl, hd⟩
  rw [h2]
  exact (h _).inter (h _)

/-- The phase points of the states of the speed `b` in an open set form a measurable set. -/
theorem retu_measurable_slice {O : Set M.LState} (hO : IsOpen O) {b : ℝ} (hb : 0 < b) :
    MeasurableSet (M.toPhase '' {x | M.massNorm x.2.1 = b ∧ x ∈ O}) := by
  set p : M.LState → M.UPhase := Prod.map M.uproj id with hp
  have hopen : IsOpenMap p :=
    (QuotientAddGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).isOpenMap
  have hO' : IsOpen {x : M.LState | ((x.1, b • x.2) : M.LState) ∈ O} :=
    hO.preimage (by fun_prop)
  have hcl : MeasurableSet {y : M.UPhase | M.massNorm y.2.1 = 1} := by
    have h1 : Continuous fun y : M.UPhase => M.massNorm y.2.1 :=
      (M.continuous_mInner_self.comp (continuous_subtypeVal.comp continuous_snd)).sqrt
    exact (isClosed_eq h1 continuous_const).measurableSet
  convert hcl.inter (hopen _ hO').measurableSet using 1
  ext y
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    have h3 : M.toUnitSpeed x.2 = b⁻¹ • x.2 := by rw [toUnitSpeed, h1]
    refine ⟨?_, (x.1, b⁻¹ • x.2), ?_, ?_⟩
    · change M.massNorm (M.toUnitSpeed x.2).1 = 1
      rw [h3]
      change M.massNorm (b⁻¹ • x.2.1) = 1
      rw [Comp.comp_massNorm_smul (inv_pos.2 hb), h1, inv_mul_cancel₀ hb.ne']
    · change ((x.1, b • b⁻¹ • x.2) : M.LState) ∈ O
      rw [smul_inv_smul₀ hb.ne']
      exact h2
    · exact Prod.ext rfl h3.symm
  · rintro ⟨h1, x, h2, rfl⟩
    have h1' : M.massNorm x.2.1 = 1 := h1
    refine ⟨(x.1, b • x.2), ⟨?_, h2⟩, ?_⟩
    · change M.massNorm (b • x.2.1) = b
      rw [Comp.comp_massNorm_smul hb, h1', mul_one]
    · refine Prod.ext rfl ?_
      change M.toUnitSpeed (b • x.2) = x.2
      rw [Comp.comp_toUnitSpeed_smul hb, toUnitSpeed, h1', inv_one, one_smul]

/-- The Liouville measure of the tube is small compared with the distance. -/
theorem retu_slice_small (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate)
    (hin : SemialgebraicGraphs) (hA : M.Ansatz) {T : ℝ → M.UPhase → M.UPhase}
    (hT : M.IsUBilliardFlow T) (hloc : LocalErgodicity T) (N : ℕ) {ℓ₀ ℓ₁ : ℝ} (hℓ : 0 < ℓ₀)
    {b : ℝ} (hb : 0 < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ d₀ > (0 : ℝ), ∀ d ∈ Ioo 0 d₀,
      M.uliouville (M.toPhase '' {x | M.massNorm x.2.1 = b ∧ x ∈ retuNear T N ℓ₀ ℓ₁ d}) ≤
        ENNReal.ofReal (ε * d) := by
  have hν1 : 1 ≤ ν := by omega
  obtain ⟨⟨D, -, hDb, hDi, c, -, hc, hD⟩, -⟩ := phase_compare (M := M) hν1 hN
  obtain ⟨B, hB⟩ := hDb.subset_closedBall 0
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : M.LState) B).exists_bound_of_continuousOn
    (Comp.comp_continuous_massNorm (M := M)).continuousOn
  set A : ℝ := max 1 (K / b) with hAdef
  have hA0 : 0 < A := one_pos.trans_le (le_max_left _ _)
  have hc' : 0 ≤ c.toReal := ENNReal.toReal_nonneg
  obtain ⟨ρ₀, hρ₀, hρ⟩ := singular_tube hν hN hM hin hA hT hloc N (ℓ₁ := ℓ₁) hℓ B
    (ε := ε / (A * (c.toReal + 1))) (by positivity)
  refine ⟨ρ₀ / A, by positivity, fun d hd => ?_⟩
  have hd0 : 0 < d := hd.1
  rw [hD _ (retu_measurable_slice (retu_isOpen_near T N ℓ₀ ℓ₁ d) hb)]
  have h1 := hρ (A * d) ⟨by positivity, by
    have := hd.2; rwa [lt_div_iff₀ hA0, mul_comm] at this⟩
  calc _ ≤ c * ENNReal.ofReal (ε / (A * (c.toReal + 1)) * (A * d)) := by
        refine mul_le_mul_right ((measure_mono ?_).trans h1) c
        rintro x ⟨hxD, z, ⟨hzb, ⟨s, hs, hzs⟩, f, hf, hfl, hzf⟩, hzx⟩
        have h2 : -z.1 + x.1 ∈ M.utranslations := QuotientAddGroup.eq.1 (congrArg Prod.fst hzx)
        have hV : 0 < M.massNorm x.2.1 :=
          Comp.comp_massNorm_pos fun h => (hDi hxD).2 (Subtype.ext h)
        have h3 : b⁻¹ • z.2 = (M.massNorm x.2.1)⁻¹ • x.2 := by
          have h4 : M.toUnitSpeed z.2 = M.toUnitSpeed x.2 := congrArg Prod.snd hzx
          rwa [toUnitSpeed, toUnitSpeed, hzb] at h4
        have ha : 0 < M.massNorm x.2.1 / b := div_pos hV hb
        have h4 : x.2 = (M.massNorm x.2.1 / b) • z.2 := by
          rw [div_eq_mul_inv, mul_smul, h3, smul_inv_smul₀ hV.ne']
        have h5 : M.massNorm x.2.1 / b ≤ A := by
          refine le_trans ?_ (le_max_right _ _)
          have := (le_abs_self _).trans (hK x (hB hxD))
          gcongr
        have key : ∀ y : M.LState, dist z y < d →
            dist x ((y.1 + (-z.1 + x.1), (M.massNorm x.2.1 / b) • y.2) : M.LState) ≤ A * d := by
          intro y hy
          rw [Prod.dist_eq] at hy
          obtain ⟨h6, h7⟩ := max_lt_iff.1 hy
          rw [Prod.dist_eq]
          refine max_le ?_ ?_
          · have h8 : x.1 - (y.1 + (-z.1 + x.1)) = z.1 - y.1 := by abel
            rw [dist_eq_norm, h8, ← dist_eq_norm]
            nlinarith [le_max_left 1 (K / b), dist_nonneg (x := z.1) (y := y.1)]
          · change dist x.2 ((M.massNorm x.2.1 / b) • y.2) ≤ A * d
            nth_rewrite 1 [h4]
            have h8 : dist ((M.massNorm x.2.1 / b) • z.2.1) ((M.massNorm x.2.1 / b) • y.2.1) =
                M.massNorm x.2.1 / b * dist z.2.1 y.2.1 := by
              rw [dist_smul₀, Real.norm_of_nonneg ha.le]
            exact h8.trans_le (mul_le_mul h5 h7.le dist_nonneg hA0.le)
        obtain ⟨h9, h10⟩ := retu_not_ergodic_move hν1 hN hT hf hfl h2 ha
        exact ⟨hB hxD, ⟨_, retu_singularSoon_move hs h2 ha, key s hzs⟩, _, h9, h10, key f hzf⟩
    _ = ENNReal.ofReal (c.toReal * (ε / (A * (c.toReal + 1)) * (A * d))) := by
        rw [ENNReal.ofReal_mul hc', ENNReal.ofReal_toReal hc]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : c.toReal * (ε / (A * (c.toReal + 1)) * (A * d)) =
            ε * d * (c.toReal / (c.toReal + 1)) := by field_simp
        rw [h2]
        exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))

/-! ### The flow at the sampling times -/

/-- For almost every phase point the flow is additive in the time. -/
theorem retu_flow_add {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (hν : 1 ≤ ν)
    (hN : 2 ≤ Fintype.card ι) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ y ∂M.uliouville, T t (T s y) = T (s + t) y := by
  have hg : ∀ᵐ y ∂M.uliouville, Tran.Good T y := hT.trajectory
  filter_upwards [hg, (flow_measurePreserving hν hN hT s).quasiMeasurePreserving.ae hg]
    with y h1 h2
  obtain ⟨-, q, v, hq, h3⟩ := h1
  obtain ⟨h0, q', v', hq', h4⟩ := h2
  have hR := fun t => (regularOn_iff _ _ _).1 hq t (mem_univ t)
  have hR' := fun t => (regularOn_iff _ _ _).1 hq' t (mem_univ t)
  have h5 : M.uproj (q' 0) = M.uproj (q s) := by rw [(h4 0).1, h0, (h3 s).1]
  have h6 : -q' 0 + q s ∈ M.utranslations := QuotientAddGroup.eq.1 h5
  obtain ⟨h7, h8⟩ := stab_regular_unique (T := t)
    (fun τ _ => Tran.regularAt_translation h6 (hR' τ))
    (fun τ _ => Tran.regularAt_affine (x := 1) (a := s) one_pos (hR _))
    (by simp) (by simp [(h4 0).2, h0, (h3 s).2]) t ⟨ht, le_rfl⟩
  have h9 : 1 * t + s = s + t := by ring
  rw [h9] at h7 h8
  refine Prod.ext ?_ (Subtype.ext ?_)
  · rw [← (h4 t).1, ← (h3 (s + t)).1, ← h7]
    exact (Comp.comp_uproj_add h6).symm
  · rw [← (h4 t).2, ← (h3 (s + t)).2, h8, one_smul]

theorem retu_iterate {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (hν : 1 ≤ ν)
    (hN : 2 ≤ Fintype.card ι) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ y ∂M.uliouville, ∀ i : ℕ, (T s)^[i] y = T (i * s) y := by
  have h1 : ∀ᵐ y ∂M.uliouville, ∀ i : ℕ, T s (T (i * s) y) = T (i * s + s) y :=
    ae_all_iff.2 fun i => retu_flow_add hT hν hN _ hs
  filter_upwards [hT.trajectory, h1] with y h0 h1 i
  induction i with
  | zero => simp [h0.1]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, h1 i]
    congr 1
    push_cast
    ring

/-- The speed is constant along a regular orbit. -/
theorem retu_speed {q v : ℝ → Conf ι ν} (hreg : ∀ t, M.RegularAt q v t) (h0 : M.UStrict (q 0))
    {t : ℝ} (ht : 0 ≤ t) : M.massNorm (v t) = M.massNorm (v 0) := by
  have hR : M.IsURegularTrajectoryOn (Ici 0) q v := (regularOn_iff _ _ _).2 fun t _ => hreg t
  obtain ⟨_, ε, hε, -, h1, -⟩ := hreg t
  obtain ⟨u, hu, hfree⟩ := stab_exists_free_between hR ht (lt_add_of_pos_right t hε)
  have hu0 : 0 < u := ht.trans_lt hu.1
  obtain ⟨s, l, -, hF, -, hE, -⟩ := exists_follows_of_regular hu0
    ((regularOn_iff _ _ _).2 fun t _ => hreg t) ((ustrict_iff _).1 h0).2 hfree
  have h2 := Tran.endState_massInner l _ _ _ hF
  rw [hE] at h2
  rw [← (h1 u ⟨hu.1.le, hu.2⟩).1]
  exact congrArg Real.sqrt h2

/-! ### Companions -/

theorem retu_wall_mono {φ : M.LState → ℝ} {x₁ : M.LState} {ρ ρ' η η' t₁ : ℝ}
    {q : ℝ → Conf ι ν} (hρ : ρ ≤ ρ') (hη : η ≤ η') (h : WallCompanion φ x₁ ρ η t₁ q) :
    WallCompanion φ x₁ ρ' η' t₁ q := by
  obtain ⟨x, hx, h0, q', v', h1, h2⟩ := h
  exact ⟨x, Metric.ball_subset_ball hρ hx, h0, q', v', h1, fun t ht => (h2 t ht).trans hη⟩

theorem retu_singular_mono {x₁ : M.LState} {ρ η η' t₀ : ℝ} {q : ℝ → Conf ι ν} (hη : η ≤ η')
    (h : SingularCompanion x₁ ρ η t₀ q) : SingularCompanion x₁ ρ η' t₀ q := by
  obtain ⟨p, hp, q', v', h1, h2, h3⟩ := h
  exact ⟨p, hp, q', v', h1, h2, fun t ht => (h3 t ht).trans hη⟩

theorem retu_end_mem (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    V ∈ M.velSpace → (endState q V s l).2 ∈ M.velSpace := by
  induction l with
  | nil => intro q V s hV; exact hV
  | cons a l ih => intro q V s hV; exact ih _ _ _ (out_mem a.1 (q + s • V) hV)

/-- An orbit that starts on the wall passes at its free times through interior states that are not
locally ergodic. -/
theorem retu_wall_state (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {T : ℝ → M.UPhase → M.UPhase}
    (hT : M.IsUBilliardFlow T) {W : Set M.LState} {φ : M.LState → ℝ}
    {n : M.LState → Conf ι ν × Conf ι ν} (hw : IsWall T W φ n) {x : M.LState} (hx : x ∈ W)
    (h0 : φ x = 0) {t₁ : ℝ} {q v : ℝ → Conf ι ν} (h : M.Through (Icc 0 t₁) q v x) {t : ℝ}
    (ht : t ∈ Icc 0 t₁) (hs : M.UStrict (q t)) :
    ∃ hV : v t ∈ M.velSpace, ((q t, ⟨v t, hV⟩) : M.LState) ∈ M.interiorStates ∧
      ¬ LocallyErgodic T ((q t, ⟨v t, hV⟩) : M.LState) := by
  have hl : ¬ LocallyErgodic T x := fun h1 => (IsWall.locallyErgodic_iff hw hx).1 h1 h0
  obtain ⟨hreg, hq, hv⟩ := h
  rcases ht.1.eq_or_lt with h1 | h1
  · subst h1
    have hV : v 0 ∈ M.velSpace := by rw [hv]; exact x.2.2
    have h2 : ((q 0, ⟨v 0, hV⟩) : M.LState) = x := Prod.ext hq (Subtype.ext hv)
    refine ⟨hV, ?_⟩
    rw [h2]
    exact ⟨hw.subset hx, hl⟩
  · obtain ⟨s, l, -, hF, -, hE, -⟩ := exists_follows_of_regular h1
      (fun u hu => hreg u ⟨hu.1, hu.2.trans ht.2⟩)
      (by rw [hq]; exact ((ustrict_iff _).1 (hw.subset hx).1).2) ((ustrict_iff _).1 hs).2
    rw [hq, hv] at hF hE
    have hV : v t ∈ M.velSpace := by
      have h2 := retu_end_mem l x.1 x.2.1 s x.2.2
      rwa [hE] at h2
    refine ⟨hV, ⟨hs, fun h2 => (hw.subset hx).2 (Subtype.ext ?_)⟩, fun h2 => hl ?_⟩
    · by_contra h3
      have h4 := Tran.endState_massInner l _ _ _ hF
      have h5 : v t = 0 := congrArg Subtype.val h2
      rw [hE] at h4
      change M.massInner (v t) (v t) = _ at h4
      rw [h5] at h4
      have h6 : M.massInner (0 : Conf ι ν) 0 = 0 := by simp [massInner]
      exact (mInner_self_pos h3).ne' (h4.symm.trans h6)
    · exact (locallyErgodic_transport hν hN hT (hw.subset hx) hF hE.symm).2 h2

/-- An orbit with a singular companion and a companion on the wall is in the tube during an interval of
fixed length. -/
theorem retu_near (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hcoll : M.CollisionBound N₀ ε₀) {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T)
    {W : Set M.LState} {φ : M.LState → ℝ} {n : M.LState → Conf ι ν × Conf ι ν}
    (hw : IsWall T W φ n) {x₁ : M.LState} {ρ s₀ b : ℝ} (hs₀ : 0 < s₀) (hb : 0 < b)
    (hρW : Metric.ball x₁ ρ ⊆ W)
    (hfree : ∀ x ∈ Metric.ball x₁ ρ, ∀ u ∈ Icc 0 s₀, M.UStrict (x.1 + u • x.2.1))
    (hspeed : ∀ x ∈ Metric.ball x₁ ρ, b / 2 ≤ M.massNorm x.2.1 ∧ M.massNorm x.2.1 ≤ 2 * b) :
    ∃ Δ > (0 : ℝ), ∃ ε₁ ∈ Ioo 0 s₀, ∃ N : ℕ, ∃ ℓ₀ > (0 : ℝ), ∃ ℓ₁ : ℝ, ∃ C > (0 : ℝ),
      ∀ y ∈ Metric.ball x₁ ρ, ∀ q v, M.Through univ q v y → ∀ η > (0 : ℝ), ∀ t₀ > s₀,
        SingularCompanion x₁ ρ η t₀ q → WallCompanion φ x₁ ρ η (t₀ - ε₁) q →
        ∃ a ≥ (0 : ℝ), a + Δ ≤ t₀ - ε₁ ∧ ∀ t ∈ Icc a (a + Δ), ∀ hV : v t ∈ M.velSpace,
          ((q t, ⟨v t, hV⟩) : M.LState) ∈ retuNear T N ℓ₀ ℓ₁ (C * η) := by
  obtain ⟨Δ, hΔ, ε₁, hε₁, N, ℓ₀, hℓ₀, ℓ₁, C, hC, h⟩ := common_free_interval hε₀ hcoll hs₀ hb
  obtain ⟨C₀, hC₀, hnorm⟩ := stab_norm_sq_le M
  have hK : 0 < √C₀ := Real.sqrt_pos.2 hC₀
  have hle : ∀ x : Conf ι ν, ‖x‖ ≤ √C₀ * M.massNorm x := fun x => by
    rw [massNorm, ← Real.sqrt_mul hC₀.le]
    exact Real.le_sqrt_of_sq_le (hnorm x)
  refine ⟨Δ, hΔ, ε₁, hε₁, N, ℓ₀, hℓ₀, ℓ₁, √C₀ * (1 + C), by positivity, ?_⟩
  rintro y hy q v hth η hη t₀ ht₀ ⟨p, hp, qp, vp, hthp, hnp, hdp⟩ ⟨x, hx, hφx, qx, vx, hthx, hdx⟩
  obtain ⟨a, ha, haΔ, h1⟩ := h p x y qp vp qx vx q v t₀ η
    (by
      rintro z (rfl | rfl | rfl)
      · exact ⟨(hspeed _ hp).1, (hspeed _ hp).2, hfree _ hp⟩
      · exact ⟨(hspeed _ hx).1, (hspeed _ hx).2, hfree _ hx⟩
      · exact ⟨(hspeed _ hy).1, (hspeed _ hy).2, hfree _ hy⟩)
    ht₀ hthp hnp hthx ⟨fun u _ => hth.1 u trivial, hth.2⟩
    (fun t ht => ⟨hdp t ⟨ht.1, by linarith [ht.2, hε₁.1]⟩, hdx t ht⟩)
  refine ⟨a, ha, haΔ, fun t ht hV => ?_⟩
  obtain ⟨⟨hVp, hs⟩, hv1, hv2, hstr⟩ := h1 t ht
  have ht' : t ∈ Icc 0 (t₀ - ε₁) := ⟨ha.trans ht.1, ht.2.trans haΔ⟩
  have hd : ∀ (q₁ v₁ : Conf ι ν) (hV₁ : v₁ ∈ M.velSpace), M.massNorm (q₁ - q t) ≤ η →
      M.massNorm (v₁ - v t) ≤ C * η →
      dist ((q t, ⟨v t, hV⟩) : M.LState) (q₁, ⟨v₁, hV₁⟩) < √C₀ * (1 + C) * η := by
    intro q₁ v₁ hV₁ h2 h3
    have h4 := hle (q₁ - q t)
    have h5 := hle (v₁ - v t)
    have h6 := mul_le_mul_of_nonneg_left h2 hK.le
    have h7 := mul_le_mul_of_nonneg_left h3 hK.le
    have h8 : 0 < √C₀ * η := by positivity
    have h9 : 0 < √C₀ * (C * η) := by positivity
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [dist_comm, dist_eq_norm]
      linarith
    · change dist (v t) v₁ < _
      rw [dist_comm, dist_eq_norm]
      linarith
  obtain ⟨hVx, hfi, hfl⟩ := retu_wall_state hν hN hT hw (hρW hx) hφx hthx ht' hstr
  exact ⟨⟨_, hs, hd _ _ hVp (hdp t ⟨ht'.1, by linarith [ht'.2, hε₁.1]⟩) hv1⟩, _, hfi, hfl,
    hd _ _ hVx (hdx t ht') hv2⟩

/-- A small ball around a point of the wall. -/
theorem retu_ball {T : ℝ → M.UPhase → M.UPhase} {W : Set M.LState} {φ : M.LState → ℝ}
    {n : M.LState → Conf ι ν × Conf ι ν} (hw : IsWall T W φ n) {x₁ : M.LState} (hx : x₁ ∈ W)
    {P : M.LState → Prop} (hP : ∀ᶠ x in 𝓝 x₁, P x) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > (0 : ℝ), ∃ s₀ > (0 : ℝ), ρ ≤ ε ∧ Metric.ball x₁ ρ ⊆ W ∧
      (∀ x ∈ Metric.ball x₁ ρ, ∀ u ∈ Icc 0 s₀, M.UStrict (x.1 + u • x.2.1)) ∧
      (∀ x ∈ Metric.ball x₁ ρ, M.massNorm x₁.2.1 / 2 ≤ M.massNorm x.2.1 ∧
        M.massNorm x.2.1 ≤ 2 * M.massNorm x₁.2.1) ∧ ∀ x ∈ Metric.ball x₁ ρ, P x := by
  have hb : 0 < M.massNorm x₁.2.1 :=
    Comp.comp_massNorm_pos fun h => (hw.subset hx).2 (Subtype.ext h)
  have hc := (Comp.comp_continuous_massNorm (M := M)).continuousAt (x := x₁)
  have h1 : ∀ᶠ x : M.LState in 𝓝 x₁, x ∈ W ∧ P x ∧
      M.massNorm x.2.1 ∈ Ioo (M.massNorm x₁.2.1 / 2) (2 * M.massNorm x₁.2.1) :=
    (hw.isOpen.eventually_mem hx).and (hP.and (hc.eventually (Ioo_mem_nhds (by linarith) (by linarith))))
  obtain ⟨ρ₁, hρ₁, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have hcont : Continuous fun z : M.LState × ℝ => z.1.1 + z.2 • z.1.2.1 := by fun_prop
  have h3 : ∀ᶠ z : M.LState × ℝ in 𝓝 (x₁, 0), M.UStrict (z.1.1 + z.2 • z.1.2.1) :=
    hcont.continuousAt.eventually (Comp.comp_isOpen_strict.mem_nhds
      (by simpa using (hw.subset hx).1))
  obtain ⟨σ, hσ, h4⟩ := Metric.eventually_nhds_iff_ball.1 h3
  refine ⟨min ε (min ρ₁ σ), by positivity, σ / 2, by positivity, min_le_left _ _,
    fun x hx => ?_, fun x hx u hu => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact (h2 x (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx)).1
  · refine h4 (x, u) ?_
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt (hx.trans_le ((min_le_right _ _).trans (min_le_right _ _))) ?_
    change dist u 0 < σ
    rw [Real.dist_0_eq_abs, abs_of_nonneg hu.1]
    linarith [hu.2]
  · have h5 := (h2 x (Metric.ball_subset_ball
      ((min_le_right _ _).trans (min_le_left _ _)) hx)).2.2
    exact ⟨h5.1.le, h5.2.le⟩
  · exact (h2 x (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx)).2.1

theorem retu_isFinite (M : Model ι ν) : IsFiniteMeasure M.uliouville := by
  constructor
  rw [uliouville, smul_apply, smul_eq_mul]
  exact (ENNReal.inv_mul_le_one _).trans_lt ENNReal.one_lt_top

theorem retu_massNorm_eq {x y : Conf ι ν} (h : M.kinetic x = M.kinetic y) :
    M.massNorm x = M.massNorm y := by
  refine congrArg Real.sqrt ?_
  unfold kinetic at h
  linarith

/-! ### The return -/

/-- A return with a companion on the wall: near every point of a wall with a positive rate there are
arbitrarily thin layers and an orbit that comes back to its layer after an arbitrarily long time
and has a companion on the wall up to the time of the return. -/
theorem exists_return_with_companion (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate)
    (hin : SemialgebraicGraphs) (hA : M.Ansatz) {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hcoll : M.CollisionBound N₀ ε₀) {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T)
    (hloc : LocalErgodicity T) {W : Set M.LState} {φ : M.LState → ℝ}
    {n : M.LState → Conf ι ν × Conf ι ν} (hw : IsWall T W φ n) {x₁ : M.LState} (hx : x₁ ∈ W)
    (h0 : φ x₁ = 0) {r : ℝ} (hr : 0 < r) (hrate : ∀ᶠ x in 𝓝 x₁, 0 < φ x → HasRate φ r x)
    (R₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Ioo 0 ε, ∃ y ∈ Metric.ball x₁ ε, δ / 2 < φ y ∧ φ y < δ ∧ ∃ q v, M.Through univ q v y ∧
      ∃ R > R₀, ∃ h ∈ M.utranslations, ∃ y' ∈ Metric.ball x₁ ε, y'.1 = q R + h ∧ y'.2.1 = v R ∧
        δ / 2 < φ y' ∧ φ y' < δ ∧ WallCompanion φ x₁ ε (2 * δ / r) R q := by
  by_contra hcon
  have hν1 : 1 ≤ ν := by omega
  have := retu_isFinite M
  have hb : 0 < M.massNorm x₁.2.1 :=
    Comp.comp_massNorm_pos fun h => (hw.subset hx).2 (Subtype.ext h)
  obtain ⟨ρ, hρ, s₀, hs₀, hρε, hρW, hfree, hspeed, hrate'⟩ := retu_ball hw hx hrate hε
  have hφ : ContDiffOn ℝ 1 φ (Metric.ball x₁ ρ) :=
    (hw.smooth.of_le (by exact_mod_cast le_top)).mono hρW
  obtain ⟨κ, hκ, hcomp⟩ := singular_and_wall hρ hr hs₀ hφ hfree hrate'
  obtain ⟨Δ, hΔ, ε₁, hε₁, N, ℓ₀, hℓ₀, ℓ₁, C, hC, hnear⟩ :=
    retu_near hν1 hN hε₀ hcoll hT hw hs₀ hb hρW hfree hspeed
  set b := M.massNorm x₁.2.1 with hbdef
  obtain ⟨c, hc, δ₀, hδ₀, hlayer⟩ := layer_lower hν1 hN hw hx h0 (lt_min hκ hρ)
    ((Metric.ball_subset_ball (min_le_right κ ρ)).trans hρW)
  obtain ⟨m, hm⟩ := exists_nat_gt (max (R₀ / Δ) 0)
  have hm0' : (0 : ℝ) < m := (le_max_right _ _).trans_lt hm
  have hm0 : 0 < m := by exact_mod_cast hm0'
  have hmR : R₀ < m * Δ := (div_lt_iff₀ hΔ).1 ((le_max_left _ _).trans_lt hm)
  obtain ⟨d₀, hd₀, hsmall⟩ := retu_slice_small hν hN hM hin hA hT hloc N (ℓ₁ := ℓ₁) hℓ₀ hb
    (ε := c * r / (4 * m * C)) (by positivity)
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
  obtain ⟨hU, hUc⟩ := hlayer δ ⟨hδ, hδδ⟩
  set U := M.toPhase '' {x ∈ Metric.ball x₁ (min κ ρ) |
    M.kinetic x.2.1 = M.kinetic x₁.2.1 ∧ δ / 2 < φ x ∧ φ x < δ} with hUdef
  have hη : 0 < 2 * δ / r := by positivity
  set V := M.toPhase '' {x | M.massNorm x.2.1 = b ∧ x ∈ retuNear T N ℓ₀ ℓ₁ (C * (2 * δ / r))}
    with hVdef
  have hV : MeasurableSet V := retu_measurable_slice (retu_isOpen_near _ _ _ _ _) hb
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
      ae_all_iff.2 fun i => ae_all_iff.2 fun k => retu_flow_add hT hν1 hN _ (by positivity)
    have hgood : ∀ᵐ y ∂M.uliouville, Tran.Good T y := hT.trajectory
    filter_upwards [hgood, retu_iterate hT hν1 hN (s := b * (m * Δ)) (by positivity), hadd]
      with y hg hit hadd
    rintro ⟨y, ⟨hy, hkin, hφ1, hφ2⟩, rfl⟩ j hj ⟨y', ⟨hy', hkin', hφ1', hφ2'⟩, hjy⟩ -
    have hyρ := Metric.ball_subset_ball (min_le_right κ ρ) hy
    have hyκ := Metric.ball_subset_ball (min_le_left κ ρ) hy
    have hyρ' := Metric.ball_subset_ball (min_le_right κ ρ) hy'
    have hyi := hw.subset (hρW hyρ)
    have hyb : M.massNorm y.2.1 = b := retu_massNorm_eq hkin
    have hyb' : M.massNorm y'.2.1 = b := retu_massNorm_eq hkin'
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
        retu_wall_mono hρε hηle h2⟩).elim
    obtain ⟨t₀, ht₀, hsc, hwc⟩ := h2 ε₁ hε₁
    obtain ⟨a, ha, haΔ, hin⟩ := hnear y hyρ q v hth _ hη t₀ ht₀.1
      (retu_singular_mono hηle hsc) (retu_wall_mono le_rfl hηle hwc)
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
      rw [retu_speed hreg (by rw [hq0]; exact hyi.1) (by positivity), hv0, hyb]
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

end Retu

alias singular_tube := Retu.singular_tube
alias exists_return_with_companion := Retu.exists_return_with_companion

end Model

end HardBallsBox
