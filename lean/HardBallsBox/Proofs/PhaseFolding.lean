-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.System
public import HardBallsBox.Proofs.Folding
public import HardBallsBox.Proofs.Liouville

/-!
# Folding of the phase space

Folding the positions and giving the velocities the signs of the sheet is a measurable map from the
unfolded phase space to the physical one, it carries one normalized Liouville measure to the other
one, and almost every state has `2^{N k}` preimages.

The unfolded reduced torus is the quotient of the group of reduced configurations by the countable
group of the shifts of the box coordinates by the periods `2 a_s`. A fundamental domain of these
shifts consists of the classes with all box coordinates in `[-a_s, a_s)`. By uniqueness of Haar
measure, the Haar measure of the unfolded torus is a multiple of the image of the Haar measure on
the fundamental domain. Up to a null set the fundamental domain is the disjoint union of the images
of the open cell under the `2^{N k}` choices of signs. Each choice of signs is an involutive
automorphism and preserves the Haar measure, and folding inverts it on the cell. The same argument
shows that the signs preserve the measure on the velocity sphere.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal Pointwise

/-! ### Involutive automorphisms -/

/-- A continuous involutive automorphism preserves the Haar measure. -/
theorem measurePreserving_of_involutive_hom {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]
    [SecondCountableTopology G] (μ : Measure G) [μ.IsAddHaarMeasure] (f : G →+ G)
    (hf : Continuous f) (hff : ∀ x, f (f x) = x) : MeasurePreserving f μ μ := by
  let e : G ≃+ G := { f with invFun := f, left_inv := hff, right_inv := hff }
  have h0 : (μ.map f).IsAddHaarMeasure := e.isAddHaarMeasure_map μ hf hf
  have h1 := Measure.isAddLeftInvariant_eq_smul (μ.map f) μ
  set c := Measure.addHaarScalarFactor (μ.map f) μ
  have h2 : μ = c • c • μ := by
    have h3 : (μ.map f).map f = μ := by
      rw [Measure.map_map hf.measurable hf.measurable]
      have : (f ∘ f : G → G) = id := funext hff
      rw [this, Measure.map_id]
    calc μ = (μ.map f).map f := h3.symm
      _ = (c • μ).map f := by rw [← h1]
      _ = c • μ.map f := Measure.map_smul _ hf.aemeasurable
      _ = c • c • μ := by rw [← h1]
  obtain ⟨K⟩ : Nonempty (TopologicalSpace.PositiveCompacts G) := inferInstance
  have hK0 : μ K ≠ 0 := (Measure.measure_pos_of_nonempty_interior _ K.interior_nonempty).ne'
  have hK1 : μ K ≠ ⊤ := K.isCompact.measure_lt_top.ne
  have h4 : μ K = ((c * c : NNReal) : ℝ≥0∞) * μ K := by
    calc μ K = (c • c • μ) K := by rw [← h2]
      _ = ((c * c : NNReal) : ℝ≥0∞) * μ K := by
        rw [smul_smul]; rfl
  have h5 : ((c * c : NNReal) : ℝ≥0∞) = 1 := by
    have h6 : ((c * c : NNReal) : ℝ≥0∞) * μ K = 1 * μ K := by rw [← h4, one_mul]
    exact (ENNReal.mul_left_inj hK0 hK1).1 h6
  have h7 : c = 1 := by
    have h8 : c * c = 1 := by exact_mod_cast h5
    exact (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).1 (by rw [sq, h8])
  refine ⟨hf.measurable, ?_⟩
  rw [h1, h7, one_smul]

/-! ### The sign of the sheet -/

theorem foldSign_period (a x : ℝ) (ha : 0 < a) (n : ℤ) :
    Even ⌊(x + 2 * n * a) / a⌋ ↔ Even ⌊x / a⌋ := by
  have h : (x + 2 * n * a) / a = x / a + ((2 * n : ℤ) : ℝ) := by
    push_cast; field_simp
  rw [h, Int.floor_add_intCast, Int.even_add]
  simp

/-- Every number is its folded value times the sign of its sheet, up to a period. -/
theorem exists_eq_sheet_sign {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∃ n : ℤ, x = (if Even ⌊x / a⌋ then 1 else -1) * fold a x + 2 * n * a := by
  have h1 : (⌊x / a⌋ : ℝ) * a ≤ x := (le_div_iff₀ ha).1 (Int.floor_le _)
  have h2 : x < (⌊x / a⌋ + 1 : ℝ) * a := (div_lt_iff₀ ha).1 (Int.lt_floor_add_one _)
  rcases Int.even_or_odd ⌊x / a⌋ with h | h
  · obtain ⟨k, hk⟩ := id h
    rw [ite_eq_left h]
    rw [hk] at h1 h2
    push_cast at h1 h2
    have h3 : fold a x = x - 2 * k * a := by
      have h4 := fold_units a x 1 (-k)
      rw [← h4, fold_of_mem]
      · push_cast; ring
      · push_cast; linarith
      · push_cast; linarith
    exact ⟨k, by rw [h3]; ring⟩
  · obtain ⟨k, hk⟩ := id h
    rw [ite_eq_right (Int.not_even_iff_odd.2 h)]
    rw [hk] at h1 h2
    push_cast at h1 h2
    have h3 : fold a x = 2 * (k + 1) * a - x := by
      have h4 := fold_units a x (-1) (k + 1)
      rw [← h4, fold_of_mem]
      · push_cast; ring
      · push_cast; linarith
      · push_cast; linarith
    exact ⟨k + 1, by rw [h3]; push_cast; ring⟩

theorem even_floor_of_mem_sheet {a x : ℝ} (h0 : 0 < x) (h1 : x < a) : Even ⌊x / a⌋ := by
  have ha : 0 < a := h0.trans h1
  have : ⌊x / a⌋ = 0 := Int.floor_eq_iff.2
    ⟨by simp; positivity, by simpa using (div_lt_one ha).2 h1⟩
  simp [this]

theorem not_even_floor_neg_sheet {a x : ℝ} (h0 : 0 < x) (h1 : x < a) : ¬ Even ⌊-x / a⌋ := by
  have ha : 0 < a := h0.trans h1
  have h2 : x / a < 1 := (div_lt_one ha).2 h1
  have h3 : 0 < x / a := by positivity
  have : ⌊-x / a⌋ = -1 :=
    Int.floor_eq_iff.2 ⟨by rw [neg_div]; push_cast; linarith, by rw [neg_div]; push_cast; linarith⟩
  simp [this]

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν)

/-! ### FoldSigns of the box coordinates -/

/-- A sign for every ball and every axis with walls. -/
abbrev FoldSigns : Type _ := ι × M.box → ℤˣ

variable {M} in
/-- The sign of a coordinate, `1` on the periodic axes. -/
noncomputable def FoldSigns.val (σ : M.FoldSigns) (i : ι) (s : Fin ν) : ℝ :=
  if h : s ∈ M.box then ((σ (i, ⟨s, h⟩) : ℤ) : ℝ) else 1

variable {M} in
/-- The reflections of the box coordinates. -/
noncomputable def FoldSigns.flip (σ : M.FoldSigns) : Conf ι ν →ₗ[ℝ] Conf ι ν where
  toFun q := fun i => WithLp.toLp 2 fun s => σ.val i s * q i s
  map_add' p q := by funext i; ext s; simp [mul_add]
  map_smul' c q := by funext i; ext s; simp; ring

/-- The signs of the sheet of a lifted configuration. -/
noncomputable def liftSigns (q : Conf ι ν) : M.FoldSigns := fun x =>
  if Even ⌊q x.1 x.2 / M.width x.2⌋ then 1 else -1

section Signs

variable {M} (σ : M.FoldSigns)

theorem FoldSigns.flip_apply (q : Conf ι ν) (i : ι) (s : Fin ν) :
    σ.flip q i s = σ.val i s * q i s := rfl

theorem FoldSigns.val_mul_self (i : ι) (s : Fin ν) : σ.val i s * σ.val i s = 1 := by
  unfold FoldSigns.val
  split_ifs with h
  · exact units_mul_self _
  · simp

theorem FoldSigns.val_box (i : ι) (s : M.box) : σ.val i s = ((σ (i, s) : ℤ) : ℝ) := by
  simp [FoldSigns.val]

theorem FoldSigns.val_periodic (i : ι) {s : Fin ν} (hs : s ∉ M.box) : σ.val i s = 1 := by
  simp [FoldSigns.val, hs]

theorem FoldSigns.flip_flip (q : Conf ι ν) : σ.flip (σ.flip q) = q := by
  funext i; ext s
  rw [FoldSigns.flip_apply, FoldSigns.flip_apply, ← mul_assoc, σ.val_mul_self, one_mul]

theorem FoldSigns.continuous_flip : Continuous σ.flip := σ.flip.continuous_of_finiteDimensional

theorem FoldSigns.flip_translations {h : Conf ι ν} (hh : h ∈ M.translations) :
    σ.flip h ∈ M.translations := by
  refine ⟨fun s hs i => ?_, fun s hs => ?_⟩
  · rw [FoldSigns.flip_apply, hh.1 s hs i, mul_zero]
  · obtain ⟨c, hc⟩ := hh.2 s hs
    refine ⟨c, fun i => ?_⟩
    rw [FoldSigns.flip_apply, σ.val_periodic i hs, one_mul]
    exact hc i

theorem FoldSigns.flip_velSpace {w : Conf ι ν} (hw : w ∈ M.velSpace) : σ.flip w ∈ M.velSpace := by
  intro s hs
  simp only [FoldSigns.flip_apply, σ.val_periodic _ hs, one_mul]
  exact hw s hs

theorem FoldSigns.massInner_flip (u w : Conf ι ν) :
    M.massInner (σ.flip u) (σ.flip w) = M.massInner u w := by
  unfold massInner
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.inner_apply, PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [FoldSigns.flip_apply, FoldSigns.flip_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  linear_combination (w i s * u i s) * σ.val_mul_self i s

theorem FoldSigns.kinetic_flip (u : Conf ι ν) : M.kinetic (σ.flip u) = M.kinetic u := by
  unfold kinetic; rw [σ.massInner_flip]

theorem FoldSigns.foldConf_flip (q : Conf ι ν) : M.foldConf (σ.flip q) = M.foldConf q := by
  funext i; ext s
  by_cases hs : s ∈ M.box
  · rw [foldConf_box _ _ _ hs, foldConf_box _ _ _ hs, FoldSigns.flip_apply]
    have := fold_units (M.width s) (q i s) (σ (i, ⟨s, hs⟩)) 0
    rw [show σ.val i s = _ from σ.val_box i ⟨s, hs⟩]
    simpa using this
  · rw [foldConf_periodic _ _ _ hs, foldConf_periodic _ _ _ hs, FoldSigns.flip_apply,
      σ.val_periodic i hs, one_mul]

/-- The reflections of the box coordinates on the velocities of zero total momentum. -/
noncomputable def FoldSigns.flipVel : M.velSpace →ₗ[ℝ] M.velSpace :=
  σ.flip.restrict fun _ hw => σ.flip_velSpace hw

theorem FoldSigns.flipVel_coe (w : M.velSpace) : (σ.flipVel w).1 = σ.flip w.1 := rfl

theorem FoldSigns.flipVel_flipVel (w : M.velSpace) : σ.flipVel (σ.flipVel w) = w :=
  Subtype.ext (σ.flip_flip w.1)

/-- The reflections of the box coordinates on the reduced configurations. -/
noncomputable def FoldSigns.flipRed : M.Reduced →+ M.Reduced :=
  QuotientAddGroup.map _ _ σ.flip.toAddMonoidHom fun _ hh => σ.flip_translations hh

theorem FoldSigns.flipRed_proj (q : Conf ι ν) : σ.flipRed (M.proj q) = M.proj (σ.flip q) := rfl

theorem FoldSigns.flipRed_flipRed (x : M.Reduced) : σ.flipRed (σ.flipRed x) = x := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  change M.proj (σ.flip (σ.flip q)) = M.proj q
  rw [σ.flip_flip]

theorem FoldSigns.continuous_flipRed : Continuous σ.flipRed :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2
    (QuotientAddGroup.continuous_mk.comp σ.continuous_flip)

theorem FoldSigns.measurePreserving_flipRed :
    MeasurePreserving σ.flipRed (Measure.addHaar : Measure M.Reduced) Measure.addHaar :=
  measurePreserving_of_involutive_hom _ _ σ.continuous_flipRed σ.flipRed_flipRed

/-- The signs preserve the measure on the velocity sphere. -/
theorem FoldSigns.measurePreserving_flipVel :
    MeasurePreserving σ.flipVel M.sphereMeasure M.sphereMeasure := by
  have hc : Continuous σ.flipVel := σ.flipVel.continuous_of_finiteDimensional
  have h1 : MeasurePreserving σ.flipVel (Measure.addHaar : Measure M.velSpace) Measure.addHaar :=
    measurePreserving_of_involutive_hom _ σ.flipVel.toAddMonoidHom hc σ.flipVel_flipVel
  have h2 := h1.restrict_preimage M.measurableSet_shell
  have h3 : σ.flipVel ⁻¹' {v : M.velSpace | 0 < M.kinetic v.1 ∧ M.kinetic v.1 ≤ 1 / 2} =
      {v : M.velSpace | 0 < M.kinetic v.1 ∧ M.kinetic v.1 ≤ 1 / 2} := by
    ext v
    simp only [mem_preimage, mem_ofPred_eq, σ.flipVel_coe, σ.kinetic_flip]
  rw [h3] at h2
  refine ⟨hc.measurable, ?_⟩
  have h4 : (σ.flipVel ∘ M.toUnitSpeed : M.velSpace → M.velSpace) =
      M.toUnitSpeed ∘ σ.flipVel := by
    funext v
    change σ.flipVel ((M.massNorm v.1)⁻¹ • v) = (M.massNorm (σ.flip v.1))⁻¹ • σ.flipVel v
    rw [map_smul, massNorm, massNorm, σ.massInner_flip]
  unfold sphereMeasure
  rw [Measure.map_map hc.measurable M.measurable_toUnitSpeed, h4,
    ← Measure.map_map M.measurable_toUnitSpeed hc.measurable, h2.map_eq]

end Signs

/-! ### Box coordinates of reduced configurations -/

/-- A box coordinate of a reduced configuration. -/
noncomputable def redBoxCoord (i : ι) (s : M.box) : M.Reduced →+ ℝ :=
  QuotientAddGroup.lift M.translations
    { toFun := fun q : Conf ι ν => q i s, map_zero' := rfl, map_add' := fun _ _ => rfl }
    fun _ hh => hh.1 s s.2 i

theorem redBoxCoord_proj (i : ι) (s : M.box) (q : Conf ι ν) :
    M.redBoxCoord i s (M.proj q) = q i s := rfl

theorem continuous_redBoxCoord (i : ι) (s : M.box) : Continuous (M.redBoxCoord i s) :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 (continuous_ball_coord i (s : Fin ν))

theorem redBoxCoord_flipRed (σ : M.FoldSigns) (i : ι) (s : M.box) (x : M.Reduced) :
    M.redBoxCoord i s (σ.flipRed x) = ((σ (i, s) : ℤ) : ℝ) * M.redBoxCoord i s x := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  change σ.flip q i s = _ * q i s
  rw [σ.flip_apply, σ.val_box]

/-- The hyperplanes of constant box coordinate are null sets. -/
theorem measure_redBoxCoord_eq (i : ι) (s : M.box) (t : ℝ) :
    (Measure.addHaar : Measure M.Reduced) {x | M.redBoxCoord i s x = t} = 0 := by
  by_contra h
  have h1 := Measure.countable_meas_level_set_pos (μ := (Measure.addHaar : Measure M.Reduced))
    (M.continuous_redBoxCoord i s).measurable
  have h2 : {t' : ℝ | 0 < (Measure.addHaar : Measure M.Reduced) {x | M.redBoxCoord i s x = t'}} =
      univ := by
    refine eq_univ_of_forall fun t' => ?_
    let g : M.Reduced := M.proj fun _ => WithLp.toLp 2 fun _ => t - t'
    have hg : M.redBoxCoord i s g = t - t' := rfl
    have h3 : (fun x => g + x) ⁻¹' {x | M.redBoxCoord i s x = t} =
        {x | M.redBoxCoord i s x = t'} := by
      ext x
      simp only [mem_preimage, mem_ofPred_eq, map_add, hg]
      constructor <;> intro h <;> linarith
    rw [mem_ofPred_eq, ← h3, measure_preimage_add]
    exact pos_iff_ne_zero.2 h
  rw [h2] at h1
  exact not_countable (countable_univ_iff.1 h1)

/-- The classes with all box coordinates strictly between the walls. -/
def foldCell : Set M.Reduced :=
  {x | ∀ i (s : M.box), 0 < M.redBoxCoord i s x ∧ M.redBoxCoord i s x < M.width s}

/-- The classes with all box coordinates in `[-a_s, a_s)`. -/
def unfoldedCell : Set M.Reduced :=
  {x | ∀ i (s : M.box), M.redBoxCoord i s x ∈ Ico (-M.width s) (M.width s)}

theorem isOpen_foldCell : IsOpen M.foldCell := by
  simp only [foldCell, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun s =>
    (isOpen_lt continuous_const (M.continuous_redBoxCoord i s)).inter
      (isOpen_lt (M.continuous_redBoxCoord i s) continuous_const)

theorem measurableSet_unfoldedCell : MeasurableSet M.unfoldedCell := by
  simp only [unfoldedCell, ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun s =>
    (M.continuous_redBoxCoord i s).measurable measurableSet_Ico

theorem foldCell_nonempty : M.foldCell.Nonempty := by
  refine ⟨M.proj fun _ => WithLp.toLp 2 fun s => M.width s / 2, fun i s => ?_⟩
  have h := M.width_pos s.2
  rw [redBoxCoord_proj]
  change 0 < M.width s / 2 ∧ M.width s / 2 < M.width s
  constructor <;> linarith

theorem foldCell_subset_unfoldedCell : M.foldCell ⊆ M.unfoldedCell := by
  intro x hx i s
  have h := M.width_pos s.2
  exact ⟨by linarith [(hx i s).1], (hx i s).2⟩

theorem measure_unfoldedCell_ne_zero : (Measure.addHaar : Measure M.Reduced) M.unfoldedCell ≠ 0 :=
  ((M.isOpen_foldCell.measure_pos _ M.foldCell_nonempty).trans_le
    (measure_mono M.foldCell_subset_unfoldedCell)).ne'

theorem measure_unfoldedCell_lt_top : (Measure.addHaar : Measure M.Reduced) M.unfoldedCell < ⊤ := by
  have hB : IsCompact (Set.pi univ fun _ : ι => Set.pi univ fun s => Icc (-M.len s) (M.len s)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hc : Continuous fun x : ι → Fin ν → ℝ =>
      M.proj (fun i => WithLp.toLp 2 (x i) : Conf ι ν) :=
    QuotientAddGroup.continuous_mk.comp (by fun_prop)
  refine (measure_mono ?_).trans_lt (hB.image hc).measure_lt_top
  intro x hx
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨fun i s => if s ∈ M.box then q i s else q i s - ⌊q i s / M.len s⌋ * M.len s,
    fun i _ s _ => ?_, QuotientAddGroup.eq.2 ⟨fun s hs i => ?_, fun s hs => ⟨0, fun i =>
      ⟨⌊q i s / M.len s⌋, ?_⟩⟩⟩⟩
  · have h3 := M.len_pos s
    by_cases hs : s ∈ M.box
    · have h1 := hx i ⟨s, hs⟩
      have h2 : M.width s ≤ M.len s := by
        have := M.radius_pos
        unfold width; linarith
      have h4 : M.redBoxCoord i ⟨s, hs⟩ (M.proj q) = q i s := rfl
      simp only [hs, ite_true]
      have h5 : -M.width s ≤ q i s := h1.1
      have h6 : q i s < M.width s := h1.2
      exact ⟨by linarith, by linarith⟩
    · simp only [hs, ite_false]
      have h1 := Int.sub_floor_div_mul_nonneg (q i s) h3
      exact ⟨by linarith, (Int.sub_floor_div_mul_lt _ h3).le⟩
  · simp [hs]
  · simp [hs]

/-! ### The unfolded torus as a quotient of the reduced configurations -/

theorem translations_le_utranslations : M.translations ≤ M.utranslations := fun h hh =>
  ⟨fun s hs i => ⟨0, by simp [hh.1 s hs i]⟩, hh.2⟩

/-- The projection of the reduced configurations to the unfolded reduced torus. -/
noncomputable def redToUnfolded : M.Reduced →+ M.UReduced :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id _) M.translations_le_utranslations

theorem redToUnfolded_proj (q : Conf ι ν) : M.redToUnfolded (M.proj q) = M.uproj q := rfl

theorem continuous_redToUnfolded : Continuous M.redToUnfolded :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 QuotientAddGroup.continuous_mk

theorem redToUnfolded_surjective : Function.Surjective M.redToUnfolded := by
  intro x
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨M.proj q, rfl⟩

/-- The shifts of the box coordinates by multiples of the periods. -/
noncomputable def periodShift : (ι × M.box → ℤ) →+ M.Reduced :=
  (QuotientAddGroup.mk' M.translations).comp
    { toFun := fun n i => WithLp.toLp 2 fun s =>
        if h : s ∈ M.box then n (i, ⟨s, h⟩) * (2 * M.width s) else 0
      map_zero' := by funext i; ext s; simp
      map_add' := fun m n => by
        funext i; ext s
        by_cases h : s ∈ M.box <;> simp [h, add_mul] }

theorem redBoxCoord_periodShift (n : ι × M.box → ℤ) (i : ι) (s : M.box) :
    M.redBoxCoord i s (M.periodShift n) = n (i, s) * (2 * M.width s) := by
  change (if h : (s : Fin ν) ∈ M.box then (n (i, ⟨s, h⟩) : ℝ) * (2 * M.width s) else 0) = _
  simp

theorem redToUnfolded_periodShift (n : ι × M.box → ℤ) : M.redToUnfolded (M.periodShift n) = 0 := by
  refine (QuotientAddGroup.eq_zero_iff _).2 ⟨fun s hs i => ⟨n (i, ⟨s, hs⟩), ?_⟩, fun s hs =>
    ⟨0, fun i => ⟨0, ?_⟩⟩⟩
  · simp [hs]
  · simp [hs]

/-- The classes with box coordinates in `[-a_s, a_s)` are a fundamental domain of the shifts. -/
theorem isAddFundamentalDomain_unfoldedCell :
    IsAddFundamentalDomain M.periodShift.range M.unfoldedCell
      (Measure.addHaar : Measure M.Reduced) := by
  refine IsAddFundamentalDomain.mk' M.measurableSet_unfoldedCell.nullMeasurableSet fun x => ?_
  have h1 : ∀ a : ι × M.box, ∃! m : ℤ, M.redBoxCoord a.1 a.2 x + m • (2 * M.width a.2) ∈
      Ico (-M.width a.2) (-M.width a.2 + 2 * M.width a.2) := fun a =>
    existsUnique_add_zsmul_mem_Ico (by have := M.width_pos a.2.2; linarith) _ _
  choose n hn hn' using h1
  have key : ∀ (m : ι × M.box → ℤ) (i : ι) (s : M.box),
      M.redBoxCoord i s (M.periodShift m + x) ∈ Ico (-M.width s) (M.width s) ↔
      M.redBoxCoord i s x + m (i, s) • (2 * M.width s) ∈
        Ico (-M.width s) (-M.width s + 2 * M.width s) := by
    intro m i s
    rw [map_add, redBoxCoord_periodShift, zsmul_eq_mul, add_comm,
      show -M.width s + 2 * M.width s = M.width s by ring]
  refine ⟨⟨M.periodShift n, n, rfl⟩, fun i s => (key n i s).2 (hn (i, s)), ?_⟩
  rintro ⟨_, m, rfl⟩ hm
  have h2 : m = n := funext fun a => hn' a (m a) ((key m a.1 a.2).1 (hm a.1 a.2))
  subst h2
  rfl

/-- The image of the Haar measure on the fundamental domain. -/
noncomputable def unfoldedCellMeasure : Measure M.UReduced :=
  ((Measure.addHaar : Measure M.Reduced).restrict M.unfoldedCell).map M.redToUnfolded

theorem unfoldedCellMeasure_apply {E : Set M.UReduced} (hE : MeasurableSet E) :
    M.unfoldedCellMeasure E =
      (Measure.addHaar : Measure M.Reduced) (M.redToUnfolded ⁻¹' E ∩ M.unfoldedCell) := by
  rw [unfoldedCellMeasure, Measure.map_apply M.continuous_redToUnfolded.measurable hE,
    Measure.restrict_apply (M.continuous_redToUnfolded.measurable hE)]

theorem unfoldedCellMeasure_univ :
    M.unfoldedCellMeasure univ = (Measure.addHaar : Measure M.Reduced) M.unfoldedCell := by
  rw [unfoldedCellMeasure_apply _ MeasurableSet.univ, preimage_univ, univ_inter]

instance : IsFiniteMeasure M.unfoldedCellMeasure :=
  ⟨by rw [unfoldedCellMeasure_univ]; exact M.measure_unfoldedCell_lt_top⟩

instance : M.unfoldedCellMeasure.IsAddLeftInvariant := by
  refine ⟨fun y => ?_⟩
  obtain ⟨g, rfl⟩ := M.redToUnfolded_surjective y
  ext E hE
  have hm : Measurable fun x : M.UReduced => M.redToUnfolded g + x := measurable_const_add _
  rw [Measure.map_apply hm hE, unfoldedCellMeasure_apply _ (hm hE), unfoldedCellMeasure_apply _ hE]
  have hA : MeasurableSet (M.redToUnfolded ⁻¹' E) := M.continuous_redToUnfolded.measurable hE
  have h1 := M.isAddFundamentalDomain_unfoldedCell
  have hcount : Countable M.periodShift.range := (countable_range M.periodShift).to_subtype
  have h2 : IsAddFundamentalDomain M.periodShift.range (g +ᵥ M.unfoldedCell)
      (Measure.addHaar : Measure M.Reduced) := h1.vadd_of_comm g
  have h3 := h1.measure_set_eq h2 hA (by
    rintro ⟨_, n, rfl⟩
    ext x
    change M.redToUnfolded (M.periodShift n + x) ∈ E ↔ M.redToUnfolded x ∈ E
    rw [map_add, redToUnfolded_periodShift, zero_add])
  rw [h3, ← measure_preimage_add _ g (M.redToUnfolded ⁻¹' E ∩ (g +ᵥ M.unfoldedCell))]
  congr 1
  ext x
  have h4 : g + x ∈ g +ᵥ M.unfoldedCell ↔ x ∈ M.unfoldedCell := vadd_mem_vadd_set_iff
  simp only [mem_inter_iff, mem_preimage, map_add, h4]

/-- The Haar measure of the unfolded torus is a multiple of the image of the Haar measure on the
fundamental domain. -/
theorem exists_haar_eq_unfoldedCellMeasure : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
    (Measure.addHaar : Measure M.UReduced) = c • M.unfoldedCellMeasure := by
  have h1 := Measure.isAddLeftInvariant_eq_smul M.unfoldedCellMeasure
    (Measure.addHaar : Measure M.UReduced)
  set k := Measure.addHaarScalarFactor M.unfoldedCellMeasure (Measure.addHaar : Measure M.UReduced)
  have hk : (k : ℝ≥0∞) ≠ 0 := by
    intro h0
    have h2 : k = 0 := by exact_mod_cast h0
    rw [h2, zero_smul] at h1
    refine M.measure_unfoldedCell_ne_zero ?_
    rw [← unfoldedCellMeasure_univ, h1]
    simp
  refine ⟨(k : ℝ≥0∞)⁻¹, ENNReal.inv_ne_zero.2 ENNReal.coe_ne_top, ENNReal.inv_ne_top.2 hk, ?_⟩
  have h3 : M.unfoldedCellMeasure = (k : ℝ≥0∞) • (Measure.addHaar : Measure M.UReduced) := h1
  rw [h3, smul_smul, ENNReal.inv_mul_cancel hk ENNReal.coe_ne_top, one_smul]

/-! ### Folding of the Haar measure -/

/-- Up to a null set the fundamental domain is the union of the images of the open cell. -/
theorem unfoldedCell_ae_eq :
    (M.unfoldedCell : Set M.Reduced) =ᵐ[(Measure.addHaar : Measure M.Reduced)]
      ⋃ σ : M.FoldSigns, σ.flipRed ⁻¹' M.foldCell := by
  have h0 : ∀ᵐ x ∂(Measure.addHaar : Measure M.Reduced), ∀ i (s : M.box),
      M.redBoxCoord i s x ≠ 0 ∧ M.redBoxCoord i s x ≠ -M.width s := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun s => Filter.Eventually.and ?_ ?_
    · rw [ae_iff]; simpa using M.measure_redBoxCoord_eq i s 0
    · rw [ae_iff]; simpa using M.measure_redBoxCoord_eq i s (-M.width s)
  refine Filter.eventuallyEqSet_iff.2 ?_
  filter_upwards [h0] with x hx
  rw [mem_iUnion]
  constructor
  · intro h
    refine ⟨fun a => if 0 < M.redBoxCoord a.1 a.2 x then 1 else -1, fun i s => ?_⟩
    rw [redBoxCoord_flipRed]
    have h1 := h i s
    have h2 := hx i s
    by_cases h3 : 0 < M.redBoxCoord i s x
    · simp only [h3, ite_true, Units.val_one, Int.cast_one, one_mul]
      exact ⟨trivial, h1.2⟩
    · have h4 : M.redBoxCoord i s x < 0 := lt_of_le_of_ne (not_lt.1 h3) h2.1
      have h5 : -M.width s < M.redBoxCoord i s x := lt_of_le_of_ne h1.1 (Ne.symm h2.2)
      simp only [h3, ite_false, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul,
        one_mul]
      constructor <;> linarith
  · rintro ⟨σ, hσ⟩ i s
    have h1 := hσ i s
    rw [redBoxCoord_flipRed] at h1
    have h2 := M.width_pos s.2
    rcases Int.units_eq_one_or (σ (i, s)) with h | h
    · simp only [h, Units.val_one, Int.cast_one, one_mul] at h1
      exact ⟨by linarith, h1.2⟩
    · simp only [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul,
        one_mul] at h1
      exact ⟨by linarith, by linarith⟩

theorem disjoint_flipRed {σ τ : M.FoldSigns} (h : σ ≠ τ) :
    Disjoint (σ.flipRed ⁻¹' M.foldCell) (τ.flipRed ⁻¹' M.foldCell) := by
  refine Set.disjoint_left.2 fun x hx hy => h (funext fun a => ?_)
  have h1 := (hx a.1 a.2).1
  have h2 := (hy a.1 a.2).1
  rw [redBoxCoord_flipRed] at h1 h2
  change 0 < ((σ a : ℤ) : ℝ) * _ at h1
  change 0 < ((τ a : ℤ) : ℝ) * _ at h2
  rcases Int.units_eq_one_or (σ a) with h3 | h3 <;> rcases Int.units_eq_one_or (τ a) with h4 | h4
  · rw [h3, h4]
  · rw [h3] at h1; rw [h4] at h2; simp at h1 h2; linarith
  · rw [h3] at h1; rw [h4] at h2; simp at h1 h2; linarith
  · rw [h3, h4]

theorem card_foldSigns : Fintype.card M.FoldSigns = 2 ^ (Fintype.card ι * M.box.card) := by
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_coe, Fintype.card_units_int]

/-- Folding carries the measure of the fundamental domain to `2^{N k}` times the Haar measure on
the open cell. -/
theorem map_unfoldedCellMeasure {Φ : M.UReduced → M.Reduced} (hΦ : Continuous Φ)
    (h : ∀ q, Φ (M.uproj q) = M.proj (M.foldConf q)) :
    M.unfoldedCellMeasure.map Φ = ((2 : ℝ≥0∞) ^ (Fintype.card ι * M.box.card)) •
      (Measure.addHaar : Measure M.Reduced).restrict M.foldCell := by
  set μ : Measure M.Reduced := Measure.addHaar with hμ
  have hG : Measurable fun x => Φ (M.redToUnfolded x) :=
    (hΦ.comp M.continuous_redToUnfolded).measurable
  have h1 : ∀ x ∈ M.foldCell, Φ (M.redToUnfolded x) = x := by
    intro x hx
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
    change Φ (M.uproj q) = M.proj q
    rw [h, M.foldConf_of_walls]
    intro i s hs
    have := hx i ⟨s, hs⟩
    exact ⟨this.1.le, this.2.le⟩
  have h2 : ∀ (σ : M.FoldSigns) x, Φ (M.redToUnfolded (σ.flipRed x)) = Φ (M.redToUnfolded x) := by
    intro σ x
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
    change Φ (M.uproj (σ.flip q)) = Φ (M.uproj q)
    rw [h, h, σ.foldConf_flip]
  ext E hE
  have hA : MeasurableSet {x | Φ (M.redToUnfolded x) ∈ E} := hG hE
  have hC : MeasurableSet M.foldCell := M.isOpen_foldCell.measurableSet
  rw [Measure.map_apply hΦ.measurable hE, M.unfoldedCellMeasure_apply (hΦ.measurable hE)]
  change μ ({x | Φ (M.redToUnfolded x) ∈ E} ∩ M.unfoldedCell) = _
  have h5 : ({x | Φ (M.redToUnfolded x) ∈ E} ∩ M.unfoldedCell : Set M.Reduced) =ᵐ[μ]
      ({x | Φ (M.redToUnfolded x) ∈ E} ∩ ⋃ σ : M.FoldSigns, σ.flipRed ⁻¹' M.foldCell :
        Set M.Reduced) := by
    filter_upwards [Filter.eventuallyEqSet_iff.1 M.unfoldedCell_ae_eq] with x hx
    exact and_congr_right fun _ => hx
  rw [measure_congr h5, inter_iUnion,
    measure_iUnion (fun σ τ hστ => ((M.disjoint_flipRed hστ).inter_left' _).inter_right' _)
      (fun σ => hA.inter (σ.continuous_flipRed.measurable hC)), tsum_fintype]
  have h3 : ∀ σ : M.FoldSigns, μ ({x | Φ (M.redToUnfolded x) ∈ E} ∩ σ.flipRed ⁻¹' M.foldCell) =
      μ (E ∩ M.foldCell) := by
    intro σ
    have h4 : {x | Φ (M.redToUnfolded x) ∈ E} ∩ σ.flipRed ⁻¹' M.foldCell =
        σ.flipRed ⁻¹' (E ∩ M.foldCell) := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage]
      refine and_congr_left fun hx => ?_
      rw [← h2 σ x, h1 _ hx]
    rw [h4, σ.measurePreserving_flipRed.measure_preimage (hE.inter hC).nullMeasurableSet]
  rw [Finset.sum_congr rfl fun σ _ => h3 σ, Finset.sum_const, Finset.card_univ, card_foldSigns,
    smul_apply, Measure.restrict_apply hE, nsmul_eq_mul, smul_eq_mul]
  push_cast
  rfl

/-- Almost every configuration in the configuration space has all box coordinates strictly between
the walls. -/
theorem ae_mem_foldCell :
    ∀ᵐ x ∂(Measure.addHaar : Measure M.Reduced).restrict M.confSpace, x ∈ M.foldCell := by
  have h0 : ∀ᵐ x ∂(Measure.addHaar : Measure M.Reduced), ∀ i (s : M.box),
      M.redBoxCoord i s x ≠ 0 ∧ M.redBoxCoord i s x ≠ M.width s := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun s => Filter.Eventually.and ?_ ?_
    · rw [ae_iff]; simpa using M.measure_redBoxCoord_eq i s 0
    · rw [ae_iff]; simpa using M.measure_redBoxCoord_eq i s (M.width s)
  filter_upwards [ae_restrict_of_ae h0, ae_restrict_mem M.measurableSet_confSpace] with x hx hc
  obtain ⟨q, hq, rfl⟩ := hc
  intro i s
  have h1 := hq.1 i s s.2
  have h2 := hx i s
  exact ⟨lt_of_le_of_ne h1.1 (Ne.symm h2.1), lt_of_le_of_ne h1.2 h2.2⟩

/-- Folding carries the volume of the unfolded configuration space to a multiple of the volume of
the configuration space. -/
theorem exists_measurePreserving_folding {Φ : M.UReduced → M.Reduced} (hΦ : Continuous Φ)
    (h : ∀ q, Φ (M.uproj q) = M.proj (M.foldConf q)) (h' : Φ ⁻¹' M.confSpace = M.uconfSpace) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
      MeasurePreserving Φ ((Measure.addHaar : Measure M.UReduced).restrict M.uconfSpace)
        (c • (Measure.addHaar : Measure M.Reduced).restrict M.confSpace) := by
  obtain ⟨c, hc0, hc1, hc⟩ := M.exists_haar_eq_unfoldedCellMeasure
  refine ⟨c * 2 ^ (Fintype.card ι * M.box.card), mul_ne_zero hc0 (by simp),
    ENNReal.mul_ne_top hc1 (by simp), hΦ.measurable, ?_⟩
  rw [← h', ← Measure.restrict_map hΦ.measurable M.measurableSet_confSpace, hc,
    Measure.map_smul _ hΦ.aemeasurable,
    M.map_unfoldedCellMeasure hΦ h, smul_smul, Measure.restrict_smul, Measure.restrict_comm
      M.measurableSet_confSpace, Measure.restrict_eq_self_of_ae_mem M.ae_mem_foldCell]

/-! ### The signs of the sheet on the unfolded torus -/

theorem liftSigns_translation (p q : Conf ι ν) (h : -p + q ∈ M.utranslations) :
    M.liftSigns p = M.liftSigns q := by
  funext ⟨i, s⟩
  obtain ⟨n, hn⟩ := h.1 s s.2 i
  have h1 : q i s = p i s + 2 * n * M.width s := by
    simp only [Pi.add_apply, Pi.neg_apply, PiLp.add_apply, PiLp.neg_apply] at hn
    linear_combination hn
  simp only [liftSigns]
  rw [h1, if_congr (foldSign_period _ _ (M.width_pos s.2) n) rfl rfl]

/-- The signs of the sheet of a point of the unfolded reduced torus. -/
noncomputable def sheetSigns (x : M.UReduced) : M.FoldSigns :=
  Quotient.liftOn' x M.liftSigns fun p q hpq =>
    M.liftSigns_translation p q (QuotientAddGroup.leftRel_apply.1 hpq)

theorem sheetSigns_uproj (q : Conf ι ν) : M.sheetSigns (M.uproj q) = M.liftSigns q := rfl

theorem foldVel_eq_flip (q V : Conf ι ν) : M.foldVel q V = (M.liftSigns q).flip V := by
  funext i; ext s
  rw [FoldSigns.flip_apply]
  by_cases hs : s ∈ M.box
  · rw [show (M.liftSigns q).val i s = _ from (M.liftSigns q).val_box i ⟨s, hs⟩]
    simp only [foldVel, hs, ite_true, foldSign, liftSigns]
    split_ifs <;> simp
  · rw [(M.liftSigns q).val_periodic i hs]
    simp [foldVel, hs]

/-- Every lifted configuration is the folded one, reflected by the signs of its sheet, up to the
translations of the unfolded torus. -/
theorem flip_liftSigns_foldConf (q : Conf ι ν) :
    M.uproj ((M.liftSigns q).flip (M.foldConf q)) = M.uproj q := by
  refine QuotientAddGroup.eq.2 ⟨fun s hs i => ?_, fun s hs => ⟨0, fun i => ⟨0, ?_⟩⟩⟩
  · obtain ⟨n, hn⟩ := exists_eq_sheet_sign (M.width_pos hs) (q i s)
    refine ⟨n, ?_⟩
    simp only [Pi.add_apply, Pi.neg_apply, PiLp.add_apply, PiLp.neg_apply, FoldSigns.flip_apply]
    rw [show (M.liftSigns q).val i s = _ from (M.liftSigns q).val_box i ⟨s, hs⟩,
      foldConf_box _ _ _ hs]
    have h1 : (((M.liftSigns q (i, ⟨s, hs⟩) : ℤˣ) : ℤ) : ℝ) =
        if Even ⌊q i s / M.width s⌋ then 1 else -1 := by
      simp only [liftSigns]; split_ifs <;> simp
    rw [h1]
    linear_combination hn
  · simp only [Pi.add_apply, Pi.neg_apply, PiLp.add_apply, PiLp.neg_apply, FoldSigns.flip_apply]
    rw [(M.liftSigns q).val_periodic i hs, foldConf_periodic _ _ _ hs]
    simp

/-- The sheet of a reflected point of the open cell. -/
theorem liftSigns_flip (σ : M.FoldSigns) {q : Conf ι ν}
    (hq : ∀ i (s : M.box), 0 < q i s ∧ q i s < M.width s) : M.liftSigns (σ.flip q) = σ := by
  funext ⟨i, s⟩
  have h := hq i s
  simp only [liftSigns]
  rw [FoldSigns.flip_apply, σ.val_box]
  rcases Int.units_eq_one_or (σ (i, s)) with h1 | h1
  · rw [h1]
    simp [even_floor_of_mem_sheet h.1 h.2]
  · rw [h1]
    simp [not_even_floor_neg_sheet h.1 h.2]

theorem measurableSet_sheetSigns {Φ : M.UReduced → M.Reduced} (hΦ : Continuous Φ)
    (h : ∀ q, Φ (M.uproj q) = M.proj (M.foldConf q)) (a : ι × M.box) :
    MeasurableSet {x | M.sheetSigns x a = 1} := by
  have hw := M.width_pos a.2.2
  have h1 : {x | M.sheetSigns x a = 1} =
      M.uproj '' {q | 0 < q a.1 a.2 ∧ q a.1 a.2 < M.width a.2} ∪
        {x | M.redBoxCoord a.1 a.2 (Φ x) = 0} := by
    ext x
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
    have h2 : M.redBoxCoord a.1 a.2 (Φ (M.uproj q)) = fold (M.width a.2) (q a.1 a.2) := by
      rw [h, redBoxCoord_proj, foldConf_box _ _ _ a.2.2]
    change M.liftSigns q a = 1 ↔ _ ∨ M.redBoxCoord a.1 a.2 (Φ (M.uproj q)) = 0
    rw [h2]
    set p : Conf ι ν := (M.liftSigns q).flip (M.foldConf q) with hp
    have hpq : M.uproj p = M.uproj q := M.flip_liftSigns_foldConf q
    have h3 : M.liftSigns p = M.liftSigns q := congrArg M.sheetSigns hpq
    have h4 : p a.1 a.2 = ((M.liftSigns q a : ℤ) : ℝ) * fold (M.width a.2) (q a.1 a.2) := by
      rw [hp, FoldSigns.flip_apply, FoldSigns.val_box, foldConf_box _ _ _ a.2.2]
    constructor
    · intro h5
      rw [h5, Units.val_one, Int.cast_one, one_mul] at h4
      rcases (fold_nonneg (M.width a.2) (q a.1 a.2)).eq_or_lt with h6 | h6
      · exact Or.inr h6.symm
      refine Or.inl ⟨p, ⟨by rw [h4]; exact h6, ?_⟩, hpq⟩
      refine lt_of_le_of_ne (by rw [h4]; exact fold_le_self hw _) fun h7 => ?_
      rw [← h3] at h5
      simp [liftSigns, h7, div_self hw.ne'] at h5
    · rintro (⟨r, hr, hrq⟩ | h5)
      · have h6 : M.liftSigns r = M.liftSigns q := congrArg M.sheetSigns hrq
        rw [← h6]
        simp [liftSigns, even_floor_of_mem_sheet hr.1 hr.2]
      · rw [h5, mul_zero] at h4
        rw [← h3]
        simp [liftSigns, h4]
  rw [h1]
  refine MeasurableSet.union (IsOpen.measurableSet ?_) ?_
  · exact QuotientAddGroup.isOpenMap_coe _
      ((isOpen_lt continuous_const (continuous_ball_coord a.1 (a.2 : Fin ν))).inter
        (isOpen_lt (continuous_ball_coord a.1 (a.2 : Fin ν)) continuous_const))
  · exact (isClosed_eq ((M.continuous_redBoxCoord _ _).comp hΦ) continuous_const).measurableSet

theorem measurable_flipVel {Φ : M.UReduced → M.Reduced} (hΦ : Continuous Φ)
    (h : ∀ q, Φ (M.uproj q) = M.proj (M.foldConf q)) :
    Measurable fun x : M.UPhase => (M.sheetSigns x.1).flipVel x.2 := by
  refine Measurable.subtype_mk (f := fun x : M.UPhase => (M.sheetSigns x.1).flip x.2.1) ?_
  refine measurable_pi_iff.2 fun i => (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.2 fun s => Measurable.mul ?_ ?_)
  · by_cases hs : s ∈ M.box
    · have h1 : (fun x : M.UPhase => (M.sheetSigns x.1).val i s) =
          fun x : M.UPhase => if M.sheetSigns x.1 (i, ⟨s, hs⟩) = 1 then (1 : ℝ) else -1 := by
        funext x
        rw [show (M.sheetSigns x.1).val i s = _ from (M.sheetSigns x.1).val_box i ⟨s, hs⟩]
        rcases Int.units_eq_one_or (M.sheetSigns x.1 (i, ⟨s, hs⟩)) with h2 | h2 <;> rw [h2] <;> simp
      rw [h1]
      exact Measurable.ite (measurable_fst (M.measurableSet_sheetSigns hΦ h (i, ⟨s, hs⟩)))
        measurable_const measurable_const
    · have h1 : (fun x : M.UPhase => (M.sheetSigns x.1).val i s) = fun _ => 1 := by
        funext x
        exact (M.sheetSigns x.1).val_periodic i hs
      rw [h1]
      exact measurable_const
  · exact ((continuous_ball_coord i s).comp
      (continuous_subtypeVal.comp continuous_snd)).measurable

/-! ### The folding of the phase space -/

/-- Folding of the phase space: it is measurable, carries the normalized Liouville measure of the
unfolded system to the one of the physical system, and is almost everywhere `2^{N k}` to one. -/
theorem exists_phase_folding (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    (hne : (interior M.confSpace).Nonempty) :
    ∃ π : M.UPhase → M.Phase, Measurable π ∧
      (∀ (q : Conf ι ν) (V : M.velSpace), (π (M.uproj q, V)).1 = M.proj (M.foldConf q) ∧
        (π (M.uproj q, V)).2.1 = M.foldVel q V) ∧
      MeasurePreserving π M.uliouville M.liouville ∧
      ∀ᵐ y ∂M.liouville, (π ⁻¹' {y}).ncard = 2 ^ (Fintype.card ι * M.box.card) := by
  obtain ⟨Φ, hΦ, h, h'⟩ := exists_folding M
  have hV := M.measurable_flipVel hΦ h
  have hπ : Measurable fun x : M.UPhase => ((Φ x.1, (M.sheetSigns x.1).flipVel x.2) : M.Phase) :=
    (hΦ.measurable.comp measurable_fst).prodMk hV
  refine ⟨fun x => (Φ x.1, (M.sheetSigns x.1).flipVel x.2), hπ, fun q V => ⟨h q, ?_⟩, ⟨hπ, ?_⟩, ?_⟩
  · change (M.liftSigns q).flip V.1 = _
    rw [foldVel_eq_flip]
  · obtain ⟨c, hc0, hc1, hc⟩ := M.exists_measurePreserving_folding hΦ h h'
    have h1 : M.uliouville₀.map (fun x => ((Φ x.1, (M.sheetSigns x.1).flipVel x.2) : M.Phase)) =
        c • M.liouville₀ := by
      have := (hc.skew_product (μc := M.sphereMeasure) (μd := M.sphereMeasure)
        (g := fun x V => (M.sheetSigns x).flipVel V) hV
        (Eventually.of_forall fun x => (M.sheetSigns x).measurePreserving_flipVel.map_eq)).map_eq
      rw [Measure.prod_smul_left] at this
      exact this
    have h2 : M.uliouville₀ univ = c * M.liouville₀ univ := by
      rw [← smul_eq_mul, ← smul_apply, ← h1, Measure.map_apply hπ MeasurableSet.univ,
        preimage_univ]
    rw [uliouville, liouville, Measure.map_smul _ hπ.aemeasurable, h1, h2, smul_smul,
      ENNReal.mul_inv (Or.inl hc0) (Or.inl hc1), mul_right_comm, ENNReal.inv_mul_cancel hc0 hc1,
      one_mul]
  · have h1 : ∀ᵐ y ∂M.liouville, y.1 ∈ M.foldCell :=
      Measure.ae_smul_measure (Measure.quasiMeasurePreserving_fst.ae M.ae_mem_foldCell) _
    filter_upwards [h1] with y hy
    obtain ⟨x, W⟩ := y
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hq : ∀ i (s : M.box), 0 < q i s ∧ q i s < M.width s := hy
    have hinj : Function.Injective fun σ : M.FoldSigns =>
        ((M.uproj (σ.flip q), σ.flipVel W) : M.UPhase) := by
      intro σ τ hστ
      have h2 := congrArg M.sheetSigns (congrArg Prod.fst hστ)
      change M.liftSigns (σ.flip q) = M.liftSigns (τ.flip q) at h2
      rwa [M.liftSigns_flip σ hq, M.liftSigns_flip τ hq] at h2
    have hset : (fun x : M.UPhase => ((Φ x.1, (M.sheetSigns x.1).flipVel x.2) : M.Phase)) ⁻¹'
        {(M.proj q, W)} = (fun σ : M.FoldSigns =>
          ((M.uproj (σ.flip q), σ.flipVel W) : M.UPhase)) '' univ := by
      ext ⟨x, V⟩
      simp only [mem_preimage, mem_singleton_iff, image_univ, mem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨h2, h3⟩
        obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
        refine ⟨M.liftSigns p, ?_, ?_⟩
        · change M.uproj _ = M.uproj p
          rw [← M.flip_liftSigns_foldConf p]
          have h4 : (M.liftSigns p).flipRed (M.proj q) =
              (M.liftSigns p).flipRed (M.proj (M.foldConf p)) := by
            rw [← h2, ← h]
          exact congrArg M.redToUnfolded h4
        · rw [← h3]
          exact (M.liftSigns p).flipVel_flipVel V
      · rintro ⟨σ, rfl, rfl⟩
        constructor
        · rw [h, σ.foldConf_flip, M.foldConf_of_walls]
          exact fun i s hs => ⟨(hq i ⟨s, hs⟩).1.le, (hq i ⟨s, hs⟩).2.le⟩
        · rw [sheetSigns_uproj, M.liftSigns_flip σ hq, σ.flipVel_flipVel]
    change ncard _ = _
    rw [hset, ncard_image_of_injective _ hinj, ncard_univ, Nat.card_eq_fintype_card, card_foldSigns]

end Model

end HardBallsBox
