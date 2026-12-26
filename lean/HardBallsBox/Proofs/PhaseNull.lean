-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.TopBase
public import HardBallsBox.Proofs.Liouville
public import HardBallsBox.Proofs.Folding

/-!
# Null sets of the unfolded phase space and of the lifted states

A Borel set of a quotient group is null exactly when its preimage is null; a set of unit velocities
is null exactly when the cone over it is null; the cylinders have null boundaries. Together: a set of
the unfolded phase space is null exactly when the set of interior lifted states over it is null, and
the flow is ergodic exactly when the interior states belong to a single component.
-/

public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal Pointwise

/-- A measurable set of a quotient group is a Haar null set exactly when its preimage is one: both
statements say that `{(g, x) | g + x ∈ A}` is a null set of the product. -/
theorem quotient_haar_null_iff {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [SecondCountableTopology G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (H : AddSubgroup G) [MeasurableSpace (G ⧸ H)]
    [BorelSpace (G ⧸ H)] {A : Set (G ⧸ H)} (hA : MeasurableSet A) :
    (Measure.addHaar : Measure (G ⧸ H)) A = 0 ↔
      (Measure.addHaar : Measure G) ((QuotientAddGroup.mk : G → G ⧸ H) ⁻¹' A) = 0 := by
  have hmk : Continuous (QuotientAddGroup.mk : G → G ⧸ H) := QuotientAddGroup.continuous_mk
  have hsum : Continuous fun p : G × (G ⧸ H) => (QuotientAddGroup.mk p.1 : G ⧸ H) + p.2 :=
    (hmk.comp continuous_fst).add continuous_snd
  have hS : MeasurableSet {p : G × (G ⧸ H) | (QuotientAddGroup.mk p.1 : G ⧸ H) + p.2 ∈ A} :=
    hsum.measurable hA
  have hS' : MeasurableSet {p : (G ⧸ H) × G | (QuotientAddGroup.mk p.2 : G ⧸ H) + p.1 ∈ A} :=
    (hsum.comp continuous_swap).measurable hA
  have h1 : ((Measure.addHaar : Measure G).prod (Measure.addHaar : Measure (G ⧸ H)))
      {p : G × (G ⧸ H) | (QuotientAddGroup.mk p.1 : G ⧸ H) + p.2 ∈ A} = 0 ↔
      (Measure.addHaar : Measure (G ⧸ H)) A = 0 := by
    rw [Measure.measure_prod_null hS]
    have h : ∀ g : G, (Measure.addHaar : Measure (G ⧸ H)) (Prod.mk g ⁻¹'
        {p : G × (G ⧸ H) | (QuotientAddGroup.mk p.1 : G ⧸ H) + p.2 ∈ A}) =
        (Measure.addHaar : Measure (G ⧸ H)) A :=
      fun g => measure_preimage_add _ (QuotientAddGroup.mk g : G ⧸ H) A
    simp only [h]
    refine ⟨fun h0 => ?_, fun h0 => by simp [h0]; rfl⟩
    obtain ⟨g, hg⟩ := h0.exists
    exact hg
  have h2 : ((Measure.addHaar : Measure (G ⧸ H)).prod (Measure.addHaar : Measure G))
      {p : (G ⧸ H) × G | (QuotientAddGroup.mk p.2 : G ⧸ H) + p.1 ∈ A} = 0 ↔
      (Measure.addHaar : Measure G) ((QuotientAddGroup.mk : G → G ⧸ H) ⁻¹' A) = 0 := by
    rw [Measure.measure_prod_null hS']
    have h : ∀ x : G ⧸ H, (Measure.addHaar : Measure G) (Prod.mk x ⁻¹'
        {p : (G ⧸ H) × G | (QuotientAddGroup.mk p.2 : G ⧸ H) + p.1 ∈ A}) =
        (Measure.addHaar : Measure G) ((QuotientAddGroup.mk : G → G ⧸ H) ⁻¹' A) := by
      intro x
      obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective x
      exact measure_preimage_add_right _ g ((QuotientAddGroup.mk : G → G ⧸ H) ⁻¹' A)
    simp only [h]
    refine ⟨fun h0 => ?_, fun h0 => by simp [h0]; rfl⟩
    obtain ⟨g, hg⟩ := h0.exists
    exact hg
  rw [← h1, ← h2, ← Measure.prod_swap, Measure.map_apply measurable_swap hS]
  rfl

namespace Model

namespace Brid

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### The unfolded reduced torus is compact -/

theorem period_pos (M : Model ι ν) (s : Fin ν) : 0 < M.period s := by
  unfold period
  split_ifs with hs
  · have := M.width_pos hs
    linarith
  · exact M.len_pos s

theorem compactSpace_uReduced (M : Model ι ν) : CompactSpace M.UReduced := by
  have hB : IsCompact (Set.pi univ fun _ : ι => Set.pi univ fun s => Icc 0 (M.period s)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hc : Continuous fun x : ι → Fin ν → ℝ => M.uproj (fun i => WithLp.toLp 2 (x i)) := by
    have h1 : Continuous M.uproj := QuotientAddGroup.continuous_mk
    exact h1.comp (by fun_prop)
  refine ⟨?_⟩
  convert hB.image hc
  refine (eq_univ_of_forall fun x => ?_).symm
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨fun i s => q i s - ⌊q i s / M.period s⌋ * M.period s, fun i _ s _ =>
    ⟨Int.sub_floor_div_mul_nonneg _ (period_pos M s),
      (Int.sub_floor_div_mul_lt _ (period_pos M s)).le⟩, ?_⟩
  refine QuotientAddGroup.eq.2 ⟨fun s hs i => ⟨⌊q i s / M.period s⌋, ?_⟩,
    fun s hs => ⟨0, fun i => ⟨⌊q i s / M.period s⌋, ?_⟩⟩⟩
  · have h : M.period s = 2 * M.width s := by simp [period, hs]
    simp [h]
  · have h : M.period s = M.len s := by simp [period, hs]
    simp [h]

/-! ### The boundaries of the cylinders are null sets -/

theorem countable_contact (M : Model ι ν) : Countable M.Contact := by
  have h : Function.Injective fun c : M.Contact => (c.e.i, c.e.j, c.e.ε, c.n) := by
    rintro ⟨⟨i, j, ε, h1, h2⟩, n, h3⟩ ⟨⟨i', j', ε', h1', h2'⟩, n', h3'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl
  exact h.countable

theorem haar_contact_eq_zero (c : M.Contact) :
    (Measure.addHaar : Measure (Conf ι ν)) {q | ‖c.rel q‖ = 2 * M.radius} = 0 := by
  have hr : 2 * M.radius ≠ 0 := by have := M.radius_pos; positivity
  have h1 := Measure.addHaar_sphere_of_ne_zero
    (Measure.addHaar : Measure (EuclideanSpace ℝ (Fin ν))) (M.shiftVec c.n) hr
  have h2 := (ae_comp_linearMap_mem_iff c.e.relVel (Measure.addHaar : Measure (Conf ι ν))
    (Measure.addHaar : Measure (EuclideanSpace ℝ (Fin ν)))
    (fun z => ⟨c.e.lift z, relVel_lift' c.e z⟩)
    (s := (Metric.sphere (M.shiftVec c.n) (2 * M.radius))ᶜ)
    Metric.isClosed_sphere.measurableSet.compl).2 (measure_eq_zero_iff_ae_notMem.1 h1)
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [h2] with q hq hq'
  exact hq (by rwa [mem_sphere_iff_norm])

/-- Almost every configuration that avoids the open cylinders avoids the closed ones. -/
theorem ae_uAdmissible_iff (M : Model ι ν) :
    ∀ᵐ q ∂(Measure.addHaar : Measure (Conf ι ν)), M.UAdmissible q ↔ M.UStrict q := by
  have := countable_contact M
  have h : ∀ᵐ q ∂(Measure.addHaar : Measure (Conf ι ν)), ∀ c : M.Contact,
      ‖c.rel q‖ ≠ 2 * M.radius :=
    ae_all_iff.2 fun c => measure_eq_zero_iff_ae_notMem.1 (haar_contact_eq_zero c)
  filter_upwards [h] with q hq
  constructor
  · intro ha c
    exact lt_of_le_of_ne (ha _ _ c.e.ne _ c.e.parity c.n) (hq c).symm
  · intro hs
    exact (uproj_mem_uconfSpace M).1
      (interior_subset ((uproj_mem_interior M).2 ((uAvoids_iff_uStrict M q).2 hs)))

theorem isOpen_uStrict (M : Model ι ν) : IsOpen {q : Conf ι ν | M.UStrict q} := by
  simp only [← uAvoids_iff_uStrict]
  exact M.isOpen_uAvoids

/-! ### Unit velocities and cones -/

theorem toUnitSpeed_smul {c : ℝ} (hc : 0 < c) (v : M.velSpace) :
    M.toUnitSpeed (c • v) = M.toUnitSpeed v := by
  have h : M.massNorm (c • v).1 = c * M.massNorm v.1 := by
    change M.massNorm (c • v.1) = _
    rw [massNorm, mInner_smul_self, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, massNorm]
  rw [toUnitSpeed, h, toUnitSpeed, smul_smul]
  congr 1
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- A set of unit velocities is null exactly when the cone over it is null. -/
theorem sphereMeasure_null_iff {B : Set M.velSpace} (hB : MeasurableSet B) :
    M.sphereMeasure B = 0 ↔
      (Measure.addHaar : Measure M.velSpace) {v | v ≠ 0 ∧ M.toUnitSpeed v ∈ B} = 0 := by
  rw [sphereMeasure, Measure.map_apply M.measurable_toUnitSpeed hB,
    Measure.restrict_apply (M.measurable_toUnitSpeed hB)]
  constructor
  · intro h
    refine measure_mono_null (t := ⋃ n : ℕ, ((n : ℝ) + 1) • (M.toUnitSpeed ⁻¹' B ∩
      {v | 0 < M.kinetic v.1 ∧ M.kinetic v.1 ≤ 1 / 2})) ?_ (measure_iUnion_null fun n => ?_)
    · rintro v ⟨hv, hvB⟩
      have hv0 : v.1 ≠ 0 := fun h0 => hv (Subtype.ext h0)
      have hpos : 0 < M.massInner v.1 v.1 := mInner_self_pos hv0
      obtain ⟨n, hn⟩ := exists_nat_ge (M.massInner v.1 v.1)
      have hc : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      refine mem_iUnion.2 ⟨n, ((n : ℝ) + 1)⁻¹ • v, ⟨?_, ?_⟩, ?_⟩
      · rw [mem_preimage, toUnitSpeed_smul (inv_pos.2 hc)]
        exact hvB
      · have h1 : M.kinetic (((n : ℝ) + 1)⁻¹ • v).1 =
            1 / 2 * ((((n : ℝ) + 1)⁻¹) ^ 2 * M.massInner v.1 v.1) := by
          rw [← mInner_smul_self]; rfl
        rw [mem_ofPred_eq, h1]
        refine ⟨by positivity, ?_⟩
        have h2 : (((n : ℝ) + 1)⁻¹) ^ 2 * M.massInner v.1 v.1 ≤ 1 := by
          rw [inv_pow, inv_mul_le_iff₀ (by positivity)]
          nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        linarith
      · exact smul_inv_smul₀ hc.ne' v
    · exact (Measure.addHaar_smul (Measure.addHaar : Measure M.velSpace) _ _).trans
        (by rw [h, mul_zero])
  · refine measure_mono_null ?_
    rintro v ⟨hvB, hv, -⟩
    refine ⟨?_, hvB⟩
    rintro rfl
    simp [kinetic, massInner] at hv

/-! ### The theorems -/

theorem measurable_toPhase : Measurable M.toPhase := by
  have h : Continuous M.uproj := QuotientAddGroup.continuous_mk
  exact (h.measurable.comp measurable_fst).prodMk (M.measurable_toUnitSpeed.comp measurable_snd)

theorem measurableSet_uconfSpace (M : Model ι ν) : MeasurableSet M.uconfSpace := by
  obtain ⟨Φ, hΦ, -, h⟩ := exists_folding M
  rw [← h]
  exact hΦ.measurable M.measurableSet_confSpace

theorem uliouville₀_univ_ne_top (M : Model ι ν) : M.uliouville₀ univ ≠ ⊤ := by
  have := compactSpace_uReduced M
  have h1 : M.uliouville₀ univ =
      (Measure.addHaar : Measure M.UReduced) M.uconfSpace * M.sphereMeasure univ := by
    rw [uliouville₀, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ]
  rw [h1]
  exact ENNReal.mul_ne_top (measure_lt_top_of_subset (subset_univ _)
    isCompact_univ.measure_lt_top.ne).ne M.sphereMeasure_univ_lt_top.ne

theorem uliouville_eq_zero_iff {A : Set M.UPhase} : M.uliouville A = 0 ↔ M.uliouville₀ A = 0 := by
  rw [uliouville, smul_apply, smul_eq_mul, mul_eq_zero, ENNReal.inv_eq_zero]
  exact or_iff_right (uliouville₀_univ_ne_top M)

/-- Haar null sets of lifted states, by slices. -/
theorem haar_lState_null_iff {S : Set M.LState} (hS : MeasurableSet S) :
    (Measure.addHaar : Measure M.LState) S = 0 ↔
      ∀ᵐ q ∂(Measure.addHaar : Measure (Conf ι ν)),
        (Measure.addHaar : Measure M.velSpace) (Prod.mk q ⁻¹' S) = 0 := by
  have h1 : (Measure.addHaar : Measure M.LState) ≪
      (Measure.addHaar : Measure (Conf ι ν)).prod (Measure.addHaar : Measure M.velSpace) :=
    Measure.absolutelyContinuous_isAddHaarMeasure _ _
  have h2 : (Measure.addHaar : Measure (Conf ι ν)).prod (Measure.addHaar : Measure M.velSpace) ≪
      (Measure.addHaar : Measure M.LState) :=
    Measure.absolutelyContinuous_isAddHaarMeasure _ _
  exact ⟨fun h => (Measure.measure_prod_null hS).1 (h2 h),
    fun h => h1 ((Measure.measure_prod_null hS).2 h)⟩

/-- A measurable set of the unfolded phase space is null exactly when its lift is null. -/
theorem uliouville_null_iff (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {A : Set M.UPhase}
    (hA : MeasurableSet A) :
    M.uliouville A = 0 ↔
      (Measure.addHaar : Measure M.LState) (M.interiorStates ∩ M.toPhase ⁻¹' A) = 0 := by
  have hI : MeasurableSet M.interiorStates :=
    ((isOpen_uStrict M).preimage continuous_fst).measurableSet.inter
      (measurableSet_eq_fun measurable_snd measurable_const).compl
  have hQ := measurableSet_uconfSpace M
  have hBad : MeasurableSet {x : M.UReduced | M.sphereMeasure (Prod.mk x ⁻¹' A) ≠ 0} :=
    (measurableSet_eq_fun (measurable_measure_prodMk_left hA) measurable_const).compl
  have h1 : M.uliouville₀ A = 0 ↔ (Measure.addHaar : Measure M.UReduced)
      ({x | M.sphereMeasure (Prod.mk x ⁻¹' A) ≠ 0} ∩ M.uconfSpace) = 0 := by
    rw [uliouville₀, Measure.measure_prod_null hA, ← Measure.restrict_apply hBad]
    rfl
  rw [uliouville_eq_zero_iff, h1, quotient_haar_null_iff _ (hBad.inter hQ),
    haar_lState_null_iff (hI.inter (measurable_toPhase hA)), measure_eq_zero_iff_ae_notMem]
  refine eventually_congr ?_
  filter_upwards [ae_uAdmissible_iff M] with q hq
  have hslice : MeasurableSet (Prod.mk (M.uproj q) ⁻¹' A) := measurable_prodMk_left hA
  have hmem : (q ∈ (QuotientAddGroup.mk : Conf ι ν → M.UReduced) ⁻¹'
      ({x | M.sphereMeasure (Prod.mk x ⁻¹' A) ≠ 0} ∩ M.uconfSpace)) ↔
      M.sphereMeasure (Prod.mk (M.uproj q) ⁻¹' A) ≠ 0 ∧ M.UStrict q := by
    rw [← hq, ← uproj_mem_uconfSpace]
    rfl
  rw [hmem]
  by_cases hs : M.UStrict q
  · have h2 : Prod.mk q ⁻¹' (M.interiorStates ∩ M.toPhase ⁻¹' A) =
        {v : M.velSpace | v ≠ 0 ∧ M.toUnitSpeed v ∈ Prod.mk (M.uproj q) ⁻¹' A} := by
      ext v
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hs, h.1⟩, h.2⟩⟩
    rw [h2, ← sphereMeasure_null_iff hslice]
    simp [hs]
  · have h2 : Prod.mk q ⁻¹' (M.interiorStates ∩ M.toPhase ⁻¹' A) = ∅ :=
      eq_empty_of_forall_notMem fun v h => hs h.1.1
    rw [h2]
    simp [hs]

/-- The flow is ergodic exactly when all interior states belong to one component. -/
theorem ergodicFlow_iff (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {T : ℝ → M.UPhase → M.UPhase}
    (hT : M.IsUBilliardFlow T) :
    ErgodicFlow M.uliouville T ↔ OneComponent T M.interiorStates := by
  have key : ∀ E, MeasurableSet E → ((M.uliouville E = 0 ∨ M.uliouville Eᶜ = 0) ↔
      ((Measure.addHaar : Measure M.LState) (M.interiorStates ∩ M.toPhase ⁻¹' E) = 0 ∨
        (Measure.addHaar : Measure M.LState) (M.interiorStates \ M.toPhase ⁻¹' E) = 0)) := by
    intro E hE
    rw [uliouville_null_iff hν hN hE, uliouville_null_iff hν hN hE.compl]
    rfl
  exact ⟨fun h E hE => (key E hE.1).1 (h E hE.1 hE.2),
    fun h E hE hi => (key E hE).2 (h E ⟨hE, hi⟩)⟩

end Brid

alias measurable_toPhase := Brid.measurable_toPhase
alias uliouville_null_iff := Brid.uliouville_null_iff
alias ergodicFlow_iff := Brid.ergodicFlow_iff

end Model

end HardBallsBox
