-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.ModeDefs
public import HardBallsBox.Proofs.SkewVisits
public import HardBallsBox.Proofs.MixingPi
public import HardBallsBox.Proofs.Displacement
public import HardBallsBox.Proofs.ClusterRotation
public import HardBallsBox.Proofs.ViolatesAe
public import HardBallsBox.Proofs.AvoidingNull

/-!
# Small rotations lead to an overlap

A type of tails splits the balls into clusters, and each cluster moves as an orbit of a smaller system.
Near a state with windows there is a state with the same drifts and the same internal speeds in all
clusters whose smaller orbits lead to an overlap of two balls of the given system, when the velocity
avoids finitely many hyperplanes.

* The base is the product of the flows of all smaller systems, each with its own speed. It is mixing.
* The phase point of a smaller system forgets common translations. The few coordinates that are needed
  are observed on a torus: the position of one ball of a cluster on some axes with walls, and its
  position relative to a ball of another cluster on the axes without walls. They change by a
  displacement, which is a function of the base point, and by a constant drift.
* The hyperplanes are the resonances of the drift of the observed coordinates.
* The overlap: for a balanced axis two balls of the cluster overlap for the opposite parity, and the
  position on this axis is observed. For an antipodal pair the two halves are independent, and nothing
  is observed. For two clusters without balanced axes a ball of one comes near a ball of the other one.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

universe u

namespace Model

namespace Vrot

open Viae

/-! ### Products of flows with displacements -/

section Product

variable {ν : ℕ}

/-- A mixing flow with a reversal and a displacement. -/
structure VrotFactor {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (T : ℝ → Y → Y) (I : Y → Y)
    (D : ℝ → Y → EuclideanSpace ℝ (Fin ν)) : Prop where
  meas : Measurable fun p : ℝ × Y => T p.1 p.2
  mp : ∀ t, MeasurePreserving (T t) μ μ
  add : ∀ s t, ∀ᵐ z ∂μ, T (s + t) z = T t (T s z)
  zero : ∀ᵐ z ∂μ, T 0 z = z
  mix : MixingFlow μ T
  revMp : MeasurePreserving I μ μ
  revRev : ∀ z, I (I z) = z
  rev : ∀ t, ∀ᵐ z ∂μ, T t (I z) = I (T (-t) z)
  dispMeas : Measurable fun p : ℝ × Y => D p.1 p.2
  dispAdd : ∀ s t, ∀ᵐ z ∂μ, D (s + t) z = D s z + D t (T s z)
  dispRev : ∀ t, ∀ᵐ z ∂μ, D t (I z) = D (-t) z

/-- The visits of a product of flows with their own speeds, with a displacement on a torus that is a
linear function of the displacements of the factors, and with a constant drift. -/
theorem vrot_family_visits {d : Type*} [Fintype d] {B : Set (UnitAddTorus d)} (hB : B ∈ 𝓝 0) :
    ∃ Ξ : Set (d → ℤ), Ξ.Finite ∧ 0 ∉ Ξ ∧
      ∀ {Q : Type u} [Fintype Q] {Y : Q → Type u} [∀ q, MeasurableSpace (Y q)]
        (μ : ∀ q, Measure (Y q)) [∀ q, IsProbabilityMeasure (μ q)] (T : ∀ q, ℝ → Y q → Y q)
        (I : ∀ q, Y q → Y q) (D : ∀ q, ℝ → Y q → EuclideanSpace ℝ (Fin ν))
        (_ : ∀ q, VrotFactor (μ q) (T q) (I q) (D q))
        (L : (Q → EuclideanSpace ℝ (Fin ν)) →ₗ[ℝ] (d → ℝ)) (e : Q → ℝ) (_ : ∀ q, 0 < e q)
        (b : d → ℝ), (∀ n ∈ Ξ, ∑ i, (n i : ℝ) * b i ≠ 0) →
        ∀ G : Set (∀ q, Y q), MeasurableSet G → Measure.pi μ G ≠ 0 →
          ∀ (a₀ : UnitAddTorus d) (T₀ : ℝ),
          ∀ᵐ p ∂((Measure.pi μ).prod (volume : Measure (UnitAddTorus d))), volume {t : ℝ | T₀ ≤ t ∧
            (fun q => T q (e q * t) (p.1 q)) ∈ G ∧
            p.2 + (fun i => ((L (fun q => D q (e q * t) (p.1 q)) i : ℝ) : UnitAddCircle)) +
              (fun i => ((t * b i : ℝ) : UnitAddCircle)) - a₀ ∈ B} ≠ 0 := by
  obtain ⟨Ξ, h1, h2, h3⟩ := skew_visits.{u} hB
  refine ⟨Ξ, h1, h2, ?_⟩
  intro Q _ Y _ μ _ T I D hF L e he b hb G hG hG0 a₀ T₀
  have hev : ∀ q, Tendsto (Function.eval q) (ae (Measure.pi μ)) (ae (μ q)) := fun q =>
    (Measure.quasiMeasurePreserving_eval μ q).tendsto_ae
  have hall : ∀ {P : ∀ q, Y q → Prop}, (∀ q, ∀ᵐ z ∂μ q, P q z) →
      ∀ᵐ y ∂Measure.pi μ, ∀ q, P q (y q) := fun h => ae_all_iff.2 fun q => (hev q).eventually (h q)
  have hLm : Measurable L := (LinearMap.continuous_of_finiteDimensional L).measurable
  have hcoe : Measurable fun x : d → ℝ => fun i => ((x i : ℝ) : UnitAddCircle) :=
    Measurable.of_eval fun i => (AddCircle.measurable_mk' (a := (1 : ℝ))).comp (measurable_pi_apply i)
  have hpair : ∀ q, Measurable fun p : ℝ × (∀ q, Y q) => (e q * p.1, p.2 q) := fun q =>
    (measurable_fst.const_mul _).prodMk ((measurable_pi_apply q).comp measurable_snd)
  refine h3 (Measure.pi μ) (fun t y q => T q (e q * t) (y q)) (fun y q => I q (y q))
    (fun t y i => ((L (fun q => D q (e q * t) (y q)) i : ℝ) : UnitAddCircle)) b
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hb G hG hG0 a₀ T₀
  · exact Measurable.of_eval fun q => (hF q).meas.comp (hpair q)
  · exact fun t => measurePreserving_pi μ μ fun q => (hF q).mp (e q * t)
  · intro s t
    filter_upwards [hall fun q => (hF q).add (e q * s) (e q * t)] with y hy
    funext q
    rw [mul_add]
    exact hy q
  · filter_upwards [hall fun q => (hF q).zero] with y hy
    funext q
    rw [mul_zero]
    exact hy q
  · refine mixing_pi μ (fun q t => T q (e q * t)) (fun q t => (hF q).mp _) fun q A A' hA hA' => ?_
    exact ((hF q).mix A A' hA hA').comp (tendsto_id.const_mul_atTop (he q))
  · exact measurePreserving_pi μ μ fun q => (hF q).revMp
  · exact Eventually.of_forall fun y => funext fun q => (hF q).revRev _
  · intro t
    filter_upwards [hall fun q => (hF q).rev (e q * t)] with y hy
    funext q
    rw [mul_neg]
    exact hy q
  · exact hcoe.comp (hLm.comp (Measurable.of_eval fun q => (hF q).dispMeas.comp (hpair q)))
  · intro s t
    filter_upwards [hall fun q => (hF q).dispAdd (e q * s) (e q * t)] with y hy
    funext i
    have h4 : (fun q => D q (e q * (s + t)) (y q)) = (fun q => D q (e q * s) (y q)) +
        fun q => D q (e q * t) (T q (e q * s) (y q)) := by
      funext q
      rw [mul_add]
      exact hy q
    rw [h4, map_add, Pi.add_apply, AddCircle.coe_add]
    rfl
  · intro t
    filter_upwards [hall fun q => (hF q).dispRev (e q * t)] with y hy
    funext i
    have h4 : (fun q => D q (e q * t) (I q (y q))) = fun q => D q (e q * -t) (y q) := by
      funext q
      rw [mul_neg]
      exact hy q
    simp only [h4]

/-- A point of a product in given sets of positive measure that has properties of almost all points. -/
theorem vrot_exists_point {Q : Type*} [Fintype Q] {Y : Q → Type*} [∀ q, MeasurableSpace (Y q)]
    (μ : ∀ q, Measure (Y q)) [∀ q, IsProbabilityMeasure (μ q)] {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (μ' : Measure X) [SFinite μ'] [μ'.IsOpenPosMeasure] {U : ∀ q, Set (Y q)}
    (hU : ∀ q, μ q (U q) ≠ 0) {C : Set X} {g₀ : X} (hC : C ∈ 𝓝 g₀) {P : (∀ q, Y q) × X → Prop}
    (hP : ∀ᵐ p ∂((Measure.pi μ).prod μ'), P p) {R : ∀ q, Y q → Prop}
    (hR : ∀ q, ∀ᵐ z ∂μ q, R q z) :
    ∃ (y : ∀ q, Y q) (g : X), g ∈ C ∧ (∀ q, y q ∈ U q) ∧ (∀ q, R q (y q)) ∧ P (y, g) := by
  have h1 : ∀ᵐ y ∂Measure.pi μ, ∀ q, R q (y q) := ae_all_iff.2 fun q =>
    (Measure.quasiMeasurePreserving_eval μ q).tendsto_ae.eventually (hR q)
  have h2 : ∀ᵐ p ∂((Measure.pi μ).prod μ'), ∀ q, R q (p.1 q) :=
    Measure.quasiMeasurePreserving_fst.ae h1
  have h3 : ((Measure.pi μ).prod μ') ((univ.pi U) ×ˢ C) ≠ 0 := by
    rw [Measure.prod_prod, Measure.pi_pi]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun q _ => hU q)
      (Measure.measure_pos_of_mem_nhds μ' hC).ne'
  by_contra hcon
  push Not at hcon
  refine h3 (measure_mono_null ?_ (ae_iff.1 (hP.and h2)))
  rintro ⟨y, g⟩ ⟨hy, hg⟩ ⟨h4, h5⟩
  exact hcon y g hg (fun q => hy q (mem_univ q)) h5 h4

end Product

/-! ### One smaller system -/

section Factor

variable {κ : Type*} [Fintype κ] [LinearOrder κ] {ν : ℕ} {N : Model κ ν}

/-- The points of the phase space under the states near a given one have positive measure. -/
theorem vrot_image_ne (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card κ) {O : Set N.LState} {y : N.LState}
    (hO : O ∈ 𝓝 y) (hy : y ∈ N.interiorStates) :
    N.uliouville (N.toPhase '' (O ∩ N.interiorStates)) ≠ 0 := by
  intro h0
  have h1 := Tran.ae_lift hν hN (measure_eq_zero_iff_ae_notMem.1 h0)
  have h2 : O ∩ N.interiorStates ∈ 𝓝 y := inter_mem hO (Tran.isOpen_interiorStates.mem_nhds hy)
  have h3 : O ∩ N.interiorStates ⊆ {z | ¬ (z ∈ N.interiorStates →
      N.toPhase z ∉ N.toPhase '' (O ∩ N.interiorStates))} :=
    fun z hz h4 => h4 hz.2 ⟨z, hz, rfl⟩
  exact (Measure.measure_pos_of_mem_nhds (Measure.addHaar : Measure N.LState) h2).ne'
    (measure_mono_null h3 (ae_iff.1 h1))

theorem vrot_exists_interior (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card κ) {p : Conf κ ν}
    (hp : N.UStrict p) : ∃ w : N.velSpace, (p, w) ∈ N.interiorStates := by
  have : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨w, hw⟩ := Avoi.exists_velocity (M := N) hν hN
  exact ⟨w, hp, hw⟩

theorem vrot_target_ne (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card κ) {O : Set (Conf κ ν)} (hO : IsOpen O)
    {p : Conf κ ν} (hp : p ∈ O) (hps : N.UStrict p) :
    N.uliouville {z : N.UPhase | z.1 ∈ N.uproj '' O} ≠ 0 := by
  obtain ⟨w, hw⟩ := vrot_exists_interior hν hN hps
  intro h0
  refine vrot_image_ne hν hN ((hO.preimage continuous_fst).mem_nhds (show (p, w).1 ∈ O from hp)) hw
    (measure_mono_null ?_ h0)
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z.1, hz.1, rfl⟩

theorem vrot_target_measurable {O : Set (Conf κ ν)} (hO : IsOpen O) :
    MeasurableSet {z : N.UPhase | z.1 ∈ N.uproj '' O} :=
  measurable_fst ((QuotientAddGroup.isOpenMap_coe _ hO).measurableSet)

/-- The Liouville measure is a probability measure when there is a strict configuration. -/
theorem vrot_probability (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card κ) {p : Conf κ ν}
    (hp : N.UStrict p) : IsProbabilityMeasure N.uliouville := by
  have h1 := vrot_target_ne hν hN isOpen_univ (mem_univ p) hp
  have h2 : N.uliouville₀ univ ≠ 0 := by
    intro h0
    refine h1 (measure_mono_null (subset_univ _) ?_)
    rw [uliouville, smul_apply, h0, smul_zero]
  refine ⟨?_⟩
  rw [uliouville, smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h2 (Brid.uliouville₀_univ_ne_top N)

/-- A settled system is a mixing flow with a reversal and the displacement of a given ball. -/
theorem vrot_factor (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card κ) {T : ℝ → N.UPhase → N.UPhase}
    (hT : N.IsUBilliardFlow T) (hmix : MixingFlow N.uliouville T) (k₀ : κ) :
    ∃ D : ℝ → N.UPhase → EuclideanSpace ℝ (Fin ν),
      VrotFactor N.uliouville T (fun z : N.UPhase => (z.1, -z.2)) D ∧
        ∀ᵐ z ∂N.uliouville, ∀ q v : ℝ → Conf κ ν, N.IsURegularTrajectoryOn univ q v →
          N.uproj (q 0) = z.1 → v 0 = z.2.1 → ∀ t, D t z = q t k₀ - q 0 k₀ := by
  obtain ⟨h1, h2, h3, h4, D, h5, h6, h7, h8⟩ := exists_displacement hν hN hT k₀
  refine ⟨D, ⟨hT.measurable, h1, h2, ?_, hmix, h3, fun z => ?_, h4, h5, h6, h7⟩, h8⟩
  · filter_upwards [hT.trajectory] with z hz using hz.1
  · simp

/-- The orbit of a lifted state over the orbit of its point of the phase space, together with the
displacement of one ball. -/
theorem vrot_orbit [Nonempty κ] {T : ℝ → N.UPhase → N.UPhase} {k₀ : κ}
    {D : ℝ → N.UPhase → EuclideanSpace ℝ (Fin ν)} {z : N.LState} (hz : z ∈ N.interiorStates)
    (hg : Tran.Good T (N.toPhase z))
    (hD : ∀ q v : ℝ → Conf κ ν, N.IsURegularTrajectoryOn univ q v →
      N.uproj (q 0) = (N.toPhase z).1 → v 0 = (N.toPhase z).2.1 →
        ∀ t, D t (N.toPhase z) = q t k₀ - q 0 k₀) :
    ∀ᵐ t ∂(volume : Measure ℝ), 0 < t → (z.1, z.2.1) ∈ N.regularTo t ∧
      N.uproj (viaeEnd N t (z.1, z.2.1)) = (T (N.massNorm z.2.1 * t) (N.toPhase z)).1 ∧
      viaeEnd N t (z.1, z.2.1) k₀ = z.1 k₀ + D (N.massNorm z.2.1 * t) (N.toPhase z) := by
  obtain ⟨h0, q, v, hreg, ht⟩ := hg
  have hreg' := fun t => (regularOn_iff _ _ _).1 hreg t (mem_univ t)
  have hV : 0 < N.massNorm z.2.1 := Tran.massNorm_pos fun h => hz.2 (Subtype.ext h)
  have h1 : N.uproj (q 0) = N.uproj z.1 := by rw [(ht 0).1, h0]; rfl
  have h2 : -q 0 + z.1 ∈ N.utranslations := QuotientAddGroup.eq.1 h1
  have h3 : v 0 = (N.massNorm z.2.1)⁻¹ • z.2.1 := by rw [(ht 0).2, h0]; rfl
  have h4 := hD q v hreg h1 (by rw [(ht 0).2, h0])
  set q' : ℝ → Conf κ ν := fun u => q (N.massNorm z.2.1 * u + 0) + (-q 0 + z.1) with hq'
  set v' : ℝ → Conf κ ν := fun u => N.massNorm z.2.1 • v (N.massNorm z.2.1 * u + 0) with hv'
  have hr : ∀ t, N.RegularAt q' v' t := fun t =>
    Tran.regularAt_translation h2 (Tran.regularAt_affine hV (hreg' _))
  have hq0 : q' 0 = z.1 := by simp [hq']
  have hv0 : v' 0 = z.2.1 := by
    simp only [hv', mul_zero, add_zero]
    rw [h3, smul_smul, mul_inv_cancel₀ hV.ne', one_smul]
  have hq0s : N.UStrict (q' 0) := by rw [hq0]; exact hz.1
  filter_upwards [Liou.flo_ae_strict hr] with t hts ht0
  obtain ⟨s, l, -, hF, hsT, hend, -⟩ := exists_follows_of_regular ht0
    ((regularOn_iff _ _ _).2 fun τ _ => hr τ) ((ustrict_iff _).1 hq0s).2 ((ustrict_iff _).1 hts).2
  rw [hq0, hv0] at hF hend
  have h5 : viaeEnd N t (z.1, z.2.1) = q' t := by
    have h6 := viaeEnd_follows (x := (z.1, z.2.1)) hz.1 hF
    rw [hsT] at h6
    rw [h6, hend]
  refine ⟨⟨hz.1, s, l, hF, hsT⟩, ?_, ?_⟩
  · rw [h5, ← (ht _).1]
    simp only [hq', add_zero]
    exact Comp.comp_uproj_add h2
  · rw [h5, h4]
    simp only [hq', add_zero, Pi.add_apply, Pi.neg_apply]
    abel

/-- Common translations and drifts of a state that is regular up to the time `t`. -/
theorem vrot_move [Nonempty κ] {t : ℝ} {x : Conf κ ν × Conf κ ν} (h : x ∈ N.regularTo t)
    (c d : EuclideanSpace ℝ (Fin ν)) :
    (x.1 + Avoi.common N c, x.2 + Avoi.common N d) ∈ N.regularTo t ∧
      viaeEnd N t (x.1 + Avoi.common N c, x.2 + Avoi.common N d) =
        viaeEnd N t x + Avoi.common N (c + t • d) := by
  have e1 : ((x.1 + Avoi.common N c) + Avoi.common N (-c),
      (x.2 + Avoi.common N d) + Avoi.common N (-d)) = x := by
    ext1 <;> simp
  have h1 := viae_move (M := N) (t := t) (x := (x.1 + Avoi.common N c, x.2 + Avoi.common N d))
    (c := -c) (d := -d) (by simp only; rw [e1]; exact h)
  simp only at h1
  rw [e1] at h1
  refine ⟨h1.1, ?_⟩
  rw [h1.2, add_assoc, ← map_add]
  have e2 : -c + t • -d + (c + t • d) = 0 := by
    rw [smul_neg]
    abel
  rw [e2, map_zero, add_zero]

end Factor

/-! ### The internal motion -/

section Internal

variable {κ : Type*} [Fintype κ] [LinearOrder κ] {ν : ℕ}

/-- The removal of the common drift as a linear map. -/
@[expose] noncomputable def vrotInt (N : Model κ ν) : Conf κ ν →ₗ[ℝ] Conf κ ν where
  toFun := N.internalFun
  map_add' x y := by
    funext i
    ext s
    change (x + y) i s - _ = (x i s - _) + (y i s - _)
    by_cases hs : s ∈ N.box
    · simp [hs]
    · simp only [hs, ite_false, Pi.add_apply, PiLp.add_apply, mul_add,
        Finset.sum_add_distrib, add_div]
      ring
  map_smul' c x := by
    funext i
    ext s
    change (c • x) i s - _ = c * (x i s - _)
    by_cases hs : s ∈ N.box
    · simp [hs]
    · simp only [hs, ite_false, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
        mul_left_comm _ c, ← Finset.mul_sum, mul_div_assoc]
      ring

variable {N : Model κ ν}

theorem vrotInt_apply (v : Conf κ ν) : vrotInt N v = N.internalFun v := rfl

theorem vrotInt_of_mem {v : Conf κ ν} (hv : v ∈ N.velSpace) : vrotInt N v = v := by
  funext i
  ext s
  change v i s - (if s ∈ N.box then 0 else (∑ j, N.mass j * v j s) / ∑ j, N.mass j) = _
  by_cases hs : s ∈ N.box
  · simp [hs]
  · simp only [hs, ite_false]
    rw [hv s hs, zero_div, sub_zero]

theorem vrotInt_mem [Nonempty κ] (v : Conf κ ν) : vrotInt N v ∈ N.velSpace := (N.internal v).2

theorem vrotInt_common [Nonempty κ] (c : EuclideanSpace ℝ (Fin ν)) :
    vrotInt N (Avoi.common N c) = 0 := by
  have hm : 0 < ∑ i, N.mass i := Finset.sum_pos (fun i _ => N.mass_pos i) Finset.univ_nonempty
  funext i
  ext s
  change Avoi.common N c i s - (if s ∈ N.box then 0 else
    (∑ j, N.mass j * Avoi.common N c j s) / ∑ j, N.mass j) = 0
  simp only [Avoi.common_apply]
  by_cases hs : s ∈ N.box
  · simp [hs]
  · simp only [hs, ite_false, ← Finset.sum_mul]
    rw [mul_div_assoc, mul_div_cancel₀ _ hm.ne', sub_self]

theorem vrotInt_add_common [Nonempty κ] {v : Conf κ ν} (hv : v ∈ N.velSpace)
    (c : EuclideanSpace ℝ (Fin ν)) : vrotInt N (v + Avoi.common N c) = v := by
  rw [map_add, vrotInt_of_mem hv, vrotInt_common, add_zero]

theorem vrotInt_split [Nonempty κ] (v : Conf κ ν) :
    ∃ c : EuclideanSpace ℝ (Fin ν), v - vrotInt N v = Avoi.common N c := by
  obtain ⟨c, hc⟩ := Avoi.internal_add_common (M := N) v
  exact ⟨c, sub_eq_iff_eq_add'.2 hc⟩

/-- A linear functional is represented in the mass inner product. -/
theorem vrot_riesz (N : Model κ ν) (l : Conf κ ν →ₗ[ℝ] ℝ) :
    ∃ w : Conf κ ν, ∀ v, N.massInner w v = l v := by
  let A : Conf κ ν →ₗ[ℝ] Module.Dual ℝ (Conf κ ν) :=
    { toFun := fun w => N.massForm w
      map_add' := fun a b => LinearMap.ext fun v => by
        rw [LinearMap.add_apply, massForm_apply, massForm_apply, massForm_apply, mInner_add_left]
      map_smul' := fun c a => LinearMap.ext fun v => by
        rw [LinearMap.smul_apply, massForm_apply, massForm_apply, mInner_smul_left]
        rfl }
  have hinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have h1 : N.massForm w w = 0 := by
      change A w w = 0
      rw [hw]
      rfl
    rw [massForm_apply] at h1
    exact mInner_self_eq_zero.1 h1
  have hsurj : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 hinj
  obtain ⟨w, hw⟩ := hsurj l
  exact ⟨w, fun v => by rw [← massForm_apply, ← hw]; rfl⟩

end Internal

/-! ### The smaller systems of a type -/

section Family

variable {ι : Type u} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- The indices of the smaller systems: the clusters of at least two balls that are not antipodal pairs,
and the two halves of the antipodal pairs. -/
abbrev VrotIdx (m : TailMode M) : Type u :=
  {V : Finset ι // V ∈ m.parts ∧ V ∉ m.anti ∧ 2 ≤ V.card} ⊕ ({V : Finset ι // V ∈ m.anti} × ℤˣ)

noncomputable scoped instance vrot_fintype (m : TailMode M) : Fintype (VrotIdx m) :=
  Fintype.ofFinite _

variable (m : TailMode M)

/-- The balls of a smaller system. -/
abbrev vrotSet : VrotIdx m → Finset ι
  | .inl V => V.1
  | .inr p => p.1.1

/-- The smaller system. -/
abbrev vrotSys : (q : VrotIdx m) → Model (vrotSet m q) ν
  | .inl V => m.small V.1
  | .inr p => m.torus p.1.1

/-- The part of a vector in a smaller system. -/
noncomputable abbrev vrotMap : (q : VrotIdx m) → Conf ι ν →ₗ[ℝ] Conf (vrotSet m q) ν
  | .inl V => m.proj V.1
  | .inr p => m.half p.1.1 (m.nonempty _ (m.anti_sub p.1.2)) p.2

theorem vrot_nonempty (q : VrotIdx m) : (vrotSet m q).Nonempty := by
  rcases q with V | p
  · exact m.nonempty _ V.2.1
  · exact m.nonempty _ (m.anti_sub p.1.2)

theorem vrot_card (q : VrotIdx m) : 2 ≤ Fintype.card (vrotSet m q) := by
  rw [Fintype.card_coe]
  rcases q with V | p
  · exact V.2.2.2
  · exact (m.anti_pair _ p.1.2).1.ge

instance vrot_nonempty_coe (q : VrotIdx m) : Nonempty (vrotSet m q) :=
  (vrot_nonempty m q).coe_sort

variable {m}

theorem vrot_settled (hν : 1 ≤ ν) (hs : M.SmallerSettled) (hm : m.Proper) (q : VrotIdx m) :
    (vrotSys m q).Settled := by
  rcases q with V | p
  · exact hs V.1 (m.bal V.1) (m.bal_sub V.1) V.2.2.2 (viae_smaller hm V.2.1 V.2.2.1)
  · obtain ⟨hc, hbox, -, -⟩ := m.anti_pair p.1.1 p.1.2
    exact hs p.1.1 M.box subset_rfl hc.ge (Or.inr (hbox ▸ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩))

theorem vrot_strict {Q : Conf ι ν} (h : M.UStrict Q) (q : VrotIdx m) :
    (vrotSys m q).UStrict (vrotMap m q Q) := by
  rcases q with V | p
  · exact viae_proj_strict m V.1 h
  · obtain ⟨hc, hbox, -, -⟩ := m.anti_pair p.1.1 p.1.2
    exact viae_half_strict m _ hc hbox p.2 h

theorem vrot_window {x : Conf ι ν × Conf ι ν} (h : m.HasWindows x) (q : VrotIdx m) :
    (vrotSys m q).HasWindow (vrotMap m q x.1, vrotMap m q x.2) := by
  rcases q with V | p
  · exact h.1 V.1 V.2.1 V.2.2.2 V.2.2.1
  · exact h.2 p.1.1 p.1.2 _ p.2

theorem vrot_half_mem (p : {V : Finset ι // V ∈ m.anti} × ℤˣ) (Q : Conf ι ν) :
    vrotMap m (.inr p) Q ∈ (vrotSys m (.inr p)).velSpace := by
  obtain ⟨hc, -, -, hmass⟩ := m.anti_pair p.1.1 p.1.2
  exact viae_half_mem m _ hc hmass p.2 Q

/-- The internal parts in the smaller systems can be prescribed, while the drifts and the single balls are
kept. -/
theorem vrot_glue (v : Conf ι ν) (a : ∀ q : VrotIdx m, Conf (vrotSet m q) ν) :
    ∃ v' : Conf ι ν, (∀ q, vrotMap m q v' = vrotInt (vrotSys m q) (a q) +
      (vrotMap m q v - vrotInt (vrotSys m q) (vrotMap m q v))) ∧
        ∀ V ∈ m.parts, V.card < 2 → ∀ i ∈ V, v' i = v i := by
  have h1 : ∀ V : Finset ι, ∃ u : Conf ι ν, V ∈ m.parts →
      (∀ h : V ∈ m.parts ∧ V ∉ m.anti ∧ 2 ≤ V.card, vrotMap m (.inl ⟨V, h⟩) u =
        vrotInt (vrotSys m (.inl ⟨V, h⟩)) (a (.inl ⟨V, h⟩)) + (vrotMap m (.inl ⟨V, h⟩) v -
          vrotInt (vrotSys m (.inl ⟨V, h⟩)) (vrotMap m (.inl ⟨V, h⟩) v))) ∧
      (∀ (h : V ∈ m.anti) (b : ℤˣ), vrotMap m (.inr (⟨V, h⟩, b)) u =
        vrotInt (vrotSys m (.inr (⟨V, h⟩, b))) (a (.inr (⟨V, h⟩, b)))) ∧
      (V.card < 2 → ∀ i ∈ V, u i = v i) := by
    intro V
    by_cases hV : V ∈ m.parts
    swap
    · exact ⟨0, fun h => absurd h hV⟩
    by_cases ha : V ∈ m.anti
    · obtain ⟨hc, -, -, hmass⟩ := m.anti_pair V ha
      have hVn := m.nonempty V (m.anti_sub ha)
      have : Nonempty V := hVn.coe_sort
      obtain ⟨u, hu⟩ := viae_half_exists m hVn hc hmass (y := fun b =>
        vrotInt (vrotSys m (.inr (⟨V, ha⟩, b))) (a (.inr (⟨V, ha⟩, b)))) fun b =>
          vrotInt_mem (N := vrotSys m (.inr (⟨V, ha⟩, b))) _
      exact ⟨u, fun _ => ⟨fun h => absurd ha h.2.1, fun h b => hu b, fun h => by omega⟩⟩
    · by_cases hc : 2 ≤ V.card
      · obtain ⟨u, -, hu⟩ := viae_proj_extend m V 0
          (vrotInt (vrotSys m (.inl ⟨V, hV, ha, hc⟩)) (a (.inl ⟨V, hV, ha, hc⟩)) +
            (vrotMap m (.inl ⟨V, hV, ha, hc⟩) v - vrotInt (vrotSys m (.inl ⟨V, hV, ha, hc⟩))
              (vrotMap m (.inl ⟨V, hV, ha, hc⟩) v)))
        exact ⟨u, fun _ => ⟨fun h => hu, fun h => absurd h ha, fun h => by omega⟩⟩
      · exact ⟨v, fun _ => ⟨fun h => absurd h.2.2 hc, fun h => absurd h ha, fun _ i _ => rfl⟩⟩
  choose u hu using h1
  obtain ⟨Q, hQ⟩ := viae_glue m u
  refine ⟨Q, fun q => ?_, fun V hV hc i hi => ?_⟩
  · rcases q with ⟨V, h⟩ | ⟨⟨V, h⟩, b⟩
    · rw [← (hu V h.1).1 h]
      exact viae_proj_congr m (hQ V h.1)
    · have h2 : vrotInt (vrotSys m (.inr (⟨V, h⟩, b))) (vrotMap m (.inr (⟨V, h⟩, b)) v) =
          vrotMap m (.inr (⟨V, h⟩, b)) v := vrotInt_of_mem (vrot_half_mem _ v)
      rw [h2, sub_self, add_zero, ← (hu V (m.anti_sub h)).2.1 h b]
      exact viae_half_congr m _ b (hQ V (m.anti_sub h))
  · rw [hQ V hV i hi]
    exact (hu V hV).2.2 hc i hi

/-- The parts in the smaller systems and the single balls control a vector. -/
theorem vrot_norm_le {u : Conf ι ν} {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ q : VrotIdx m, ‖vrotMap m q u‖ ≤ ε)
    (h' : ∀ V ∈ m.parts, V.card < 2 → ∀ i ∈ V, u i = 0) : ‖u‖ ≤ 2 * ε := by
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_
  obtain ⟨V, hV, hi⟩ := m.cover i
  rcases Nat.lt_or_ge V.card 2 with hc | hc
  · rw [h' V hV hc i hi, norm_zero]
    linarith
  by_cases ha : V ∈ m.anti
  · obtain ⟨hc2, -, -, -⟩ := m.anti_pair V ha
    have hVn := m.nonempty V (m.anti_sub ha)
    have h1 : ∀ b : ℤˣ, ‖m.half V hVn b u (viaeFst hVn)‖ ≤ ε := fun b =>
      (norm_le_pi_norm _ _).trans (h (.inr (⟨V, ha⟩, b)))
    rcases viae_pair_cases hVn hc2 ⟨i, hi⟩ with h2 | h2
    · have h3 : i = V.min' hVn := congrArg Subtype.val h2
      rw [h3, ← viae_half_sum m hVn u]
      linarith [norm_add_le (m.half V hVn 1 u (viaeFst hVn)) (m.half V hVn (-1) u (viaeFst hVn)),
        h1 1, h1 (-1)]
    · have h3 : i = V.max' hVn := congrArg Subtype.val h2
      have h4 : u i = Kind.signDiag (m.par V) (m.half V hVn (-1) u (viaeFst hVn) -
          m.half V hVn 1 u (viaeFst hVn)) := by
        ext s
        rw [Kind.signDiag_apply, PiLp.sub_apply, viae_half_fst, viae_half_fst, h3]
        simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg]
        linear_combination (-(u (V.max' hVn) s)) * unit_sq (m.par V s)
      rw [h4, Kind.norm_signDiag]
      linarith [norm_sub_le (m.half V hVn (-1) u (viaeFst hVn)) (m.half V hVn 1 u (viaeFst hVn)),
        h1 1, h1 (-1)]
  · have h1 : u i = Kind.signDiag (viaeSign m V i) (m.proj V u ⟨i, hi⟩) := by
      ext s
      rw [Kind.signDiag_apply, viae_proj_apply, ← mul_assoc, unit_sq, one_mul]
    rw [h1, Kind.norm_signDiag]
    have h2 : ‖m.proj V u‖ ≤ ε := h (.inl ⟨V, hV, ha, hc⟩)
    linarith [norm_le_pi_norm (m.proj V u) ⟨i, hi⟩]

/-! ### The regularity and the end position in terms of the smaller systems -/

theorem vrot_regularTo {t : ℝ} (ht : 0 < t) {x : Conf ι ν × Conf ι ν}
    (h : ∀ q : VrotIdx m, (vrotMap m q x.1, vrotMap m q x.2) ∈ (vrotSys m q).regularTo t) :
    m.RegularTo t x := by
  refine ⟨fun V hV ha => ?_, fun V ha hV b => h (.inr (⟨V, ha⟩, b))⟩
  rcases Nat.lt_or_ge V.card 2 with hc | hc
  · have : Subsingleton V := Finset.card_le_one_iff_subsingleton_coe.1 (by omega)
    exact viae_single_regularTo ht _
  · exact h (.inl ⟨V, hV, ha, hc⟩)

theorem vrot_end {t : ℝ} {x : Conf ι ν × Conf ι ν} {Q : Conf ι ν} (hR : m.RegularTo t x)
    (hQ : m.EndsAt t x Q) (q : VrotIdx m) :
    vrotMap m q Q = viaeEnd (vrotSys m q) t (vrotMap m q x.1, vrotMap m q x.2) := by
  rcases q with V | p
  · exact (hQ.1 V.1 V.2.1 V.2.2.1).trans (viaeEnd_eq (hR.1 V.1 V.2.1 V.2.2.1)).symm
  · exact (hQ.2 p.1.1 p.1.2 _ p.2).trans (viaeEnd_eq (hR.2 p.1.1 p.1.2 _ p.2)).symm

/-- A single ball moves on a straight line. -/
theorem vrot_end_single {t : ℝ} (ht : 0 < t) {x : Conf ι ν × Conf ι ν} {Q : Conf ι ν}
    (hR : m.RegularTo t x) (hQ : m.EndsAt t x Q) {V : Finset ι} (hV : V ∈ m.parts)
    (ha : V ∉ m.anti) (hc : V.card < 2) : m.proj V Q = m.proj V x.1 + t • m.proj V x.2 := by
  have : Nonempty V := (m.nonempty V hV).coe_sort
  have : Subsingleton V := Finset.card_le_one_iff_subsingleton_coe.1 (by omega)
  have h : ∀ p : Conf V ν, (m.small V).UStrict p := fun p c => absurd (Subsingleton.elim _ _) c.e.ne
  have hF : Follows (M := m.small V) (m.proj V x.1) (m.proj V x.2) t [] := ⟨ht, fun _ _ => h _⟩
  have h1 := viaeEnd_follows (M := m.small V) (x := (m.proj V x.1, m.proj V x.2)) (h _) hF
  rw [stab_totalTime_nil] at h1
  rw [hQ.1 V hV ha, ← viaeEnd_eq (hR.1 V hV ha), h1]
  rfl

end Family

/-! ### The observed coordinates -/

section Probe

variable {ι : Type u} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- The coordinates that are observed on the axes in `S`: on an axis with walls the position of the first
ball of the cluster `V₁`, on an axis without walls its position relative to the first ball of `V₂`.
On the axes with walls the cluster `V₁` moves with a constant mean velocity. -/
structure VrotProbe (m : TailMode M) where
  /-- the first cluster -/
  V₁ : Finset ι
  /-- the second cluster -/
  V₂ : Finset ι
  /-- the axes -/
  S : Finset (Fin ν)
  mem₁ : V₁ ∈ m.parts
  mem₂ : V₂ ∈ m.parts
  anti₁ : ∀ s ∈ S, V₁ ∉ m.anti
  box : ∀ s ∈ S, s ∈ M.box → s ∈ m.bal V₁ ∨ V₁.card < 2
  free : ∀ s ∈ S, s ∉ M.box → V₁ ≠ V₂ ∧ V₂ ∉ m.anti

variable {m : TailMode M}

variable (m) in
/-- The first ball of a cluster. -/
abbrev vrotRef {V : Finset ι} (hV : V ∈ m.parts) : V := viaeFst (m.nonempty V hV)

variable (m) in
/-- The position of the first ball of a cluster, with its signs. -/
@[expose] noncomputable def vrotAt {V : Finset ι} (hV : V ∈ m.parts) :
    Conf ι ν →ₗ[ℝ] EuclideanSpace ℝ (Fin ν) :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : V => EuclideanSpace ℝ (Fin ν)) (vrotRef m hV)).comp
    (m.proj V)

variable (m) in
/-- The mean velocity of a cluster. -/
@[expose] noncomputable def vrotDrift {V : Finset ι} (hV : V ∈ m.parts) :
    Conf ι ν →ₗ[ℝ] EuclideanSpace ℝ (Fin ν) :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : V => EuclideanSpace ℝ (Fin ν)) (vrotRef m hV)).comp
    (m.proj V - if 2 ≤ V.card then (vrotInt (m.small V)).comp (m.proj V) else 0)

variable (m) in
/-- The entry of a cluster of at least two balls in a family over all smaller systems. -/
@[expose] noncomputable def vrotSel (V : Finset ι) :
    (VrotIdx m → EuclideanSpace ℝ (Fin ν)) →ₗ[ℝ] EuclideanSpace ℝ (Fin ν) :=
  if h : V ∈ m.parts ∧ V ∉ m.anti ∧ 2 ≤ V.card then LinearMap.proj (Sum.inl ⟨V, h⟩) else 0

variable (F : VrotProbe m)

/-- The observed coordinates, in units of the periods, for the contributions of the two clusters. -/
@[expose] noncomputable def VrotProbe.comb {X : Type*} [AddCommGroup X] [Module ℝ X]
    (f₁ f₂ : X →ₗ[ℝ] EuclideanSpace ℝ (Fin ν)) : X →ₗ[ℝ] (F.S → ℝ) where
  toFun x := fun s => (f₁ x s - if (s : Fin ν) ∈ M.box then 0 else f₂ x s) / M.period s
  map_add' x y := by
    funext s
    by_cases hs : (s : Fin ν) ∈ M.box
    · simp [hs, add_div]
    · simp only [map_add, PiLp.add_apply, hs, ite_false, Pi.add_apply]
      ring
  map_smul' c x := by
    funext s
    by_cases hs : (s : Fin ν) ∈ M.box
    · simp [hs, mul_div_assoc]
    · simp only [map_smul, PiLp.smul_apply, smul_eq_mul, hs, ite_false, Pi.smul_apply,
        RingHom.id_apply]
      ring

theorem VrotProbe.comb_apply {X : Type*} [AddCommGroup X] [Module ℝ X]
    (f₁ f₂ : X →ₗ[ℝ] EuclideanSpace ℝ (Fin ν)) (x : X) (s : F.S) :
    F.comb f₁ f₂ x s = (f₁ x s - if (s : Fin ν) ∈ M.box then 0 else f₂ x s) / M.period s := rfl

/-- The observed coordinates of a position. -/
@[expose] noncomputable def VrotProbe.obs : Conf ι ν →ₗ[ℝ] (F.S → ℝ) :=
  F.comb (vrotAt m F.mem₁) (vrotAt m F.mem₂)

/-- The drift of the observed coordinates. -/
@[expose] noncomputable def VrotProbe.drift : Conf ι ν →ₗ[ℝ] (F.S → ℝ) :=
  F.comb (vrotDrift m F.mem₁) (vrotDrift m F.mem₂)

/-- The displacement of the observed coordinates as a function of the displacements of the first balls. -/
@[expose] noncomputable def VrotProbe.sel :
    (VrotIdx m → EuclideanSpace ℝ (Fin ν)) →ₗ[ℝ] (F.S → ℝ) :=
  F.comb (vrotSel m F.V₁) (vrotSel m F.V₂)

/-- The vector with given observed coordinates. -/
@[expose] noncomputable def VrotProbe.vec : (F.S → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin ν) where
  toFun r := WithLp.toLp 2 fun s => if h : s ∈ F.S then r ⟨s, h⟩ * M.period s else 0
  map_add' r r' := by
    ext s
    by_cases h : s ∈ F.S <;> simp [h, add_mul]
  map_smul' c r := by
    ext s
    by_cases h : s ∈ F.S <;> simp [h, mul_assoc]

theorem VrotProbe.vec_apply (r : F.S → ℝ) (s : Fin ν) :
    F.vec r s = if h : s ∈ F.S then r ⟨s, h⟩ * M.period s else 0 := rfl

/-- A translation of the cluster `V₁` with given observed coordinates. -/
@[expose] noncomputable def VrotProbe.move : (F.S → ℝ) →ₗ[ℝ] Conf ι ν where
  toFun r := fun i => if i ∈ F.V₁ then Kind.signDiag (viaeSign m F.V₁ i) (F.vec r) else 0
  map_add' r r' := by
    funext i
    by_cases h : i ∈ F.V₁ <;> simp [h]
  map_smul' c r := by
    funext i
    by_cases h : i ∈ F.V₁ <;> simp [h]

theorem VrotProbe.move_off (r : F.S → ℝ) {i : ι} (h : i ∉ F.V₁) : F.move r i = 0 := ite_eq_right h

theorem VrotProbe.proj_move (r : F.S → ℝ) (k : F.V₁) : m.proj F.V₁ (F.move r) k = F.vec r := by
  ext s
  have h : F.move r k = Kind.signDiag (viaeSign m F.V₁ k) (F.vec r) := ite_eq_left k.2
  rw [viae_proj_apply, h, Kind.signDiag_apply, ← mul_assoc, unit_sq, one_mul]

theorem VrotProbe.move_disjoint (r : F.S → ℝ) {V : Finset ι} (hV : V ∈ m.parts) (hne : V ≠ F.V₁) :
    ∀ i ∈ V, F.move r i = (0 : Conf ι ν) i := fun _ hi =>
  F.move_off r fun h => Finset.disjoint_left.1 (m.disjoint V hV F.V₁ F.mem₁ hne) hi h

theorem VrotProbe.vec_box (r : F.S → ℝ) (hc : 2 ≤ F.V₁.card) {s : Fin ν}
    (hs : s ∈ (m.small F.V₁).box) : F.vec r s = 0 := by
  rw [F.vec_apply]
  refine dite_eq_right fun h => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hs
  rcases F.box s h h1 with h3 | h3
  · exact h2 h3
  · omega

theorem VrotProbe.proj_move_common [Nonempty F.V₁] (r : F.S → ℝ) (hc : 2 ≤ F.V₁.card) :
    m.proj F.V₁ (F.move r) = Avoi.common (m.small F.V₁) (F.vec r) := by
  funext k
  ext s
  rw [F.proj_move, Avoi.common_apply]
  by_cases hs : s ∈ (m.small F.V₁).box
  · rw [ite_eq_left hs, F.vec_box r hc hs]
  · rw [ite_eq_right hs]

/-- The translation of the cluster is invisible in all smaller systems. -/
theorem VrotProbe.map_move (r : F.S → ℝ) (q : VrotIdx m) :
    ∃ c, vrotMap m q (F.move r) = Avoi.common (vrotSys m q) c := by
  rcases q with ⟨V, hV⟩ | ⟨⟨V, hV⟩, b⟩
  · by_cases h : V = F.V₁
    · subst h
      have : Nonempty F.V₁ := (m.nonempty _ F.mem₁).coe_sort
      exact ⟨F.vec r, F.proj_move_common r hV.2.2⟩
    · refine ⟨0, ?_⟩
      rw [map_zero]
      exact (viae_proj_congr m (F.move_disjoint r hV.1 h)).trans (map_zero _)
  · refine ⟨0, ?_⟩
    rw [map_zero]
    refine (viae_half_congr m _ b (q' := 0) ?_).trans (map_zero _)
    by_cases h : V = F.V₁
    · have h1 : F.vec r = 0 := by
        ext s
        rw [F.vec_apply]
        exact dite_eq_right fun h2 => F.anti₁ s h2 (h ▸ hV)
      intro i hi
      change (if i ∈ F.V₁ then Kind.signDiag (viaeSign m F.V₁ i) (F.vec r) else 0) = 0
      rw [h1, map_zero, ite_self]
    · exact F.move_disjoint r (m.anti_sub hV) h

theorem VrotProbe.comb_eq {X : Type*} [AddCommGroup X] [Module ℝ X]
    {f₁ f₂ : X →ₗ[ℝ] EuclideanSpace ℝ (Fin ν)} {x : X} {r : F.S → ℝ} (h₁ : f₁ x = F.vec r)
    (h₂ : F.V₁ ≠ F.V₂ → f₂ x = 0) : F.comb f₁ f₂ x = r := by
  funext s
  have h1 : F.vec r s = r s * M.period s := by
    rw [F.vec_apply]
    exact dite_eq_left s.2
  have h2 : (if (s : Fin ν) ∈ M.box then 0 else f₂ x s) = 0 := by
    by_cases hs : (s : Fin ν) ∈ M.box
    · exact ite_eq_left hs
    · rw [ite_eq_right hs, h₂ (F.free s s.2 hs).1]
      rfl
  rw [F.comb_apply, h₁, h1, h2, sub_zero, mul_div_cancel_right₀ _ (Brid.period_pos M s).ne']

theorem VrotProbe.obs_move (r : F.S → ℝ) : F.obs (F.move r) = r := by
  refine F.comb_eq (F.proj_move r _) fun h => ?_
  change m.proj F.V₂ (F.move r) (vrotRef m F.mem₂) = 0
  rw [viae_proj_congr m (F.move_disjoint r F.mem₂ h.symm), map_zero]
  rfl

theorem VrotProbe.drift_move (r : F.S → ℝ) : F.drift (F.move r) = r := by
  have : Nonempty F.V₁ := (m.nonempty _ F.mem₁).coe_sort
  refine F.comb_eq ?_ fun h => ?_
  · unfold vrotDrift
    by_cases hc : 2 ≤ F.V₁.card
    · rw [ite_eq_left hc, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        F.proj_move_common r hc, vrotInt_common, sub_zero, ← F.proj_move_common r hc]
      exact F.proj_move r _
    · rw [ite_eq_right hc, sub_zero]
      exact F.proj_move r _
  · have h1 : m.proj F.V₂ (F.move r) = 0 := by
      rw [viae_proj_congr m (F.move_disjoint r F.mem₂ h.symm), map_zero]
    unfold vrotDrift
    split_ifs
    · rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.comp_apply, h1, map_zero, sub_zero,
        map_zero]
    · rw [sub_zero, LinearMap.comp_apply, h1, map_zero]

theorem vrot_proj_common [Nonempty ι] {V : Finset ι} [Nonempty V] (c : EuclideanSpace ℝ (Fin ν)) :
    ∃ c' : EuclideanSpace ℝ (Fin ν), (∀ s, c' s = if s ∈ M.box then 0 else c s) ∧
      m.proj V (Avoi.common M c) = Avoi.common (m.small V) c' := by
  refine ⟨WithLp.toLp 2 fun s => if s ∈ M.box then 0 else c s, fun s => rfl, ?_⟩
  funext k
  ext s
  rw [viae_proj_apply, Avoi.common_apply, Avoi.common_apply]
  by_cases hs : s ∈ M.box
  · simp [hs]
  · have h1 : s ∉ (m.small V).box := fun h => hs (Finset.mem_sdiff.1 h).1
    have h2 : viaeSign m V k s = 1 := ite_eq_right fun h => hs (m.bal_sub V h)
    simp [hs, h1, h2]

theorem vrotDrift_common [Nonempty ι] {V : Finset ι} (hV : V ∈ m.parts)
    (c : EuclideanSpace ℝ (Fin ν)) (s : Fin ν) :
    vrotDrift m hV (Avoi.common M c) s = if s ∈ M.box then 0 else c s := by
  have : Nonempty V := (m.nonempty _ hV).coe_sort
  obtain ⟨c', h1, h2⟩ := vrot_proj_common (m := m) (V := V) c
  have h3 : vrotDrift m hV (Avoi.common M c) = m.proj V (Avoi.common M c) (vrotRef m hV) := by
    unfold vrotDrift
    split_ifs
    · rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.comp_apply, h2, vrotInt_common,
        sub_zero]
      rfl
    · rw [sub_zero]
      rfl
  rw [h3, viae_proj_apply, Avoi.common_apply]
  by_cases hs : s ∈ M.box
  · simp [hs]
  · have h2 : viaeSign m V (vrotRef m hV) s = 1 := ite_eq_right fun h => hs (m.bal_sub V h)
    simp [hs, h2]

theorem VrotProbe.drift_common [Nonempty ι] (c : EuclideanSpace ℝ (Fin ν)) :
    F.drift (Avoi.common M c) = 0 := by
  funext s
  rw [VrotProbe.drift, F.comb_apply, vrotDrift_common, vrotDrift_common]
  by_cases hs : (s : Fin ν) ∈ M.box <;> simp [hs]

theorem vrot_baryVel_congr {V : Finset ι} {σ σ' : Fin ν → ι → ℤˣ} {s : Fin ν}
    (h : ∀ i ∈ V, σ s i = σ' s i) (v : Conf ι ν) : baryVel M V σ v s = baryVel M V σ' v s := by
  unfold baryVel
  exact congrArg _ (Finset.sum_congr rfl fun i hi => by rw [h i hi])

/-- The drift of a cluster is its mean signed velocity. -/
theorem vrotDrift_eq {V : Finset ι} (hV : V ∈ m.parts) {s : Fin ν}
    (hs : s ∈ M.box → s ∈ m.bal V ∨ V.card < 2) (v : Conf ι ν) :
    vrotDrift m hV v s = baryVel M V (fun s i => viaeSign m V i s) v s := by
  have : Nonempty V := (m.nonempty _ hV).coe_sort
  have hpos : 0 < ∑ j : V, (m.small V).mass j :=
    Finset.sum_pos (fun j _ => (m.small V).mass_pos j) Finset.univ_nonempty
  have h1 : baryVel M V (fun s i => viaeSign m V i s) v s =
      (∑ j : V, (m.small V).mass j)⁻¹ * ∑ j : V, (m.small V).mass j * m.proj V v j s := by
    unfold baryVel clusterMass
    rw [← Finset.sum_coe_sort V, ← Finset.sum_coe_sort V]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    rw [viae_proj_apply]
    rfl
  rw [h1]
  by_cases hc : 2 ≤ V.card
  · have hbox : s ∉ (m.small V).box := fun h => by
      have h2 := Finset.mem_sdiff.1 h
      exact (hs h2.1).elim h2.2 (not_lt.2 hc)
    unfold vrotDrift
    rw [ite_eq_left hc]
    change m.proj V v (vrotRef m hV) s - (m.small V).internalFun (m.proj V v) (vrotRef m hV) s = _
    rw [Bneu.bneu_internal_apply, ite_eq_right hbox, sub_sub_cancel, div_eq_inv_mul]
  · have hsub : Subsingleton V := Finset.card_le_one_iff_subsingleton_coe.1 (by omega)
    unfold vrotDrift
    rw [ite_eq_right hc, sub_zero]
    change m.proj V v (vrotRef m hV) s = _
    have h2 : ∀ j : V, m.proj V v j s = m.proj V v (vrotRef m hV) s := fun j => by
      rw [Subsingleton.elim j (vrotRef m hV)]
    simp only [h2]
    rw [← Finset.sum_mul, inv_mul_cancel_left₀ hpos.ne']

/-- A vector that represents a nontrivial integer combination of the drifts defines a resonance
hyperplane. -/
theorem VrotProbe.isResonance (hm : m.Proper) {n : F.S → ℤ} (hn : n ≠ 0) {w : Conf ι ν}
    (hw : ∀ v, M.massInner w v = ∑ s, (n s : ℝ) * F.drift v s) :
    M.IsResonance (M.velSpace ⊓ LinearMap.ker (M.massForm w)) := by
  classical
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.1 hn
  let N : Fin ν → ℤ := fun s => if h : s ∈ F.S then n ⟨s, h⟩ else 0
  have hN : ∀ s : F.S, N s = n s := fun s => dite_eq_left s.2
  have hN0 : ∀ s ∉ F.S, N s = 0 := fun s hs => dite_eq_right hs
  let σ : Fin ν → ι → ℤˣ := fun s i => viaeSign m F.V₁ i s
  have hσ : ∀ s ∉ M.box, ∀ V i, viaeSign m V i s = 1 := fun s hs V i =>
    ite_eq_right fun h => hs (m.bal_sub V h)
  refine Or.inl ⟨m.parts, σ, fun V s => (if V = F.V₁ then N s else 0) +
    if V = F.V₂ then (if s ∈ M.box then 0 else -N s) else 0,
    ⟨m.nonempty, m.disjoint, m.cover, hm.1⟩, fun s hs => ⟨fun i => hσ s hs _ i, ?_⟩, ⟨F.V₁, F.mem₁, s₀, ?_⟩, fun v => ?_⟩
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' _ _ _, Finset.sum_ite_eq' _ _ _,
      ite_eq_left F.mem₁, ite_eq_left F.mem₂, ite_eq_right hs]
    ring
  · have h1 : N s₀ ≠ 0 := by rw [hN]; exact hs₀
    by_cases hs : (s₀ : Fin ν) ∈ M.box
    · simpa [hs] using h1
    · have h2 := (F.free s₀ s₀.2 hs).1
      simpa [hs, h2] using h1
  · rw [Submodule.mem_inf, LinearMap.mem_ker, massForm_apply, hw]
    refine and_congr_right fun _ => ?_
    have h1 : ∑ V ∈ m.parts, ∑ s, (((if V = F.V₁ then N s else 0) +
          if V = F.V₂ then (if s ∈ M.box then 0 else -N s) else 0 : ℤ) : ℝ) *
            (baryVel M V σ v s / M.period s) =
        ∑ s, (N s : ℝ) * ((baryVel M F.V₁ σ v s -
          if s ∈ M.box then 0 else baryVel M F.V₂ σ v s) / M.period s) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      have h2 : ∀ V ∈ m.parts, (((if V = F.V₁ then N s else 0) +
          if V = F.V₂ then (if s ∈ M.box then 0 else -N s) else 0 : ℤ) : ℝ) *
            (baryVel M V σ v s / M.period s) =
          (if V = F.V₁ then (N s : ℝ) * (baryVel M V σ v s / M.period s) else 0) +
          if V = F.V₂ then (if s ∈ M.box then 0 else -(N s : ℝ) *
            (baryVel M V σ v s / M.period s)) else 0 := by
        intro V _
        split_ifs <;> push_cast <;> ring
      rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_ite_eq' _ _ _,
        Finset.sum_ite_eq' _ _ _, ite_eq_left F.mem₁, ite_eq_left F.mem₂]
      split_ifs <;> ring
    have h3 : ∑ s, (N s : ℝ) * ((baryVel M F.V₁ σ v s -
          if s ∈ M.box then 0 else baryVel M F.V₂ σ v s) / M.period s) =
        ∑ s : F.S, (n s : ℝ) * F.drift v s := by
      rw [← Finset.sum_subset (Finset.subset_univ F.S) fun s _ hs => by rw [hN0 s hs]; simp,
        ← Finset.sum_coe_sort F.S]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hN, VrotProbe.drift, F.comb_apply, vrotDrift_eq F.mem₁ (F.box s s.2)]
      by_cases hs : (s : Fin ν) ∈ M.box
      · rw [ite_eq_left hs, ite_eq_left hs]
      · rw [ite_eq_right hs, ite_eq_right hs, vrotDrift_eq F.mem₂ fun h => absurd h hs,
          vrot_baryVel_congr (V := F.V₂) (σ := σ) (σ' := fun s i => viaeSign m F.V₂ i s)
            fun i _ => (hσ s hs _ i).trans (hσ s hs _ i).symm]
    rw [h1, h3]

/-- An integer combination of the drifts is given by a vector in the space of the velocities without a
common drift. -/
theorem VrotProbe.exists_resonance {n : F.S → ℤ} (hn : n ≠ 0) :
    ∃ w ∈ M.velSpace, w ≠ 0 ∧ ∀ v, M.massInner w v = ∑ s, (n s : ℝ) * F.drift v s := by
  have : Nonempty ι := ⟨(m.nonempty _ F.mem₁).choose⟩
  let l : Conf ι ν →ₗ[ℝ] ℝ :=
    (∑ s, (n s : ℝ) • LinearMap.proj (R := ℝ) (φ := fun _ : F.S => ℝ) s).comp F.drift
  have hl : ∀ v, l v = ∑ s, (n s : ℝ) * F.drift v s := fun v => by
    simp [l]
  obtain ⟨w, hw⟩ := vrot_riesz M l
  refine ⟨w, fun s hs => ?_, fun h0 => hn ?_, fun v => (hw v).trans (hl v)⟩
  · have h1 := (hw (Avoi.common M (EuclideanSpace.single s 1))).trans (hl _)
    rw [F.drift_common] at h1
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have h2 : Avoi.common M (EuclideanSpace.single s (1 : ℝ)) i = EuclideanSpace.single s (1 : ℝ) := by
      ext s'
      rw [Avoi.common_apply]
      by_cases h3 : s' ∈ M.box
      · have h4 : s' ≠ s := fun h => hs (h ▸ h3)
        simp [h3, h4]
      · simp [h3]
    rw [h2, EuclideanSpace.inner_single_right]
    simp
  · have h1 := (hw (F.move fun s => (n s : ℝ))).trans (hl _)
    rw [h0, mInner_zero_left, F.drift_move] at h1
    funext s
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => mul_self_nonneg (n s : ℝ)).1 h1.symm s
      (Finset.mem_univ s)
    exact_mod_cast mul_self_eq_zero.1 h2

/-! ### The motion of the observed coordinates -/

variable (m) in
/-- The first ball of a smaller system. -/
abbrev vrotFirst (q : VrotIdx m) : vrotSet m q := viaeFst (vrot_nonempty m q)

/-- The motion of the first ball of a cluster. -/
theorem vrot_motion {t : ℝ} (ht : 0 < t) {v : Conf ι ν} {x : Conf ι ν × Conf ι ν} {Q : Conf ι ν}
    (hR : m.RegularTo t x) (hQ : m.EndsAt t x Q)
    (hsing : ∀ V ∈ m.parts, V.card < 2 → ∀ i ∈ V, x.2 i = v i)
    {Δ : VrotIdx m → EuclideanSpace ℝ (Fin ν)}
    (hΔ : ∀ q, vrotMap m q Q (vrotFirst m q) = vrotMap m q x.1 (vrotFirst m q) + Δ q +
      t • (vrotMap m q v - vrotInt (vrotSys m q) (vrotMap m q v)) (vrotFirst m q))
    {V : Finset ι} (hV : V ∈ m.parts) (ha : V ∉ m.anti) :
    vrotAt m hV Q = vrotAt m hV x.1 + vrotSel m V Δ + t • vrotDrift m hV v := by
  rcases Nat.lt_or_ge V.card 2 with hc | hc
  · have h1 : vrotSel m V Δ = 0 := by
      unfold vrotSel
      rw [dite_eq_right fun h => by omega]
      rfl
    have h2 : vrotDrift m hV v = m.proj V v (vrotRef m hV) := by
      unfold vrotDrift
      rw [ite_eq_right (by omega), sub_zero]
      rfl
    rw [h1, h2, add_zero]
    change m.proj V Q _ = _
    rw [vrot_end_single ht hR hQ hV ha hc, viae_proj_congr m (hsing V hV hc)]
    rfl
  · have h1 : vrotSel m V Δ = Δ (.inl ⟨V, hV, ha, hc⟩) := by
      unfold vrotSel
      rw [dite_eq_left ⟨hV, ha, hc⟩]
      rfl
    have h2 : vrotDrift m hV v =
        (m.proj V v - vrotInt (m.small V) (m.proj V v)) (vrotRef m hV) := by
      unfold vrotDrift
      rw [ite_eq_left hc]
      rfl
    rw [h1, h2]
    exact hΔ (.inl ⟨V, hV, ha, hc⟩)

theorem VrotProbe.obs_motion {t : ℝ} (ht : 0 < t) {v : Conf ι ν} {x : Conf ι ν × Conf ι ν}
    {Q : Conf ι ν} (hR : m.RegularTo t x) (hQ : m.EndsAt t x Q)
    (hsing : ∀ V ∈ m.parts, V.card < 2 → ∀ i ∈ V, x.2 i = v i)
    {Δ : VrotIdx m → EuclideanSpace ℝ (Fin ν)}
    (hΔ : ∀ q, vrotMap m q Q (vrotFirst m q) = vrotMap m q x.1 (vrotFirst m q) + Δ q +
      t • (vrotMap m q v - vrotInt (vrotSys m q) (vrotMap m q v)) (vrotFirst m q)) (s : F.S) :
    F.obs Q s = F.obs x.1 s + F.sel Δ s + t * F.drift v s := by
  rw [VrotProbe.obs, VrotProbe.sel, VrotProbe.drift, F.comb_apply, F.comb_apply, F.comb_apply,
    F.comb_apply, vrot_motion ht hR hQ hsing hΔ F.mem₁ (F.anti₁ s s.2)]
  by_cases hs : (s : Fin ν) ∈ M.box
  · simp only [hs, ite_true, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · rw [vrot_motion ht hR hQ hsing hΔ F.mem₂ (F.free s s.2 hs).2]
    simp only [hs, ite_false, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

end Probe

/-! ### The visits of the smaller systems -/

section Core

/-- A linear map is small near zero. -/
theorem vrot_small {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (f : E →ₗ[ℝ] E') {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ u, ‖u‖ < δ → ‖f u‖ < ε := by
  have h : ContinuousAt f 0 := (LinearMap.continuous_of_finiteDimensional f).continuousAt
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.1 h ε hε
  refine ⟨δ, hδ, fun u hu => ?_⟩
  have h2 := h1 (x := u) (by rwa [dist_zero_right])
  rwa [map_zero, dist_zero_right] at h2

theorem vrot_common_mem {κ : Type*} [Fintype κ] [LinearOrder κ] [Nonempty κ] {ν : ℕ} {N : Model κ ν}
    (c : EuclideanSpace ℝ (Fin ν)) : Avoi.common N c ∈ N.utranslations := by
  refine ⟨fun s hs i => ⟨0, ?_⟩, fun s hs => ⟨c s, fun i => ⟨0, ?_⟩⟩⟩
  · rw [Avoi.common_apply, ite_eq_left hs]
    simp
  · rw [Avoi.common_apply, ite_eq_right hs]
    simp

variable {ι : Type u} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν} {m : TailMode M}

/-- The states near a given one, after a change to its speed. -/
theorem vrot_near {κ : Type*} [Fintype κ] [LinearOrder κ] [Nonempty κ] {ν : ℕ} {N : Model κ ν}
    {ξ : N.LState} (hξ : ξ ∈ N.interiorStates) {ε : ℝ} (hε : 0 < ε) :
    {z : N.LState | ‖vrotInt N z.1 - vrotInt N ξ.1‖ < ε ∧
      ‖(Phco.phcoSpeed N (N.massNorm ξ.2.1) z).2.1 - ξ.2.1‖ < ε} ∈ 𝓝 ξ := by
  have h1 : ContinuousAt (fun z : N.LState => vrotInt N z.1 - vrotInt N ξ.1) ξ :=
    (((LinearMap.continuous_of_finiteDimensional (vrotInt N)).comp
      continuous_fst).sub continuous_const).continuousAt
  have h2 : ContinuousAt (fun z : N.LState => Phco.phcoSpeed N (N.massNorm ξ.2.1) z) ξ :=
    (Phco.phco_contDiffAt_speed (N.massNorm ξ.2.1) hξ).continuousAt
  have h3 : Continuous fun z : N.LState => z.2.1 - ξ.2.1 :=
    (continuous_subtypeVal.comp continuous_snd).sub continuous_const
  have h4 : ContinuousAt (fun z : N.LState =>
      (Phco.phcoSpeed N (N.massNorm ξ.2.1) z).2.1 - ξ.2.1) ξ :=
    ContinuousAt.comp (g := fun z : N.LState => z.2.1 - ξ.2.1) h3.continuousAt h2
  refine Filter.inter_mem (h1.norm.eventually_lt_const ?_) (h4.norm.eventually_lt_const ?_)
  · simp only
    rwa [sub_self, norm_zero]
  · simp only
    rwa [Phco.phcoSpeed_self hξ, sub_self, norm_zero]

/-- The change to a given speed. -/
theorem vrot_speed {κ : Type*} [Fintype κ] [LinearOrder κ] [Nonempty κ] {ν : ℕ} {N : Model κ ν}
    {z : N.LState} (hz : z ∈ N.interiorStates) {e : ℝ} (he : 0 < e) :
    Phco.phcoSpeed N e z ∈ N.interiorStates ∧ N.massNorm (Phco.phcoSpeed N e z).2.1 = e ∧
      N.toPhase (Phco.phcoSpeed N e z) = N.toPhase z := by
  have h1 := Phco.phco_pos hz
  refine ⟨⟨hz.1, smul_ne_zero (div_pos he h1).ne' hz.2⟩, ?_, Phco.phcoSpeed_toPhase he hz⟩
  change N.massNorm ((e / N.massNorm z.2.1) • z.2.1) = e
  rw [Tran.massNorm_smul (div_pos he h1), div_mul_cancel₀ _ h1.ne']

/-- A state of the given system near `x` with given internal states in all smaller systems, with the drifts
of `x`, and with given observed coordinates. -/
theorem vrot_assemble (F : VrotProbe m) (x : Conf ι ν × Conf ι ν) {ε : ℝ} (hε : 0 < ε)
    (ζ : ∀ q : VrotIdx m, (vrotSys m q).LState)
    (h₁ : ∀ q, ‖vrotInt (vrotSys m q) (ζ q).1 - vrotInt (vrotSys m q) (vrotMap m q x.1)‖ < ε)
    (h₂ : ∀ q, ‖(ζ q).2.1 - vrotInt (vrotSys m q) (vrotMap m q x.2)‖ < ε) (r₁ : F.S → ℝ) :
    ∃ (q₁ : Conf ι ν) (x' : Conf ι ν × Conf ι ν), ‖q₁ - x.1‖ ≤ 2 * ε ∧
      x'.1 = q₁ + F.move (r₁ - F.obs q₁) ∧ F.obs x'.1 = r₁ ∧ ‖x'.2 - x.2‖ ≤ 2 * ε ∧
      (∀ V ∈ m.parts, V.card < 2 → ∀ i ∈ V, x'.2 i = x.2 i) ∧
      ∀ q, vrotInt (vrotSys m q) (vrotMap m q x'.2) = (ζ q).2.1 ∧
        ∃ c d, vrotMap m q x'.1 = (ζ q).1 + Avoi.common (vrotSys m q) c ∧
          vrotMap m q x'.2 = (ζ q).2.1 + Avoi.common (vrotSys m q) d ∧
          vrotMap m q x.2 - vrotInt (vrotSys m q) (vrotMap m q x.2) =
            Avoi.common (vrotSys m q) d := by
  obtain ⟨q₁, hq₁, hq₁'⟩ := vrot_glue (m := m) x.1 fun q => (ζ q).1
  obtain ⟨v', hv', hv''⟩ := vrot_glue (m := m) x.2 fun q => (ζ q).2.1
  have hu : ∀ q, vrotInt (vrotSys m q) (ζ q).2.1 = (ζ q).2.1 := fun q => vrotInt_of_mem (ζ q).2.2
  refine ⟨q₁, (q₁ + F.move (r₁ - F.obs q₁), v'), ?_, rfl, ?_, ?_, hv'', fun q => ?_⟩
  · refine vrot_norm_le (m := m) hε.le (fun q => ?_) fun V hV hc i hi => ?_
    · have h1 : vrotMap m q (q₁ - x.1) =
          vrotInt (vrotSys m q) (ζ q).1 - vrotInt (vrotSys m q) (vrotMap m q x.1) := by
        rw [map_sub, hq₁ q]
        abel
      rw [h1]
      exact (h₁ q).le
    · rw [Pi.sub_apply, hq₁' V hV hc i hi, sub_self]
  · simp only
    rw [map_add, F.obs_move]
    abel
  · refine vrot_norm_le (m := m) hε.le (fun q => ?_) fun V hV hc i hi => ?_
    · have h1 : vrotMap m q (v' - x.2) =
          (ζ q).2.1 - vrotInt (vrotSys m q) (vrotMap m q x.2) := by
        rw [map_sub, hv' q, hu q]
        abel
      rw [h1]
      exact (h₂ q).le
    · exact sub_eq_zero.2 (hv'' V hV hc i hi)
  · obtain ⟨c₁, h1⟩ := vrotInt_split (N := vrotSys m q) (ζ q).1
    obtain ⟨c₂, h2⟩ := vrotInt_split (N := vrotSys m q) (vrotMap m q x.1)
    obtain ⟨c₃, h3⟩ := F.map_move (r₁ - F.obs q₁) q
    obtain ⟨d, h4⟩ := vrotInt_split (N := vrotSys m q) (vrotMap m q x.2)
    have h5 : vrotMap m q v' = (ζ q).2.1 + Avoi.common (vrotSys m q) d := by
      rw [hv' q, hu q, h4]
    refine ⟨?_, -c₁ + c₂ + c₃, d, ?_, h5, h4⟩
    · simp only
      rw [h5, vrotInt_add_common (ζ q).2.2]
    · simp only
      rw [map_add, hq₁ q, map_add, map_add, map_neg, ← h1, ← h2, ← h3]
      abel

/-- The end position of such a state. -/
theorem vrot_arrive (F : VrotProbe m) {x x' : Conf ι ν × Conf ι ν} {t : ℝ} (ht : 0 < t)
    {ζ : ∀ q : VrotIdx m, (vrotSys m q).LState}
    (hsing : ∀ V ∈ m.parts, V.card < 2 → ∀ i ∈ V, x'.2 i = x.2 i)
    (h : ∀ q, ∃ c d, vrotMap m q x'.1 = (ζ q).1 + Avoi.common (vrotSys m q) c ∧
          vrotMap m q x'.2 = (ζ q).2.1 + Avoi.common (vrotSys m q) d ∧
          vrotMap m q x.2 - vrotInt (vrotSys m q) (vrotMap m q x.2) =
            Avoi.common (vrotSys m q) d)
    {Δ : VrotIdx m → EuclideanSpace ℝ (Fin ν)}
    (ho : ∀ q, ((ζ q).1, (ζ q).2.1) ∈ (vrotSys m q).regularTo t ∧
      viaeEnd (vrotSys m q) t ((ζ q).1, (ζ q).2.1) (vrotFirst m q) =
        (ζ q).1 (vrotFirst m q) + Δ q) :
    ∃ Q, m.RegularTo t x' ∧ m.EndsAt t x' Q ∧
      (∀ q, (vrotSys m q).uproj (vrotMap m q Q) =
        (vrotSys m q).uproj (viaeEnd (vrotSys m q) t ((ζ q).1, (ζ q).2.1))) ∧
      ∀ s, F.obs Q s = F.obs x'.1 s + F.sel Δ s + t * F.drift x.2 s := by
  choose c d hc hd hd' using h
  have hmove : ∀ q, (vrotMap m q x'.1, vrotMap m q x'.2) ∈ (vrotSys m q).regularTo t ∧
      viaeEnd (vrotSys m q) t (vrotMap m q x'.1, vrotMap m q x'.2) =
        viaeEnd (vrotSys m q) t ((ζ q).1, (ζ q).2.1) +
          Avoi.common (vrotSys m q) (c q + t • d q) := by
    intro q
    rw [hc q, hd q]
    exact vrot_move (ho q).1 (c q) (d q)
  have hRt : m.RegularTo t x' := vrot_regularTo ht fun q => (hmove q).1
  obtain ⟨Q, hQ⟩ := viae_exists_end hRt
  have hend : ∀ q, vrotMap m q Q = viaeEnd (vrotSys m q) t ((ζ q).1, (ζ q).2.1) +
      Avoi.common (vrotSys m q) (c q + t • d q) := fun q => (vrot_end hRt hQ q).trans (hmove q).2
  refine ⟨Q, hRt, hQ, fun q => ?_, F.obs_motion ht hRt hQ hsing fun q => ?_⟩
  · rw [hend q, Comp.comp_uproj_add (vrot_common_mem _)]
  · rw [hend q, hc q, hd' q, Pi.add_apply, (ho q).2, map_add, map_smul, Pi.add_apply,
      Pi.add_apply, Pi.smul_apply]
    abel

/-- When the drift of the observed coordinates avoids finitely many hyperplanes, then near every state
there is one with the same drifts and the same internal speeds that comes, at an arbitrarily late time,
near given positions in all smaller systems and near given observed coordinates. -/
theorem vrot_core (hν : 1 ≤ ν) (hs : M.SmallerSettled) (hm : m.Proper) (T₀ : ℝ) (F : VrotProbe m)
    {δ : ℝ} (hδ : 0 < δ) : ∃ W : Set (Conf ι ν), W.Finite ∧ (∀ w ∈ W, w ∈ M.velSpace ∧ w ≠ 0 ∧
        M.IsResonance (M.velSpace ⊓ LinearMap.ker (M.massForm w))) ∧
      ∀ x : Conf ι ν × Conf ι ν, M.UStrict x.1 →
        (∀ q : VrotIdx m, 0 < (vrotSys m q).massNorm (vrotInt (vrotSys m q) (vrotMap m q x.2))) →
        (∀ w ∈ W, M.massInner w x.2 ≠ 0) → ∀ η > (0 : ℝ),
        ∀ O : ∀ q : VrotIdx m, Set (Conf (vrotSet m q) ν), (∀ q, IsOpen (O q)) →
          (∀ q, ∃ p ∈ O q, (vrotSys m q).UStrict p) → ∀ α : F.S → ℝ,
          ∃ (x' : Conf ι ν × Conf ι ν) (t : ℝ) (Q : Conf ι ν), ‖x'.1 - x.1‖ < η ∧ ‖x'.2 - x.2‖ < η ∧
            (∀ V ∈ m.parts, V.card < 2 → ∀ i ∈ V, x'.2 i = x.2 i) ∧
            (∀ q, vrotMap m q x'.2 - vrotInt (vrotSys m q) (vrotMap m q x'.2) =
                vrotMap m q x.2 - vrotInt (vrotSys m q) (vrotMap m q x.2) ∧
              (vrotSys m q).massNorm (vrotInt (vrotSys m q) (vrotMap m q x'.2)) =
                (vrotSys m q).massNorm (vrotInt (vrotSys m q) (vrotMap m q x.2))) ∧
            T₀ ≤ t ∧ m.RegularTo t x' ∧ m.EndsAt t x' Q ∧
            (∀ q, (vrotSys m q).uproj (vrotMap m q Q) ∈ (vrotSys m q).uproj '' O q) ∧
            ∀ s : F.S, ∃ n : ℤ, |F.obs Q s - α s - n| < δ := by
  choose T hT hmix using fun q : VrotIdx m => (vrot_settled hν hs hm q).flow
  choose D hD hD' using fun q : VrotIdx m =>
    vrot_factor hν (vrot_card m q) (hT q) (hmix q) (vrotFirst m q)
  let B : Set (UnitAddTorus F.S) := Set.pi univ fun _ => Metric.ball 0 δ
  have hB : B ∈ 𝓝 0 := set_pi_mem_nhds finite_univ fun _ _ => Metric.ball_mem_nhds _ hδ
  obtain ⟨Ξ, hfin, h0, hvis⟩ := vrot_family_visits.{u} (ν := ν) hB
  have hres : ∀ n : F.S → ℤ, ∃ w, n ≠ 0 → w ∈ M.velSpace ∧ w ≠ 0 ∧
      ∀ v, M.massInner w v = ∑ s, (n s : ℝ) * F.drift v s := by
    intro n
    by_cases hn : n = 0
    · exact ⟨0, fun h => absurd hn h⟩
    · obtain ⟨w, h1, h2, h3⟩ := F.exists_resonance hn
      exact ⟨w, fun _ => ⟨h1, h2, h3⟩⟩
  choose w hw using hres
  have hΞ : ∀ n ∈ Ξ, n ≠ 0 := fun n hn h => h0 (h ▸ hn)
  refine ⟨w '' Ξ, hfin.image w, ?_, ?_⟩
  · rintro _ ⟨n, hn, rfl⟩
    exact ⟨(hw n (hΞ n hn)).1, (hw n (hΞ n hn)).2.1,
      F.isResonance hm (hΞ n hn) (hw n (hΞ n hn)).2.2⟩
  intro x hx he hW η hη O hO hp α
  have hprob : ∀ q : VrotIdx m, IsProbabilityMeasure (vrotSys m q).uliouville := fun q =>
    vrot_probability hν (vrot_card m q) (vrot_strict hx q)
  set e : VrotIdx m → ℝ := fun q =>
    (vrotSys m q).massNorm (vrotInt (vrotSys m q) (vrotMap m q x.2)) with hedef
  -- the visits of almost all points
  let G : Set (∀ q : VrotIdx m, (vrotSys m q).UPhase) :=
    univ.pi fun q => {z | z.1 ∈ (vrotSys m q).uproj '' O q}
  have hG : MeasurableSet G := MeasurableSet.univ_pi fun q => vrot_target_measurable (hO q)
  have hG0 : Measure.pi (fun q : VrotIdx m => (vrotSys m q).uliouville) G ≠ 0 := by
    rw [Measure.pi_pi]
    refine Finset.prod_ne_zero_iff.2 fun q _ => ?_
    obtain ⟨p, hp1, hp2⟩ := hp q
    exact vrot_target_ne hν (vrot_card m q) (hO q) hp1 hp2
  have hae := hvis (fun q : VrotIdx m => (vrotSys m q).uliouville) T (fun q z => (z.1, -z.2)) D hD
    F.sel e he (F.drift x.2) (fun n hn => by
      rw [← (hw n (hΞ n hn)).2.2]
      exact hW _ ⟨n, hn, rfl⟩) G hG hG0 (fun s => ((α s : ℝ) : UnitAddCircle)) (max T₀ 1)
  -- small quantities
  have hη3 : 0 < η / 3 := by linarith
  obtain ⟨ε₁, hε₁, hsm₁⟩ := vrot_small (F.move.comp F.obs) hη3
  obtain ⟨δ', hδ', hsm₂⟩ := vrot_small F.move hη3
  obtain ⟨ε, hε, hεη, hεε⟩ : ∃ ε > (0 : ℝ), 2 * ε < η / 3 ∧ 2 * ε < ε₁ :=
    ⟨min (η / 3) ε₁ / 4, by positivity, by linarith [min_le_left (η / 3) ε₁, lt_min hη3 hε₁],
      by linarith [min_le_right (η / 3) ε₁, lt_min hη3 hε₁]⟩
  -- the internal states
  let ξ : ∀ q : VrotIdx m, (vrotSys m q).LState := fun q =>
    (vrotMap m q x.1, (vrotSys m q).internal (vrotMap m q x.2))
  have hξ : ∀ q, ξ q ∈ (vrotSys m q).interiorStates := by
    refine fun q => ⟨vrot_strict hx q, fun h => (he q).ne' ?_⟩
    have h1 : vrotInt (vrotSys m q) (vrotMap m q x.2) = 0 := congrArg Subtype.val h
    rw [h1, massNorm, mInner_zero_left, Real.sqrt_zero]
  let O' : ∀ q : VrotIdx m, Set (vrotSys m q).LState := fun q =>
    {z | ‖vrotInt (vrotSys m q) z.1 - vrotInt (vrotSys m q) (vrotMap m q x.1)‖ < ε ∧
      ‖(Phco.phcoSpeed (vrotSys m q) (e q) z).2.1 -
        vrotInt (vrotSys m q) (vrotMap m q x.2)‖ < ε}
  have hO' : ∀ q, O' q ∈ 𝓝 (ξ q) := fun q => vrot_near (hξ q) hε
  -- a set of points on the torus
  let coe' : (F.S → ℝ) → UnitAddTorus F.S := Pi.map fun _ r => (r : UnitAddCircle)
  have hcoe : IsOpenMap coe' := IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
    (Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)
  have hC : coe' '' Metric.ball (F.obs x.1) δ' ∈ 𝓝 (coe' (F.obs x.1)) :=
    hcoe.image_mem_nhds (Metric.ball_mem_nhds _ hδ')
  obtain ⟨y, g, ⟨r₁, hr₁, rfl⟩, hy, hR, hP⟩ := vrot_exists_point
    (fun q : VrotIdx m => (vrotSys m q).uliouville) (volume : Measure (UnitAddTorus F.S))
    (fun q => vrot_image_ne hν (vrot_card m q) (hO' q) (hξ q)) hC hae
    (fun q => (hT q).trajectory.and (hD' q))
  choose z hz hzy using hy
  let ζ : ∀ q : VrotIdx m, (vrotSys m q).LState := fun q =>
    Phco.phcoSpeed (vrotSys m q) (e q) (z q)
  have hζ : ∀ q, ζ q ∈ (vrotSys m q).interiorStates ∧ (vrotSys m q).massNorm (ζ q).2.1 = e q ∧
      (vrotSys m q).toPhase (ζ q) = y q := fun q =>
    ⟨(vrot_speed (hz q).2 (he q)).1, (vrot_speed (hz q).2 (he q)).2.1,
      (vrot_speed (hz q).2 (he q)).2.2.trans (hzy q)⟩
  have horb : ∀ q, ∀ᵐ t ∂(volume : Measure ℝ), 0 < t →
      ((ζ q).1, (ζ q).2.1) ∈ (vrotSys m q).regularTo t ∧
      (vrotSys m q).uproj (viaeEnd (vrotSys m q) t ((ζ q).1, (ζ q).2.1)) =
        (T q (e q * t) (y q)).1 ∧
      viaeEnd (vrotSys m q) t ((ζ q).1, (ζ q).2.1) (vrotFirst m q) =
        (ζ q).1 (vrotFirst m q) + D q (e q * t) (y q) := by
    intro q
    have h1 := vrot_orbit (T := T q) (k₀ := vrotFirst m q) (D := D q) (hζ q).1
      (by rw [(hζ q).2.2]; exact (hR q).1) (by rw [(hζ q).2.2]; exact (hR q).2)
    rwa [(hζ q).2.1, (hζ q).2.2] at h1
  obtain ⟨t, ⟨htT, htG, htB⟩, ht'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hP
    (ae_restrict_of_ae (ae_all_iff.2 horb))
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ((le_max_right _ _).trans htT)
  -- the state
  obtain ⟨q₁, x', hn₁, hx', hobs, hn₂, hsing, hint⟩ := vrot_assemble F x hε ζ
    (fun q => (hz q).1.1) (fun q => (hz q).1.2) r₁
  obtain ⟨Q, hRt, hQ, hup, hobsQ⟩ := vrot_arrive F ht0 hsing (fun q => (hint q).2)
    (Δ := fun q => D q (e q * t) (y q)) fun q => ⟨(ht' q ht0).1, (ht' q ht0).2.2⟩
  refine ⟨x', t, Q, ?_, by linarith, hsing, fun q => ⟨?_, ?_⟩, (le_max_left _ _).trans htT, hRt, hQ,
    fun q => ?_, fun s => ?_⟩
  · have h1 : x'.1 - x.1 =
        (q₁ - x.1) + F.move (r₁ - F.obs x.1) - F.move (F.obs (q₁ - x.1)) := by
      rw [hx', map_sub F.obs, map_sub F.move, map_sub F.move, map_sub F.move]
      abel
    have h2 := hsm₁ (q₁ - x.1) (hn₁.trans_lt hεε)
    have h3 := hsm₂ (r₁ - F.obs x.1) (by rwa [Metric.mem_ball, dist_eq_norm] at hr₁)
    change ‖F.move (F.obs (q₁ - x.1))‖ < η / 3 at h2
    rw [h1]
    linarith [norm_sub_le ((q₁ - x.1) + F.move (r₁ - F.obs x.1)) (F.move (F.obs (q₁ - x.1))),
      norm_add_le (q₁ - x.1) (F.move (r₁ - F.obs x.1))]
  · obtain ⟨h1, c, d, -, h2, h3⟩ := hint q
    rw [h1, h3, h2, add_sub_cancel_left]
  · rw [(hint q).1]
    exact (hζ q).2.1
  · rw [hup q, (ht' q ht0).2.1]
    exact htG q (mem_univ q)
  · have h2 := htB s (mem_univ s)
    rw [mem_ball_zero_iff] at h2
    have h3 : (coe' r₁ + (fun i => ((F.sel (fun q => D q (e q * t) (y q)) i : ℝ) : UnitAddCircle)) +
        (fun i => ((t * F.drift x.2 i : ℝ) : UnitAddCircle)) -
          fun s => ((α s : ℝ) : UnitAddCircle)) s = ((F.obs Q s - α s : ℝ) : UnitAddCircle) := by
      rw [hobsQ s, hobs, AddCircle.coe_sub, AddCircle.coe_add, AddCircle.coe_add]
      rfl
    have h4 : ‖((F.obs Q s - α s : ℝ) : UnitAddCircle)‖ < δ := h3 ▸ h2
    rw [UnitAddCircle.norm_eq] at h4
    exact ⟨_, h4⟩

end Core

/-! ### Positions of the smaller systems at which two balls overlap -/

section Target

/-- A position with the class of a point of a given set is this point up to periods and a common
translation. -/
theorem vrot_class {κ : Type*} [Fintype κ] [LinearOrder κ] [Nonempty κ] {ν : ℕ} {N : Model κ ν}
    {O : Set (Conf κ ν)} {a : Conf κ ν} (h : N.uproj a ∈ N.uproj '' O) :
    ∃ p ∈ O, ∃ (n : κ → Fin ν → ℤ) (c : EuclideanSpace ℝ (Fin ν)), ∀ i s,
      a i s = p i s + n i s * N.period s + if s ∈ N.box then 0 else c s := by
  obtain ⟨p, hp, h1⟩ := h
  obtain ⟨n, c, h2⟩ := Avoi.translation_split (QuotientAddGroup.eq.1 h1)
  refine ⟨p, hp, n, c, fun i s => ?_⟩
  have h3 : a = p + ((fun i => N.shiftVec (n i)) + Avoi.common N c) := by
    rw [← h2]
    abel
  rw [h3]
  change p i s + (n i s * N.period s + Avoi.common N c i s) = _
  rw [Avoi.common_apply, add_assoc]

variable {ι : Type u} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν} {m : TailMode M}

variable (m) in
/-- Open sets of positions of the smaller systems and observed coordinates that lead to an overlap. -/
@[expose] def VrotTarget : Prop :=
  ∃ (F : VrotProbe m) (δ : ℝ) (O : ∀ q : VrotIdx m, Set (Conf (vrotSet m q) ν)) (α : F.S → ℝ),
    0 < δ ∧ (∀ q, IsOpen (O q)) ∧ (∀ q, ∃ p ∈ O q, (vrotSys m q).UStrict p) ∧
      ∀ Q : Conf ι ν, (∀ q, (vrotSys m q).uproj (vrotMap m q Q) ∈ (vrotSys m q).uproj '' O q) →
        (∀ s : F.S, ∃ n : ℤ, |F.obs Q s - α s - n| < δ) → ∃ c : M.Contact, ‖c.rel Q‖ < 2 * M.radius

theorem vrot_period (V : Finset ι) (s : Fin ν) : (m.small V).period s = M.period s :=
  Kind.kind_period_sub V (m.bal V) (m.bal_sub V) s

/-- The case of a balanced axis. -/
theorem vrot_target_balanced {q₀ : Conf ι ν} (hq₀ : M.UStrict q₀) {V : Finset ι} (hV : V ∈ m.parts)
    (hc : 2 ≤ V.card) {s₀ : Fin ν} (hs₀ : s₀ ∈ m.bal V) : VrotTarget m := by
  classical
  have hVa : V ∉ m.anti := fun h => by
    rw [(m.anti_pair V h).2.2.1] at hs₀
    exact Finset.notMem_empty s₀ hs₀
  have hN : 2 ≤ Fintype.card V := by rwa [Fintype.card_coe]
  have : Nonempty V := (m.nonempty V hV).coe_sort
  have hsb : s₀ ∉ (m.small V).box := fun h => (Finset.mem_sdiff.1 h).2 hs₀
  obtain ⟨p, ⟨i, j, hij, ε, hε, n, h⟩, hp⟩ := viae_exists_opposite hsb hN (viae_proj_strict m V hq₀)
  let ix : VrotIdx m := .inl ⟨V, hV, hVa, hc⟩
  let k : V := vrotRef m hV
  set r₁ : ℝ := (‖(m.small V).urel p i j (Function.update ε s₀ (-1)) n‖ +
    2 * (m.small V).radius) / 2 with hr₁
  set g : ℝ := 2 * (m.small V).radius - r₁ with hg
  have hg0 : 0 < g := by rw [hg, hr₁]; linarith
  have hP := Brid.period_pos M s₀
  let O₀ : Set (Conf V ν) := {p' | ‖(m.small V).urel p' i j (Function.update ε s₀ (-1)) n‖ < r₁ ∧
    |p' k s₀ - p k s₀| < g / 8}
  have hO₀ : IsOpen O₀ := by
    have h1 : Continuous fun q : Conf V ν =>
        ‖(m.small V).urel q i j (Function.update ε s₀ (-1)) n‖ := by
      unfold urel
      fun_prop
    have h2 : Continuous fun q : Conf V ν => |q k s₀ - p k s₀| := by fun_prop
    exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)
  let F : VrotProbe m :=
    { V₁ := V, V₂ := V, S := {s₀}, mem₁ := hV, mem₂ := hV, anti₁ := fun _ _ => hVa,
      box := fun s hs _ => Or.inl (Finset.mem_singleton.1 hs ▸ hs₀),
      free := fun s hs h => absurd (m.bal_sub V (Finset.mem_singleton.1 hs ▸ hs₀)) h }
  refine ⟨F, g / 8 / M.period s₀, Function.update (fun _ => univ) ix O₀,
    fun _ => p k s₀ / M.period s₀, by positivity, fun q => ?_, fun q => ?_, fun Q hQ hobs => ?_⟩
  · by_cases hq : q = ix
    · subst hq
      rwa [Function.update_self]
    · rw [Function.update_of_ne hq]
      exact isOpen_univ
  · by_cases hq : q = ix
    · subst hq
      rw [Function.update_self]
      exact ⟨p, ⟨by rw [hr₁]; linarith, by rw [sub_self, abs_zero]; linarith⟩, hp⟩
    · rw [Function.update_of_ne hq]
      exact ⟨_, mem_univ _, vrot_strict hq₀ q⟩
  · have h1 := hQ ix
    rw [Function.update_self] at h1
    obtain ⟨p', ⟨hp1, hp2⟩, a, c, ha⟩ := vrot_class (N := m.small V) (a := m.proj V Q) h1
    obtain ⟨l, hl⟩ := hobs ⟨s₀, Finset.mem_singleton_self _⟩
    have h2 : F.obs Q ⟨s₀, Finset.mem_singleton_self _⟩ = m.proj V Q k s₀ / M.period s₀ := by
      rw [VrotProbe.obs, F.comb_apply, ite_eq_left (m.bal_sub V hs₀), sub_zero]
      rfl
    rw [h2, ha k s₀, ite_eq_right hsb, vrot_period, lt_div_iff₀ hP, ← abs_of_pos hP, ← abs_mul,
      abs_of_pos hP] at hl
    set c₀ : ℝ := c s₀ + (a k s₀ - l) * M.period s₀ with hc₀
    have h3 : ((p' k s₀ + a k s₀ * M.period s₀ + c s₀) / M.period s₀ - p k s₀ / M.period s₀ - l) *
        M.period s₀ = c₀ + (p' k s₀ - p k s₀) := by
      rw [hc₀]
      field_simp
      ring
    rw [h3] at hl
    have h4 : |c₀| < g / 4 := by
      rw [abs_lt] at hl hp2 ⊢
      constructor <;> linarith [hl.1, hl.2, hp2.1, hp2.2]
    refine viae_opposite_overlap (viaeEmb m V) (m.bal_sub V hs₀) ?_
    rw [viaeEmb_map]
    refine ⟨i, j, hij, ε, hε, fun s => n s + a i s - (Function.update ε s₀ (-1) s : ℤˣ) * a j s -
      if s = s₀ then 2 * (a k s₀ - l) else 0, ?_⟩
    have h5 : (m.small V).urel (m.proj V Q) i j (Function.update ε s₀ (-1)) (fun s => n s + a i s -
        (Function.update ε s₀ (-1) s : ℤˣ) * a j s - if s = s₀ then 2 * (a k s₀ - l) else 0) =
        (m.small V).urel p' i j (Function.update ε s₀ (-1)) n +
          EuclideanSpace.single s₀ (2 * c₀) := by
      ext s
      change m.proj V Q i s - (((Function.update ε s₀ (-1) s : ℤˣ) : ℤ) : ℝ) * m.proj V Q j s -
        ((n s + a i s - (Function.update ε s₀ (-1) s : ℤˣ) * a j s -
          if s = s₀ then 2 * (a k s₀ - l) else 0 : ℤ) : ℝ) * (m.small V).period s =
        (p' i s - (((Function.update ε s₀ (-1) s : ℤˣ) : ℤ) : ℝ) * p' j s -
          n s * (m.small V).period s) + EuclideanSpace.single s₀ (2 * c₀) s
      rw [ha i s, ha j s]
      by_cases hs : s = s₀
      · subst hs
        simp only [Function.update_self, hsb, ite_false, ite_true, vrot_period, hc₀,
          PiLp.single_apply]
        push_cast
        ring
      · rw [Function.update_of_ne hs]
        by_cases hb : s ∈ (m.small V).box
        · simp only [hs, hb, ite_false, ite_true, PiLp.single_apply]
          push_cast
          ring
        · simp only [hs, hb, ite_false, PiLp.single_apply, hε s hb]
          push_cast
          ring
    rw [h5]
    refine (norm_add_le _ _).trans_lt ?_
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_mul, abs_two]
    linarith

/-- The case of an antipodal pair. -/
theorem vrot_target_antipodal (hν : 2 ≤ ν) {q₀ : Conf ι ν} (hq₀ : M.UStrict q₀) {V : Finset ι}
    (ha : V ∈ m.anti) : VrotTarget m := by
  classical
  obtain ⟨hcard, hbox, -, -⟩ := m.anti_pair V ha
  have hV := m.nonempty V (m.anti_sub ha)
  have : Nonempty V := hV.coe_sort
  have hlt := viae_pair_lt hV hcard
  let s₀ : Fin ν := ⟨0, by omega⟩
  obtain ⟨c, hc0, hc, hc', p, hp, hps⟩ := viae_exists_line hν (viae_torus_box m) hlt
    (viae_pair_cases hV hcard) (viae_half_strict m hV hcard hbox 1 hq₀) s₀
  obtain ⟨p', hp', hps'⟩ := viae_exists_cross (viae_torus_box m) hlt
    (viae_pair_cases hV hcard) (viae_half_strict m hV hcard hbox (-1) hq₀) s₀ hc0.le hc hc'
  let ix : ℤˣ → VrotIdx m := fun b => .inr (⟨V, ha⟩, b)
  have hne : ix 1 ≠ ix (-1) := fun h => by
    have h1 : (1 : ℤˣ) = -1 := congrArg Prod.snd (Sum.inr.inj h)
    exact absurd h1 (by decide)
  let F : VrotProbe m :=
    { V₁ := V, V₂ := V, S := ∅, mem₁ := m.anti_sub ha, mem₂ := m.anti_sub ha,
      anti₁ := fun s hs => absurd hs (Finset.notMem_empty s),
      box := fun s hs => absurd hs (Finset.notMem_empty s),
      free := fun s hs => absurd hs (Finset.notMem_empty s) }
  refine ⟨F, 1, Function.update (Function.update (fun _ => univ) (ix 1)
    (viaeLine (m.torus V) (viaeFst hV) (viaeSnd hV) s₀ c)) (ix (-1))
      (viaeCross (m.torus V) (viaeFst hV) (viaeSnd hV) s₀ c), fun _ => 0, one_pos, fun q => ?_,
    fun q => ?_, fun Q hQ _ => ?_⟩
  · by_cases h1 : q = ix (-1)
    · subst h1
      rw [Function.update_self]
      exact viae_isOpen_cross _ _ _ _
    rw [Function.update_of_ne h1]
    by_cases h2 : q = ix 1
    · subst h2
      rw [Function.update_self]
      exact viae_isOpen_line _ _ _ _
    rw [Function.update_of_ne h2]
    exact isOpen_univ
  · by_cases h1 : q = ix (-1)
    · subst h1
      rw [Function.update_self]
      exact ⟨p', hp', hps'⟩
    rw [Function.update_of_ne h1]
    by_cases h2 : q = ix 1
    · subst h2
      rw [Function.update_self]
      exact ⟨p, hp, hps⟩
    rw [Function.update_of_ne h2]
    exact ⟨_, mem_univ _, vrot_strict hq₀ q⟩
  have h1 := hQ (ix 1)
  rw [Function.update_of_ne hne, Function.update_self] at h1
  have h2 := hQ (ix (-1))
  rw [Function.update_self] at h2
  obtain ⟨p₁, ⟨n₁, hn₁⟩, a, d, hd⟩ := vrot_class (N := m.torus V) (a := m.half V hV 1 Q) h1
  obtain ⟨p₂, ⟨n₂, hn₂⟩, a', d', hd'⟩ := vrot_class (N := m.torus V) (a := m.half V hV (-1) Q) h2
  have hn : |Q (V.min' hV) s₀ - (((1 : ℤˣ) : ℤ) : ℝ) * ((m.par V s₀ : ℤ) : ℝ) * Q (V.max' hV) s₀ -
      ((n₁ + a (viaeFst hV) s₀ - a (viaeSnd hV) s₀ : ℤ) : ℝ) * M.period s₀| < c := by
    rw [← viae_half_sub m hV hcard, hd, hd, ← viae_torus_period m (V := V)]
    refine lt_of_eq_of_lt (congrArg abs ?_) hn₁
    push_cast
    ring
  have hn' : c ^ 2 + ∑ s ∈ Finset.univ.erase s₀, (Q (V.min' hV) s - (((-1 : ℤˣ) : ℤ) : ℝ) *
      ((m.par V s : ℤ) : ℝ) * Q (V.max' hV) s -
      ((n₂ s + a' (viaeFst hV) s - a' (viaeSnd hV) s : ℤ) : ℝ) * M.period s) ^ 2 <
        (2 * M.radius) ^ 2 := by
    refine lt_of_eq_of_lt ?_ hn₂
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← viae_half_sub m hV hcard, hd', hd', ← viae_torus_period m (V := V)]
    push_cast
    ring
  refine ⟨⟨⟨V.min' hV, V.max' hV, fun s => if s = s₀ then m.par V s else -m.par V s,
    fun h => hlt.ne (Subtype.ext h), fun s hs => absurd (hbox ▸ Finset.mem_univ s) hs⟩,
    fun s => if s = s₀ then n₁ + a (viaeFst hV) s₀ - a (viaeSnd hV) s₀
      else n₂ s + a' (viaeFst hV) s - a' (viaeSnd hV) s, hlt⟩, ?_⟩
  have hr := M.radius_pos
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
  have hsq := pow_lt_pow_left₀ hn (abs_nonneg _) two_ne_zero
  rw [sq_abs] at hsq
  refine lt_trans (add_lt_add_of_lt_of_le (lt_of_eq_of_lt ?_ hsq)
    (le_of_eq (Finset.sum_congr rfl fun s hs => ?_))) hn'
  · change (Q (V.min' hV) s₀ - (((if s₀ = s₀ then m.par V s₀ else -m.par V s₀ : ℤˣ) : ℤ) : ℝ) *
      Q (V.max' hV) s₀ - ((if s₀ = s₀ then n₁ + a (viaeFst hV) s₀ - a (viaeSnd hV) s₀
        else n₂ s₀ + a' (viaeFst hV) s₀ - a' (viaeSnd hV) s₀ : ℤ) : ℝ) * M.period s₀) ^ 2 = _
    simp
  · have h4 : s ≠ s₀ := (Finset.mem_erase.1 hs).1
    change (Q (V.min' hV) s - (((if s = s₀ then m.par V s else -m.par V s : ℤˣ) : ℤ) : ℝ) *
      Q (V.max' hV) s - ((if s = s₀ then n₁ + a (viaeFst hV) s₀ - a (viaeSnd hV) s₀
        else n₂ s + a' (viaeFst hV) s - a' (viaeSnd hV) s : ℤ) : ℝ) * M.period s) ^ 2 = _
    simp [h4]

/-- The case of two clusters without balanced axes and without antipodal pairs. -/
theorem vrot_target_clusters {q₀ : Conf ι ν} (hq₀ : M.UStrict q₀)
    (hbal : ∀ V ∈ m.parts, 2 ≤ V.card → m.bal V = ∅) (hanti : ∀ V, V ∉ m.anti) {V V' : Finset ι}
    (hV : V ∈ m.parts) (hc : 2 ≤ V.card) (hV' : V' ∈ m.parts) (hne : V' ≠ V) : VrotTarget m := by
  classical
  have : Nonempty V := (m.nonempty V hV).coe_sort
  have hNb : ∀ s, s ∈ (m.small V).box ↔ s ∈ M.box := fun s => by
    change s ∈ M.box \ m.bal V ↔ _
    rw [hbal V hV hc, Finset.sdiff_empty]
  let k : V := vrotRef m hV
  let j : V' := vrotRef m hV'
  have hdisj : ∀ l : V, (l : ι) ≠ (j : ι) := fun l hl =>
    Finset.disjoint_left.1 (m.disjoint V' hV' V hV hne) j.2 (hl ▸ l.2)
  let ix : VrotIdx m := .inl ⟨V, hV, hanti V, hc⟩
  set y₀ : EuclideanSpace ℝ (Fin ν) := q₀ j with hy₀
  obtain ⟨p, ⟨i, ε, hε, n, h⟩, hp⟩ := viae_exists_near (viae_proj_strict m V hq₀) y₀
  set r₁ : ℝ := (‖p i - Kind.signDiag ε y₀ - (m.small V).shiftVec n‖ + 2 * (m.small V).radius) / 2
    with hr₁
  have hg0 : 0 < 2 * (m.small V).radius - r₁ := by rw [hr₁]; linarith
  obtain ⟨δ₂, hδ₂, hsm⟩ := vrot_small (WithLp.linearEquiv 2 ℝ (Fin ν → ℝ)).symm.toLinearMap hg0
  have hsum : ∀ s, M.period s < 1 + ∑ s, M.period s := fun s => by
    have := Finset.single_le_sum (f := M.period) (fun s _ => (Brid.period_pos M s).le)
      (Finset.mem_univ s)
    linarith
  have hsum0 : 0 < 1 + ∑ s, M.period s := by
    have := Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) => (Brid.period_pos M s).le
    linarith
  set δ : ℝ := δ₂ / 2 / (1 + ∑ s, M.period s) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδP : ∀ s, δ * M.period s < δ₂ / 2 := fun s => by
    have h1 := mul_lt_mul_of_pos_left (hsum s) hδ0
    rwa [hδ, div_mul_cancel₀ _ hsum0.ne'] at h1
  let O₀ : Set (Conf V ν) :=
    {p₁ | ‖p₁ i - Kind.signDiag ε y₀ - (m.small V).shiftVec n‖ < r₁} ∩ Metric.ball p (δ₂ / 2)
  have hO₀ : IsOpen O₀ := by
    have h1 : Continuous fun q : Conf V ν =>
        ‖q i - Kind.signDiag ε y₀ - (m.small V).shiftVec n‖ := by fun_prop
    exact (isOpen_lt h1 continuous_const).inter Metric.isOpen_ball
  have hcoord : ∀ {U : Finset ι} {u u' : Conf U ν}, u ∈ Metric.ball u' (δ₂ / 2) → ∀ l s,
      |u l s - u' l s| < δ₂ / 2 := by
    intro U u u' hu l s
    rw [Metric.mem_ball, dist_eq_norm] at hu
    exact ((PiLp.norm_apply_le ((u - u') l) s).trans (norm_le_pi_norm (u - u') l)).trans_lt hu
  let F : VrotProbe m :=
    { V₁ := V', V₂ := V, S := if V'.card < 2 then Finset.univ else Finset.univ \ M.box,
      mem₁ := hV', mem₂ := hV, anti₁ := fun _ _ => hanti V',
      box := fun s hs hsb => by
        by_cases h1 : V'.card < 2
        · exact Or.inr h1
        · rw [ite_eq_right h1] at hs
          exact absurd hsb (Finset.mem_sdiff.1 hs).2
      free := fun _ _ _ => ⟨hne, hanti V⟩ }
  refine ⟨F, δ, Function.update (fun q => Metric.ball (vrotMap m q q₀) (δ₂ / 2)) ix O₀,
    fun s => (m.proj V' q₀ j s - if (s : Fin ν) ∈ M.box then 0 else p k s) / M.period s, hδ0,
    fun q => ?_, fun q => ?_, fun Q hQ hobs => ?_⟩
  · by_cases hq : q = ix
    · subst hq
      rwa [Function.update_self]
    · rw [Function.update_of_ne hq]
      exact Metric.isOpen_ball
  · by_cases hq : q = ix
    · subst hq
      rw [Function.update_self]
      refine ⟨p, ⟨?_, Metric.mem_ball_self (by positivity)⟩, hp⟩
      change ‖p i - Kind.signDiag ε y₀ - (m.small V).shiftVec n‖ < r₁
      rw [hr₁]
      linarith
    · rw [Function.update_of_ne hq]
      exact ⟨_, Metric.mem_ball_self (by positivity), vrot_strict hq₀ q⟩
  have h1 := hQ ix
  rw [Function.update_self] at h1
  obtain ⟨p₁, ⟨hp1, hp2⟩, a, c, hac⟩ := vrot_class (N := m.small V) (a := m.proj V Q) h1
  simp only [hNb, vrot_period] at hac
  have hkey : ∀ s, ∃ l : ℤ, |Q j s - y₀ s - (if s ∈ M.box then 0 else c s) - l * M.period s| < δ₂ := by
    intro s
    have hP := Brid.period_pos M s
    have hsgn := unit_sq (viaeSign m V' j s)
    by_cases hs : s ∈ F.S
    · obtain ⟨l, hl⟩ := hobs ⟨s, hs⟩
      have h2 : F.obs Q ⟨s, hs⟩ =
          (m.proj V' Q j s - if s ∈ M.box then 0 else m.proj V Q k s) / M.period s := rfl
      rw [h2] at hl
      simp only at hl
      rw [viae_proj_apply m V' Q, viae_proj_apply m V' q₀, hac k s] at hl
      have h3 := mul_lt_mul_of_pos_right hl hP
      rw [← abs_of_pos hP, ← abs_mul, abs_of_pos hP] at h3
      have h4 := h3.trans (hδP s)
      by_cases hsb : s ∈ M.box
      · refine ⟨(viaeSign m V' j s : ℤ) * l, ?_⟩
        simp only [hsb, ite_true] at h4 ⊢
        have h5 : Q j s - y₀ s - 0 - (((viaeSign m V' j s : ℤ) * l : ℤ) : ℝ) * M.period s =
            ((viaeSign m V' j s : ℤ) : ℝ) * ((((viaeSign m V' j s : ℤ) : ℝ) * Q j s - 0) /
              M.period s - (((viaeSign m V' j s : ℤ) : ℝ) * q₀ j s - 0) / M.period s - l) *
              M.period s := by
          field_simp
          push_cast
          linear_combination (-(Q j s - y₀ s)) * hsgn
        rw [h5, mul_assoc, abs_mul, unit_abs, one_mul]
        linarith
      · refine ⟨a k s + l, ?_⟩
        have h6 : viaeSign m V' j s = 1 := ite_eq_right fun h => hsb (m.bal_sub V' h)
        simp only [hsb, ite_false, h6, Units.val_one, Int.cast_one, one_mul] at h4 ⊢
        have h5 : Q j s - y₀ s - c s - ((a k s + l : ℤ) : ℝ) * M.period s =
            ((Q j s - (p₁ k s + a k s * M.period s + c s)) / M.period s -
              (q₀ j s - p k s) / M.period s - l) * M.period s + (p₁ k s - p k s) := by
          field_simp
          push_cast
          ring
        rw [h5]
        exact (abs_add_le _ _).trans_lt (by linarith [hcoord hp2 k s])
    · have hc' : 2 ≤ V'.card := by
        by_contra h2
        refine hs ?_
        change s ∈ if V'.card < 2 then Finset.univ else Finset.univ \ M.box
        rw [ite_eq_left (by omega)]
        exact Finset.mem_univ s
      have hsb : s ∈ M.box := by
        by_contra h2
        refine hs ?_
        change s ∈ if V'.card < 2 then Finset.univ else Finset.univ \ M.box
        rw [ite_eq_right (by omega)]
        exact Finset.mem_sdiff.2 ⟨Finset.mem_univ s, h2⟩
      have : Nonempty V' := (m.nonempty V' hV').coe_sort
      let ix' : VrotIdx m := .inl ⟨V', hV', hanti V', hc'⟩
      have hix : ix' ≠ ix := fun h => hne (congrArg Subtype.val (Sum.inl.inj h))
      have h2 := hQ ix'
      rw [Function.update_of_ne hix] at h2
      obtain ⟨p₂, hp₂, a', c', hac'⟩ := vrot_class (N := m.small V') (a := m.proj V' Q) h2
      have h3 : s ∈ (m.small V').box := by
        change s ∈ M.box \ m.bal V'
        rw [hbal V' hV' hc', Finset.sdiff_empty]
        exact hsb
      have h4 := hac' j s
      have h5 := hcoord (u' := m.proj V' q₀) hp₂ j s
      have h6 : viaeSign m V' j s = 1 := ite_eq_right fun h => by
        rw [hbal V' hV' hc'] at h
        exact absurd h (Finset.notMem_empty s)
      rw [viae_proj_apply] at h4 h5
      simp only [h6, Units.val_one, Int.cast_one, one_mul, h3, ite_true, vrot_period, add_zero]
        at h4 h5
      refine ⟨a' j s, ?_⟩
      simp only [hsb, ite_true]
      have h7 : Q j s - y₀ s - 0 - a' j s * M.period s = p₂ j s - q₀ j s := by
        rw [h4]
        ring
      rw [h7]
      linarith
  choose l hl using hkey
  set θ : Fin ν → ℝ := fun s =>
    Q j s - y₀ s - (if s ∈ M.box then 0 else c s) - l s * M.period s with hθ
  have hθn : ‖WithLp.toLp 2 θ‖ < 2 * (m.small V).radius - r₁ :=
    hsm θ ((pi_norm_lt_iff hδ₂).2 fun s => hl s)
  refine viae_near_overlap (viaeEmb m V) (j := (j : ι)) hdisj ?_
  rw [viaeEmb_map]
  refine ⟨i, ε, hε, fun s => n s + a i s - (ε s : ℤ) * l s, ?_⟩
  have h2 : m.proj V Q i - Kind.signDiag ε (Q j) -
      (m.small V).shiftVec (fun s => n s + a i s - (ε s : ℤ) * l s) =
      (p₁ i - Kind.signDiag ε y₀ - (m.small V).shiftVec n) -
        Kind.signDiag ε (WithLp.toLp 2 θ) := by
    ext s
    simp only [PiLp.sub_apply, Kind.signDiag_apply, viae_shiftVec_apply, hac i s, vrot_period, hθ]
    by_cases hsb : s ∈ M.box
    · simp only [hsb, ite_true]
      push_cast
      ring
    · have h3 : ε s = 1 := hε s fun h => hsb ((hNb s).1 h)
      simp only [hsb, ite_false, h3]
      push_cast
      ring
  rw [h2]
  refine (norm_sub_le _ _).trans_lt ?_
  rw [Kind.norm_signDiag]
  have h3 : ‖p₁ i - Kind.signDiag ε y₀ - (m.small V).shiftVec n‖ < r₁ := hp1
  linarith

/-- For a proper type there are positions of the smaller systems that lead to an overlap. -/
theorem vrot_exists_target (hν : 2 ≤ ν) (hm : m.Proper) {q₀ : Conf ι ν} (hq₀ : M.UStrict q₀) :
    VrotTarget m := by
  by_cases h1 : ∃ V ∈ m.parts, 2 ≤ V.card ∧ (m.bal V).Nonempty
  · obtain ⟨V, hV, hc, s, hs⟩ := h1
    exact vrot_target_balanced hq₀ hV hc hs
  by_cases h2 : m.anti.Nonempty
  · obtain ⟨V, hV⟩ := h2
    exact vrot_target_antipodal hν hq₀ hV
  · obtain ⟨⟨V, hV, hc⟩, h3⟩ := hm
    have h4 : 1 < m.parts.card := (h3.resolve_right (not_or.2 ⟨h1, h2⟩) : 2 ≤ m.parts.card)
    obtain ⟨V', hV', hne⟩ := Finset.exists_mem_ne h4 V
    refine vrot_target_clusters hq₀ (fun U hU hU2 => ?_) (fun U hU => h2 ⟨U, hU⟩) hV hc hV' hne
    by_contra h5
    exact h1 ⟨U, hU, hU2, Finset.ne_empty_iff_nonempty.1 h5⟩

end Target

/-! ### The result -/

section Result

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

theorem vrot_continuous_massNorm (N : Model ι ν) : Continuous N.massNorm := by
  unfold massNorm massInner
  fun_prop

/-- From every state near a state with windows a small change of the position and a small rotation of the
velocities inside the clusters lead to a state whose orbits in the smaller systems lead to an
overlap, when the velocity avoids finitely many hyperplanes. The speeds and the drifts in the
clusters are kept, and for some drifts there is no overlap: the hyperplanes belong to
resonances of the drifts. -/
theorem violates_rotation (hν : 2 ≤ ν) (hs : M.SmallerSettled) {m : TailMode M} (hm : m.Proper)
    (T₀ : ℝ) :
    ∃ W : Set (Conf ι ν), W.Finite ∧ (∀ w ∈ W, w ∈ M.velSpace ∧ w ≠ 0 ∧
        M.IsResonance (M.velSpace ⊓ LinearMap.ker (M.massForm w))) ∧
      ∀ x₀ : Conf ι ν × Conf ι ν, M.UStrict x₀.1 → m.HasWindows x₀ →
        (∀ w ∈ W, M.massInner w x₀.2 ≠ 0) →
        ∃ ρ > (0 : ℝ), ∀ x ∈ Metric.ball x₀ ρ, ∀ η > (0 : ℝ), ∃ (q' : Conf ι ν)
          (A : Conf ι ν →ₗ[ℝ] Conf ι ν) (γ : ℝ → Conf ι ν), ‖q' - x.1‖ < η ∧
            M.RotatesFlat m.flat A ∧ γ 0 = x.2 ∧
            (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (A (γ t)) (Icc 0 1) t) ∧
            (∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - x.2‖ < η) ∧ m.Violates T₀ (q', γ 1) := by
  by_cases hne : ∃ q₀, M.UStrict q₀
  swap
  · exact ⟨∅, finite_empty, fun w hw => absurd hw (notMem_empty w),
      fun x₀ hx₀ => absurd ⟨_, hx₀⟩ hne⟩
  obtain ⟨q₀, hq₀⟩ := hne
  obtain ⟨F, δ, O, α, hδ, hO, hOp, htarget⟩ := vrot_exists_target hν hm hq₀
  obtain ⟨W, hWf, hW, hcore⟩ := vrot_core (by omega) hs hm T₀ F hδ
  refine ⟨W, hWf, hW, fun x₀ hx₀ hwin hWx => ?_⟩
  have h1 : ∀ᶠ x : Conf ι ν × Conf ι ν in 𝓝 x₀, M.UStrict x.1 :=
    ((Brid.isOpen_uStrict M).preimage continuous_fst).mem_nhds hx₀
  have h2 : ∀ᶠ x : Conf ι ν × Conf ι ν in 𝓝 x₀, ∀ q : VrotIdx m,
      0 < (vrotSys m q).massNorm (vrotInt (vrotSys m q) (vrotMap m q x.2)) := by
    refine eventually_all.2 fun q => ?_
    have h3 : Continuous fun x : Conf ι ν × Conf ι ν =>
        (vrotSys m q).massNorm (vrotInt (vrotSys m q) (vrotMap m q x.2)) :=
      (vrot_continuous_massNorm _).comp ((LinearMap.continuous_of_finiteDimensional
        ((vrotInt (vrotSys m q)).comp (vrotMap m q))).comp continuous_snd)
    exact h3.continuousAt.eventually_const_lt
      (Avog.speed_pos_of_window (by omega) (vrot_card m q) (vrot_window hwin q))
  have h3 : ∀ᶠ x : Conf ι ν × Conf ι ν in 𝓝 x₀, ∀ w ∈ W, M.massInner w x.2 ≠ 0 := by
    refine (Filter.eventually_all_finite hWf).2 fun w hw => ?_
    have h4 : Continuous fun x : Conf ι ν × Conf ι ν => M.massInner w x.2 := by
      unfold massInner
      fun_prop
    exact h4.continuousAt.eventually_ne (hWx w hw)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (h2.and h3))
  refine ⟨ρ, hρ, fun x hx η hη => ?_⟩
  obtain ⟨hx1, hx2, hx3⟩ := hball x hx
  obtain ⟨ζ, hζ, hrot⟩ := exists_rotation m x.2 hη
  obtain ⟨x', t, Q, hq', hv', hsing, hint, htT, hR, hQ, hup, hobs⟩ :=
    hcore x hx1 hx2 hx3 (min η ζ) (lt_min hη hζ) O hO hOp α
  obtain ⟨A, γ, hA, hγ0, hγ1, hγ, hγη⟩ := hrot x'.2 (hv'.trans_le (min_le_right _ _))
    (fun V hV hc => viae_proj_congr m (hsing V hV hc))
    (fun V hV hc ha => hint (.inl ⟨V, hV, ha, hc⟩))
    (fun V ha hV b => by
      have h4 := (hint (.inr (⟨V, ha⟩, b))).2
      rwa [vrotInt_of_mem (vrot_half_mem _ _), vrotInt_of_mem (vrot_half_mem _ _)] at h4)
  refine ⟨x'.1, A, γ, hq'.trans_le (min_le_left _ _), hA, hγ0, hγ, hγη, t, htT, ?_, Q, ?_,
    htarget Q hup hobs⟩
  · rw [hγ1]
    exact hR
  · rw [hγ1]
    exact hQ

end Result

end Vrot

alias violates_rotation := Vrot.violates_rotation

end Model

end HardBallsBox
