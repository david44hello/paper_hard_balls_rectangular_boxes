-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.ModeSplitting
public import HardBallsBox.Proofs.AvoidPoints
public import HardBallsBox.Proofs.Clusters
public import HardBallsBox.Proofs.ModeBase
public import HardBallsBox.Proofs.AvoidingVolume
public import HardBallsBox.Proofs.AvoidLines
public import HardBallsBox.Proofs.BalancedWindow
public import HardBallsBox.Proofs.Antipodal

/-!
# The orbits of the smaller systems lead to an overlap

A type of tails splits the balls into clusters, and each cluster moves as an orbit of a smaller system.
The smaller systems do not know all contacts of the given system. For almost every state their orbits
are regular at all the times `k + 1`, and at one of these times, as late as we want, two balls of the
given system overlap.

* A cluster with a balanced axis: in the smaller system this axis is periodic, and the positions at
  which two balls overlap for the opposite parity form an open set that contains a strict
  configuration.
* Two clusters: the orbit of a ball outside the cluster is a given sequence of points. It has a limit
  point modulo the periods, and some ball of the cluster comes near it. A strict configuration near a
  given point exists, since otherwise a ball could be put at the point.
* An antipodal pair: the two halves are independent states of two balls on a torus. At infinitely many
  times one of them is near a hyperplane, and at one of these times the other one is near the
  complementary line. For a mixed parity this is an overlap.

In the last two cases the times depend on one factor, and the theorem of Fubini is used for the
measurable set of the pairs of states.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

namespace Viae

/-! ### Null sets, linear maps and products -/

section Null

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- The product of two finite dimensional spaces has the Borel sets of the product topology. -/
theorem viae_borel_prod : BorelSpace (E × F) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  infer_instance

/-- The product of two Haar measures is a Haar measure. -/
theorem viae_haar_prod (μ : Measure E) [μ.IsAddHaarMeasure] (μ' : Measure F)
    [μ'.IsAddHaarMeasure] : (μ.prod μ').IsAddHaarMeasure := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : ProperSpace F := FiniteDimensional.proper_real F
  exact Measure.prod.instIsAddHaarMeasure μ μ'

/-- A property of almost all points holds for the images of almost all points under a surjective linear
map. -/
theorem viae_ae_pull (L : E →ₗ[ℝ] F) (hL : Function.Surjective L) (μ : Measure E)
    [μ.IsAddHaarMeasure] (μ' : Measure F) [μ'.IsAddHaarMeasure] {P : F → Prop}
    (h : ∀ᵐ y ∂μ', P y) : ∀ᵐ x ∂μ, P (L x) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨c, -, hc⟩ := L.exists_map_addHaar_eq_smul_addHaar μ μ' hL
  have h1 : ∀ᵐ y ∂(μ.map L), P y := by
    rw [hc]
    exact Measure.smul_absolutelyContinuous.ae_le h
  exact ae_of_ae_map (LinearMap.continuous_of_finiteDimensional _).aemeasurable h1

end Null

section Orbits

variable {κ : Type*} [Fintype κ] [LinearOrder κ] {ν : ℕ} {M : Model κ ν}

/-! ### At a fixed time almost all orbits are regular up to this time -/

/-- A measurable property of a unit state and a number that holds for almost all pairs holds for almost
all lifted states and their speeds. -/
theorem viae_ae_polar (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card κ) {R : M.UPhase → ℝ → Prop}
    (hRm : MeasurableSet {p : M.UPhase × ℝ | R p.1 p.2})
    (h : ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ z ∂M.uliouville, R z s) :
    ∀ᵐ y ∂(Measure.addHaar : Measure M.LState), y ∈ M.interiorStates →
      R (M.toPhase y) (M.massNorm y.2.1) := by
  have h1 : ∀ᵐ z ∂M.uliouville, ∀ᵐ s ∂(volume : Measure ℝ), R z s := by
    rwa [Measure.ae_ae_comm hRm]
  have h2 := Tran.ae_lift hν hN h1
  have h3 : ∀ᵐ y ∂(Measure.addHaar : Measure M.LState), ∀ᵐ l ∂(volume : Measure ℝ),
      y ∈ M.interiorStates → R (M.toPhase y) (l * M.massNorm y.2.1) := by
    filter_upwards [h2] with y hy
    by_cases hyi : y ∈ M.interiorStates
    · have hs : M.massNorm y.2.1 ≠ 0 := (Tran.massNorm_pos fun h => hyi.2 (Subtype.ext h)).ne'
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
      (Brid.measurable_toPhase.comp measurable_fst).prodMk
        (measurable_snd.mul (Tran.measurable_massNorm.comp measurable_fst))
    have h5 : {p : M.LState × ℝ |
        p.1 ∈ M.interiorStates → R (M.toPhase p.1) (p.2 * M.massNorm p.1.2.1)} =
        (Prod.fst ⁻¹' M.interiorStates)ᶜ ∪ (fun p : M.LState × ℝ =>
          (M.toPhase p.1, p.2 * M.massNorm p.1.2.1)) ⁻¹' {p | R p.1 p.2} := by
      ext p
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage]
      tauto
    rw [h5]
    exact (measurable_fst Tran.isOpen_interiorStates.measurableSet).compl.union (h4 hRm)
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
  obtain ⟨f, hf⟩ := Tran.exists_speedEquiv M (inv_ne_zero hl0.ne')
  filter_upwards [Tran.ae_comp f hl] with y hy hyi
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
    rw [Submodule.coe_smul, Tran.massNorm_smul hli, ← mul_assoc, mul_inv_cancel₀ hl0.ne', one_mul]
  rw [h7, h8] at h6
  exact h6

/-- Almost every lifted state has a nonzero velocity. -/
theorem viae_ae_ne [Nonempty κ] (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card κ) :
    ∀ᵐ y ∂(Measure.addHaar : Measure M.LState), y.2 ≠ 0 := by
  have h1 : LinearMap.ker (LinearMap.snd ℝ (Conf κ ν) M.velSpace) ≠ ⊤ := by
    intro h2
    obtain ⟨w, hw⟩ := Avoi.exists_velocity (M := M) hν hN
    have h3 : ((0, w) : M.LState) ∈ LinearMap.ker (LinearMap.snd ℝ (Conf κ ν) M.velSpace) := by
      rw [h2]
      trivial
    exact hw (LinearMap.mem_ker.1 h3)
  have h2 := Measure.addHaar_submodule (Measure.addHaar : Measure M.LState) _ h1
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with y hy h0
  exact hy (LinearMap.mem_ker.2 h0)

/-- In a settled system, for a fixed time, almost every state has an orbit that is regular up to this time
and ends in the interior. -/
theorem viae_ae_regularTo (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card κ) (hs : M.Settled) {t : ℝ}
    (ht : 0 < t) : ∀ᵐ x ∂(Measure.addHaar : Measure (Conf κ ν × Conf κ ν)),
      M.UStrict x.1 → x ∈ M.regularTo t := by
  have : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨T, hT, -⟩ := hs.flow
  have hgood : ∀ᵐ y ∂(Measure.addHaar : Measure M.LState), y ∈ M.interiorStates →
      Tran.Good T (M.toPhase y) := Tran.ae_lift hν hN hT.trajectory
  have hfree := viae_ae_polar (M := M) hν hN
    (R := fun z s => 0 < s → (T (s * t) z).1 ∈ interior M.uconfSpace) (by
      have h1 : Measurable fun p : M.UPhase × ℝ => (T (p.2 * t) p.1).1 :=
        measurable_fst.comp
          (hT.measurable.comp ((measurable_snd.mul_const _).prodMk measurable_fst))
      have h2 : {p : M.UPhase × ℝ | 0 < p.2 → (T (p.2 * t) p.1).1 ∈ interior M.uconfSpace} =
          {p | 0 < p.2}ᶜ ∪ (fun p : M.UPhase × ℝ => (T (p.2 * t) p.1).1) ⁻¹'
            interior M.uconfSpace := by
        ext p
        simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage]
        tauto
      rw [h2]
      exact (measurableSet_lt measurable_const measurable_snd).compl.union
        (h1 isOpen_interior.measurableSet))
    (Eventually.of_forall fun s => by
      by_cases h0 : 0 < s
      · filter_upwards [Tran.ae_free hT hν hN (mul_pos h0 ht).le] with z hz _ using hz
      · exact Eventually.of_forall fun z hz => absurd hz h0)
  filter_upwards [Avoi.ae_restState hgood, Avoi.ae_restState hfree,
    Avoi.ae_restState (viae_ae_ne (M := M) hν hN)] with x h1 h2 h3 hx
  have hyi : M.restState x ∈ M.interiorStates := ⟨hx, h3⟩
  obtain ⟨q, v, hreg, hq0, hv0, hproj⟩ := Tran.exists_lifted h3 (h1 hyi)
  have hV : 0 < M.massNorm (M.restState x).2.1 :=
    Tran.massNorm_pos fun h => h3 (Subtype.ext h)
  have h4 := h2 hyi hV
  rw [← (hproj t).1] at h4
  have h5 : M.UStrict (q t) := (uAvoids_iff_uStrict M _).1 ((uproj_mem_interior M).1 h4)
  have hq0s : M.UStrict (q 0) := by rw [hq0]; exact hx
  obtain ⟨s, l, -, hF, hsT, -, -⟩ := exists_follows_of_regular ht
    ((regularOn_iff _ _ _).2 fun τ _ => hreg τ) ((ustrict_iff _).1 hq0s).2 ((ustrict_iff _).1 h5).2
  rw [hq0, hv0] at hF
  obtain ⟨m, hm⟩ := Avoi.internal_add_common (M := M) x.2
  have hV2 : Rfam.SameRel M (M.restState x).2.1 x.2 := by
    have h6 := Avoi.sameRel_common (M := M) (M.internal x.2).1 m
    rw [← hm] at h6
    exact h6
  exact ⟨hx, s, l, (Rfam.follows_congr l _ _ _ _ s (fun _ => rfl) hV2 hF).1, hsT⟩

/-- A single ball flies freely. -/
theorem viae_single_regularTo [Subsingleton κ] {t : ℝ} (ht : 0 < t) (x : Conf κ ν × Conf κ ν) :
    x ∈ M.regularTo t := by
  have h : ∀ p : Conf κ ν, M.UStrict p := fun p c => absurd (Subsingleton.elim _ _) c.e.ne
  exact ⟨h _, t, [], ⟨ht, fun _ _ => h _⟩, stab_totalTime_nil t⟩

/-! ### The position at a fixed time -/

variable (M) in
open Classical in
/-- The position at the time `t` of the orbit of a state. -/
@[expose] noncomputable def viaeEnd (t : ℝ) (x : Conf κ ν × Conf κ ν) : Conf κ ν :=
  if x ∈ M.regularTo t then x.1 + (twoPoint M t x).2 else x.1

theorem viaeEnd_eq {t : ℝ} {x : Conf κ ν × Conf κ ν} (h : x ∈ M.regularTo t) :
    viaeEnd M t x = x.1 + (twoPoint M t x).2 := by
  unfold viaeEnd
  exact ite_eq_left h

variable [Nonempty κ]

theorem viaeEnd_follows {x : Conf κ ν × Conf κ ν} (hx : M.UStrict x.1) {s : ℝ}
    {l : List (M.Contact × ℝ)} (hF : Follows x.1 x.2 s l) :
    viaeEnd M (totalTime s l) x = (endState x.1 x.2 s l).1 := by
  rw [viaeEnd_eq ⟨hx, s, l, hF, rfl⟩, Twop.twoPoint_eq hF]
  exact add_sub_cancel _ _

theorem viae_measurableSet_regularTo {t : ℝ} (ht : 0 < t) : MeasurableSet (M.regularTo t) :=
  (Twop.twoPoint_props (M := M) ht).1.measurableSet

theorem viae_measurable_end {t : ℝ} (ht : 0 < t) : Measurable (viaeEnd M t) := by
  classical
  have h1 : ContinuousOn (fun x : Conf κ ν × Conf κ ν => x.1 + (twoPoint M t x).2)
      (M.regularTo t) :=
    continuousOn_fst.add (Twop.twoPoint_props (M := M) ht).2.1.continuousOn.snd
  have h2 := h1.measurable_piecewise (continuous_fst.continuousOn (s := (M.regularTo t)ᶜ))
    (viae_measurableSet_regularTo ht)
  have h3 : viaeEnd M t = (M.regularTo t).piecewise (fun x => x.1 + (twoPoint M t x).2)
      Prod.fst := by
    funext x
    by_cases hx : x ∈ M.regularTo t
    · rw [viaeEnd_eq hx, Set.piecewise_eq_of_mem _ _ _ hx]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
      unfold viaeEnd
      exact ite_eq_right hx
  rw [h3]
  exact h2

theorem viae_measurableSet_strict : MeasurableSet {q : Conf κ ν | M.UStrict q} :=
  (Brid.isOpen_uStrict M).measurableSet

theorem viae_visit_iff {O : Set (Conf κ ν)} {t : ℝ} {x : Conf κ ν × Conf κ ν} :
    x ∈ Avoi.visit M O t ↔ x ∈ M.regularTo t ∧ viaeEnd M t x ∈ O := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rwa [viaeEnd_eq h1]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rwa [viaeEnd_eq h1] at h2⟩

/-- The end position under a common translation and a common drift. -/
theorem viae_move {t : ℝ} {x : Conf κ ν × Conf κ ν} {c d : EuclideanSpace ℝ (Fin ν)}
    (h : (x.1 + Avoi.common M c, x.2 + Avoi.common M d) ∈ M.regularTo t) :
    x ∈ M.regularTo t ∧ viaeEnd M t (x.1 + Avoi.common M c, x.2 + Avoi.common M d) =
      viaeEnd M t x + Avoi.common M (c + t • d) := by
  obtain ⟨hx, s, l, hF, rfl⟩ := h
  have h1 : ∀ (V : Conf κ ν) (b : EuclideanSpace ℝ (Fin ν)),
      Rfam.SameRel M (V + Avoi.common M b) V := fun V b e => (Avoi.sameRel_common V b e).symm
  have hF' := (Rfam.follows_congr l _ _ _ _ s (h1 x.1 c) (h1 x.2 d) hF).1
  have hx' : M.UStrict x.1 := (h1 x.1 c).ustrict hx
  refine ⟨⟨hx', s, l, hF', rfl⟩, ?_⟩
  rw [viaeEnd_follows (x := (x.1 + Avoi.common M c, x.2 + Avoi.common M d)) hx hF,
    viaeEnd_follows hx' hF', Avoi.endState_common]

/-- The end position has the centre of mass at rest at the origin when the state has. -/
theorem viae_end_mem {t : ℝ} {x : Conf κ ν × Conf κ ν} (h : x ∈ M.regularTo t)
    (h1 : x.1 ∈ M.velSpace) (h2 : x.2 ∈ M.velSpace) : viaeEnd M t x ∈ M.velSpace := by
  obtain ⟨hx, s, l, hF, rfl⟩ := h
  rw [viaeEnd_follows hx hF]
  clear hF hx
  obtain ⟨q, V⟩ := x
  simp only at h1 h2 ⊢
  induction l generalizing q V s with
  | nil => exact M.velSpace.add_mem h1 (M.velSpace.smul_mem _ h2)
  | cons a l ih =>
    exact ih _ _ _ (M.velSpace.add_mem h1 (M.velSpace.smul_mem _ h2)) (out_mem a.1 _ h2)

end Orbits

open Kind

/-! ### Configurations with a ball near a given point -/

section Near

variable {κ : Type*} [Fintype κ] [LinearOrder κ] {ν : ℕ} {M : Model κ ν}

theorem viae_shiftVec_apply (n : Fin ν → ℤ) (s : Fin ν) : M.shiftVec n s = n s * M.period s := rfl

/-- Two different balls that are too near each other violate a contact. -/
theorem viae_contact_of_urel {q : Conf κ ν} {i j : κ} (hij : i ≠ j) {ε : Fin ν → ℤˣ}
    (hε : M.IsParity ε) {n : Fin ν → ℤ} (h : ‖M.urel q i j ε n‖ < 2 * M.radius) :
    ∃ c : M.Contact, ‖c.rel q‖ < 2 * M.radius := by
  by_contra hcon
  push Not at hcon
  exact absurd ((uadmissible_iff q).2 hcon i j hij ε hε n) (not_le.2 h)

variable (M) in
/-- The positions at which some ball is near the point `y`, up to periods and parities. -/
@[expose] def viaeNear (r : ℝ) (y : EuclideanSpace ℝ (Fin ν)) : Set (Conf κ ν) :=
  {p | ∃ i, ∃ ε, M.IsParity ε ∧ ∃ n : Fin ν → ℤ, ‖p i - signDiag ε y - M.shiftVec n‖ < r}

theorem viae_isOpen_near (r : ℝ) (y : EuclideanSpace ℝ (Fin ν)) : IsOpen (viaeNear M r y) := by
  rw [isOpen_iff_mem_nhds]
  rintro q ⟨i, ε, hε, n, h⟩
  have h1 : Continuous fun q : Conf κ ν => ‖q i - signDiag ε y - M.shiftVec n‖ := by fun_prop
  filter_upwards [h1.continuousAt.eventually_lt_const h] with q' h'
  exact ⟨i, ε, hε, n, h'⟩

theorem viae_lattice_near (r : ℝ) (y : EuclideanSpace ℝ (Fin ν)) :
    M.LatticeInvariant (viaeNear M r y) := by
  rintro m q ⟨i, ε, hε, n, h⟩
  refine ⟨i, ε, hε, n + m i, ?_⟩
  convert h using 2
  ext s
  simp only [PiLp.sub_apply, PiLp.add_apply, viae_shiftVec_apply, Pi.add_apply]
  push_cast
  ring

/-- If there is a strict configuration, then there is one with a ball near a given point: otherwise a
ball can be put at the point. -/
theorem viae_exists_near [Nonempty κ] {q : Conf κ ν} (hq : M.UStrict q)
    (y : EuclideanSpace ℝ (Fin ν)) : ∃ p ∈ viaeNear M (2 * M.radius) y, M.UStrict p := by
  have hr := M.radius_pos
  by_cases h : ∀ (i : κ) (ε : Fin ν → ℤˣ), M.IsParity ε → ∀ n : Fin ν → ℤ,
      2 * M.radius < ‖q i - signDiag ε y - M.shiftVec n‖
  · obtain ⟨i⟩ := ‹Nonempty κ›
    refine ⟨Function.update q i y, ⟨i, 1, fun _ _ => rfl, 0, ?_⟩, fun c => ?_⟩
    · have h1 : Function.update q i y i - signDiag 1 y - M.shiftVec 0 = 0 := by
        ext s
        simp [signDiag_apply, viae_shiftVec_apply]
      rw [h1, norm_zero]
      linarith
    · by_cases hi : c.e.i = i
      · have hj : c.e.j ≠ i := fun h => c.e.ne (hi.trans h.symm)
        have h1 : c.rel (Function.update q i y) = signDiag c.e.ε (-(q c.e.j - signDiag c.e.ε y -
            M.shiftVec fun s => -((c.e.ε s : ℤ) * c.n s))) := by
          ext s
          change Function.update q i y c.e.i s - ((c.e.ε s : ℤ) : ℝ) *
              Function.update q i y c.e.j s - c.n s * M.period s =
            ((c.e.ε s : ℤ) : ℝ) * (-(q c.e.j s - ((c.e.ε s : ℤ) : ℝ) * y s -
              ((-((c.e.ε s : ℤ) * c.n s) : ℤ) : ℝ) * M.period s))
          rw [hi, Function.update_self, Function.update_of_ne hj]
          push_cast
          linear_combination (-(y s) + c.n s * M.period s) * unit_sq (c.e.ε s)
        rw [h1, norm_signDiag, norm_neg]
        exact h _ _ c.e.parity _
      · by_cases hj : c.e.j = i
        · have h1 : c.rel (Function.update q i y) =
              q c.e.i - signDiag c.e.ε y - M.shiftVec c.n := by
            ext s
            change Function.update q i y c.e.i s - ((c.e.ε s : ℤ) : ℝ) *
                Function.update q i y c.e.j s - c.n s * M.period s =
              q c.e.i s - ((c.e.ε s : ℤ) : ℝ) * y s - c.n s * M.period s
            rw [hj, Function.update_self, Function.update_of_ne hi]
          rw [h1]
          exact h _ _ c.e.parity _
        · have h1 : c.rel (Function.update q i y) = c.rel q := by
            ext s
            change Function.update q i y c.e.i s - ((c.e.ε s : ℤ) : ℝ) *
                Function.update q i y c.e.j s - c.n s * M.period s =
              q c.e.i s - ((c.e.ε s : ℤ) : ℝ) * q c.e.j s - c.n s * M.period s
            rw [Function.update_of_ne hi, Function.update_of_ne hj]
          rw [h1]
          exact hq c
  · push Not at h
    obtain ⟨i, ε, hε, n, h⟩ := h
    set w := q i - signDiag ε y - M.shiftVec n with hw
    have hc : Continuous fun δ : ℝ => Function.update q i (q i - δ • w) :=
      continuous_const.update i (by fun_prop)
    have h0 : ∀ᶠ δ in 𝓝 (0 : ℝ), M.UStrict (Function.update q i (q i - δ • w)) := by
      refine hc.continuousAt.eventually ((Brid.isOpen_uStrict M).mem_nhds ?_)
      simpa using hq
    obtain ⟨η, hη, h1⟩ := Metric.eventually_nhds_iff.1 h0
    set δ := min (η / 2) (1 / 2) with hδ
    have hδ0 : 0 < δ := lt_min (half_pos hη) (by norm_num)
    have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
    refine ⟨_, ⟨i, ε, hε, n, ?_⟩, h1 (y := δ) ?_⟩
    · have h2 : Function.update q i (q i - δ • w) i - signDiag ε y - M.shiftVec n =
          (1 - δ) • w := by
        rw [Function.update_self, sub_smul, one_smul, hw]
        abel
      rw [h2, norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg w]
    · rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]
      exact (min_le_left _ _).trans_lt (half_lt_self hη)

/-- A sequence of points has a limit point modulo the periods. -/
theorem viae_exists_limit (M : Model κ ν) (y : ℕ → EuclideanSpace ℝ (Fin ν)) :
    ∃ (n : ℕ → Fin ν → ℤ) (y₀ : EuclideanSpace ℝ (Fin ν)), ∀ ε > (0 : ℝ),
      ∃ᶠ k in atTop, ‖y k - M.shiftVec (n k) - y₀‖ < ε := by
  let n : ℕ → Fin ν → ℤ := fun k s => ⌊y k s / M.period s⌋
  let K : Set (EuclideanSpace ℝ (Fin ν)) := WithLp.toLp 2 '' Icc (0 : Fin ν → ℝ) M.period
  have hK : IsCompact K := isCompact_Icc.image (PiLp.continuous_toLp 2 _)
  have hmem : ∀ k, y k - M.shiftVec (n k) ∈ K := by
    intro k
    refine ⟨fun s => y k s - n k s * M.period s, ⟨fun s => ?_, fun s => ?_⟩, ?_⟩
    · have hP := Brid.period_pos M s
      have h1 := (le_div_iff₀ hP).1 (Int.floor_le (y k s / M.period s))
      simpa [n] using h1
    · have hP := Brid.period_pos M s
      have h1 := (div_lt_iff₀ hP).1 (Int.lt_floor_add_one (y k s / M.period s))
      simp only [n]
      linarith
    · ext s
      simp [viae_shiftVec_apply]
  obtain ⟨y₀, -, θ, hθ, hlim⟩ := hK.tendsto_subseq hmem
  refine ⟨n, y₀, fun ε hε => ?_⟩
  have h1 : ∀ᶠ m in atTop, ‖y (θ m) - M.shiftVec (n (θ m)) - y₀‖ < ε := by
    filter_upwards [Metric.tendsto_nhds.1 hlim ε hε] with m hm
    simpa [dist_eq_norm] using hm
  exact hθ.tendsto_atTop.frequently h1.frequently

/-- Times one apart. -/
theorem viae_tendsto_succ : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

/-- In almost every orbit of a settled system some ball comes near one of the given points, each of them
at its own time. -/
theorem viae_visit_points [Nonempty κ] (hν : 1 ≤ ν) (hs : M.Settled) (hN : 2 ≤ Fintype.card κ)
    (y : ℕ → EuclideanSpace ℝ (Fin ν)) (K : ℕ) :
    ∀ᵐ p ∂(Measure.addHaar : Measure (Conf κ ν × Conf κ ν)), M.UStrict p.1 →
      ∃ k ≥ K, p ∈ M.regularTo ((k : ℝ) + 1) ∧
        viaeEnd M ((k : ℝ) + 1) p ∈ viaeNear M (2 * M.radius) (y k) := by
  by_cases hne : ∃ q : Conf κ ν, M.UStrict q
  swap
  · exact Eventually.of_forall fun p hp => absurd ⟨_, hp⟩ hne
  obtain ⟨q, hq⟩ := hne
  obtain ⟨n, y₀, hlim⟩ := viae_exists_limit M y
  obtain ⟨p₀, ⟨i, ε, hε, m, h1⟩, hp₀⟩ := viae_exists_near hq y₀
  set η := (2 * M.radius - ‖p₀ i - signDiag ε y₀ - M.shiftVec m‖) / 2 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop (hlim η hη0)
  obtain ⟨T, hT, hmix⟩ := hs.flow
  filter_upwards [Avoi.ae_visit hν hN hT hmix (viae_isOpen_near (M := M) (2 * M.radius - η) y₀)
    (viae_lattice_near _ _) ⟨p₀, ⟨i, ε, hε, m, by rw [hη]; linarith⟩, hp₀⟩
    (u := fun j => (φ j : ℝ) + 1) (fun j => by positivity)
    (viae_tendsto_succ.comp hφ.tendsto_atTop) K] with p hp hps
  obtain ⟨j, hj, hvis⟩ := hp hps
  obtain ⟨h2, i', ε', hε', m', h3⟩ := viae_visit_iff.1 hvis
  refine ⟨φ j, hj.trans (hφ.id_le j), h2, i', ε', hε',
    fun s => m' s - (ε' s : ℤ) * n (φ j) s, ?_⟩
  have h4 : viaeEnd M ((φ j : ℝ) + 1) p i' - signDiag ε' (y (φ j)) -
      M.shiftVec (fun s => m' s - (ε' s : ℤ) * n (φ j) s) =
      (viaeEnd M ((φ j : ℝ) + 1) p i' - signDiag ε' y₀ - M.shiftVec m') -
        signDiag ε' (y (φ j) - M.shiftVec (n (φ j)) - y₀) := by
    ext s
    simp only [PiLp.sub_apply, signDiag_apply, viae_shiftVec_apply]
    push_cast
    ring
  rw [h4]
  refine (norm_sub_le _ _).trans_lt ?_
  rw [norm_signDiag]
  linarith [hP j]

theorem viae_measurableSet_near {X : Type*} [MeasurableSpace X] {f : X → Conf κ ν}
    {g : X → EuclideanSpace ℝ (Fin ν)} (hf : Measurable f) (hg : Measurable g) (r : ℝ) :
    MeasurableSet {x | f x ∈ viaeNear M r (g x)} := by
  have h : {x | f x ∈ viaeNear M r (g x)} = ⋃ (i : κ) (ε : Fin ν → ℤˣ) (n : Fin ν → ℤ),
      {x | M.IsParity ε ∧ ‖f x i - signDiag ε (g x) - M.shiftVec n‖ < r} := by
    ext x
    simp [viaeNear]
  rw [h]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun ε => MeasurableSet.iUnion fun n => ?_
  by_cases hε : M.IsParity ε
  · simp only [hε, true_and]
    have h1 : Measurable fun x => signDiag ε (g x) :=
      (LinearMap.continuous_of_finiteDimensional (signDiag ε)).measurable.comp hg
    have h2 : Measurable fun x => f x i := (measurable_pi_apply i).comp hf
    exact measurableSet_lt ((h2.sub h1).sub measurable_const).norm measurable_const
  · simp [hε]

variable (M) in
/-- The positions at which two balls overlap, when the parity on the axis `s` is reversed. -/
@[expose] def viaeOpposite (s : Fin ν) : Set (Conf κ ν) :=
  {q | ∃ i j, i < j ∧ ∃ ε, M.IsParity ε ∧ ∃ n,
    ‖M.urel q i j (Function.update ε s (-1)) n‖ < 2 * M.radius}

theorem viae_isOpen_opposite (s : Fin ν) : IsOpen (viaeOpposite M s) := by
  rw [isOpen_iff_mem_nhds]
  rintro q ⟨i, j, hij, ε, hε, n, h⟩
  have h1 : Continuous fun q : Conf κ ν => ‖M.urel q i j (Function.update ε s (-1)) n‖ := by
    unfold urel
    fun_prop
  filter_upwards [h1.continuousAt.eventually_lt_const h] with q' h'
  exact ⟨i, j, hij, ε, hε, n, h'⟩

theorem viae_lattice_opposite (s : Fin ν) : M.LatticeInvariant (viaeOpposite M s) := by
  rintro m q ⟨i, j, hij, ε, hε, n, h⟩
  refine ⟨i, j, hij, ε, hε,
    fun t => n t + m i t - ((Function.update ε s (-1) t : ℤˣ) : ℤ) * m j t, ?_⟩
  convert h using 2
  ext t
  change q i t + m i t * M.period t - (((Function.update ε s (-1) t : ℤˣ) : ℤ) : ℝ) *
      (q j t + m j t * M.period t) -
      ((n t + m i t - ((Function.update ε s (-1) t : ℤˣ) : ℤ) * m j t : ℤ) : ℝ) * M.period t =
    q i t - (((Function.update ε s (-1) t : ℤˣ) : ℤ) : ℝ) * q j t - n t * M.period t
  push_cast
  ring

/-- When the axis `s` is periodic and there is a strict configuration, there is one in which two balls
have opposite positions on `s` and are near each other on the other axes. -/
theorem viae_exists_opposite {s : Fin ν} (hs : s ∉ M.box) (hN : 2 ≤ Fintype.card κ) {q₀ : Conf κ ν}
    (hq₀ : M.UStrict q₀) : ∃ q' ∈ viaeOpposite M s, M.UStrict q' := by
  obtain ⟨q, hq, i, j, hij, ε, hε, n, h⟩ := Bwin.exists_near hs hN hq₀
  set a : ℝ := -(q i s + q j s) / 2 with ha
  refine ⟨fun k => WithLp.toLp 2 fun t => q k t + if t = s then a else 0,
    ⟨i, j, hij, ε, hε, Function.update n s 0, ?_⟩, fun c => ?_⟩
  · convert h using 2
    ext t
    rw [Bwin.dropAxis_apply]
    change (q i t + if t = s then a else 0) - (((Function.update ε s (-1) t : ℤˣ) : ℤ) : ℝ) *
        (q j t + if t = s then a else 0) - ((Function.update n s 0 t : ℤ) : ℝ) * M.period t =
      if t = s then 0 else q i t - ((ε t : ℤ) : ℝ) * q j t - n t * M.period t
    by_cases ht : t = s
    · subst ht
      simp [ha]
      ring
    · simp [ht]
  · convert hq c using 2
    ext t
    change (q c.e.i t + if t = s then a else 0) - ((c.e.ε t : ℤ) : ℝ) *
        (q c.e.j t + if t = s then a else 0) - c.n t * M.period t =
      q c.e.i t - ((c.e.ε t : ℤ) : ℝ) * q c.e.j t - c.n t * M.period t
    by_cases ht : t = s
    · subst ht
      rw [c.e.parity t hs]
      simp
    · simp [ht]

end Near

/-! ### Overlaps in the given system -/

section Overlap

variable {κ ι : Type*} [Fintype κ] [LinearOrder κ] [Fintype ι] [LinearOrder ι] {ν : ℕ}
  {M : Model ι ν} {M' : Model κ ν} (E : SignedEmbedding M M')

/-- A ball of the smaller system near the position of a forgotten ball gives an overlap. -/
theorem viae_near_overlap {Q : Conf ι ν} {j : ι} (hj : ∀ k, E.f k ≠ j)
    (h : E.map Q ∈ viaeNear M' (2 * M'.radius) (Q j)) :
    ∃ c : M.Contact, ‖c.rel Q‖ < 2 * M.radius := by
  obtain ⟨k, ε, hε, n, h⟩ := h
  refine viae_contact_of_urel (hj k) (ε := fun s => E.σ k s * ε s) (fun s hs => ?_)
    (n := fun s => (E.σ k s : ℤ) * n s) ?_
  · change E.σ k s * ε s = 1
    rw [E.sign s hs, hε s fun h => hs (E.box h), one_mul]
  · have h1 : E.map Q k - signDiag ε (Q j) - M'.shiftVec n = signDiag (E.σ k)
        (M.urel Q (E.f k) j (fun s => E.σ k s * ε s) fun s => (E.σ k s : ℤ) * n s) := by
      ext s
      change ((E.σ k s : ℤ) : ℝ) * Q (E.f k) s - ((ε s : ℤ) : ℝ) * Q j s - n s * M'.period s =
        ((E.σ k s : ℤ) : ℝ) * (Q (E.f k) s - (((E.σ k s * ε s : ℤˣ) : ℤ) : ℝ) * Q j s -
          (((E.σ k s : ℤ) * n s : ℤ) : ℝ) * M.period s)
      rw [E.period]
      push_cast
      linear_combination (((ε s : ℤ) : ℝ) * Q j s + n s * M.period s) * unit_sq (E.σ k s)
    rwa [h1, norm_signDiag, E.radius] at h

/-- Opposite positions on an axis that is periodic only in the smaller system give an overlap. -/
theorem viae_opposite_overlap {Q : Conf ι ν} {s : Fin ν} (hs : s ∈ M.box)
    (h : E.map Q ∈ viaeOpposite M' s) : ∃ c : M.Contact, ‖c.rel Q‖ < 2 * M.radius := by
  obtain ⟨i, j, hij, ε, hε, n, h⟩ := h
  set ε' := Function.update ε s (-1) with hε'
  have h1 : M'.urel (E.map Q) i j ε' n = signDiag (E.σ i)
      (M.urel Q (E.f i) (E.f j) (fun t => E.σ i t * ε' t * E.σ j t)
        fun t => (E.σ i t : ℤ) * n t) := by
    ext t
    change ((E.σ i t : ℤ) : ℝ) * Q (E.f i) t - ((ε' t : ℤ) : ℝ) *
        (((E.σ j t : ℤ) : ℝ) * Q (E.f j) t) - n t * M'.period t =
      ((E.σ i t : ℤ) : ℝ) * (Q (E.f i) t -
        (((E.σ i t * ε' t * E.σ j t : ℤˣ) : ℤ) : ℝ) * Q (E.f j) t -
          (((E.σ i t : ℤ) * n t : ℤ) : ℝ) * M.period t)
    rw [E.period]
    push_cast
    linear_combination (((ε' t : ℤ) : ℝ) * ((E.σ j t : ℤ) : ℝ) * Q (E.f j) t +
      n t * M.period t) * unit_sq (E.σ i t)
  rw [h1, norm_signDiag, E.radius] at h
  refine viae_contact_of_urel (E.mono hij).ne (fun t ht => ?_) h
  have h3 : t ≠ s := fun h4 => ht (h4 ▸ hs)
  have h4 : ε' t = 1 := by
    rw [hε', Function.update_of_ne h3]
    exact hε t fun h5 => ht (E.box h5)
  change E.σ i t * ε' t * E.σ j t = 1
  rw [E.sign t ht, E.sign t ht, h4, one_mul, one_mul]

end Overlap

/-! ### The clusters of a type -/

section Clusters

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν} (m : TailMode M)

/-- The signs of a cluster. -/
@[expose] def viaeSign (V : Finset ι) (i : ι) (s : Fin ν) : ℤˣ :=
  if s ∈ m.bal V then m.sign s i else 1

/-- The embedding of the balls of a cluster with their signs. -/
@[expose] noncomputable def viaeEmb (V : Finset ι) : SignedEmbedding M (m.small V) :=
  embedSub V (m.bal V) (m.bal_sub V) (fun k => viaeSign m V k)
    fun _ hs _ => ite_eq_right fun h => hs (m.bal_sub V h)

theorem viae_proj_apply (V : Finset ι) (q : Conf ι ν) (k : V) (s : Fin ν) :
    m.proj V q k s = ((viaeSign m V k s : ℤ) : ℝ) * q k s := by
  change (if s ∈ m.bal V then ((m.sign s k : ℤ) : ℝ) * q k s else q k s) = _
  unfold viaeSign
  split_ifs <;> simp

theorem viaeEmb_map (V : Finset ι) (q : Conf ι ν) : (viaeEmb m V).map q = m.proj V q := by
  ext k s
  rw [viae_proj_apply]
  rfl

theorem viae_proj_strict (V : Finset ι) {q : Conf ι ν} (h : M.UStrict q) :
    (m.small V).UStrict (m.proj V q) := by
  rw [← viaeEmb_map]
  exact (viaeEmb m V).map_strict h

theorem viae_proj_congr {V : Finset ι} {q q' : Conf ι ν} (h : ∀ i ∈ V, q i = q' i) :
    m.proj V q = m.proj V q' := by
  ext k s
  rw [viae_proj_apply, viae_proj_apply, h k k.2]

/-- The part in a cluster and the positions of the other balls are arbitrary. -/
theorem viae_proj_extend (V : Finset ι) (r : Conf {i // i ∉ V} ν) (p : Conf V ν) :
    ∃ q : Conf ι ν, (∀ i : {i // i ∉ V}, q i = r i) ∧ m.proj V q = p := by
  refine ⟨fun i => if h : i ∈ V then signDiag (viaeSign m V i) (p ⟨i, h⟩) else r ⟨i, h⟩,
    fun i => dite_eq_right i.2, ?_⟩
  ext k s
  rw [viae_proj_apply, dite_eq_left k.2, signDiag_apply, ← mul_assoc, unit_sq, one_mul]

/-- The state of a cluster. -/
@[expose] noncomputable def viaeState (V : Finset ι) :
    (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf V ν × Conf V ν) := (m.proj V).prodMap (m.proj V)

theorem viaeState_surjective (V : Finset ι) : Function.Surjective (viaeState m V) := by
  rintro ⟨p, p'⟩
  obtain ⟨q, -, hq⟩ := viae_proj_extend m V 0 p
  obtain ⟨q', -, hq'⟩ := viae_proj_extend m V 0 p'
  exact ⟨(q, q'), Prod.ext hq hq'⟩

/-- When a cluster has a balanced axis, almost every orbit of its smaller system leads to an overlap of
two of its balls, for the opposite parity on this axis. -/
theorem viae_balanced (hν : 1 ≤ ν) {V : Finset ι} (hcard : 2 ≤ V.card) {s : Fin ν}
    (hs : s ∈ m.bal V) (hset : (m.small V).Settled) (K : ℕ) :
    ∀ᵐ x ∂(Measure.addHaar : Measure (Conf ι ν × Conf ι ν)), M.UStrict x.1 → ∃ k ≥ K,
      ∀ Q, m.proj V Q = viaeEnd (m.small V) ((k : ℝ) + 1) (m.proj V x.1, m.proj V x.2) →
        ∃ c : M.Contact, ‖c.rel Q‖ < 2 * M.radius := by
  have hN : 2 ≤ Fintype.card V := by rwa [Fintype.card_coe]
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  by_cases hne : ∃ q : Conf ι ν, M.UStrict q
  swap
  · exact Eventually.of_forall fun p hp => absurd ⟨_, hp⟩ hne
  obtain ⟨q, hq⟩ := hne
  have hsb : s ∉ (m.small V).box := fun h => (Finset.mem_sdiff.1 h).2 hs
  obtain ⟨p, hpO, hp⟩ := viae_exists_opposite hsb hN (viae_proj_strict m V hq)
  obtain ⟨T, hT, hmix⟩ := hset.flow
  have h1 := viae_ae_pull (viaeState m V) (viaeState_surjective m V)
    (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) _
    (Avoi.ae_visit hν hN hT hmix (viae_isOpen_opposite (M := m.small V) s)
      (viae_lattice_opposite s) ⟨p, hpO, hp⟩
      (u := fun j => (j : ℝ) + 1) (fun j => by positivity) viae_tendsto_succ K)
  filter_upwards [h1] with x hx hxs
  obtain ⟨k, hk, hvis⟩ := hx (viae_proj_strict m V hxs)
  refine ⟨k, hk, fun Q hQ => ?_⟩
  have h2 := (viae_visit_iff.1 hvis).2
  refine viae_opposite_overlap (viaeEmb m V) (m.bal_sub V hs) ?_
  rw [viaeEmb_map, hQ]
  exact h2

theorem viae_half_congr {V : Finset ι} (hV : V.Nonempty) (b : ℤˣ) {q q' : Conf ι ν}
    (h : ∀ i ∈ V, q i = q' i) : m.half V hV b q = m.half V hV b q' := by
  ext l s
  change _ * ((q (V.min' hV) s - _ * q (V.max' hV) s) / 2) =
    _ * ((q' (V.min' hV) s - _ * q' (V.max' hV) s) / 2)
  rw [h _ (V.min'_mem hV), h _ (V.max'_mem hV)]

/-- The first ball of a pair is the sum of the two halves. -/
theorem viae_half_sum {V : Finset ι} (hV : V.Nonempty) (q : Conf ι ν) :
    m.half V hV 1 q ⟨V.min' hV, V.min'_mem hV⟩ + m.half V hV (-1) q ⟨V.min' hV, V.min'_mem hV⟩ =
      q (V.min' hV) := by
  ext s
  change (if V.min' hV = V.min' hV then (1 : ℝ) else -1) * ((q (V.min' hV) s -
      ((((1 : ℤˣ) * m.par V s : ℤˣ) : ℤ) : ℝ) * q (V.max' hV) s) / 2) +
    (if V.min' hV = V.min' hV then (1 : ℝ) else -1) * ((q (V.min' hV) s -
      ((((-1 : ℤˣ) * m.par V s : ℤˣ) : ℤ) : ℝ) * q (V.max' hV) s) / 2) = _
  simp only [ite_true]
  push_cast
  ring

/-- One ball of a cluster at a fixed time, as a measurable function of the initial states of the balls of
the cluster. -/
theorem viae_other {V : Finset ι} (hV : V ∈ m.parts) :
    ∃ j ∈ V, ∃ Y : ℕ → Conf ι ν × Conf ι ν → EuclideanSpace ℝ (Fin ν), (∀ k, Measurable (Y k)) ∧
      (∀ k x x', (∀ i ∈ V, x.1 i = x'.1 i ∧ x.2 i = x'.2 i) → Y k x = Y k x') ∧
      ∀ (k : ℕ) x Q, m.RegularTo ((k : ℝ) + 1) x → m.EndsAt ((k : ℝ) + 1) x Q → Q j = Y k x := by
  have hVn := m.nonempty V hV
  have : Nonempty V := ⟨⟨_, hVn.choose_spec⟩⟩
  have hpos : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 1 := fun k => by positivity
  by_cases ha : V ∈ m.anti
  · let a : V := ⟨V.min' hVn, V.min'_mem hVn⟩
    refine ⟨a, a.2, fun k x =>
      viaeEnd (m.torus V) ((k : ℝ) + 1) (m.half V hVn 1 x.1, m.half V hVn 1 x.2) a +
        viaeEnd (m.torus V) ((k : ℝ) + 1) (m.half V hVn (-1) x.1, m.half V hVn (-1) x.2) a,
      fun k => ?_, fun k x x' h => ?_, fun k x Q hR hQ => ?_⟩
    · have h1 : ∀ b : ℤˣ, Measurable fun x : Conf ι ν × Conf ι ν =>
          viaeEnd (m.torus V) ((k : ℝ) + 1) (m.half V hVn b x.1, m.half V hVn b x.2) a := by
        intro b
        have h2 : Measurable (m.half V hVn b) :=
          (LinearMap.continuous_of_finiteDimensional _).measurable
        exact (measurable_pi_apply a).comp ((viae_measurable_end (hpos k)).comp
          ((h2.comp measurable_fst).prodMk (h2.comp measurable_snd)))
      exact (h1 1).add (h1 (-1))
    · simp only [viae_half_congr m hVn _ fun i hi => (h i hi).1,
        viae_half_congr m hVn _ fun i hi => (h i hi).2]
    · simp only
      rw [viaeEnd_eq (hR.2 V ha hVn 1), viaeEnd_eq (hR.2 V ha hVn (-1)), ← hQ.2 V ha hVn 1,
        ← hQ.2 V ha hVn (-1)]
      exact (viae_half_sum m hVn Q).symm
  · obtain ⟨j, hj⟩ := hVn
    refine ⟨j, hj, fun k x => signDiag (viaeSign m V j)
      (viaeEnd (m.small V) ((k : ℝ) + 1) (m.proj V x.1, m.proj V x.2) ⟨j, hj⟩),
      fun k => ?_, fun k x x' h => ?_, fun k x Q hR hQ => ?_⟩
    · have h2 : Measurable (m.proj V) :=
        (LinearMap.continuous_of_finiteDimensional _).measurable
      exact (LinearMap.continuous_of_finiteDimensional (signDiag (viaeSign m V j))).measurable.comp
        ((measurable_pi_apply (⟨j, hj⟩ : V)).comp ((viae_measurable_end (hpos k)).comp
          ((h2.comp measurable_fst).prodMk (h2.comp measurable_snd))))
    · simp only [viae_proj_congr m fun i hi => (h i hi).1,
        viae_proj_congr m fun i hi => (h i hi).2]
    · simp only
      rw [viaeEnd_eq (hR.1 V hV ha), ← hQ.1 V hV ha]
      ext s
      rw [signDiag_apply, viae_proj_apply, ← mul_assoc, unit_sq, one_mul]

/-- When there is another cluster, almost every orbit of a cluster of at least two balls comes near one of
its balls. -/
theorem viae_clusters (hν : 1 ≤ ν) {V V' : Finset ι} (hV : V ∈ m.parts) (hVa : V ∉ m.anti)
    (hcard : 2 ≤ V.card) (hset : (m.small V).Settled) (hV' : V' ∈ m.parts) (hne : V' ≠ V)
    (K : ℕ) : ∀ᵐ x ∂(Measure.addHaar : Measure (Conf ι ν × Conf ι ν)), M.UStrict x.1 → ∃ k ≥ K,
      m.RegularTo ((k : ℝ) + 1) x → ∀ Q, m.EndsAt ((k : ℝ) + 1) x Q →
        ∃ c : M.Contact, ‖c.rel Q‖ < 2 * M.radius := by
  have hN : 2 ≤ Fintype.card V := by rwa [Fintype.card_coe]
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hpos : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 1 := fun k => by positivity
  obtain ⟨j, hj, Y, hYm, hYc, hY⟩ := viae_other m hV'
  have hdisj : ∀ i ∈ V', i ∉ V := fun i hi hi' =>
    Finset.disjoint_left.1 (m.disjoint V' hV' V hV hne) hi hi'
  let ex : Conf {i // i ∉ V} ν → Conf ι ν := fun r i => if h : i ∈ V then 0 else r ⟨i, h⟩
  have hex : Continuous ex := by
    refine continuous_pi fun i => ?_
    by_cases h : i ∈ V
    · simp only [ex, h, dite_true]
      exact continuous_const
    · simp only [ex, h, dite_false]
      exact continuous_apply _
  let P : (Conf {i // i ∉ V} ν × Conf {i // i ∉ V} ν) × (Conf V ν × Conf V ν) → Prop := fun w =>
    (m.small V).UStrict w.2.1 → ∃ k ≥ K, w.2 ∈ (m.small V).regularTo ((k : ℝ) + 1) ∧
      viaeEnd (m.small V) ((k : ℝ) + 1) w.2 ∈ viaeNear (m.small V) (2 * (m.small V).radius)
        (Y k (ex w.1.1, ex w.1.2))
  have hPm : MeasurableSet {w | P w} := by
    have h1 : {w | P w} = (Prod.snd ⁻¹' (Prod.fst ⁻¹' {q : Conf V ν | (m.small V).UStrict q}))ᶜ ∪
        ⋃ k : ℕ, {w | k ≥ K ∧ (w.2 ∈ (m.small V).regularTo ((k : ℝ) + 1) ∧
          viaeEnd (m.small V) ((k : ℝ) + 1) w.2 ∈ viaeNear (m.small V) (2 * (m.small V).radius)
            (Y k (ex w.1.1, ex w.1.2)))} := by
      ext w
      simp only [P, mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, mem_iUnion]
      tauto
    rw [h1]
    refine (measurable_snd (measurable_fst viae_measurableSet_strict)).compl.union
      (MeasurableSet.iUnion fun k => ?_)
    by_cases hk : k ≥ K
    · simp only [hk, true_and]
      refine (measurable_snd (viae_measurableSet_regularTo (hpos k))).inter
        (viae_measurableSet_near ((viae_measurable_end (hpos k)).comp measurable_snd)
          ((hYm k).comp ?_) _)
      exact ((hex.comp continuous_fst).prodMk (hex.comp continuous_snd)).measurable.comp
        measurable_fst
    · simp [hk]
  have hPae : ∀ᵐ w ∂((Measure.addHaar : Measure (Conf {i // i ∉ V} ν × Conf {i // i ∉ V} ν)).prod
      (Measure.addHaar : Measure (Conf V ν × Conf V ν))), P w := by
    rw [Measure.ae_prod_iff_ae_ae hPm]
    exact Eventually.of_forall fun r =>
      viae_visit_points hν hset hN (fun k => Y k (ex r.1, ex r.2)) K
  have hB : BorelSpace ((Conf {i // i ∉ V} ν × Conf {i // i ∉ V} ν) × (Conf V ν × Conf V ν)) :=
    viae_borel_prod
  have hH := viae_haar_prod (Measure.addHaar : Measure (Conf {i // i ∉ V} ν × Conf {i // i ∉ V} ν))
    (Measure.addHaar : Measure (Conf V ν × Conf V ν))
  let res : Conf ι ν →ₗ[ℝ] Conf {i // i ∉ V} ν := LinearMap.funLeft ℝ _ Subtype.val
  let L : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf {i // i ∉ V} ν × Conf {i // i ∉ V} ν) × (Conf V ν × Conf V ν) :=
    (res.prodMap res).prod (viaeState m V)
  have hL : Function.Surjective L := by
    rintro ⟨⟨r, r'⟩, ⟨p, p'⟩⟩
    obtain ⟨q, hq1, hq2⟩ := viae_proj_extend m V r p
    obtain ⟨q', hq1', hq2'⟩ := viae_proj_extend m V r' p'
    exact ⟨(q, q'), Prod.ext (Prod.ext (funext hq1) (funext hq1')) (Prod.ext hq2 hq2')⟩
  filter_upwards [viae_ae_pull L hL (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) _ hPae]
    with x hx hxs
  obtain ⟨k, hk, h1, h2⟩ := hx (viae_proj_strict m V hxs)
  refine ⟨k, hk, fun hR Q hQ => ?_⟩
  have h3 : Y k (ex (L x).1.1, ex (L x).1.2) = Y k x := by
    refine hYc k _ _ fun i hi => ⟨?_, ?_⟩
    · exact dite_eq_right (hdisj i hi)
    · exact dite_eq_right (hdisj i hi)
  rw [h3, ← hY k x Q hR hQ] at h2
  refine viae_near_overlap (viaeEmb m V) (j := j) (fun l hl => hdisj j hj (hl ▸ l.2)) ?_
  rw [viaeEmb_map, hQ.1 V hV hVa, ← viaeEnd_eq (hR.1 V hV hVa)]
  exact h2

end Clusters

/-! ### Two balls on a torus -/

section Torus

variable {κ : Type*} [Fintype κ] [LinearOrder κ] {ν : ℕ} {M : Model κ ν}

variable (M) in
/-- The positions at which the balls `i` and `j` are, up to periods, near each other on the axis `s`. -/
@[expose] def viaeLine (i j : κ) (s : Fin ν) (c : ℝ) : Set (Conf κ ν) :=
  {q | ∃ n : ℤ, |q i s - q j s - n * M.period s| < c}

theorem viae_isOpen_line (i j : κ) (s : Fin ν) (c : ℝ) : IsOpen (viaeLine M i j s c) := by
  have h : viaeLine M i j s c = ⋃ n : ℤ, {q | |q i s - q j s - n * M.period s| < c} := by
    ext q
    simp [viaeLine]
  rw [h]
  exact isOpen_iUnion fun n => isOpen_lt (by fun_prop) continuous_const

theorem viae_lattice_line (i j : κ) (s : Fin ν) (c : ℝ) :
    M.LatticeInvariant (viaeLine M i j s c) := by
  rintro k q ⟨n, hn⟩
  refine ⟨n + k i s - k j s, ?_⟩
  convert hn using 2
  change q i s + k i s * M.period s - (q j s + k j s * M.period s) -
    ((n + k i s - k j s : ℤ) : ℝ) * M.period s = _
  push_cast
  ring

/-- There is a strict configuration in which the two balls are near each other on the axis `s`. -/
theorem viae_exists_line (hν : 2 ≤ ν) (hbox : M.box = ∅) {i j : κ} (hij : i < j)
    (hκ : ∀ l, l = i ∨ l = j) {q : Conf κ ν} (hq : M.UStrict q) (s : Fin ν) :
    ∃ c, 0 < c ∧ c < 2 * M.radius ∧ 2 * c < M.period s ∧
      ∃ p ∈ viaeLine M i j s c, M.UStrict p := by
  have hr := M.radius_pos
  have hP : ∀ s, 0 < M.period s := fun s => Brid.period_pos M s
  obtain ⟨c, hc, hcs⟩ := Apod.apod_exists_radii hν (by positivity : 0 < 2 * M.radius) hP
    (Apod.apod_diagonal hbox hij hκ hq)
  obtain ⟨c', h1, h2⟩ := exists_between
    (lt_min (hc s).2.1 (show c s < M.period s / 2 by linarith [(hc s).2.2]))
  have h3 := h2.trans_le (min_le_right _ _)
  refine ⟨c', (hc s).1.trans_lt h1, h2.trans_le (min_le_left _ _), by linarith,
    fun l => if l = i then WithLp.toLp 2 c else 0, ⟨0, ?_⟩, fun e => ?_⟩
  · simpa [hij.ne', abs_of_nonneg (hc s).1] using h1
  · refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    refine hcs.trans_le (Finset.sum_le_sum fun s' _ => ?_)
    rw [Apod.apod_contact_rel hbox hij hκ]
    simpa [hij.ne'] using
      Avln.avln_le_shift (hc s').1 (by linarith [(hc s').2.2] : c s' ≤ M.period s' / 2) (e.n s')

variable (M) in
/-- The positions at which the balls `i` and `j` are, up to periods, near each other on the axes different
from `s`. -/
@[expose] def viaeCross (i j : κ) (s : Fin ν) (c : ℝ) : Set (Conf κ ν) :=
  {q | ∃ n : Fin ν → ℤ, c ^ 2 + ∑ s' ∈ Finset.univ.erase s,
    (q i s' - q j s' - n s' * M.period s') ^ 2 < (2 * M.radius) ^ 2}

theorem viae_isOpen_cross (i j : κ) (s : Fin ν) (c : ℝ) : IsOpen (viaeCross M i j s c) := by
  have h : viaeCross M i j s c = ⋃ n : Fin ν → ℤ, {q | c ^ 2 + ∑ s' ∈ Finset.univ.erase s,
      (q i s' - q j s' - n s' * M.period s') ^ 2 < (2 * M.radius) ^ 2} := by
    ext q
    simp [viaeCross]
  rw [h]
  refine isOpen_iUnion fun n => isOpen_lt ?_ continuous_const
  fun_prop

theorem viae_lattice_cross (i j : κ) (s : Fin ν) (c : ℝ) :
    M.LatticeInvariant (viaeCross M i j s c) := by
  rintro k q ⟨n, hn⟩
  refine ⟨fun s' => n s' + k i s' - k j s', lt_of_eq_of_lt ?_ hn⟩
  congr 1
  refine Finset.sum_congr rfl fun s' _ => ?_
  change (q i s' + k i s' * M.period s' - (q j s' + k j s' * M.period s') -
    ((n s' + k i s' - k j s' : ℤ) : ℝ) * M.period s') ^ 2 = _
  push_cast
  ring

/-- There is a strict configuration in which the two balls are near each other on the axes different from
`s`: the relative vector has half a period on `s` and a common multiple of the half periods on the
other axes. -/
theorem viae_exists_cross (hbox : M.box = ∅) {i j : κ} (hij : i < j) (hκ : ∀ l, l = i ∨ l = j)
    {q : Conf κ ν} (hq : M.UStrict q) (s : Fin ν) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 2 * M.radius)
    (hc' : 2 * c < M.period s) : ∃ p ∈ viaeCross M i j s c, M.UStrict p := by
  have hP : ∀ s, 0 < M.period s := fun s => Brid.period_pos M s
  have hK := Apod.apod_diagonal hbox hij hκ hq
  have hsum := Finset.add_sum_erase Finset.univ (fun s' => (M.period s' / 2) ^ 2)
    (Finset.mem_univ s)
  have hc1 : c ^ 2 < (M.period s / 2) ^ 2 := pow_lt_pow_left₀ (by linarith) hc0 two_ne_zero
  have hc2 : c ^ 2 < (2 * M.radius) ^ 2 := pow_lt_pow_left₀ hc hc0 two_ne_zero
  obtain ⟨l, hl0, hl1, hl2, hl3⟩ := Avln.avln_exists_factor
    (K := ∑ s' ∈ Finset.univ.erase s, (M.period s' / 2) ^ 2)
    (a := (2 * M.radius) ^ 2 - (M.period s / 2) ^ 2) (b := (2 * M.radius) ^ 2 - c ^ 2)
    (by linarith) (by linarith) (by linarith)
  rw [Finset.mul_sum] at hl2 hl3
  let d : EuclideanSpace ℝ (Fin ν) :=
    WithLp.toLp 2 fun s' => if s' = s then M.period s / 2 else l * (M.period s' / 2)
  have hds : d s = M.period s / 2 := by simp [d]
  have hds' : ∀ s' ∈ Finset.univ.erase s, d s' = l * (M.period s' / 2) := fun s' hs' => by
    simp [d, Finset.ne_of_mem_erase hs']
  have hd0 : ∀ s', 0 ≤ d s' ∧ d s' ≤ M.period s' / 2 := by
    intro s'
    have hP' := hP s'
    by_cases h : s' = s
    · subst h
      rw [hds]
      exact ⟨by linarith, le_rfl⟩
    · rw [hds' s' (Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩)]
      exact ⟨mul_nonneg hl0 (by linarith), mul_le_of_le_one_left (by linarith) hl1⟩
  have hsq : ∑ s' ∈ Finset.univ.erase s, d s' ^ 2 =
      ∑ s' ∈ Finset.univ.erase s, l ^ 2 * (M.period s' / 2) ^ 2 :=
    Finset.sum_congr rfl fun s' hs' => by rw [hds' s' hs', mul_pow]
  have hdn : (2 * M.radius) ^ 2 < ∑ s', d s' ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun s' => d s' ^ 2) (Finset.mem_univ s), hsq]
    simp only [hds]
    linarith
  refine ⟨fun a => if a = i then d else 0, ⟨0, ?_⟩, fun e => ?_⟩
  · have h1 : ∑ s' ∈ Finset.univ.erase s, ((if i = i then d else 0 : EuclideanSpace ℝ (Fin ν)) s' -
        (if j = i then d else 0 : EuclideanSpace ℝ (Fin ν)) s' - ((0 : Fin ν → ℤ) s' : ℤ) *
          M.period s') ^ 2 = ∑ s' ∈ Finset.univ.erase s, d s' ^ 2 :=
      Finset.sum_congr rfl fun s' _ => by simp [hij.ne']
    rw [h1, hsq]
    linarith
  · refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    refine hdn.trans_le (Finset.sum_le_sum fun s' _ => ?_)
    rw [Apod.apod_contact_rel hbox hij hκ]
    simpa [hij.ne'] using Avln.avln_le_shift (hd0 s').1 (hd0 s').2 (e.n s')

/-- For almost every pair of states there is a late time at which the first one is near a hyperplane and
the second one near the complementary line. -/
theorem viae_visit_pair [Nonempty κ] (hν : 2 ≤ ν) (hbox : M.box = ∅) (hs : M.Settled)
    (hN : Fintype.card κ = 2) {i j : κ} (hij : i < j) (hκ : ∀ l, l = i ∨ l = j) (s : Fin ν)
    (K : ℕ) : ∃ c, 0 < c ∧
      ∀ᵐ w ∂((Measure.addHaar : Measure (Conf κ ν × Conf κ ν)).prod
        (Measure.addHaar : Measure (Conf κ ν × Conf κ ν))), M.UStrict w.1.1 → M.UStrict w.2.1 →
        ∃ k ≥ K, w.1 ∈ Avoi.visit M (viaeLine M i j s c) ((k : ℝ) + 1) ∧
          w.2 ∈ Avoi.visit M (viaeCross M i j s c) ((k : ℝ) + 1) := by
  by_cases hne : ∃ q : Conf κ ν, M.UStrict q
  swap
  · exact ⟨1, one_pos, Eventually.of_forall fun p hp => absurd ⟨_, hp⟩ hne⟩
  obtain ⟨q, hq⟩ := hne
  have hpos : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 1 := fun k => by positivity
  obtain ⟨c, hc0, hc, hc', hline⟩ := viae_exists_line hν hbox hij hκ hq s
  refine ⟨c, hc0, ?_⟩
  obtain ⟨T, hT, hmix⟩ := hs.flow
  have hO1 := viae_isOpen_line (M := M) i j s c
  have hO2 := viae_isOpen_cross (M := M) i j s c
  have hstr : MeasurableSet {x : Conf κ ν × Conf κ ν | M.UStrict x.1} :=
    measurable_fst viae_measurableSet_strict
  have hm : MeasurableSet {w : (Conf κ ν × Conf κ ν) × (Conf κ ν × Conf κ ν) |
      M.UStrict w.1.1 → M.UStrict w.2.1 →
        ∃ k ≥ K, w.1 ∈ Avoi.visit M (viaeLine M i j s c) ((k : ℝ) + 1) ∧
          w.2 ∈ Avoi.visit M (viaeCross M i j s c) ((k : ℝ) + 1)} := by
    have h1 : {w : (Conf κ ν × Conf κ ν) × (Conf κ ν × Conf κ ν) |
        M.UStrict w.1.1 → M.UStrict w.2.1 →
          ∃ k ≥ K, w.1 ∈ Avoi.visit M (viaeLine M i j s c) ((k : ℝ) + 1) ∧
            w.2 ∈ Avoi.visit M (viaeCross M i j s c) ((k : ℝ) + 1)} =
        (Prod.fst ⁻¹' {x : Conf κ ν × Conf κ ν | M.UStrict x.1})ᶜ ∪
          (Prod.snd ⁻¹' {x : Conf κ ν × Conf κ ν | M.UStrict x.1})ᶜ ∪
          ⋃ k : ℕ, {w | k ≥ K ∧ (w.1 ∈ Avoi.visit M (viaeLine M i j s c) ((k : ℝ) + 1) ∧
            w.2 ∈ Avoi.visit M (viaeCross M i j s c) ((k : ℝ) + 1))} := by
      ext w
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, mem_iUnion]
      tauto
    rw [h1]
    refine ((measurable_fst hstr).compl.union (measurable_snd hstr).compl).union
      (MeasurableSet.iUnion fun k => ?_)
    by_cases hk : k ≥ K
    · simp only [hk, true_and]
      exact (measurable_fst (Avoi.isOpen_visit hO1 (hpos k)).measurableSet).inter
        (measurable_snd (Avoi.isOpen_visit hO2 (hpos k)).measurableSet)
    · simp [hk]
  rw [Measure.ae_prod_iff_ae_ae hm]
  have h1 : ∀ᵐ x ∂(Measure.addHaar : Measure (Conf κ ν × Conf κ ν)), ∀ J : ℕ, M.UStrict x.1 →
      ∃ k ≥ J, x ∈ Avoi.visit M (viaeLine M i j s c) ((k : ℝ) + 1) :=
    ae_all_iff.2 fun J => Avoi.ae_visit (by omega) hN.ge hT hmix hO1 (viae_lattice_line i j s c)
      hline hpos viae_tendsto_succ J
  filter_upwards [h1] with x hx
  by_cases hxs : M.UStrict x.1
  swap
  · exact Eventually.of_forall fun y h => absurd h hxs
  obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop
    (frequently_atTop.2 fun J => (hx J hxs))
  filter_upwards [Avoi.ae_visit (by omega) hN.ge hT hmix hO2 (viae_lattice_cross i j s c)
    (viae_exists_cross hbox hij hκ hq s hc0.le hc hc')
    (u := fun j => (φ j : ℝ) + 1) (fun j => hpos _) (viae_tendsto_succ.comp hφ.tendsto_atTop) K]
    with y hy _ hys
  obtain ⟨k, hk, h2⟩ := hy hys
  exact ⟨φ k, hk.trans (hφ.id_le k), hP k, h2⟩

end Torus

/-! ### The two halves of an antipodal pair -/

section Halves

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν} (m : TailMode M)
  {V : Finset ι} (hV : V.Nonempty)

/-- The first ball of a pair. -/
abbrev viaeFst : V := ⟨V.min' hV, V.min'_mem hV⟩

/-- The second ball of a pair. -/
abbrev viaeSnd : V := ⟨V.max' hV, V.max'_mem hV⟩

theorem viae_torus_box : (m.torus V).box = ∅ := Finset.sdiff_self _

theorem viae_torus_period (s : Fin ν) : (m.torus V).period s = M.period s :=
  Kind.kind_period_sub V M.box subset_rfl s

theorem viae_pair_lt (hcard : V.card = 2) : viaeFst hV < viaeSnd hV :=
  Finset.min'_lt_max'_of_card V (by omega)

theorem viae_pair_cases (hcard : V.card = 2) (l : V) : l = viaeFst hV ∨ l = viaeSnd hV := by
  have hlt := viae_pair_lt hV hcard
  have h1 : ({viaeFst hV, viaeSnd hV} : Finset V) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair hlt.ne, Fintype.card_coe, hcard])
  have h2 : l ∈ ({viaeFst hV, viaeSnd hV} : Finset V) := by rw [h1]; exact Finset.mem_univ l
  simpa using h2

theorem viae_half_fst (b : ℤˣ) (q : Conf ι ν) (s : Fin ν) :
    m.half V hV b q (viaeFst hV) s =
      (q (V.min' hV) s - ((b : ℤ) : ℝ) * ((m.par V s : ℤ) : ℝ) * q (V.max' hV) s) / 2 := by
  change (if V.min' hV = V.min' hV then (1 : ℝ) else -1) * ((q (V.min' hV) s -
    (((b * m.par V s : ℤˣ) : ℤ) : ℝ) * q (V.max' hV) s) / 2) = _
  simp

theorem viae_half_snd (hcard : V.card = 2) (b : ℤˣ) (q : Conf ι ν) (s : Fin ν) :
    m.half V hV b q (viaeSnd hV) s =
      -((q (V.min' hV) s - ((b : ℤ) : ℝ) * ((m.par V s : ℤ) : ℝ) * q (V.max' hV) s) / 2) := by
  have h : V.max' hV ≠ V.min' hV := (Finset.min'_lt_max'_of_card V (by omega)).ne'
  change (if V.max' hV = V.min' hV then (1 : ℝ) else -1) * ((q (V.min' hV) s -
    (((b * m.par V s : ℤˣ) : ℤ) : ℝ) * q (V.max' hV) s) / 2) = _
  simp [h]

theorem viae_half_sub (hcard : V.card = 2) (b : ℤˣ) (q : Conf ι ν) (s : Fin ν) :
    m.half V hV b q (viaeFst hV) s - m.half V hV b q (viaeSnd hV) s =
      q (V.min' hV) s - ((b : ℤ) : ℝ) * ((m.par V s : ℤ) : ℝ) * q (V.max' hV) s := by
  rw [viae_half_fst, viae_half_snd m hV hcard]
  ring

theorem viae_half_strict (hcard : V.card = 2) (hbox : M.box = Finset.univ) (b : ℤˣ) {q : Conf ι ν}
    (h : M.UStrict q) : (m.torus V).UStrict (m.half V hV b q) := by
  intro c
  have hlt := viae_pair_lt hV hcard
  have h1 := h ⟨⟨V.min' hV, V.max' hV, b • m.par V, fun h => hlt.ne (Subtype.ext h),
    fun s hs => absurd (hbox ▸ Finset.mem_univ s) hs⟩, c.n, hlt⟩
  refine h1.trans_eq (congrArg norm ?_)
  ext s
  rw [Apod.apod_contact_rel (viae_torus_box m) hlt (viae_pair_cases hV hcard) c,
    viae_half_sub m hV hcard, viae_torus_period]
  change q (V.min' hV) s - (((b * m.par V s : ℤˣ) : ℤ) : ℝ) * q (V.max' hV) s -
    c.n s * M.period s = _
  push_cast
  ring

/-- The two halves are independent of each other, up to common translations. -/
theorem viae_half_extend (hcard : V.card = 2) (p p' : Conf V ν) :
    ∃ (u : Conf ι ν) (c c' : EuclideanSpace ℝ (Fin ν)),
      m.half V hV 1 u + Avoi.common (m.torus V) c = p ∧
        m.half V hV (-1) u + Avoi.common (m.torus V) c' = p' := by
  have hlt : V.max' hV ≠ V.min' hV := (Finset.min'_lt_max'_of_card V (by omega)).ne'
  have : Nonempty V := ⟨viaeFst hV⟩
  have hb : ∀ s, s ∉ (m.torus V).box := fun s => by
    rw [viae_torus_box]
    exact Finset.notMem_empty s
  let a := viaeFst hV
  let b := viaeSnd hV
  refine ⟨fun l => WithLp.toLp 2 fun s =>
      if l = V.min' hV then (p a s - p b s) / 2 + (p' a s - p' b s) / 2
      else ((m.par V s : ℤ) : ℝ) * ((p' a s - p' b s) / 2 - (p a s - p b s) / 2),
    WithLp.toLp 2 fun s => (p a s + p b s) / 2, WithLp.toLp 2 fun s => (p' a s + p' b s) / 2,
    ?_, ?_⟩
  all_goals
    ext l s
    have h1 := unit_sq (m.par V s)
    rw [Pi.add_apply, PiLp.add_apply, Avoi.common_apply, ite_eq_right (hb s)]
    rcases viae_pair_cases hV hcard l with rfl | rfl
    · rw [viae_half_fst]
      simp only [ite_true, hlt, ite_false, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg]
      first
        | linear_combination (-((p' a s - p' b s) / 2 - (p a s - p b s) / 2) / 2) * h1
        | linear_combination (((p' a s - p' b s) / 2 - (p a s - p b s) / 2) / 2) * h1
    · rw [viae_half_snd m hV hcard]
      simp only [ite_true, hlt, ite_false, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg]
      first
        | linear_combination (((p' a s - p' b s) / 2 - (p a s - p b s) / 2) / 2) * h1
        | linear_combination (-((p' a s - p' b s) / 2 - (p a s - p b s) / 2) / 2) * h1

/-- The state of one half. -/
@[expose] noncomputable def viaeHalf (b : ℤˣ) :
    (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf V ν × Conf V ν) := (m.half V hV b).prodMap (m.half V hV b)

/-- A property of almost all pairs of states of two balls on the torus that does not depend on common
translations and drifts holds for the two halves of almost all states. -/
theorem viae_ae_halves (hcard : V.card = 2)
    {P : Conf V ν × Conf V ν → Conf V ν × Conf V ν → Prop}
    (h : ∀ᵐ w ∂((Measure.addHaar : Measure (Conf V ν × Conf V ν)).prod
      (Measure.addHaar : Measure (Conf V ν × Conf V ν))), P w.1 w.2)
    (hmove : ∀ (p p' : Conf V ν × Conf V ν) (c d c' d' : EuclideanSpace ℝ (Fin ν)),
      P (p.1 + Avoi.common (m.torus V) c, p.2 + Avoi.common (m.torus V) d)
        (p'.1 + Avoi.common (m.torus V) c', p'.2 + Avoi.common (m.torus V) d') → P p p') :
    ∀ᵐ x ∂(Measure.addHaar : Measure (Conf ι ν × Conf ι ν)),
      P (viaeHalf m hV 1 x) (viaeHalf m hV (-1) x) := by
  have hB₁ : BorelSpace ((EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)) ×
      (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν))) := viae_borel_prod
  have hB₂ : BorelSpace ((Conf ι ν × Conf ι ν) × ((EuclideanSpace ℝ (Fin ν) ×
      EuclideanSpace ℝ (Fin ν)) × (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)))) :=
    viae_borel_prod
  have hB₃ : BorelSpace ((Conf V ν × Conf V ν) × (Conf V ν × Conf V ν)) := viae_borel_prod
  have hH₁ := viae_haar_prod (Measure.addHaar : Measure (Conf ι ν × Conf ι ν))
    (Measure.addHaar : Measure ((EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)) ×
      (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν))))
  have hH₂ := viae_haar_prod (Measure.addHaar : Measure (Conf V ν × Conf V ν))
    (Measure.addHaar : Measure (Conf V ν × Conf V ν))
  let D : (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)) →ₗ[ℝ] Conf V ν × Conf V ν :=
    (Avoi.common (m.torus V)).toLinearMap.prodMap (Avoi.common (m.torus V)).toLinearMap
  let L : ((Conf ι ν × Conf ι ν) × ((EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)) ×
      (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)))) →ₗ[ℝ]
      ((Conf V ν × Conf V ν) × (Conf V ν × Conf V ν)) :=
    ((viaeHalf m hV 1).prod (viaeHalf m hV (-1))).coprod (D.prodMap D)
  have hLa : ∀ x c, L (x, c) = (viaeHalf m hV 1 x + D c.1, viaeHalf m hV (-1) x + D c.2) :=
    fun x c => by simp [L]
  have hL : Function.Surjective L := by
    rintro ⟨⟨p, r⟩, ⟨p', r'⟩⟩
    obtain ⟨u, c, c', h1, h2⟩ := viae_half_extend m hV hcard p p'
    obtain ⟨w, d, d', h3, h4⟩ := viae_half_extend m hV hcard r r'
    refine ⟨((u, w), ((c, d), (c', d'))), ?_⟩
    rw [hLa]
    exact Prod.ext (Prod.ext h1 h3) (Prod.ext h2 h4)
  have h1 := viae_ae_pull L hL ((Measure.addHaar : Measure (Conf ι ν × Conf ι ν)).prod
    (Measure.addHaar : Measure ((EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)) ×
      (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν))))) _ h
  filter_upwards [Measure.ae_ae_of_ae_prod h1] with x hx
  obtain ⟨c, hc⟩ := hx.exists
  rw [hLa] at hc
  exact hmove _ _ c.1.1 c.1.2 c.2.1 c.2.2 hc

/-- For a fixed time the orbits of both halves of almost every state are regular up to this time. -/
theorem viae_ae_regular_half (hν : 1 ≤ ν) (hcard : V.card = 2) (hs : (m.torus V).Settled) {t : ℝ}
    (ht : 0 < t) : ∀ᵐ x ∂(Measure.addHaar : Measure (Conf ι ν × Conf ι ν)), ∀ b : ℤˣ,
      (m.torus V).UStrict (m.half V hV b x.1) →
        (m.half V hV b x.1, m.half V hV b x.2) ∈ (m.torus V).regularTo t := by
  have hN : 2 ≤ Fintype.card V := by rw [Fintype.card_coe, hcard]
  have : Nonempty V := ⟨viaeFst hV⟩
  have h0 := viae_ae_regularTo hν hN hs ht
  have h1 := viae_ae_halves m hV hcard
    (P := fun p p' => ((m.torus V).UStrict p.1 → p ∈ (m.torus V).regularTo t) ∧
      ((m.torus V).UStrict p'.1 → p' ∈ (m.torus V).regularTo t))
    ((Measure.quasiMeasurePreserving_fst.ae h0).and (Measure.quasiMeasurePreserving_snd.ae h0))
    (fun p p' c d c' d' h =>
      ⟨fun h2 => (viae_move (h.1 ((Avoi.sameRel_common _ _).ustrict h2))).1,
        fun h2 => (viae_move (h.2 ((Avoi.sameRel_common _ _).ustrict h2))).1⟩)
  filter_upwards [h1] with x hx b
  rcases Int.units_eq_one_or b with rfl | rfl
  · exact hx.1
  · exact hx.2

/-- The two halves of almost every state come, at the same late time, near a hyperplane and near the
complementary line. For a mixed parity this is an overlap. -/
theorem viae_antipodal (hν : 2 ≤ ν) (hcard : V.card = 2) (hbox : M.box = Finset.univ)
    (hs : (m.torus V).Settled) (K : ℕ) :
    ∀ᵐ x ∂(Measure.addHaar : Measure (Conf ι ν × Conf ι ν)), M.UStrict x.1 → ∃ k ≥ K,
      ∀ Q, (∀ b : ℤˣ, m.half V hV b Q = viaeEnd (m.torus V) ((k : ℝ) + 1)
        (m.half V hV b x.1, m.half V hV b x.2)) → ∃ c : M.Contact, ‖c.rel Q‖ < 2 * M.radius := by
  have hN : Fintype.card V = 2 := by rw [Fintype.card_coe, hcard]
  have : Nonempty V := ⟨viaeFst hV⟩
  have hlt := viae_pair_lt hV hcard
  have hb : ∀ s, s ∉ (m.torus V).box := fun s => by
    rw [viae_torus_box]
    exact Finset.notMem_empty s
  let s₀ : Fin ν := ⟨0, by omega⟩
  obtain ⟨c, hc0, hc⟩ := viae_visit_pair hν (viae_torus_box m) hs hN hlt
    (viae_pair_cases hV hcard) s₀ K
  have hsub : ∀ (q : Conf V ν) (d : EuclideanSpace ℝ (Fin ν)) (s : Fin ν),
      (q + Avoi.common (m.torus V) d) (viaeFst hV) s -
        (q + Avoi.common (m.torus V) d) (viaeSnd hV) s =
          q (viaeFst hV) s - q (viaeSnd hV) s := by
    intro q d s
    rw [Pi.add_apply, Pi.add_apply, PiLp.add_apply, PiLp.add_apply, Avoi.common_apply,
      Avoi.common_apply]
    ring
  have h1 := viae_ae_halves m hV hcard
    (P := fun p p' => (m.torus V).UStrict p.1 → (m.torus V).UStrict p'.1 → ∃ k ≥ K,
      p ∈ Avoi.visit (m.torus V) (viaeLine (m.torus V) (viaeFst hV) (viaeSnd hV) s₀ c)
          ((k : ℝ) + 1) ∧
        p' ∈ Avoi.visit (m.torus V)
          (viaeCross (m.torus V) (viaeFst hV) (viaeSnd hV) s₀ c) ((k : ℝ) + 1)) hc
    (fun p p' a d a' d' h h2 h3 => by
      obtain ⟨k, hk, h4, h5⟩ := h ((Avoi.sameRel_common _ _).ustrict h2)
        ((Avoi.sameRel_common _ _).ustrict h3)
      rw [viae_visit_iff] at h4 h5
      obtain ⟨h6, h7⟩ := viae_move h4.1
      obtain ⟨h8, h9⟩ := viae_move h5.1
      rw [h7] at h4
      rw [h9] at h5
      refine ⟨k, hk, viae_visit_iff.2 ⟨h6, ?_⟩, viae_visit_iff.2 ⟨h8, ?_⟩⟩
      · obtain ⟨n, hn⟩ := h4.2
        rw [hsub] at hn
        exact ⟨n, hn⟩
      · obtain ⟨n, hn⟩ := h5.2
        simp only [hsub] at hn
        exact ⟨n, hn⟩)
  filter_upwards [h1] with x hx hxs
  obtain ⟨k, hk, h2, h3⟩ := hx (viae_half_strict m hV hcard hbox 1 hxs)
    (viae_half_strict m hV hcard hbox (-1) hxs)
  refine ⟨k, hk, fun Q hQ => ?_⟩
  obtain ⟨-, n, hn⟩ := viae_visit_iff.1 h2
  obtain ⟨-, n', hn'⟩ := viae_visit_iff.1 h3
  have e1 : viaeEnd (m.torus V) ((k : ℝ) + 1) (viaeHalf m hV 1 x) = m.half V hV 1 Q := (hQ 1).symm
  have e2 : viaeEnd (m.torus V) ((k : ℝ) + 1) (viaeHalf m hV (-1) x) = m.half V hV (-1) Q :=
    (hQ (-1)).symm
  rw [e1, viae_half_sub m hV hcard, viae_torus_period] at hn
  simp only [e2, viae_half_sub m hV hcard, viae_torus_period] at hn'
  refine ⟨⟨⟨V.min' hV, V.max' hV, fun s => if s = s₀ then m.par V s else -m.par V s,
    fun h => hlt.ne (Subtype.ext h), fun s hs => absurd (hbox ▸ Finset.mem_univ s) hs⟩,
    fun s => if s = s₀ then n else n' s, hlt⟩, ?_⟩
  have hr := M.radius_pos
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
  have hsq : (Q (V.min' hV) s₀ - (((1 : ℤˣ) : ℤ) : ℝ) * ((m.par V s₀ : ℤ) : ℝ) *
      Q (V.max' hV) s₀ - n * M.period s₀) ^ 2 < c ^ 2 := by
    rw [← sq_abs]
    exact pow_lt_pow_left₀ hn (abs_nonneg _) two_ne_zero
  refine lt_trans (add_lt_add_of_lt_of_le (lt_of_eq_of_lt ?_ hsq)
    (le_of_eq (Finset.sum_congr rfl fun s hs => ?_))) hn'
  · change (Q (V.min' hV) s₀ - (((if s₀ = s₀ then m.par V s₀ else -m.par V s₀ : ℤˣ) : ℤ) : ℝ) *
      Q (V.max' hV) s₀ - ((if s₀ = s₀ then n else n' s₀ : ℤ) : ℝ) * M.period s₀) ^ 2 = _
    simp
  · have h4 : s ≠ s₀ := (Finset.mem_erase.1 hs).1
    change (Q (V.min' hV) s - (((if s = s₀ then m.par V s else -m.par V s : ℤˣ) : ℤ) : ℝ) *
      Q (V.max' hV) s - ((if s = s₀ then n else n' s : ℤ) : ℝ) * M.period s) ^ 2 = _
    simp [h4]

/-! ### The halves have their centre of mass at the origin -/

theorem viae_half_mem (hcard : V.card = 2) (hm : ∀ i ∈ V, ∀ j ∈ V, M.mass i = M.mass j) (b : ℤˣ)
    (q : Conf ι ν) : m.half V hV b q ∈ (m.torus V).velSpace := by
  intro s _
  rw [Fintype.sum_eq_add (viaeFst hV) (viaeSnd hV) (viae_pair_lt hV hcard).ne
    fun l hl => absurd (viae_pair_cases hV hcard l) (by tauto)]
  have h1 : (m.torus V).mass (viaeSnd hV) = (m.torus V).mass (viaeFst hV) :=
    hm _ (V.max'_mem hV) _ (V.min'_mem hV)
  rw [h1, viae_half_fst, viae_half_snd m hV hcard]
  ring

theorem viae_mem_half (hcard : V.card = 2) (hm : ∀ i ∈ V, ∀ j ∈ V, M.mass i = M.mass j) (b : ℤˣ)
    {w : Conf V ν} (hw : w ∈ (m.torus V).velSpace) : w ∈ LinearMap.range (m.half V hV b) := by
  have hlt : V.max' hV ≠ V.min' hV := (Finset.min'_lt_max'_of_card V (by omega)).ne'
  have h2 : ∀ s, w (viaeSnd hV) s = -w (viaeFst hV) s := by
    intro s
    have h3 := hw s (by rw [viae_torus_box]; exact Finset.notMem_empty s)
    rw [Fintype.sum_eq_add (viaeFst hV) (viaeSnd hV) (viae_pair_lt hV hcard).ne
      fun l hl => absurd (viae_pair_cases hV hcard l) (by tauto)] at h3
    have h1 : (m.torus V).mass (viaeSnd hV) = (m.torus V).mass (viaeFst hV) :=
      hm _ (V.max'_mem hV) _ (V.min'_mem hV)
    rw [h1, ← mul_add] at h3
    have h4 := (mul_eq_zero.1 h3).resolve_left ((m.torus V).mass_pos _).ne'
    linarith
  refine ⟨fun l => WithLp.toLp 2 fun s => if l = V.min' hV then w (viaeFst hV) s
    else -(((b : ℤ) : ℝ) * ((m.par V s : ℤ) : ℝ) * w (viaeFst hV) s), ?_⟩
  ext l s
  have h1 := unit_sq (m.par V s)
  have h3 := unit_sq b
  have h4 : ((b : ℤ) : ℝ) * ((m.par V s : ℤ) : ℝ) * (((b : ℤ) : ℝ) * ((m.par V s : ℤ) : ℝ)) = 1 := by
    linear_combination ((b : ℤ) : ℝ) * ((b : ℤ) : ℝ) * h1 + h3
  rcases viae_pair_cases hV hcard l with rfl | rfl
  · rw [viae_half_fst]
    simp only [ite_true, hlt, ite_false]
    linear_combination (w (viaeFst hV) s / 2) * h4
  · rw [viae_half_snd m hV hcard, h2]
    simp only [ite_true, hlt, ite_false]
    linear_combination (-(w (viaeFst hV) s / 2)) * h4

end Halves

/-! ### The result -/

section Result

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- A cluster of a proper type that is not an antipodal pair and has all balls has a balanced axis. -/
theorem viae_smaller {m : TailMode M} (hm : m.Proper) {V : Finset ι} (hV : V ∈ m.parts)
    (hVa : V ∉ m.anti) : V ≠ Finset.univ ∨ (m.bal V).Nonempty := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h3 : ∀ V' ∈ m.parts, V' = V := by
    intro V' hV'
    by_contra hne
    obtain ⟨i, hi⟩ := m.nonempty V' hV'
    exact Finset.disjoint_left.1 (m.disjoint V' hV' V hV hne) hi (h1 ▸ Finset.mem_univ i)
  rcases hm.2 with h4 | ⟨V', hV', -, h4⟩ | ⟨V', hV'⟩
  · have h5 : m.parts.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => (h3 a ha).trans (h3 b hb).symm
    omega
  · rw [h3 V' hV', h2] at h4
    exact Finset.not_nonempty_empty h4
  · exact hVa (h3 V' (m.anti_sub hV') ▸ hV')

/-- The orbits of the smaller systems of almost every state are regular up to a fixed time. -/
theorem viae_ae_regular (hν : 2 ≤ ν) (hs : M.SmallerSettled) {m : TailMode M} (hm : m.Proper)
    {t : ℝ} (ht : 0 < t) : ∀ᵐ x ∂(Measure.addHaar : Measure (Conf ι ν × Conf ι ν)),
      M.UStrict x.1 → m.RegularTo t x := by
  have h1 : ∀ V : Finset ι, ∀ᵐ x ∂(Measure.addHaar : Measure (Conf ι ν × Conf ι ν)),
      M.UStrict x.1 → V ∈ m.parts → V ∉ m.anti →
        (m.proj V x.1, m.proj V x.2) ∈ (m.small V).regularTo t := by
    intro V
    by_cases h : V ∈ m.parts ∧ V ∉ m.anti
    swap
    · exact Eventually.of_forall fun x _ h2 h3 => absurd ⟨h2, h3⟩ h
    rcases Nat.lt_or_ge V.card 2 with hc | hc
    · have : Subsingleton V := Finset.card_le_one_iff_subsingleton_coe.1 (by omega)
      exact Eventually.of_forall fun x _ _ _ => viae_single_regularTo ht _
    · have hset : (m.small V).Settled :=
        hs V (m.bal V) (m.bal_sub V) hc (viae_smaller hm h.1 h.2)
      filter_upwards [viae_ae_pull (viaeState m V) (viaeState_surjective m V)
        (Measure.addHaar : Measure (Conf ι ν × Conf ι ν))
        (Measure.addHaar : Measure (Conf V ν × Conf V ν))
        (viae_ae_regularTo (by omega) (by rwa [Fintype.card_coe]) hset ht)] with x hx hxs _ _
      exact hx (viae_proj_strict m V hxs)
  have h2 : ∀ V : Finset ι, ∀ᵐ x ∂(Measure.addHaar : Measure (Conf ι ν × Conf ι ν)),
      M.UStrict x.1 → V ∈ m.anti → ∀ (hV : V.Nonempty) (b : ℤˣ),
        (m.half V hV b x.1, m.half V hV b x.2) ∈ (m.torus V).regularTo t := by
    intro V
    by_cases h : V ∈ m.anti
    swap
    · exact Eventually.of_forall fun x _ h2 => absurd h2 h
    obtain ⟨hc, hbox, -, -⟩ := m.anti_pair V h
    have hset : (m.torus V).Settled := hs V M.box subset_rfl hc.ge
      (Or.inr (hbox ▸ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩))
    filter_upwards [viae_ae_regular_half m (m.nonempty V (m.anti_sub h)) (by omega) hc hset ht]
      with x hx hxs _ hV b
    exact hx b (viae_half_strict m hV hc hbox b hxs)
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2] with x hx1 hx2 hxs
  exact ⟨fun V hV hVa => hx1 V hxs hV hVa, fun V hV => hx2 V hxs hV⟩

/-- The two halves of an antipodal pair are arbitrary vectors with the centre of mass at the origin. -/
theorem viae_half_exists (m : TailMode M) {V : Finset ι} (hV : V.Nonempty) (hcard : V.card = 2)
    (hm : ∀ i ∈ V, ∀ j ∈ V, M.mass i = M.mass j) {y : ℤˣ → Conf V ν}
    (hy : ∀ b, y b ∈ (m.torus V).velSpace) : ∃ u : Conf ι ν, ∀ b, m.half V hV b u = y b := by
  have : Nonempty V := ⟨viaeFst hV⟩
  obtain ⟨u, c, c', h1, h2⟩ := viae_half_extend m hV hcard (y 1) (y (-1))
  have h3 : ∀ (b : ℤˣ) (d : EuclideanSpace ℝ (Fin ν)),
      m.half V hV b u + Avoi.common (m.torus V) d = y b → m.half V hV b u = y b := by
    intro b d hd
    have h4 : Avoi.common (m.torus V) d ∈ (m.torus V).velSpace := by
      have h5 := (m.torus V).velSpace.sub_mem (hy b) (viae_half_mem m hV hcard hm b u)
      rwa [← hd, add_sub_cancel_left] at h5
    have h6 : Avoi.common (m.torus V) d = 0 := by
      ext l s
      have hs : s ∉ (m.torus V).box := by
        rw [viae_torus_box]
        exact Finset.notMem_empty s
      have h7 := h4 s hs
      simp only [Avoi.common_apply, ite_eq_right hs] at h7
      rw [← Finset.sum_mul] at h7
      have h8 : 0 < ∑ i, (m.torus V).mass i :=
        Finset.sum_pos (fun i _ => (m.torus V).mass_pos i) Finset.univ_nonempty
      rw [Avoi.common_apply, ite_eq_right hs]
      exact (mul_eq_zero.1 h7).resolve_left h8.ne'
    rw [← hd, h6, add_zero]
  refine ⟨u, fun b => ?_⟩
  rcases Int.units_eq_one_or b with rfl | rfl
  · exact h3 1 c h1
  · exact h3 (-1) c' h2

/-- Configurations that are given separately for all clusters are the parts of one configuration. -/
theorem viae_glue (m : TailMode M) (u : Finset ι → Conf ι ν) :
    ∃ Q : Conf ι ν, ∀ V ∈ m.parts, ∀ i ∈ V, Q i = u V i := by
  choose W hW hiW using m.cover
  refine ⟨fun i => u (W i) i, fun V hV i hi => ?_⟩
  have h : W i = V := by
    by_contra hne
    exact Finset.disjoint_left.1 (m.disjoint (W i) (hW i) V hV hne) (hiW i) hi
  simp only [h]

/-- The end positions of the orbits of the smaller systems belong to a position of the given system. -/
theorem viae_exists_end {m : TailMode M} {t : ℝ} {x : Conf ι ν × Conf ι ν} (h : m.RegularTo t x) :
    ∃ Q, m.EndsAt t x Q := by
  have h1 : ∀ V : Finset ι, ∃ u : Conf ι ν, V ∈ m.parts →
      (V ∉ m.anti → m.proj V u =
        m.proj V x.1 + (twoPoint (m.small V) t (m.proj V x.1, m.proj V x.2)).2) ∧
      (V ∈ m.anti → ∀ (hV : V.Nonempty) (b : ℤˣ), m.half V hV b u = m.half V hV b x.1 +
        (twoPoint (m.torus V) t (m.half V hV b x.1, m.half V hV b x.2)).2) := by
    intro V
    by_cases hV : V ∈ m.parts
    swap
    · exact ⟨0, fun h => absurd h hV⟩
    by_cases ha : V ∈ m.anti
    · obtain ⟨hc, -, -, hmass⟩ := m.anti_pair V ha
      have hVn := m.nonempty V hV
      have : Nonempty V := ⟨viaeFst hVn⟩
      obtain ⟨u, hu⟩ := viae_half_exists m hVn hc hmass (y := fun b =>
        viaeEnd (m.torus V) t (m.half V hVn b x.1, m.half V hVn b x.2)) fun b =>
          viae_end_mem (h.2 V ha hVn b) (viae_half_mem m hVn hc hmass b _)
            (viae_half_mem m hVn hc hmass b _)
      exact ⟨u, fun _ => ⟨fun h2 => absurd ha h2, fun _ hV' b => by
        rw [hu b, viaeEnd_eq (h.2 V ha hVn b)]⟩⟩
    · obtain ⟨u, -, hu⟩ := viae_proj_extend m V 0
        (m.proj V x.1 + (twoPoint (m.small V) t (m.proj V x.1, m.proj V x.2)).2)
      exact ⟨u, fun _ => ⟨fun _ => hu, fun h2 => absurd h2 ha⟩⟩
  choose u hu using h1
  obtain ⟨Q, hQ⟩ := viae_glue m u
  refine ⟨Q, fun V hV ha => ?_, fun V ha hV b => ?_⟩
  · rw [viae_proj_congr m (hQ V hV)]
    exact (hu V hV).1 ha
  · rw [viae_half_congr m hV b (hQ V (m.anti_sub ha))]
    exact (hu V (m.anti_sub ha)).2 ha hV b

/-- Almost every state leads, in the smaller systems, to an overlap at one of the times `k + 1`. -/
theorem viae_overlap (hν : 2 ≤ ν) (hs : M.SmallerSettled) {m : TailMode M} (hm : m.Proper)
    (K : ℕ) : ∀ᵐ x ∂(Measure.addHaar : Measure (Conf ι ν × Conf ι ν)), M.UStrict x.1 → ∃ k ≥ K,
      m.RegularTo ((k : ℝ) + 1) x → ∀ Q, m.EndsAt ((k : ℝ) + 1) x Q →
        ∃ c : M.Contact, ‖c.rel Q‖ < 2 * M.radius := by
  by_cases h1 : ∃ V ∈ m.parts, 2 ≤ V.card ∧ (m.bal V).Nonempty
  · obtain ⟨V, hV, hc, s, hsV⟩ := h1
    have hVa : V ∉ m.anti := fun h => by
      rw [(m.anti_pair V h).2.2.1] at hsV
      exact Finset.notMem_empty s hsV
    have : Nonempty V := ⟨⟨_, (m.nonempty V hV).choose_spec⟩⟩
    filter_upwards [viae_balanced m (by omega) hc hsV
      (hs V (m.bal V) (m.bal_sub V) hc (Or.inr ⟨s, hsV⟩)) K] with x hx hxs
    obtain ⟨k, hk, h2⟩ := hx hxs
    exact ⟨k, hk, fun hR Q hQ => h2 Q (by rw [viaeEnd_eq (hR.1 V hV hVa), hQ.1 V hV hVa])⟩
  by_cases h2 : m.anti.Nonempty
  · obtain ⟨V, hV⟩ := h2
    obtain ⟨hc, hbox, -, -⟩ := m.anti_pair V hV
    have hVn := m.nonempty V (m.anti_sub hV)
    have hset : (m.torus V).Settled := hs V M.box subset_rfl hc.ge
      (Or.inr (hbox ▸ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩))
    filter_upwards [viae_antipodal m hVn hν hc hbox hset K] with x hx hxs
    obtain ⟨k, hk, h3⟩ := hx hxs
    exact ⟨k, hk, fun hR Q hQ => h3 Q fun b => by
      rw [viaeEnd_eq (hR.2 V hV hVn b), hQ.2 V hV hVn b]⟩
  · obtain ⟨⟨V, hV, hc⟩, h3⟩ := hm
    have hVa : V ∉ m.anti := fun h => h2 ⟨V, h⟩
    have h4 : 1 < m.parts.card := (h3.resolve_right (not_or.2 ⟨h1, h2⟩) : 2 ≤ m.parts.card)
    obtain ⟨V', hV', hne⟩ := Finset.exists_mem_ne h4 V
    exact viae_clusters m (by omega) hV hVa hc
      (hs V (m.bal V) (m.bal_sub V) hc (viae_smaller ⟨⟨V, hV, hc⟩, h3⟩ hV hVa)) hV' hne K

/-- Almost every state leads, in the smaller systems, to an overlap of two balls of the given system. -/
theorem violates_ae (hν : 2 ≤ ν) (hs : M.SmallerSettled) {m : TailMode M} (hm : m.Proper) (T₀ : ℝ) :
    ∀ᵐ x ∂(Measure.addHaar : Measure (Conf ι ν × Conf ι ν)), M.UStrict x.1 → m.Violates T₀ x := by
  obtain ⟨K, hK⟩ := exists_nat_ge T₀
  filter_upwards [viae_overlap hν hs hm K, ae_all_iff.2 fun k : ℕ =>
    viae_ae_regular hν hs hm (t := (k : ℝ) + 1) (by positivity)] with x h1 h2 hxs
  obtain ⟨k, hk, h3⟩ := h1 hxs
  have hR := h2 k hxs
  obtain ⟨Q, hQ⟩ := viae_exists_end hR
  have hkK : (K : ℝ) ≤ k := by exact_mod_cast hk
  exact ⟨(k : ℝ) + 1, by linarith, hR, Q, hQ, h3 hR Q hQ⟩

end Result

end Viae

alias violates_ae := Viae.violates_ae

end Model

end HardBallsBox
