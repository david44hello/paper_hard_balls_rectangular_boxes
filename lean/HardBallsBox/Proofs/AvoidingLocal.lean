-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.TailBase
public import HardBallsBox.Proofs.DistBase
public import HardBallsBox.Proofs.DistortionMajorant
public import HardBallsBox.Proofs.EarlyExit
public import HardBallsBox.Proofs.CutVolume
public import HardBallsBox.Proofs.FlowMeasure
public import HardBallsBox.Proofs.TwoPoint
public import HardBallsBox.Proofs.FluxLemma
public import HardBallsBox.Proofs.AvoidingVolume
public import HardBallsBox.Proofs.PhaseCompare
public import HardBallsBox.Proofs.TubeMeasure

/-!
# Orbits from a hypersurface visit an open set: the local statement

The flux inequality is applied to the part of the hypersurface whose orbits avoid the open set up to
a fixed horizon. The volume that is reached is small because the orbits that start there avoid a
smaller open set, the distortion has an integrable majorant, and the lifts that end early start in a
set whose volume is small compared with the length.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {ν : ℕ} {M : Model ι ν}

namespace Avol

open Rate Flux

/-! ### A smaller open set -/

/-- A lattice invariant open set contains a smaller one with a uniform margin. -/
theorem exists_smaller {O : Set (Conf ι ν)} (hO : IsOpen O) (hinv : M.LatticeInvariant O)
    (hne : ∃ q ∈ O, M.UStrict q) :
    ∃ O' : Set (Conf ι ν), IsOpen O' ∧ M.LatticeInvariant O' ∧ (∃ q ∈ O', M.UStrict q) ∧
      ∃ r₀ > (0 : ℝ), ∀ q' ∈ O', ∀ q, M.massNorm (q' - q) ≤ r₀ → q ∈ O := by
  obtain ⟨p₀, hp₀, hs⟩ := hne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO p₀ hp₀
  obtain ⟨C, hC, hCn⟩ := stab_norm_sq_le (M := M)
  let S : (ι → Fin ν → ℤ) → Conf ι ν := fun n i => M.shiftVec (n i)
  refine ⟨⋃ n, (fun q => q + S n) '' Metric.ball p₀ (δ / 2), ?_, ?_, ⟨p₀, ?_, hs⟩,
    δ / 2 / (√C + 1), by positivity, ?_⟩
  · exact isOpen_iUnion fun n => (Homeomorph.addRight (S n)).isOpenMap _ Metric.isOpen_ball
  · intro m q hq
    obtain ⟨n, p, hp, rfl⟩ := mem_iUnion.1 hq
    refine mem_iUnion.2 ⟨fun i s => n i s + m i s, p, hp, ?_⟩
    funext i
    ext s
    change p i s + ((n i s + m i s : ℤ) : ℝ) * M.period s =
      p i s + (n i s : ℝ) * M.period s + (m i s : ℝ) * M.period s
    push_cast
    ring
  · refine mem_iUnion.2 ⟨0, p₀, Metric.mem_ball_self (half_pos hδ), ?_⟩
    funext i
    ext s
    change p₀ i s + ((0 : ℤ) : ℝ) * M.period s = p₀ i s
    simp
  · intro q' hq' q hq
    obtain ⟨n, p, hp, rfl⟩ := mem_iUnion.1 hq'
    have h1 : ‖p + S n - q‖ ≤ δ / 2 := by
      have h2 := hCn (p + S n - q)
      rw [← rate_massNorm_sq] at h2
      have h3 := Real.sqrt_le_sqrt h2
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hC.le,
        Real.sqrt_sq (rate_massNorm_nonneg _)] at h3
      have h4 : √C * M.massNorm (p + S n - q) ≤ √C * (δ / 2 / (√C + 1)) := by gcongr
      have h5 : √C * (δ / 2 / (√C + 1)) ≤ δ / 2 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [Real.sqrt_nonneg C]
      linarith
    have h2 : q - S n ∈ O := by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm] at hp ⊢
      have h3 : q - S n - p₀ = (p - p₀) - (p + S n - q) := by abel
      rw [h3]
      linarith [norm_sub_le (p - p₀) (p + S n - q)]
    have h3 := hinv n _ h2
    have h4 : (fun i => (q - S n) i + M.shiftVec (n i)) = q := by
      funext i
      exact sub_add_cancel (q i) _
    rwa [h4] at h3

/-- The states in a ball that avoid an open set at finitely many times of a sequence have a small
volume. -/
theorem visits_small (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {T : ℝ → M.UPhase → M.UPhase}
    (hT : M.IsUBilliardFlow T) (hmix : MixingFlow M.uliouville T) {O : Set (Conf ι ν)}
    (hO : IsOpen O) (hinv : M.LatticeInvariant O) (hne : ∃ q ∈ O, M.UStrict q) {u : ℕ → ℝ}
    (hu0 : ∀ j, 0 < u j) (hu : Tendsto u atTop atTop) (x₀ : Conf ι ν × Conf ι ν) (B : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ n : ℕ, (Measure.addHaar : Measure (Conf ι ν × Conf ι ν))
      {x ∈ Metric.closedBall x₀ B | M.UStrict x.1 ∧ ∀ j < n, x ∉ Avoi.visit M O (u j)} ≤
        ENNReal.ofReal δ := by
  have hstrict : IsOpen {q : Conf ι ν | M.UStrict q} := by
    have := isOpen_avoid (M := M) ∅
    simpa [UStrict] using this
  set F : ℕ → Set (Conf ι ν × Conf ι ν) := fun n => Metric.closedBall x₀ B ∩
    (Prod.fst ⁻¹' {q : Conf ι ν | M.UStrict q} ∩ ⋂ j : ℕ, {x | j < n → x ∉ Avoi.visit M O (u j)}) with hF
  have hFm : ∀ n, MeasurableSet (F n) := fun n => by
    refine Metric.isClosed_closedBall.measurableSet.inter ((measurable_fst hstrict.measurableSet).inter
      (MeasurableSet.iInter fun j => ?_))
    by_cases hj : j < n
    · simp only [hj, forall_const]
      exact (Avoi.isOpen_visit hO (hu0 j)).measurableSet.compl
    · simp [hj]
  have hanti : Antitone F := fun n n' hnn x hx =>
    ⟨hx.1, hx.2.1, mem_iInter.2 fun j hj => mem_iInter.1 hx.2.2 j (hj.trans_le hnn)⟩
  have hlim := tendsto_measure_iInter_atTop
    (μ := (Measure.addHaar : Measure (Conf ι ν × Conf ι ν))) (fun n => (hFm n).nullMeasurableSet)
    hanti ⟨0, ((measure_mono inter_subset_left).trans_lt
      (isCompact_closedBall _ _).measure_lt_top).ne⟩
  have hzero : (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) (⋂ n, F n) = 0 := by
    have h1 := Avoi.ae_visit hν hN hT hmix hO hinv hne hu0 hu 0
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h1)
    intro h2
    obtain ⟨j, -, hj⟩ := h2 (mem_iInter.1 hx 0).2.1
    exact mem_iInter.1 (mem_iInter.1 hx (j + 1)).2.2 j (Nat.lt_succ_self j) hj
  rw [hzero] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (Iic_mem_nhds (ENNReal.ofReal_pos.2 hδ))).exists
  refine ⟨n, (measure_mono ?_).trans hn⟩
  rintro x ⟨h1, h2, h3⟩
  exact ⟨h1, h2, mem_iInter.2 fun j hj => h3 j hj⟩

/-! ### Volumes near a state -/

/-- The volume of the preimage in a bounded set under the removal of the common drift. -/
theorem rest_volume_le (x₀ : Conf ι ν × Conf ι ν) (ρ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ R : ℝ, ∀ N : Set M.LState, MeasurableSet N →
      (Measure.addHaar : Measure (Conf ι ν × Conf ι ν))
        (Metric.ball x₀ ρ ∩ M.restState ⁻¹' N) ≤
          C * (Measure.addHaar : Measure M.LState) (N ∩ Metric.closedBall 0 R) := by
  -- the states are pairs of a state without drift and a vector of the kernel
  let L := Avoi.restLin M
  let i : M.LState →ₗ[ℝ] (Conf ι ν × Conf ι ν) :=
    (LinearMap.fst ℝ _ _).prod (M.velSpace.subtype.comp (LinearMap.snd ℝ _ _))
  have hLi : ∀ y, L (i y) = y := by
    intro y
    obtain ⟨x, hx⟩ := Avoi.restLin_surjective (M := M) y
    refine Prod.ext rfl (Subtype.ext ?_)
    funext a
    ext s
    change y.2.1 a s - (if s ∈ M.box then 0 else (∑ j, M.mass j * y.2.1 j s) / ∑ j, M.mass j) = _
    by_cases hs : s ∈ M.box
    · simp [hs]
    · have h := y.2.2 s hs
      simp only [hs, if_false]
      rw [h, zero_div, sub_zero]
  let e : (M.LState × LinearMap.ker L) ≃ₗ[ℝ] (Conf ι ν × Conf ι ν) :=
    LinearEquiv.ofLinearMap (i.comp (LinearMap.fst ℝ _ _) +
        (LinearMap.ker L).subtype.comp (LinearMap.snd ℝ _ _))
      (L.prod ((LinearMap.id - i.comp L).codRestrict (LinearMap.ker L) fun x => by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.id_apply,
          LinearMap.comp_apply, hLi, sub_self]))
      (by
        refine LinearMap.ext fun x => ?_
        change i (L x) + (x - i (L x)) = x
        abel)
      (by
        refine LinearMap.ext fun x => ?_
        have h1 : L (i x.1 + (x.2 : Conf ι ν × Conf ι ν)) = x.1 := by
          rw [map_add, hLi, LinearMap.mem_ker.1 x.2.2, add_zero]
        refine Prod.ext h1 (Subtype.ext ?_)
        change (i x.1 + (x.2 : Conf ι ν × Conf ι ν)) - i (L (i x.1 + (x.2 : Conf ι ν × Conf ι ν))) = _
        rw [h1]
        abel)
  let eL := e.toContinuousLinearEquiv
  have : SecondCountableTopology M.velSpace := TopologicalSpace.Subtype.secondCountableTopology _
  have : BorelSpace M.LState := Prod.borelSpace
  have : ProperSpace (LinearMap.ker L) := FiniteDimensional.proper_real _
  have : SecondCountableTopology (LinearMap.ker L) := secondCountable_of_proper
  have : MeasurableAdd M.LState := inferInstance
  have hprod : ((Measure.addHaar : Measure M.LState).prod
      (Measure.addHaar : Measure (LinearMap.ker L))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hmap : (((Measure.addHaar : Measure M.LState).prod
      (Measure.addHaar : Measure (LinearMap.ker L))).map eL).IsAddHaarMeasure :=
    eL.isAddHaarMeasure_map _
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) =
      c • ((Measure.addHaar : Measure M.LState).prod
        (Measure.addHaar : Measure (LinearMap.ker L))).map eL :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  -- the preimage of the ball is bounded
  have hbd : Bornology.IsBounded (eL ⁻¹' Metric.ball x₀ ρ) := by
    have h1 : eL ⁻¹' Metric.ball x₀ ρ = eL.symm '' Metric.ball x₀ ρ := by
      rw [ContinuousLinearEquiv.image_symm_eq_preimage]
    rw [h1]
    exact (eL.symm.toContinuousLinearMap.lipschitz).isBounded_image Metric.isBounded_ball
  obtain ⟨R, hR⟩ := hbd.subset_closedBall 0
  refine ⟨c * (Measure.addHaar : Measure (LinearMap.ker L)) (Metric.closedBall 0 R),
    ENNReal.mul_ne_top ENNReal.coe_ne_top (isCompact_closedBall _ _).measure_lt_top.ne, R,
    fun N hN => ?_⟩
  have hsub : eL ⁻¹' (Metric.ball x₀ ρ ∩ M.restState ⁻¹' N) ⊆
      (N ∩ Metric.closedBall 0 R) ×ˢ Metric.closedBall 0 R := by
    rintro x ⟨h1, h2⟩
    have h3 : L (eL x) = x.1 := by
      change L (i x.1 + (x.2 : Conf ι ν × Conf ι ν)) = x.1
      rw [map_add, hLi, LinearMap.mem_ker.1 x.2.2, add_zero]
    have h4 : M.restState (eL x) = x.1 := h3
    have h5 := hR h1
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at h5
    refine ⟨⟨?_, mem_closedBall_zero_iff.2 h5.1⟩, mem_closedBall_zero_iff.2 h5.2⟩
    have h6 : M.restState (eL x) ∈ N := h2
    rwa [h4] at h6
  have hrest : Measurable (M.restState : Conf ι ν × Conf ι ν → M.LState) :=
    (LinearMap.continuous_of_finiteDimensional (Avoi.restLin M)).measurable
  have hm : MeasurableSet (Metric.ball x₀ ρ ∩ M.restState ⁻¹' N) :=
    Metric.isOpen_ball.measurableSet.inter (hrest hN)
  calc (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) (Metric.ball x₀ ρ ∩ M.restState ⁻¹' N)
      = c * ((Measure.addHaar : Measure M.LState).prod
          (Measure.addHaar : Measure (LinearMap.ker L)))
            (eL ⁻¹' (Metric.ball x₀ ρ ∩ M.restState ⁻¹' N)) := by
        conv_lhs => rw [hc]
        rw [smul_apply, Measure.map_apply eL.continuous.measurable hm]
        rfl
    _ ≤ c * ((Measure.addHaar : Measure M.LState).prod
          (Measure.addHaar : Measure (LinearMap.ker L)))
            ((N ∩ Metric.closedBall 0 R) ×ˢ Metric.closedBall 0 R) := by gcongr
    _ = _ := by
        rw [Measure.prod_prod]
        ring

theorem speed_eq (x : Conf ι ν × Conf ι ν) : M.speed x = M.massNorm (M.restState x).2.1 := rfl

theorem continuous_restState : Continuous (M.restState : Conf ι ν × Conf ι ν → M.LState) :=
  LinearMap.continuous_of_finiteDimensional (Avoi.restLin M)

theorem continuous_speed : Continuous (M.speed : Conf ι ν × Conf ι ν → ℝ) :=
  rate_continuous_massNorm.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_restState))

/-- An integrable function on the phase space is integrable near a state. -/
theorem lintegral_near (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {D : M.UPhase → ℝ≥0∞}
    (hDm : Measurable D) (hD : ∫⁻ x, D x ∂M.uliouville ≠ ⊤) {x₀ : Conf ι ν × Conf ι ν} {ρ : ℝ}
    (hs : ∀ x ∈ Metric.ball x₀ ρ, M.UStrict x.1 ∧ 0 < M.speed x) :
    ∫⁻ x in Metric.ball x₀ ρ, D (M.toPhase (M.restState x))
      ∂(Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) ≠ ⊤ := by
  obtain ⟨C, hC, R, hR⟩ := rest_volume_le (M := M) x₀ ρ
  have hio : IsOpen M.interiorStates := Tran.isOpen_interiorStates
  obtain ⟨C', hC', hle⟩ := (Phco.phase_compare (M := M) hν hN).2
    (M.interiorStates ∩ Metric.closedBall 0 R)
    (hio.measurableSet.inter Metric.isClosed_closedBall.measurableSet)
    (Metric.isBounded_closedBall.subset inter_subset_right) inter_subset_left
  have hπ : Measurable fun x : Conf ι ν × Conf ι ν => M.toPhase (M.restState x) :=
    Brid.measurable_toPhase.comp continuous_restState.measurable
  have hmeas : ((Measure.addHaar : Measure (Conf ι ν × Conf ι ν)).restrict (Metric.ball x₀ ρ)).map
      (fun x => M.toPhase (M.restState x)) ≤ (C * C') • M.uliouville := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [Measure.map_apply hπ hA, Measure.restrict_apply (hπ hA)]
    have h1 : (fun x => M.toPhase (M.restState x)) ⁻¹' A ∩ Metric.ball x₀ ρ ⊆
        Metric.ball x₀ ρ ∩ M.restState ⁻¹' (M.interiorStates ∩ M.toPhase ⁻¹' A) := by
      rintro x ⟨h2, h3⟩
      refine ⟨h3, ⟨(hs x h3).1, fun h0 => ?_⟩, h2⟩
      have h4 := (hs x h3).2
      rw [speed_eq, h0] at h4
      have h5 : M.massNorm ((0 : M.velSpace) : Conf ι ν) = 0 := rate_massNorm_zero
      rw [h5] at h4
      exact lt_irrefl _ h4
    refine (measure_mono h1).trans ((hR _ (hio.measurableSet.inter
      (Brid.measurable_toPhase hA))).trans ?_)
    rw [smul_apply, smul_eq_mul, mul_assoc]
    refine mul_le_mul' le_rfl (le_trans (measure_mono ?_) (hle A hA))
    rintro y ⟨⟨h2, h3⟩, h4⟩
    exact ⟨⟨h2, h4⟩, h3⟩
  have h1 : ∫⁻ x in Metric.ball x₀ ρ, D (M.toPhase (M.restState x))
      ∂(Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) =
      ∫⁻ z, D z ∂((Measure.addHaar : Measure (Conf ι ν × Conf ι ν)).restrict
        (Metric.ball x₀ ρ)).map (fun x => M.toPhase (M.restState x)) := (lintegral_map hDm hπ).symm
  rw [h1]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono' hmeas le_rfl)
  rw [lintegral_smul_measure]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hC hC') hD

/-! ### Lifts in a ball -/

/-- Short lifts from the middle of a ball stay in the ball. -/
theorem lift_stays {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ψ : E → E} {Ω : Set E} (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 2 Ψ Ω)
    (hdet : ∀ x ∈ Ω, (fderiv ℝ Ψ x).det ≠ 0) {a x₀ : E} {ρ K : ℝ} (hK : 0 < K)
    (hdir : ∀ x ∈ Metric.ball x₀ ρ, x ∈ Ω → ‖dir Ψ a x‖ < K) {x : E}
    (hx : x ∈ Metric.ball x₀ (ρ / 2)) {τ : ℝ} (hτ : K * τ < ρ / 2) {c : ℝ → E}
    (hc : ContinuousOn c (Icc 0 τ)) (hc0 : c 0 = x)
    (hl : ∀ s ∈ Icc 0 τ, c s ∈ Ω ∧ Ψ (c s) = Ψ x + s • a) :
    ∀ s ∈ Icc 0 τ, ‖c s - x‖ ≤ K * s ∧ c s ∈ Metric.ball x₀ ρ := by
  have hin : ∀ s ∈ Icc 0 τ, ‖c s - x‖ ≤ K * s → c s ∈ Metric.ball x₀ ρ := by
    intro s hs h
    rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
    have h1 : c s - x₀ = (c s - x) + (x - x₀) := by abel
    have h2 : K * s ≤ K * τ := by gcongr; exact hs.2
    rw [h1]
    linarith [norm_add_le (c s - x) (x - x₀)]
  have key := image_norm_le_of_norm_deriv_right_lt_deriv_boundary' (f := fun s => c s - x)
    (f' := fun s => dir Ψ a (c s)) (a := 0) (b := τ) (B := fun s => K * s) (B' := fun _ => K)
    (hc.sub continuousOn_const)
    (fun s hs => ((lift_deriv hΩ hΨ hdet hc hl ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))).sub_const x)
    (by simp [hc0]) (by fun_prop)
    (fun s _ => by simpa using ((hasDerivAt_id s).const_mul K).hasDerivWithinAt)
    (fun s hs h => hdir _ (hin s ⟨hs.1, hs.2.le⟩ h.le) (hl s ⟨hs.1, hs.2.le⟩).1)
  exact fun s hs => ⟨key hs, hin s hs (key hs)⟩

/-- The integral of a function over a thin layer around a hypersurface is small. -/
theorem layer_integral_small {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {x₀ : E} {ρ : ℝ} {φ : E → ℝ} (hφ : ContDiffOn ℝ 1 φ (Metric.ball x₀ ρ))
    (hd : ∀ x ∈ Metric.ball x₀ ρ, φ x = 0 → fderiv ℝ φ x ≠ 0) {D : E → ℝ≥0∞}
    (hD : ∫⁻ x in Metric.ball x₀ ρ, D x ∂μ ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s > (0 : ℝ), ∫⁻ x in Metric.ball x₀ ρ ∩ {x | |φ x| ≤ s}, D x ∂μ ≤ ENNReal.ofReal δ := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : SecondCountableTopology E := secondCountable_of_proper
  have hnull : μ (Metric.ball x₀ ρ ∩ {x | φ x = 0}) = 0 := by
    refine measure_null_of_locally_null _ fun x hx => ?_
    have h1 := hφ.contDiffAt (Metric.isOpen_ball.mem_nhds hx.1)
    have h2 := h1.hasStrictFDerivAt' (h1.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
    have h3 : Function.Surjective (fderiv ℝ φ x) := by
      refine LinearMap.surjective (f := (fderiv ℝ φ x : E →ₗ[ℝ] ℝ)) fun h => hd x hx.1 hx.2 ?_
      ext y
      exact LinearMap.congr_fun h y
    obtain ⟨U, hU, hU0⟩ := Cntm.hausdorff_null_near_submersion h2 h3
      (d := Module.finrank ℝ E) (by simp) (Nat.cast_nonneg _)
    refine ⟨U ∩ {y | φ y = φ x}, ?_, Measure.absolutelyContinuous_isAddHaarMeasure μ _ hU0⟩
    refine mem_nhdsWithin.2 ?_
    obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
    exact ⟨V, hV, hxV, fun y hy => ⟨hVU hy.1, hy.2.2.trans hx.2.symm⟩⟩
  set κ := μ.restrict (Metric.ball x₀ ρ) with hκ
  obtain ⟨m, hm, hsmall⟩ := exists_pos_setLIntegral_lt_of_measure_lt hD
    (ENNReal.ofReal_pos.2 hδ).ne'
  have hcl : ∀ s : ℝ, MeasurableSet (Metric.ball x₀ ρ ∩ {x | |φ x| ≤ s}) := by
    intro s
    have h1 : Metric.ball x₀ ρ ∩ {x | |φ x| ≤ s} =
        Metric.ball x₀ ρ \ (Metric.ball x₀ ρ ∩ (fun x => |φ x|) ⁻¹' Ioi s) := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff, mem_preimage, mem_Ioi, not_and, not_lt]
      tauto
    rw [h1]
    exact Metric.isOpen_ball.measurableSet.diff
      ((hφ.continuousOn.abs).isOpen_inter_preimage Metric.isOpen_ball isOpen_Ioi).measurableSet
  have hanti : Antitone fun n : ℕ => Metric.ball x₀ ρ ∩ {x | |φ x| ≤ 1 / ((n : ℝ) + 1)} :=
    fun n n' hnn x hx => by
      have h1 : (n : ℝ) ≤ n' := by exact_mod_cast hnn
      have h2 : 1 / ((n' : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact ⟨hx.1, le_trans hx.2 h2⟩
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hcl _).nullMeasurableSet) hanti
    ⟨0, ((measure_mono inter_subset_left).trans_lt Metric.isBounded_ball.measure_lt_top).ne⟩
  have hinter : ⋂ n : ℕ, (Metric.ball x₀ ρ ∩ {x | |φ x| ≤ 1 / ((n : ℝ) + 1)}) ⊆
      Metric.ball x₀ ρ ∩ {x | φ x = 0} := by
    intro x hx
    refine ⟨(mem_iInter.1 hx 0).1, ?_⟩
    have h1 : |φ x| ≤ 0 := ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat
      fun n => (mem_iInter.1 hx n).2
    exact abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _))
  rw [measure_mono_null hinter hnull] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hm)).exists
  refine ⟨1 / ((n : ℝ) + 1), by positivity, ?_⟩
  have h1 := hsmall {x | |φ x| ≤ 1 / ((n : ℝ) + 1)} (by
    refine lt_of_le_of_lt ?_ hn
    rw [Measure.restrict_apply' Metric.isOpen_ball.measurableSet, inter_comm]
    rfl)
  rw [hκ, Measure.restrict_restrict' Metric.isOpen_ball.measurableSet, inter_comm] at h1
  exact h1.le

/-! ### The local statement -/

set_option maxHeartbeats 1000000 in
theorem avoiding_null_local (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate)
    (hin : SemialgebraicGraphs) {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀)
    {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (hmix : MixingFlow M.uliouville T)
    {x₀ : Conf ι ν × Conf ι ν} (hx : M.UStrict x₀.1) (hE : M.speed x₀ = 1)
    (hwin : M.HasWindow x₀) {W : Set (Conf ι ν × Conf ι ν)} (hW : IsOpen W) (hxW : x₀ ∈ W)
    {φ : Conf ι ν × Conf ι ν → ℝ} (hφ : ContDiffOn ℝ 1 φ W) (h0 : φ x₀ = 0)
    (hd : ∀ x ∈ W, φ x = 0 → ∃ z w : Conf ι ν, M.massInner z w < 0 ∧
      ∀ ξ, fderiv ℝ φ x ξ = M.massInner z ξ.1 + M.massInner w ξ.2)
    {O : Set (Conf ι ν)} (hO : IsOpen O) (hinv : M.LatticeInvariant O)
    (hne : ∃ q ∈ O, M.UStrict q) {Θ : Set ℝ} (hΘ : ∀ a, ∃ u ∈ Θ, a < u) :
    ∃ ρ > (0 : ℝ), μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1]
      {x ∈ Metric.ball x₀ ρ | φ x = 0 ∧ ∃ q v, M.OrbitOf (Ici 0) q v x ∧
        ∃ a : ℝ, ∀ u ∈ Θ, a < u → q u ∉ O} = 0 := by
  have hν1 : 1 ≤ ν := by omega
  obtain ⟨z, w, hzw, hzd⟩ := hd x₀ hxW h0
  set a : Conf ι ν × Conf ι ν := (w, -w) with ha
  set μ : Measure (Conf ι ν × Conf ι ν) := Measure.addHaar with hμ
  -- the constants of the ingredients
  obtain ⟨ρ₁, hρ₁, r, hr, hfoc⟩ := focusing_rate hx (hφ.contDiffAt (hW.mem_nhds hxW)) hzd hzw
  obtain ⟨ρ₂, hρ₂, D, hDm, hDi, hDb⟩ :=
    exists_distortion_majorant hν hN hε₀ hcoll hT hx hE hwin w
  obtain ⟨U, hU, hxU, θ, hθ, h, hh, C, hC, N, ℓ₀, hℓ₀, ℓ₁, ρ₃, hρ₃, hexit⟩ :=
    exit_near_singular hν hN hε₀ hcoll hx hE hwin w
  obtain ⟨ρ₄, hρ₄, hcut⟩ := singular_cut_small hν hN hM hin hε₀ hcoll hT hx hE hW hxW hφ hd hU hxU hθ
    hh N hℓ₀ (ℓ₁ := ℓ₁) hC
  obtain ⟨c₀, hc₀, hflux⟩ := flux_le μ
  obtain ⟨O', hO', hinv', hne', r₀, hr₀, hOO'⟩ := exists_smaller hO hinv hne
  obtain ⟨Cn, hCn, hCnb⟩ := stab_norm_sq_le (M := M)
  have hstrict : IsOpen {q : Conf ι ν | M.UStrict q} := by
    have := isOpen_avoid (M := M) ∅
    simpa [UStrict] using this
  set K : ℝ := ‖fderiv ℝ φ x₀‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  have hnear : ∀ᶠ x in 𝓝 x₀, x ∈ W ∧ M.UStrict x.1 ∧ ‖fderiv ℝ φ x‖ < K ∧ 0 < M.speed x ∧
      M.speed x < 2 := by
    have h1 : ContinuousAt (fun x => ‖fderiv ℝ φ x‖) x₀ :=
      ((hφ.contDiffAt (hW.mem_nhds hxW)).continuousAt_fderiv one_ne_zero).norm
    have h2 : ContinuousAt M.speed x₀ := continuous_speed.continuousAt
    exact (show ∀ᶠ x in 𝓝 x₀, x ∈ W from hW.mem_nhds hxW).and
      ((show ∀ᶠ x : Conf ι ν × Conf ι ν in 𝓝 x₀, M.UStrict x.1 from
        (hstrict.preimage continuous_fst).mem_nhds hx).and
      ((h1.eventually (gt_mem_nhds (lt_add_one _))).and
        ((h2.eventually (lt_mem_nhds (by rw [hE]; exact one_pos))).and
          (h2.eventually (gt_mem_nhds (by rw [hE]; exact one_lt_two))))))
  obtain ⟨ρ₅, hρ₅, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  set ρ₀ : ℝ := min (min ρ₁ ρ₂) (min (min ρ₃ ρ₄) ρ₅) with hρ₀
  have hρ₀0 : 0 < ρ₀ := by positivity
  have h01 : ρ₀ ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have h02 : ρ₀ ≤ ρ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have h03 : ρ₀ ≤ ρ₃ := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have h04 : ρ₀ ≤ ρ₄ := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have h05 : ρ₀ ≤ ρ₅ := (min_le_right _ _).trans (min_le_right _ _)
  have hB : ∀ x ∈ Metric.ball x₀ ρ₀, x ∈ W ∧ M.UStrict x.1 ∧ ‖fderiv ℝ φ x‖ < K ∧ 0 < M.speed x ∧
      M.speed x < 2 := fun x hx => hball x (Metric.ball_subset_ball h05 hx)
  have hφB : ContDiffOn ℝ 1 φ (Metric.ball x₀ ρ₀) := hφ.mono fun x hx => (hB x hx).1
  -- the direction of the lifts is bounded
  have hdet : ∀ t : ℝ, 0 < t → ∀ x ∈ M.regularTo t, (fderiv ℝ (twoPoint M t) x).det ≠ 0 := by
    intro t ht x hxt h1
    have h2 := (twoPoint_props (M := M) ht).2.2.1 x hxt
    rw [h1, abs_zero] at h2
    exact h2.1.ne h2.2
  set K₂ : ℝ := ‖w‖ + √Cn * r⁻¹ + 1 with hK₂
  have hK₂0 : 0 < K₂ := by positivity
  have hdir : ∀ t ≥ (1 : ℝ), ∀ x ∈ Metric.ball x₀ ρ₀, x ∈ M.regularTo t →
      ‖dir (twoPoint M t) a x‖ < K₂ := by
    intro t ht x hxB hxt
    have ht0 : 0 < t := by linarith
    obtain ⟨h1, -⟩ := dir_spec (a := a) (hdet t ht0) hxt
    have h2 := (hfoc t ht x (Metric.ball_subset_ball h01 hxB) hxt _ h1).2
    have h3 : (dir (twoPoint M t) a x).1 = w := by
      obtain ⟨hxs, s, l, hF, rfl⟩ := hxt
      obtain ⟨L, hL, hL'⟩ := Twop.hasFDerivAt_twoPoint hxs hF
      rw [hL.fderiv, hL'] at h1
      exact congrArg Prod.fst h1
    have h4 : ‖(dir (twoPoint M t) a x).2‖ ≤ √Cn * r⁻¹ := by
      have h5 := hCnb (dir (twoPoint M t) a x).2
      rw [← rate_massNorm_sq] at h5
      have h6 := Real.sqrt_le_sqrt h5
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hCn.le,
        Real.sqrt_sq (rate_massNorm_nonneg _)] at h6
      exact h6.trans (by gcongr)
    rw [Prod.norm_def, max_lt_iff, h3]
    have h5 : 0 ≤ √Cn * r⁻¹ := by positivity
    constructor <;> linarith [norm_nonneg w]
  set n₁ : ℝ := (Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1 with hn₁
  set κ₀ : ℝ≥0∞ := ENNReal.ofReal (c₀ * r / K) with hκ₀
  have hκ₀0 : κ₀ ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hκ₀t : κ₀ ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨ρ₀ / 4, by positivity, ?_⟩
  -- it is enough to treat a fixed bound of the times
  have hfix : ∀ α : ℝ, μH[n₁] {x ∈ Metric.ball x₀ (ρ₀ / 4) | φ x = 0 ∧ ∃ q v,
      M.OrbitOf (Ici 0) q v x ∧ ∀ u ∈ Θ, α < u → q u ∉ O} = 0 := by
    intro α
    obtain ⟨u, hu, hut⟩ := Avoi.exists_times hΘ α
    have hu0 : ∀ j, 0 < u j := fun j => (hu j).2.2
    -- the states that avoid the open set up to the time `t`
    let V : ℝ → ℕ → Set (Conf ι ν × Conf ι ν) := fun t j =>
      {x | ∀ q v, M.OrbitOf (Icc 0 t) q v x → q (u j) ∈ O}
    let As : ℝ → Set (Conf ι ν × Conf ι ν) := fun t => {x ∈ Metric.ball x₀ (ρ₀ / 4) | φ x = 0 ∧
      x ∈ M.regularTo t ∧ ∀ j, u j < t → x ∉ interior (V t j)}
    have hcore : ∀ δ > (0 : ℝ), ∃ t₀ ≥ (1 : ℝ), ∀ t ≥ t₀, κ₀ * μH[n₁] (As t) ≤
        ENNReal.ofReal (3 * δ) := by
      intro δ hδ
      have hDint := lintegral_near hν1 hN hDm hDi (x₀ := x₀) (ρ := ρ₀)
        (fun x hx => ⟨(hB x hx).2.1, (hB x hx).2.2.2.1⟩)
      obtain ⟨s₁, hs₁, hlayer⟩ := layer_integral_small μ hφB (fun x hx h1 h2 => by
        obtain ⟨z', w', h3, h4⟩ := hd x (hB x hx).1 h1
        have h5 := h4 (w', 0)
        rw [h2, mInner_zero_right, add_zero] at h5
        have h6 : (0 : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ) (w', 0) = 0 := rfl
        rw [h6] at h5
        simp only at h5
        linarith) hDint hδ
      obtain ⟨η₀, hη₀, hcutη⟩ := hcut δ hδ
      set m : ℝ := M.massNorm w with hm
      have hm0 : 0 ≤ m := rate_massNorm_nonneg _
      set η : ℝ := min (ρ₀ / (8 * K₂)) (min (min η₀ s₁ / (K * K₂)) (r₀ / (m + 1))) with hη
      have hη0 : 0 < η := by positivity
      have hη1 : K₂ * η ≤ ρ₀ / 8 := by
        calc K₂ * η ≤ K₂ * (ρ₀ / (8 * K₂)) := by gcongr; exact min_le_left _ _
          _ = ρ₀ / 8 := by field_simp
      have hη2 : K * (K₂ * η) ≤ min η₀ s₁ := by
        calc K * (K₂ * η) ≤ K * (K₂ * (min η₀ s₁ / (K * K₂))) := by
              gcongr
              exact (min_le_right _ _).trans (min_le_left _ _)
          _ = min η₀ s₁ := by field_simp
      have hη3 : η * m ≤ r₀ := by
        calc η * m ≤ r₀ / (m + 1) * (m + 1) := by
              gcongr
              · exact (min_le_right _ _).trans (min_le_right _ _)
              · linarith
          _ = r₀ := by field_simp
      obtain ⟨n₀, hn₀⟩ := visits_small hν1 hN hT hmix hO' hinv' hne' hu0 hut x₀ ρ₀
        (δ := δ * η) (by positivity)
      have hsum0 : 0 ≤ ∑ j ∈ Finset.range n₀, u j := Finset.sum_nonneg fun j _ => (hu0 j).le
      refine ⟨1 + ∑ j ∈ Finset.range n₀, u j, by linarith, fun t ht => ?_⟩
      have ht1 : 1 ≤ t := by linarith
      have ht0 : 0 < t := by linarith
      have hjt : ∀ j < n₀, u j < t := fun j hj => by
        have := Finset.single_le_sum (f := u) (fun j _ => (hu0 j).le) (Finset.mem_range.2 hj)
        linarith
      obtain ⟨hopen, hsmooth, hjac, -⟩ := twoPoint_props (M := M) ht0
      set Ψ := twoPoint M t with hΨdef
      set Ω : Set (Conf ι ν × Conf ι ν) := M.regularTo t ∩ Metric.ball x₀ ρ₀ with hΩdef
      have hΩ : IsOpen Ω := hopen.inter Metric.isOpen_ball
      have hΨ : ContDiffOn ℝ 2 Ψ Ω := hsmooth.mono inter_subset_left
      have hdetΩ : ∀ x ∈ Ω, (fderiv ℝ Ψ x).det ≠ 0 := fun x hx => hdet t ht0 x hx.1
      have hquart : Metric.ball x₀ (ρ₀ / 4) ⊆ Metric.ball x₀ (ρ₀ / 2) :=
        Metric.ball_subset_ball (by linarith)
      have hquart' : Metric.ball x₀ (ρ₀ / 4) ⊆ Metric.ball x₀ ρ₀ :=
        Metric.ball_subset_ball (by linarith)
      have hhalf : Metric.ball x₀ (ρ₀ / 2) ⊆ Metric.ball x₀ ρ₀ :=
        Metric.ball_subset_ball (by linarith)
      let A : ℝ → Set (Conf ι ν × Conf ι ν) := fun ε => As t ∩ {x | ∃ y, LiftsTo Ψ Ω a x y ε}
      have hAsm : MeasurableSet (As t) := by
        have h1 : MeasurableSet (Metric.ball x₀ (ρ₀ / 4) ∩ {x | φ x = 0}) := by
          have h2 : Metric.ball x₀ (ρ₀ / 4) ∩ {x | φ x = 0} =
              Metric.ball x₀ (ρ₀ / 4) \ (Metric.ball x₀ (ρ₀ / 4) ∩ φ ⁻¹' {0}ᶜ) := by
            ext x
            simp only [mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff, mem_preimage, mem_compl_iff,
              mem_singleton_iff]
            tauto
          rw [h2]
          exact Metric.isOpen_ball.measurableSet.diff
            ((hφB.continuousOn.mono hquart').isOpen_inter_preimage Metric.isOpen_ball
              isOpen_compl_singleton).measurableSet
        have h2 : As t = (Metric.ball x₀ (ρ₀ / 4) ∩ {x | φ x = 0}) ∩ (M.regularTo t ∩
            ⋂ j : ℕ, {x | u j < t → x ∉ interior (V t j)}) := by
          ext x
          simp only [As, mem_inter_iff, mem_ofPred_eq, mem_iInter]
          tauto
        rw [h2]
        refine h1.inter (hopen.measurableSet.inter (MeasurableSet.iInter fun j => ?_))
        by_cases hj : u j < t
        · simp only [hj, forall_const]
          exact isOpen_interior.measurableSet.compl
        · simp [hj]
      have hclaim : ∀ᶠ ε : ℝ in 𝓝[>] 0, κ₀ * μH[n₁] (A ε) ≤ ENNReal.ofReal (3 * δ) := by
        set n : ℕ := ⌈2 * t / h⌉₊ with hn
        filter_upwards [hcutη n, self_mem_nhdsWithin,
          (eventually_lt_nhds hη0).filter_mono nhdsWithin_le_nhds,
          (eventually_lt_nhds hρ₃).filter_mono nhdsWithin_le_nhds] with ε hε1 hε hε2 hε3
        have hε0 : (0 : ℝ) < ε := hε
        set S : Set (Conf ι ν × Conf ι ν) :=
          {y | ∃ x ∈ A ε, ∃ τ ∈ Ico 0 η, LiftsTo Ψ Ω a x y τ} with hS
        have hAΩ : A ε ⊆ Ω := fun x hx => ⟨hx.1.2.2.1, hquart' hx.1.1⟩
        have hflx := hflux Ω (A ε) S Ψ φ a (fun x => D (M.toPhase (M.restState x))) η ε r K hΩ hΨ
          (hφB.mono inter_subset_right) hε0 hε2.le hr hK0
          (fun x hx => ⟨hdetΩ x hx, (hB x hx.2).2.2.1.le, fun ξ hξ =>
            (hfoc t ht1 x (Metric.ball_subset_ball h01 hx.2) hx.1 ξ hξ).1⟩)
          (hDm.comp (Brid.measurable_toPhase.comp continuous_restState.measurable))
          (by
            filter_upwards [hDb t ht1] with x hx hxΩ ξ hξ
            have h1 := hx (Metric.ball_subset_ball h02 hxΩ.2) hxΩ.1 ξ hξ
            have h2 : (fun y => Real.log |(fderiv ℝ Ψ y).det|) =ᶠ[𝓝 x]
                fun y => Real.log (posJac M t y) := by
              filter_upwards [hopen.mem_nhds hxΩ.1] with y hy
              rw [(hjac y hy).2]
            rw [h2.fderiv_eq]
            exact h1)
          (hAsm.inter (isOpen_liftable hΩ hΨ hdetΩ hε0.le).measurableSet) hAΩ
          (fun x hx => ⟨hx.1.2.1, hx.2⟩) rfl
        -- the points that are reached
        have hSfacts : ∀ y ∈ S, y ∈ Metric.ball x₀ (ρ₀ / 2) ∧ |φ y| ≤ min η₀ s₁ ∧ y ∈ M.regularTo t ∧
            ∀ j < n₀, y ∉ Avoi.visit M O' (u j) := by
          rintro y ⟨x, hxA, τ, hτ, hlift⟩
          have hτK : K₂ * τ ≤ ρ₀ / 8 := le_trans (by gcongr; exact hτ.2.le) hη1
          obtain ⟨c, hc, hc0, hcτ, hl⟩ := id hlift
          have hstay := lift_stays hΩ hΨ hdetΩ hK₂0 (fun x' h1 h2 => hdir t ht1 x' h1 h2.1)
            (hquart hxA.1.1) (by linarith) hc hc0 hl τ ⟨hτ.1, le_rfl⟩
          rw [hcτ] at hstay
          have hyB : y ∈ Metric.ball x₀ (ρ₀ / 2) := by
            have h1 := hxA.1.1
            rw [Metric.mem_ball, dist_eq_norm] at h1 ⊢
            have h2 : y - x₀ = (y - x) + (x - x₀) := by abel
            rw [h2]
            linarith [norm_add_le (y - x) (x - x₀), hstay.1]
          have hyΩ : y ∈ Ω := by
            rw [← hcτ]
            exact (hl τ ⟨hτ.1, le_rfl⟩).1
          refine ⟨hyB, ?_, hyΩ.1, fun j hj hvis => ?_⟩
          · have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := φ) (C := K)
              (fun x' hx' => (hφB.contDiffAt (Metric.isOpen_ball.mem_nhds hx')).differentiableAt
                one_ne_zero) (fun x' hx' => (hB x' hx').2.2.1.le) (convex_ball x₀ ρ₀)
              (hquart' hxA.1.1) (hhalf hyB)
            rw [hxA.1.2.1, sub_zero, Real.norm_eq_abs] at h1
            refine h1.trans (le_trans ?_ hη2)
            have h2 : K₂ * τ ≤ K₂ * η := by gcongr; exact hτ.2.le
            gcongr
            exact hstay.1.trans h2
          · -- nearby initial points have lifts that end near `y`
            refine hxA.1.2.2.2 j (hjt j hj) (mem_interior_iff_mem_nhds.2 ?_)
            have h1 := lift_stable hΩ hΨ hdetΩ hτ.1 hlift
              ((Avoi.isOpen_visit hO' (hu0 j)).mem_nhds hvis)
            have h2 : Tendsto (fun x' : Conf ι ν × Conf ι ν => (x', τ)) (𝓝 x) (𝓝 (x, τ)) :=
              (by fun_prop : Continuous fun x' : Conf ι ν × Conf ι ν => (x', τ)).tendsto x
            filter_upwards [h2.eventually h1] with x' hx' q v hq
            obtain ⟨y', hy', hl'⟩ := hx' hτ.1
            have hy'Ω : y' ∈ Ω := by
              obtain ⟨c', -, -, h3, h4⟩ := hl'
              rw [← h3]
              exact (h4 τ ⟨hτ.1, le_rfl⟩).1
            obtain ⟨hy's, s', l', hF', hT'⟩ := hy'Ω.1
            obtain ⟨q', v', h5, h6, h7, -⟩ := exists_trajectory_of_follows hy's hF'
            rw [hT'] at h5
            have h8 : M.OrbitOf (Icc 0 t) q' v' y' := ⟨h5, Prod.ext h6 h7⟩
            have h9 : LiftsTo (twoPoint M t) (M.regularTo t) (w, -w) x' y' τ := by
              obtain ⟨c', h3, h4, h10, h11⟩ := hl'
              exact ⟨c', h3, h4, h10, fun s hs => ⟨(h11 s hs).1.1, (h11 s hs).2⟩⟩
            have h10 := lift_displacement ht0 hτ.1 h9 hq h8 (u j) ⟨(hu0 j).le, (hjt j hj).le⟩
            refine hOO' _ (Avoi.mem_of_visit (hjt j hj).le hy' h8) _ (h10.trans (le_trans ?_ hη3))
            gcongr
            exact hτ.2.le
        have hoe : ENNReal.ofReal (1 / η) * ENNReal.ofReal (δ * η) = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
        have hoe' : ENNReal.ofReal (1 / ε) * ENNReal.ofReal (δ * ε) = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
        have hb1 : ENNReal.ofReal (1 / η) * μ S ≤ ENNReal.ofReal δ := by
          rw [← hoe]
          refine mul_le_mul' le_rfl (le_trans (measure_mono fun y hy => ?_) hn₀)
          obtain ⟨h1, -, h3, h4⟩ := hSfacts y hy
          exact ⟨Metric.ball_subset_closedBall (hhalf h1), h3.1, h4⟩
        have hb2 : ∫⁻ x in S, D (M.toPhase (M.restState x)) ∂μ ≤ ENNReal.ofReal δ := by
          refine le_trans (lintegral_mono_set fun y hy => ?_) hlayer
          obtain ⟨h1, h2, -⟩ := hSfacts y hy
          exact ⟨hhalf h1, h2.trans (min_le_right _ _)⟩
        have hb3 : ENNReal.ofReal (1 / ε) * μ {y ∈ S | ¬ ∃ z, LiftsTo Ψ Ω a y z ε} ≤
            ENNReal.ofReal δ := by
          rw [← hoe']
          refine mul_le_mul' le_rfl (le_trans (measure_mono fun y hy => ?_) hε1)
          obtain ⟨h1, h2, h3, -⟩ := hSfacts y hy.1
          have h4 : ¬ ∃ z, LiftsTo (twoPoint M t) (M.regularTo t) (w, -w) y z ε := by
            rintro ⟨z', c, hc, hc0, hcε, hl⟩
            have hεK : K₂ * ε < ρ₀ / 2 := by
              have : K₂ * ε ≤ K₂ * η := by gcongr
              linarith
            have h5 := lift_stays hopen hsmooth (hdet t ht0) hK₂0
              (fun x' h1 h2 => hdir t ht1 x' h1 h2) h1 hεK hc hc0 hl
            exact hy.2 ⟨z', c, hc, hc0, hcε, fun s hs => ⟨⟨(hl s hs).1, (h5 s hs).2⟩, (hl s hs).2⟩⟩
          obtain ⟨k, hk1, hk2, z', hz', b, hb, hbd⟩ := hexit t ht1 y
            (Metric.ball_subset_ball h03 (hhalf h1)) h3 ε ⟨hε0, hε3⟩ h4
          refine ⟨Metric.ball_subset_ball h04 (hhalf h1), h2.trans (min_le_left _ _), k, hk1, ?_, z',
            hz', b, hb, hbd⟩
          have h5 : (k : ℝ) ≤ 2 * t / h := by
            rw [le_div_iff₀ hh]
            refine hk2.trans ?_
            have h6 := (hB y (hhalf h1)).2.2.2.2
            nlinarith
          exact_mod_cast h5.trans (Nat.le_ceil _)
        calc κ₀ * μH[n₁] (A ε) ≤ _ := hflx
          _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ :=
              add_le_add (add_le_add hb1 hb2) hb3
          _ = ENNReal.ofReal (3 * δ) := by
              rw [← ENNReal.ofReal_add hδ.le hδ.le, ← ENNReal.ofReal_add (by positivity) hδ.le]
              congr 1
              ring
      -- the sets with lifts of a given length exhaust the set
      have hexh : As t ⊆ ⋃ n : ℕ, A (1 / ((n : ℝ) + 1)) := by
        intro x hxt
        have hxΩ : x ∈ Ω := ⟨hxt.2.2.1, hquart' hxt.1⟩
        have h1 : LiftsTo Ψ Ω a x x 0 := ⟨fun _ => x, continuousOn_const, rfl, rfl, fun s hs =>
          ⟨hxΩ, by rw [le_antisymm hs.2 hs.1, zero_smul, add_zero]⟩⟩
        have h2 := lift_stable hΩ hΨ hdetΩ le_rfl h1 univ_mem
        have h3 : Tendsto (fun n : ℕ => (x, 1 / ((n : ℝ) + 1))) atTop (𝓝 (x, 0)) :=
          tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat
        obtain ⟨n, hn⟩ := (h3.eventually h2).exists
        obtain ⟨y, -, hy⟩ := hn (by positivity)
        exact mem_iUnion.2 ⟨n, hxt, y, hy⟩
      have hAmono : Monotone fun n : ℕ => A (1 / ((n : ℝ) + 1)) := by
        rintro n n' hnn x ⟨hx1, y, hy⟩
        have h1 : (n : ℝ) ≤ n' := by exact_mod_cast hnn
        obtain ⟨z', hz', -⟩ := lifts_split (σ := 1 / ((n' : ℝ) + 1)) (by positivity)
          (one_div_le_one_div_of_le (by positivity) (by linarith)) hy
        exact ⟨hx1, z', hz'⟩
      calc κ₀ * μH[n₁] (As t) ≤ κ₀ * μH[n₁] (⋃ n : ℕ, A (1 / ((n : ℝ) + 1))) :=
            mul_le_mul' le_rfl (measure_mono hexh)
        _ = ⨆ n : ℕ, κ₀ * μH[n₁] (A (1 / ((n : ℝ) + 1))) := by
            rw [hAmono.measure_iUnion, ENNReal.mul_iSup]
        _ ≤ ENNReal.ofReal (3 * δ) := by
            refine iSup_le fun n => ?_
            have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
              tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
                Eventually.of_forall fun n => by
                  rw [mem_Ioi]
                  positivity⟩
            obtain ⟨n', hn', hnn⟩ := ((h1.eventually hclaim).and (eventually_ge_atTop n)).exists
            exact (mul_le_mul' le_rfl (measure_mono (hAmono hnn))).trans hn'
    -- every orbit is free at the times shortly after a given time
    set Bad : Set (Conf ι ν × Conf ι ν) := {x ∈ Metric.ball x₀ (ρ₀ / 4) | φ x = 0 ∧ ∃ q v,
      M.OrbitOf (Ici 0) q v x ∧ ∀ u ∈ Θ, α < u → q u ∉ O} with hBad
    have hsmall : ∀ δ > (0 : ℝ), κ₀ * μH[n₁] Bad ≤ ENNReal.ofReal (3 * δ) := by
      intro δ hδ
      obtain ⟨t₀, ht₀, hle⟩ := hcore δ hδ
      let Bs : ℕ → Set (Conf ι ν × Conf ι ν) := fun I =>
        ⋂ i : ℕ, {x | I ≤ i → x ∈ As (t₀ + 1 / ((i : ℝ) + 1))}
      have hBs : Monotone Bs := fun I I' hI x hx =>
        mem_iInter.2 fun i hi => mem_iInter.1 hx i (hI.trans hi)
      have hsub : Bad ⊆ ⋃ I, Bs I := by
        rintro x ⟨hxB, hx0, q, v, ⟨hreg, hq0⟩, havoid⟩
        obtain ⟨e, he, hfree⟩ := stab_free_right hreg (a := t₀) (by linarith)
        obtain ⟨I, hI⟩ := exists_nat_one_div_lt he
        refine mem_iUnion.2 ⟨I, mem_iInter.2 fun i hi => ?_⟩
        have hi' : (I : ℝ) ≤ i := by exact_mod_cast hi
        have h1 : 1 / ((i : ℝ) + 1) ≤ 1 / ((I : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have h2 : 0 < 1 / ((i : ℝ) + 1) := by positivity
        set t : ℝ := t₀ + 1 / ((i : ℝ) + 1) with ht
        have ht0 : 0 < t := by linarith
        have hregt : M.IsURegularTrajectoryOn (Icc 0 t) q v := fun τ hτ => hreg τ hτ.1
        have hxs : M.UStrict (q 0) := by
          have h3 := (hB x (Metric.ball_subset_ball (by linarith) hxB)).2.1
          rwa [← hq0] at h3
        obtain ⟨s, l, h3, hF, hsT, -, -⟩ := exists_follows_of_regular ht0 hregt
          ((ustrict_iff _).1 hxs).2 (hfree t ⟨by linarith, by linarith⟩)
        refine ⟨hxB, hx0, ?_, fun j hj hint => ?_⟩
        · rw [← hq0]
          exact ⟨h3, s, l, hF, hsT⟩
        · exact havoid (u j) (hu j).1 (hu j).2.1 (interior_subset hint q v ⟨hregt, hq0⟩)
      calc κ₀ * μH[n₁] Bad ≤ κ₀ * μH[n₁] (⋃ I, Bs I) := mul_le_mul' le_rfl (measure_mono hsub)
        _ = ⨆ I, κ₀ * μH[n₁] (Bs I) := by rw [hBs.measure_iUnion, ENNReal.mul_iSup]
        _ ≤ ENNReal.ofReal (3 * δ) := by
            refine iSup_le fun I => ?_
            have h1 : Bs I ⊆ As (t₀ + 1 / ((I : ℝ) + 1)) := fun x hx => mem_iInter.1 hx I le_rfl
            have h2 : 0 < 1 / ((I : ℝ) + 1) := by positivity
            exact (mul_le_mul' le_rfl (measure_mono h1)).trans (hle _ (by linarith))
    have h1 : Tendsto (fun δ : ℝ => ENNReal.ofReal (3 * δ)) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Continuous fun δ : ℝ => ENNReal.ofReal (3 * δ) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      have h3 := h2.tendsto 0
      rw [mul_zero, ENNReal.ofReal_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have h2 : κ₀ * μH[n₁] Bad ≤ 0 :=
      ge_of_tendsto h1 (by filter_upwards [self_mem_nhdsWithin] with δ hδ using hsmall δ hδ)
    exact (mul_eq_zero.1 (nonpos_iff_eq_zero.1 h2)).resolve_left hκ₀0
  -- the union over the bounds
  have hsub : {x ∈ Metric.ball x₀ (ρ₀ / 4) | φ x = 0 ∧ ∃ q v, M.OrbitOf (Ici 0) q v x ∧
      ∃ a : ℝ, ∀ u ∈ Θ, a < u → q u ∉ O} ⊆ ⋃ m : ℕ, {x ∈ Metric.ball x₀ (ρ₀ / 4) | φ x = 0 ∧
        ∃ q v, M.OrbitOf (Ici 0) q v x ∧ ∀ u ∈ Θ, (m : ℝ) < u → q u ∉ O} := by
    rintro x ⟨h1, h2, q, v, h3, α, h4⟩
    obtain ⟨m, hm⟩ := exists_nat_gt α
    exact mem_iUnion.2 ⟨m, h1, h2, q, v, h3, fun u hu hmu => h4 u hu (hm.trans hmu)⟩
  exact measure_mono_null hsub (measure_iUnion_null fun m => hfix m)

end Avol

alias avoiding_null_local := Avol.avoiding_null_local

end Model

end HardBallsBox
