-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.SlimDefs
public import HardBallsBox.Proofs.EarlyExit

/-!
# Lifts that end too early, uniformly in the direction

When the lift of a segment that moves the initial position in a direction `p` and fixes the final
position ends too early, the orbit comes near a singularity. The constants are the same for all
directions of the norm at most one: the tangent vectors that fix the final position depend linearly on
`p`, so a bound for the vectors of a basis gives a bound for all of them, and otherwise `p` enters only
through bounds for its norm.
-/

public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

namespace Exun

open Rate Final Comi Coma Exit

section Tools

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### Bounds that are uniform in the direction -/

variable (M) in
/-- The mass norm is bounded on the unit ball. -/
theorem exun_massNorm_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Conf ι ν, ‖p‖ ≤ 1 → M.massNorm p ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Conf ι ν) 1).exists_bound_of_continuousOn
    (rate_continuous_massNorm (M := M)).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun p hp => ?_⟩
  exact ((le_abs_self _).trans (hC p (mem_closedBall_zero_iff.2 hp))).trans (le_max_left _ _)

/-- Tangent vectors with a spatial part in the unit ball that fix the final position are bounded, with
the same bound for all spatial parts. -/
theorem exun_focus_bound [Nonempty ι] {x₀ : Conf ι ν × Conf ι ν} (hx : M.UStrict x₀.1) :
    ∃ ρ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ t ≥ (1 : ℝ), ∀ x ∈ Metric.ball x₀ ρ, x ∈ M.regularTo t →
      ∀ p : Conf ι ν, ‖p‖ ≤ 1 → ∀ ξ : Conf ι ν × Conf ι ν,
        fderiv ℝ (twoPoint M t) x ξ = (p, -p) → M.massNorm ξ.2 ≤ r⁻¹ := by
  set b := Module.finBasis ℝ (Conf ι ν) with hb
  -- the vectors of a basis
  have h1 : ∀ i, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ x in 𝓝 x₀, ∀ t ≥ (1 : ℝ), x ∈ M.regularTo t →
      ∀ ξ : Conf ι ν × Conf ι ν, fderiv ℝ (twoPoint M t) x ξ = (b i, -b i) →
        M.massNorm ξ.2 ≤ B := fun i => by
    obtain ⟨ρ, hρ, r, hr, h⟩ := exit_focus_bound hx (b.ne_zero i)
    refine ⟨r⁻¹, by positivity, ?_⟩
    filter_upwards [Metric.ball_mem_nhds x₀ hρ] with x hx' t ht hxt ξ hξ using h t ht x hx' hxt ξ hξ
  choose B hB0 hB using h1
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 hB)
  -- the coordinates
  have h2 : ∀ i, ∃ K : ℝ, ∀ p : Conf ι ν, ‖p‖ ≤ 1 → |b.repr p i| ≤ K := fun i => by
    have hc : Continuous fun p : Conf ι ν => b.repr p i :=
      (b.coord i).continuous_of_finiteDimensional
    obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Conf ι ν) 1).exists_bound_of_continuousOn
      hc.continuousOn
    exact ⟨K, fun p hp => hK p (mem_closedBall_zero_iff.2 hp)⟩
  choose K hK using h2
  have hK0 : ∀ i, 0 ≤ K i := fun i => (abs_nonneg _).trans (hK i 0 (by simp))
  have hS : 0 ≤ ∑ i, K i * B i := Finset.sum_nonneg fun i _ => mul_nonneg (hK0 i) (hB0 i)
  refine ⟨ρ, hρ, (∑ i, K i * B i + 1)⁻¹, by positivity, fun t ht x hx' hxt p hp ξ hξ => ?_⟩
  have hdet : LinearMap.det (fderiv ℝ (twoPoint M t) x : Conf ι ν × Conf ι ν →ₗ[ℝ] _) ≠ 0 := by
    intro h0
    have h3 := (twoPoint_props (M := M) (one_pos.trans_le ht)).2.2.1 x hxt
    have h4 : (fderiv ℝ (twoPoint M t) x).det = 0 := h0
    rw [h4, abs_zero] at h3
    exact h3.1.ne h3.2
  set e := LinearMap.equivOfDetNeZero _ hdet with he
  have heq : ∀ ζ, e ζ = fderiv ℝ (twoPoint M t) x ζ := fun ζ => rfl
  set η : Fin (Module.finrank ℝ (Conf ι ν)) → Conf ι ν × Conf ι ν :=
    fun i => e.symm (b i, -b i) with hη
  have hη1 : ∀ i, fderiv ℝ (twoPoint M t) x (η i) = (b i, -b i) := fun i => by
    rw [← heq, hη, LinearEquiv.apply_symm_apply]
  have hξ1 : ξ = ∑ i, b.repr p i • η i := by
    apply e.injective
    rw [heq, hξ, map_sum]
    simp_rw [map_smul, heq, hη1]
    have h5 : ∑ i, b.repr p i • b i = p := b.sum_repr p
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      exact h5.symm
    · rw [Prod.snd_sum]
      simp only [Prod.smul_snd, smul_neg, Finset.sum_neg_distrib, h5]
  have hξ2 : ξ.2 = ∑ i, b.repr p i • (η i).2 := by
    conv_lhs => rw [hξ1]
    rw [Prod.snd_sum]
    rfl
  rw [inv_inv, hξ2, rate_massNorm_eq, map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans (le_add_of_nonneg_right
    zero_le_one))
  rw [← rate_massNorm_eq, rate_massNorm_smul]
  exact mul_le_mul (hK i p hp) (hball x hx' i t ht hxt (η i) (hη1 i)) (rate_massNorm_nonneg _)
    (hK0 i)

/-! ### The family of orbits along a lift that ends too early -/

set_option maxHeartbeats 1000000 in
/-- The lift of a segment that ends too early gives a family of orbits without a common drift, with a
constant speed and a common final position, whose limit has no regular orbit up to the horizon. The
constants are the same for all directions of the norm at most one. -/
theorem exun_exists_fan [Nonempty ι] {x₀ : Conf ι ν × Conf ι ν} (hx : M.UStrict x₀.1)
    (hE : M.speed x₀ = 1) :
    ∃ m > (0 : ℝ), ∀ R > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ t ≥ (1 : ℝ), ∀ y ∈ Metric.ball x₀ ρ,
      y ∈ M.regularTo t → ∀ p : Conf ι ν, ‖p‖ ≤ 1 → ∀ ε ∈ Ioo 0 ρ,
        (¬ ∃ z, LiftsTo (twoPoint M t) (M.regularTo t) (p, -p) y z ε) →
        ∃ ℓ ∈ Ioc 0 ε, ∃ X ξ q v, Fan M t ℓ m X ξ q v ∧ X 0 = M.restState y ∧
          (∀ s ∈ Icc 0 ℓ, X s ∈ Metric.ball (M.restState x₀) R) ∧
          Tendsto X (𝓝[<] ℓ) (𝓝 (X ℓ)) ∧ ¬ ∃ q' v', M.Through (Icc 0 t) q' v' (X ℓ) := by
  obtain ⟨s₀, ⟨hs₀, hs₀1⟩, hfree⟩ := exit_free_start hx
  obtain ⟨ρ₁, hρ₁, r, hr, hbound⟩ := exun_focus_bound hx
  obtain ⟨C, hC, hCn⟩ := coma_norm_le M
  have hncont : Continuous fun x : Conf ι ν × Conf ι ν => M.massNorm (M.internal x.2 : Conf ι ν) :=
    rate_continuous_massNorm.comp (continuous_subtypeVal.comp ((inL M).continuous.comp
      continuous_snd))
  have hspeed : ∀ᶠ x in 𝓝 x₀, M.massNorm (M.internal x.2 : Conf ι ν) ∈ Ioo (1 / 2 : ℝ) 2 := by
    refine hncont.continuousAt.eventually (isOpen_Ioo.mem_nhds ?_)
    change M.speed x₀ ∈ _
    rw [hE]
    norm_num
  obtain ⟨ρ₂, hρ₂, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hfree.and hspeed)
  obtain ⟨π, hπ0, hπp⟩ := exun_massNorm_bound M
  set K : ℝ := C * π + C * r⁻¹ with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨π + 8 * π * r⁻¹ + 16 * π + 1, by positivity, fun R hR => ?_⟩
  -- the states of the family as a continuous function
  set Φ : (Conf ι ν × Conf ι ν) × ℝ × ℝ × Conf ι ν → M.LState := fun w =>
    (w.1.1 + w.2.1 • (M.internal w.1.2 : Conf ι ν) - w.2.2.2, w.2.2.1 • M.internal w.1.2) with hΦ
  have hΦc : Continuous Φ := by
    have h1 : Continuous fun w : (Conf ι ν × Conf ι ν) × ℝ × ℝ × Conf ι ν => M.internal w.1.2 :=
      (inL M).continuous.comp (by fun_prop)
    exact ((by fun_prop : Continuous fun w : (Conf ι ν × Conf ι ν) × ℝ × ℝ × Conf ι ν =>
      w.1.1).add ((by fun_prop : Continuous fun w : (Conf ι ν × Conf ι ν) × ℝ × ℝ × Conf ι ν =>
      w.2.1).smul (continuous_subtypeVal.comp h1)) |>.sub (by fun_prop)).prodMk
      ((by fun_prop : Continuous fun w : (Conf ι ν × Conf ι ν) × ℝ × ℝ × Conf ι ν =>
      w.2.2.1).smul h1)
  have hΦ0 : Φ (x₀, 0, 1, 0) = M.restState x₀ := by
    simp [hΦ, restState]
  obtain ⟨ρ₃, hρ₃, hΦball⟩ := Metric.continuousAt_iff.1 hΦc.continuousAt R hR
  rw [hΦ0] at hΦball
  set A₀ : ℝ := ‖nul M‖ with hA₀
  have hA₀0 : 0 ≤ A₀ := norm_nonneg _
  set δ₀ : ℝ := min (min ρ₁ ρ₂) ρ₃ with hδ₀
  have hδ₀0 : 0 < δ₀ := by positivity
  set δ : ℝ := min δ₀ (s₀ / 32) with hδ
  have hδ0 : 0 < δ := by positivity
  set T : ℝ := K + 3 + 8 * π + A₀ with hT
  have hT0 : 0 < T := by positivity
  set ρ : ℝ := min 1 (δ / T) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hTρ : (K + 3 + 8 * π + A₀) * ρ ≤ δ := by
    have h1 : ρ ≤ δ / T := min_le_right _ _
    rw [le_div_iff₀ hT0] at h1
    linarith
  have hδδ₀ : δ ≤ δ₀ := min_le_left _ _
  have hδs : δ ≤ s₀ / 32 := min_le_right _ _
  have hδ3 : δ₀ ≤ ρ₃ := min_le_right _ _
  have hKρ : 0 ≤ K * ρ := by positivity
  have hπρ : 0 ≤ 8 * π * ρ := by positivity
  have haρ : 0 ≤ A₀ * ρ := by positivity
  refine ⟨ρ, hρ0, fun t ht y hy hyt p hp ε hε hno => ?_⟩
  have hpπ : M.massNorm p ≤ π := hπp p hp
  set a : Conf ι ν := nul M p with ha
  have haA : ‖a‖ ≤ A₀ :=
    ((nul M).le_opNorm p).trans (mul_le_of_le_one_right (norm_nonneg _) hp)
  have ht0 : 0 < t := one_pos.trans_le ht
  have hst : s₀ ≤ t := hs₀1.trans ht
  obtain ⟨hopen, hsmooth, hjac, -⟩ := twoPoint_props (M := M) ht0
  have hdet : ∀ x ∈ M.regularTo t, (fderiv ℝ (twoPoint M t) x).det ≠ 0 := fun z hz h0 => by
    have := hjac z hz
    rw [h0, abs_zero] at this
    exact this.1.ne this.2
  have hsub₁ : ∀ x ∈ Metric.ball x₀ δ₀, x ∈ Metric.ball x₀ ρ₁ := fun x hx' =>
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx'
  have hsub₂ : ∀ x ∈ Metric.ball x₀ δ₀, x ∈ Metric.ball x₀ ρ₂ := fun x hx' =>
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hx'
  obtain ⟨ℓ, hℓ, c, hc0, hcc, hc, hcball, hcℓ⟩ := exit_lift_end (x₀ := x₀) (ρ₀ := δ₀) (K := K)
    hopen hsmooth hdet hε.1 hK0 hyt (by
      have h1 := Metric.mem_ball.1 hy
      have h2 : (K + 1) * ε ≤ (K + 1) * ρ := by
        have := hε.2.le
        gcongr
      nlinarith) (fun x hx' hxt ξ hξ => by
      have h1 := hbound t ht x (hsub₁ x hx') hxt p hp ξ hξ
      have h2 := (exit_focus_pair hxt hξ).1
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · rw [h2]
        have h3 : 0 ≤ C * r⁻¹ := by positivity
        linarith [hCn p, mul_le_mul_of_nonneg_left hpπ hC.le]
      · have h3 : ‖ξ.2‖ ≤ C * r⁻¹ := (hCn ξ.2).trans (by gcongr)
        have h4 : 0 ≤ C * π := by positivity
        linarith) hno
  have hℓ0 : 0 < ℓ := hℓ.1
  have hℓρ : ℓ < ρ := hℓ.2.trans_lt hε.2
  -- the speed and the change of the clock
  set n : ℝ → ℝ := fun s => M.massNorm (M.internal (c s).2 : Conf ι ν) with hn
  have hnI : ∀ s ∈ Icc 0 ℓ, n s ∈ Ioo (1 / 2 : ℝ) 2 := fun s hs =>
    (hball _ (hsub₂ _ (hcball s hs))).2
  have hcfree : ∀ s ∈ Icc 0 ℓ, ∀ u ∈ Icc (-s₀) s₀, M.UStrict ((c s).1 + u • (c s).2) :=
    fun s hs => (hball _ (hsub₂ _ (hcball s hs))).1
  have h0ℓ : (0 : ℝ) ∈ Icc 0 ℓ := ⟨le_rfl, hℓ0.le⟩
  have hℓℓ : ℓ ∈ Icc 0 ℓ := ⟨hℓ0.le, le_rfl⟩
  set σ : ℝ := n 0 with hσ
  have hσI : σ ∈ Ioo (1 / 2 : ℝ) 2 := hnI 0 h0ℓ
  have hσ0 : 0 < σ := by linarith [hσI.1]
  set E : ℝ → ℝ := fun s => σ / n s with hEdef
  set G : ℝ → ℝ := fun s => t * (1 - σ / n s) with hGdef
  have hEG : ∀ s, E s * t + G s = t := fun s => by simp only [hEdef, hGdef]; ring
  have hEI : ∀ s ∈ Icc 0 ℓ, 1 / 4 ≤ E s ∧ E s ≤ 4 := by
    intro s hs
    obtain ⟨h1, h2⟩ := hnI s hs
    have h3 : 0 < n s := by linarith
    simp only [hEdef]
    rw [le_div_iff₀ h3, div_le_iff₀ h3]
    constructor <;> linarith [hσI.1, hσI.2]
  have hsub : ∀ s ∈ Ico 0 ℓ, s ∈ Icc 0 ℓ := fun s hs => ⟨hs.1, hs.2.le⟩
  choose! ζ hζ1 hζ2 using fun s hs => (hc s hs).2.2
  have hζp : ∀ s ∈ Ico 0 ℓ, (ζ s).1 = p := fun s hs =>
    (exit_focus_pair (hc s hs).1 (hζ1 s hs)).1
  have hder : ∀ s ∈ Ico 0 ℓ, ∃ G' : ℝ, |G'| ≤ 8 * π ∧
      HasDerivWithinAt G G' (Icc 0 ℓ) s ∧ HasDerivWithinAt E (-(G' / t)) (Icc 0 ℓ) s ∧
      M.massInner (((-(G' / t)) • M.internal (c s).2 + E s • M.internal (ζ s).2 : M.velSpace) :
        Conf ι ν) (M.internal (c s).2 : Conf ι ν) = 0 := by
    intro s hs
    obtain ⟨h1, h2⟩ := hnI s (hsub s hs)
    have h3 : 0 < n s := by linarith
    obtain ⟨G', h4, h5, h6, h7⟩ := exit_rest_deriv ht0 hσ0 (hζ2 s hs) (n := n s) rfl h3
      (exit_focus_pair (hc s hs).1 (hζ1 s hs)).2
    refine ⟨G', h4.trans ?_, h5, h6, h7⟩
    rw [hζp s hs, div_le_iff₀ (by positivity)]
    have h8 : (1 / 4 : ℝ) ≤ n s ^ 2 := by nlinarith
    calc σ * M.massNorm p ≤ 2 * π :=
          mul_le_mul hσI.2.le hpπ (rate_massNorm_nonneg _) two_pos.le
      _ = 8 * π * (1 / 4) := by ring
      _ ≤ 8 * π * n s ^ 2 := by gcongr
  choose! G' hG'1 hG'2 hG'3 hG'4 using hder
  have hnc : ContinuousOn n (Icc 0 ℓ) := hncont.comp_continuousOn hcc
  have hnne : ∀ s ∈ Icc 0 ℓ, n s ≠ 0 := fun s hs => by linarith [(hnI s hs).1]
  have hEc : ContinuousOn E (Icc 0 ℓ) := continuousOn_const.div hnc hnne
  have hGc : ContinuousOn G (Icc 0 ℓ) := continuousOn_const.mul (continuousOn_const.sub hEc)
  have hE0 : E 0 = 1 := div_self hσ0.ne'
  have hG0 : G 0 = 0 := by
    simp only [hGdef]
    rw [show σ / n 0 = 1 from hE0, sub_self, mul_zero]
  have hGb : ∀ s ∈ Icc 0 ℓ, |G s| ≤ 8 * π * s := by
    intro s hs
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := G) (f' := G') (a := 0) (b := ℓ)
      hGc (fun x hx' => (hG'2 x hx').mono_of_mem_nhdsWithin ?_) (B := fun s => 8 * π * s)
      (B' := fun _ => 8 * π) (by simp [hG0]) (fun x => ?_) (fun x hx' => hG'1 x hx') hs
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hx'.2)] with z h5 h6
        using ⟨hx'.1.trans h5, h6.le⟩
    · simpa using (hasDerivAt_id x).const_mul (8 * π)
  have hGρ : ∀ s ∈ Icc 0 ℓ, |G s| ≤ 8 * π * ρ := fun s hs =>
    (hGb s hs).trans (by have := hs.2.trans hℓρ.le; gcongr)
  -- the family
  have hba : ∀ s : ℝ, nul M (s • a) = s • a := fun s => by rw [map_smul, ha, nul_nul]
  set X : ℝ → M.LState := fun s =>
    ((c s).1 + G s • (M.internal (c s).2 : Conf ι ν) - s • a, E s • M.internal (c s).2) with hX
  have horb : ∀ s ∈ Ico 0 ℓ, ∃ q' v' : ℝ → Conf ι ν, M.Through (Icc 0 t) q' v' (X s) ∧
      M.UStrict (X s).1 ∧ M.UStrict (q' t) ∧
      q' t = ((twoPoint M t y).2 + y.1) - nul M ((twoPoint M t y).2 + y.1) + nul M y.1 := by
    intro s hs
    have hsI := hsub s hs
    obtain ⟨q', v', h1, h2, h3, h4⟩ := exit_rest_orbit (E := E s) (G := G s) (b := s • a) hs₀ hst
      (hc s hs).1 (hcfree s hsI) (by linarith [(hEI s hsI).1])
      ((hGρ s hsI).trans (by nlinarith)) (hEG s) (hba s)
    refine ⟨q', v', h1, h2, h3, h4.trans ?_⟩
    have h5 := (hc s hs).2.1
    have h6 : (c s).1 = y.1 + s • p := congrArg Prod.fst h5
    have h7 : (twoPoint M t (c s)).2 = (twoPoint M t y).2 + s • -p := congrArg Prod.snd h5
    have h8 : (twoPoint M t (c s)).2 + (c s).1 = (twoPoint M t y).2 + y.1 := by
      rw [h6, h7]
      module
    rw [h8, h6]
    congr 1
    rw [map_sub, map_add, map_smul, hba, ha]
    abel
  choose! q v hq1 hq2 hq3 hq4 using horb
  set ξ : ℝ → M.LState := fun s =>
    ((M.internal p : Conf ι ν) + (G s • (M.internal (ζ s).2 : Conf ι ν) +
      G' s • (M.internal (c s).2 : Conf ι ν)),
      E s • M.internal (ζ s).2 + (-(G' s / t)) • M.internal (c s).2) with hξ
  have hXder : ∀ s ∈ Ico 0 ℓ, HasDerivWithinAt X (ξ s) (Icc 0 ℓ) s := by
    intro s hs
    have h1 : HasDerivWithinAt (fun r => M.internal (c r).2) (M.internal (ζ s).2) (Icc 0 ℓ) s :=
      (inL M).hasFDerivAt.comp_hasDerivWithinAt s (hζ2 s hs).snd
    have h2 : HasDerivWithinAt (fun r => (M.internal (c r).2 : Conf ι ν))
        (M.internal (ζ s).2 : Conf ι ν) (Icc 0 ℓ) s :=
      M.velSpace.subtypeL.hasFDerivAt.comp_hasDerivWithinAt s h1
    have h3 : HasDerivWithinAt (fun r : ℝ => r • a) ((1 : ℝ) • a) (Icc 0 ℓ) s :=
      (hasDerivWithinAt_id s _).smul_const a
    have h0 : HasDerivWithinAt (fun r => (c r).1) (ζ s).1 (Icc 0 ℓ) s := (hζ2 s hs).fst
    have h4 : HasDerivWithinAt (fun r => (c r).1 + G r • (M.internal (c r).2 : Conf ι ν) - r • a)
        ((ζ s).1 + (G s • (M.internal (ζ s).2 : Conf ι ν) +
          G' s • (M.internal (c s).2 : Conf ι ν)) - (1 : ℝ) • a) (Icc 0 ℓ) s :=
      (h0.fun_add ((hG'2 s hs).fun_smul h2)).fun_sub h3
    have h5 : HasDerivWithinAt (fun r => E r • M.internal (c r).2)
        (E s • M.internal (ζ s).2 + (-(G' s / t)) • M.internal (c s).2) (Icc 0 ℓ) s :=
      (hG'3 s hs).fun_smul h1
    refine (HasDerivWithinAt.prodMk h4 h5).congr_deriv ?_
    refine Prod.ext ?_ rfl
    simp only [hξ]
    rw [hζp s hs, internal_eq p, one_smul]
    abel
  have hfan : Fan M t ℓ (π + 8 * π * r⁻¹ + 16 * π + 1) X ξ q v := by
    refine ⟨ht0, hℓ0, hq1, hq2, hq3, fun s hs => ?_, hXder, fun s hs => ?_, fun s hs => ?_,
      fun s hs => ?_⟩
    · rw [hq4 s hs, hq4 0 ⟨le_rfl, hℓ0⟩]
    · exact M.velSpace.add_mem (M.internal p).2 (M.velSpace.add_mem
        (M.velSpace.smul_mem _ (M.internal _).2) (M.velSpace.smul_mem _ (M.internal _).2))
    · have hsI := hsub s hs
      have h1 := hbound t ht _ (hsub₁ _ (hcball s hsI)) (hc s hs).1 p hp _ (hζ1 s hs)
      have h2 : M.massNorm (G s • (M.internal (ζ s).2 : Conf ι ν)) ≤ 8 * π * r⁻¹ := by
        rw [rate_massNorm_smul]
        refine mul_le_mul ((hGρ s hsI).trans ?_) ((internal_norm_le _).trans h1)
          (rate_massNorm_nonneg _) (by positivity)
        exact mul_le_of_le_one_right (by positivity) hρ1
      have h3 : M.massNorm (G' s • (M.internal (c s).2 : Conf ι ν)) ≤ 8 * π * 2 := by
        rw [rate_massNorm_smul]
        exact mul_le_mul (hG'1 s hs) (hnI s hsI).2.le (rate_massNorm_nonneg _) (by positivity)
      have h4 := rate_massNorm_add_le (M := M) (M.internal p : Conf ι ν)
        (G s • (M.internal (ζ s).2 : Conf ι ν) + G' s • (M.internal (c s).2 : Conf ι ν))
      have h5 := rate_massNorm_add_le (M := M) (G s • (M.internal (ζ s).2 : Conf ι ν))
        (G' s • (M.internal (c s).2 : Conf ι ν))
      have h6 := internal_norm_le (M := M) p
      simp only [hξ]
      linarith
    · have h1 := hG'4 s hs
      rw [add_comm] at h1
      have h2 : ((X s).2 : Conf ι ν) = E s • (M.internal (c s).2 : Conf ι ν) := rfl
      rw [h2, mInner_smul_right]
      simp only [hξ]
      rw [h1, mul_zero]
  have hXball : ∀ s ∈ Icc 0 ℓ, X s ∈ Metric.ball (M.restState x₀) R := by
    intro s hs
    have h1 : X s = Φ (c s, G s, E s, s • a) := rfl
    rw [h1, Metric.mem_ball]
    apply hΦball
    have h2 : |G s| < ρ₃ := (hGρ s hs).trans_lt (by nlinarith)
    rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
    refine max_lt ((Metric.mem_ball.1 (hcball s hs)).trans_le hδ3) (max_lt ?_ (max_lt ?_ ?_))
    · simp only
      rw [Real.dist_eq, sub_zero]
      exact h2
    · simp only
      rw [Real.dist_eq]
      have h3 : G s = t * (1 - E s) := rfl
      have h4 : |E s - 1| ≤ |G s| := by
        rw [h3, abs_mul, abs_of_pos ht0, abs_sub_comm]
        exact le_mul_of_one_le_left (abs_nonneg _) ht
      exact h4.trans_lt h2
    · simp only
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hs.1]
      have h3 : s * ‖a‖ ≤ ρ * A₀ :=
        mul_le_mul (hs.2.trans hℓρ.le) haA (norm_nonneg _) hρ0.le
      nlinarith
  have hXc : ContinuousOn X (Icc 0 ℓ) := by
    have h1 : ContinuousOn (fun s => (c s, G s, E s, s • a)) (Icc 0 ℓ) :=
      hcc.prodMk (hGc.prodMk (hEc.prodMk (by fun_prop)))
    exact hΦc.comp_continuousOn h1
  have hXlim : Tendsto X (𝓝[<] ℓ) (𝓝 (X ℓ)) := by
    refine (hXc ℓ hℓℓ).mono_left (nhdsWithin_le_of_mem ?_)
    filter_upwards [Ioo_mem_nhdsLT hℓ0] with s hs using ⟨hs.1.le, hs.2.le⟩
  refine ⟨ℓ, hℓ, X, ξ, q, v, hfan, ?_, hXball, hXlim, ?_⟩
  · simp only [hX]
    rw [hG0, hE0, hc0]
    simp [restState]
  · rintro ⟨q', v', hthr⟩
    have hGs : |G ℓ| ≤ s₀ / 32 := (hGρ ℓ hℓℓ).trans (by nlinarith)
    have hstart : M.UStrict (X ℓ).1 := by
      have hN : NoncNull M ((-(G ℓ)) • nul M (c ℓ).2 + (-ℓ) • a) :=
        noncNull_add (noncNull_smul _ (nul_null _)) (noncNull_smul _ (nul_null _))
      have h1 : (X ℓ).1 = (c ℓ).1 + G ℓ • (c ℓ).2 + ((-(G ℓ)) • nul M (c ℓ).2 + (-ℓ) • a) := by
        simp only [hX]
        rw [internal_eq]
        module
      rw [h1]
      exact (nonc_ustrict_add _ hN).2 (hcfree ℓ hℓℓ _ (abs_le.1 (hGs.trans (by linarith))))
    have h1 := hfan.limit hXlim hstart ht0 le_rfl hthr (u := t) ⟨ht0.le, le_rfl⟩ (y := q 0 t)
      (b := 0) fun s hs => by rw [hfan.fix s hs, sub_self, rate_massNorm_zero]
    have h2 : q' t = q 0 t := by
      have h3 := hCn (q' t - q 0 t)
      have h4 : ‖q' t - q 0 t‖ ≤ 0 := h3.trans (mul_nonpos_of_nonneg_of_nonpos hC.le h1)
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h4)
    exact hcℓ (exit_rest_back hs₀ hst (hcfree ℓ hℓℓ) (hEI ℓ hℓℓ).1 (hEI ℓ hℓℓ).2 hGs (hEG ℓ)
      (noncNull_smul ℓ (nul_null p)) hthr (by rw [h2]; exact hfan.final 0 ⟨le_rfl, hℓ0⟩))

end Tools

/-! ### The estimate near the singularity -/

section Main

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {ν : ℕ} {M : Model ι ν}

set_option maxHeartbeats 1000000 in
/-- When the lift of a segment of the length `ε`, in any direction, from a state near a state with a
sufficient window ends too early, for any horizon, then the orbit comes near a singularity. The
constants do not depend on the direction and on the horizon. -/
theorem exit_near_singular_uniform (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) {N₀ : ℕ} {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀) {x₀ : Conf ι ν × Conf ι ν}
    (hx : M.UStrict x₀.1) (hE : M.speed x₀ = 1) (hw : M.HasWindow x₀) :
    ∃ U : Set M.UPhase, IsOpen U ∧ M.toPhase (M.restState x₀) ∈ U ∧ ∃ θ ∈ Ioo (0 : ℝ) 1,
      ∃ h > (0 : ℝ), ∃ C > (0 : ℝ), ∃ N : ℕ, ∃ ℓ₀ > (0 : ℝ), ∃ ℓ₁ : ℝ, ∃ ρ > (0 : ℝ),
        ∀ t ≥ (1 : ℝ), ∀ y ∈ Metric.ball x₀ ρ, y ∈ M.regularTo t → ∀ p : Conf ι ν, ‖p‖ ≤ 1 →
          ∀ ε ∈ Ioo 0 ρ, (¬ ∃ z, LiftsTo (twoPoint M t) (M.regularTo t) (p, -p) y z ε) →
            NearSingular U h θ C N ℓ₀ ℓ₁ ε y := by
  obtain ⟨κ, θ₀, hθ₀, L, hL, s₀, ⟨hs₀, hs₀1⟩, R, hR, hgood⟩ := exit_good_ball hx hE hw
  obtain ⟨Cn, hCn0, hCn⟩ := coma_norm_le M
  obtain ⟨Δ, hΔ, ε₁, hε₁, N, ℓ₀, hℓ₀, ℓ₁, C₁, hC₁, hcommon⟩ :=
    common_free_interval (M := M) hε₀ hcoll hs₀ one_pos
  set h : ℝ := Δ / 4 with hh
  have hh0 : 0 < h := by positivity
  -- the number of steps that contain a window
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (L / (h / 2))
  have hm₀0 : m₀ ≠ 0 := by
    rintro rfl
    have : 0 < L / (h / 2) := by positivity
    rw [Nat.cast_zero] at hm₀
    linarith
  have hm₀L : L ≤ m₀ * (h / 2) := by
    rw [div_lt_iff₀ (by positivity)] at hm₀
    exact hm₀.le
  set θ : ℝ := θ₀ ^ ((m₀ : ℝ)⁻¹) with hθdef
  have hθpow : θ ^ m₀ = θ₀ := Real.rpow_inv_natCast_pow hθ₀.1.le hm₀0
  have hθ : θ ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hθ₀.1 _, Real.rpow_lt_one hθ₀.1.le hθ₀.2 (by positivity)⟩
  set U : Set M.UPhase := {z | ∃ q : Conf ι ν, M.uproj q = z.1 ∧ ((q, z.2) : M.LState) ∈
    Metric.ball (M.restState x₀) (R / 4)} with hU
  have hx₀U : M.toPhase (M.restState x₀) ∈ U := by
    refine ⟨x₀.1, rfl, ?_⟩
    have h1 : M.toUnitSpeed (M.internal x₀.2) = M.internal x₀.2 := by
      unfold toUnitSpeed
      rw [← speed_eq, hE, inv_one, one_smul]
    change ((x₀.1, M.toUnitSpeed (M.internal x₀.2)) : M.LState) ∈ _
    rw [h1]
    exact Metric.mem_ball_self (by positivity)
  obtain ⟨m, hm, hfan⟩ := exun_exists_fan hx hE
  obtain ⟨ρ₁, hρ₁, hfan⟩ := hfan (R / 2) (by positivity)
  have hspeedc : Continuous fun y : Conf ι ν × Conf ι ν => M.speed y :=
    rate_continuous_massNorm.comp (continuous_subtypeVal.comp ((inL M).continuous.comp
      continuous_snd))
  obtain ⟨ρ₂, hρ₂, hspeed⟩ := Metric.continuousAt_iff.1 (hspeedc.continuousAt (x := x₀))
    (min (R / (4 * Cn)) (1 / 2)) (by positivity)
  set W : ℝ := Cn * m * (1 + 2 / min s₀ L) with hW
  have hs₁0 : 0 < min s₀ L := lt_min hs₀ hL
  have hW0 : 0 < W := by positivity
  set ρ : ℝ := min (min ρ₁ ρ₂) (R / 4 / W) with hρ
  have hρ0 : 0 < ρ := by positivity
  refine ⟨U, exit_isOpen_nbhd _ _, hx₀U, θ, hθ, h, hh0,
    Cn * (1 + 8 / Δ) * ((θ₀ * θ)⁻¹ * m), by have := hθ.1; have := hθ₀.1; positivity, N, ℓ₀, hℓ₀,
    ℓ₁, ρ, hρ0, fun t ht y hy hyt p hp ε hε hno => ?_⟩
  have ht0 : 0 < t := one_pos.trans_le ht
  have hρ1 : ρ ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ ρ₂ := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨ℓ, hℓ, X, ξ, q, v, hF, hX0, hXball, hXlim, hno'⟩ := hfan t ht y
    (Metric.ball_subset_ball hρ1 hy) hyt p hp ε ⟨hε.1, hε.2.trans_le hρ1⟩ hno
  have hℓ0 := hF.len
  have h0ℓ : (0 : ℝ) ∈ Ico 0 ℓ := ⟨le_rfl, hℓ0⟩
  have hℓℓ : ℓ ∈ Icc 0 ℓ := ⟨hℓ0.le, le_rfl⟩
  have hXR : ∀ s ∈ Icc 0 ℓ, X s ∈ Metric.ball (M.restState x₀) R := fun s hs =>
    Metric.ball_subset_ball (by linarith) (hXball s hs)
  -- the speed of `y`
  set σ : ℝ := M.speed y with hσ
  have hσ1 : |σ - 1| < min (R / (4 * Cn)) (1 / 2) := by
    have := hspeed (Metric.mem_ball.1 (Metric.ball_subset_ball hρ2 hy))
    rwa [hE, Real.dist_eq] at this
  have hσ2 := abs_lt.1 (hσ1.trans_le (min_le_right _ _))
  have hσ0 : 0 < σ := by linarith [hσ2.1]
  set h' : ℝ := h / σ with hh'
  have hh'0 : 0 < h' := by positivity
  have hh'1 : h' ≤ Δ / 2 := by
    rw [hh', div_le_iff₀ hσ0]
    nlinarith [hσ2.1]
  have hh'2 : h / 2 ≤ h' := by
    rw [hh', div_le_div_iff₀ two_pos hσ0]
    nlinarith [hσ2.2]
  have hm₀' : L ≤ m₀ * h' := hm₀L.trans (by gcongr)
  have hstep : ∀ i : ℕ, (i : ℝ) * h = (i * h') * σ := fun i => by
    rw [hh']
    field_simp
  -- the first singular time of the limit state
  have hℓfree := (hgood _ (hXR ℓ hℓℓ)).2.1
  obtain ⟨t₀, ht₀, ⟨qp, vp, hpthr⟩, hpno⟩ := coma_first hs₀ (hs₀1.trans ht) hℓfree hno'
  have hℓstrict : M.UStrict (X ℓ).1 := by simpa using hℓfree 0 ⟨le_rfl, hs₀.le⟩
  have horb0 := hF.orb 0 h0ℓ
  -- the bound along the orbit of the limit state
  have hlim : ∀ u ∈ Ico 0 t₀, ∀ b : ℝ, (∀ s ∈ Ico 0 ℓ, M.massNorm (q s u - q 0 u) ≤ b) →
      M.massNorm (qp u - q 0 u) ≤ b := by
    intro u hu b hb
    have h1 : 0 < (u + t₀) / 2 := by linarith [hu.1, hs₀.trans ht₀.1]
    have h2 : (u + t₀) / 2 < t₀ := by linarith [hu.2]
    exact hF.limit hXlim hℓstrict h1 (h2.le.trans ht₀.2)
      (coma_through_mono hpthr fun r hr => ⟨hr.1, hr.2.trans_lt h2⟩) ⟨hu.1, by linarith [hu.2]⟩ hb
  have hcoarse : ∀ s ∈ Ico 0 ℓ, ∀ u ∈ Icc 0 t, M.massNorm (q s u - q 0 u) ≤ m * ε :=
    fun s hs u hu => (hF.near_zero hs u hu).trans (by
      have := hs.2.le.trans hℓ.2
      gcongr)
  -- a common free interval
  have hstates : ∀ z ∈ ({X ℓ, X 0, X 0} : Set M.LState), 1 / 2 ≤ M.massNorm z.2.1 ∧
      M.massNorm z.2.1 ≤ 2 * 1 ∧ ∀ u ∈ Icc 0 s₀, M.UStrict (z.1 + u • z.2.1) := by
    have key : ∀ s ∈ Icc 0 ℓ, 1 / 2 ≤ M.massNorm (X s).2.1 ∧ M.massNorm (X s).2.1 ≤ 2 * 1 ∧
        ∀ u ∈ Icc 0 s₀, M.UStrict ((X s).1 + u • (X s).2.1) := fun s hs => by
      obtain ⟨h1, h2, -⟩ := hgood _ (hXR s hs)
      exact ⟨h1.1.le, by linarith [h1.2], h2⟩
    rintro z (rfl | rfl | rfl)
    · exact key ℓ hℓℓ
    · exact key 0 ⟨le_rfl, hℓ0.le⟩
    · exact key 0 ⟨le_rfl, hℓ0.le⟩
  have hthr0 : M.Through (Icc 0 (t₀ - ε₁)) (q 0) (v 0) (X 0) :=
    coma_through_mono horb0 (Icc_subset_Icc_right (by linarith [hε₁.1, ht₀.2]))
  obtain ⟨a, ha0, haΔ, hfree⟩ := hcommon (X ℓ) (X 0) (X 0) qp vp (q 0) (v 0) (q 0) (v 0) t₀ (m * ε)
    hstates ht₀.1 hpthr hpno hthr0 hthr0 fun u hu => by
      have hu1 : u < t₀ := by linarith [hu.2, hε₁.1]
      refine ⟨hlim u ⟨hu.1, hu1⟩ _ fun s hs => hcoarse s hs u ⟨hu.1, hu1.le.trans ht₀.2⟩, ?_⟩
      rw [sub_self, rate_massNorm_zero]
      have := hε.1
      positivity
  have haΔ' : a + Δ < t₀ := by linarith [hε₁.1]
  have hat : a < t := by linarith [ht₀.2]
  -- the step in the free interval
  set j : ℕ := ⌊a / h'⌋₊ with hj
  have hj1 : (j : ℝ) * h' ≤ a := by
    rw [← le_div_iff₀ hh'0]
    exact Nat.floor_le (by positivity)
  have hj2 : a < ((j + 1 : ℕ) : ℝ) * h' := by
    rw [← div_lt_iff₀ hh'0]
    push_cast
    exact Nat.lt_floor_add_one _
  set τ : ℝ := ((j + 1 : ℕ) : ℝ) * h' with hτ
  have hτa : τ ≤ a + Δ / 2 := by
    rw [hτ]
    push_cast
    linarith
  have hτ0 : 0 < τ := ha0.trans_lt hj2
  have hτI : τ ∈ Icc a (a + Δ) := ⟨hj2.le, by linarith⟩
  have hτt : τ < t := by linarith [ht₀.2]
  obtain ⟨⟨hVp, hsing⟩, -, -, hstr⟩ := hfree τ hτI
  have hy0 : M.UStrict y.1 := hyt.1
  have hthr : M.Through (Icc 0 t) (q 0) (v 0) (M.restState y) := hX0 ▸ horb0
  have hv00 : v 0 0 ∈ M.velSpace := by rw [horb0.2.2]; exact (X 0).2.2
  have hσv : M.massNorm (v 0 0) = σ := by
    rw [hthr.2.2]
    rfl
  set D : Conf ι ν := nul M y.2 with hD
  have hreg0 := (regularOn_iff _ _ _).1 horb0.1
  -- the visits
  set S : Set ℕ := {i | ∃ y', M.AfterPath (i * h) y y' ∧ M.toPhase (M.restState y') ∈ U} with hS
  have hcntS : ∀ k, M.pathVisits U h k y = cnt S k := fun k => rfl
  have hvisit : ∀ i ∈ S, 1 ≤ i → i * h' < t → ∀ s ∈ Ico 0 ℓ, M.UStrict (q s (i * h')) ∧
      (i * h' + L ≤ t → M.WindowBound κ θ₀ L (q s) (v s) (i * h')) := by
    rintro i ⟨y', hy', hyU⟩ hi hit s hs
    have hi0 : (0 : ℝ) < i := by exact_mod_cast hi
    set u : ℝ := i * h' with hu
    have hu0 : 0 < u := by positivity
    rw [hstep i] at hy'
    have hy'2 := exit_afterPath_eq hthr hy0 hσ0 hit.le hy'
    have hstrict : M.UStrict (q 0 u) := by
      obtain ⟨s', l', hF', -, hE'⟩ := hy'
      have h1 := hF'.stab_strict_end
      rw [hE', hy'2] at h1
      exact (nonc_ustrict_add _ (noncNull_smul u (nul_null y.2))).1 h1
    obtain ⟨hV, hVn⟩ := comi_speed hu0 (fun r hr => hreg0 r ⟨hr.1, hr.2.trans hit.le⟩) hv00
      (comi_not_hit_of_strict hstrict)
    rw [hσv] at hVn
    have hint : M.internal y'.2 = ⟨v 0 u, hV⟩ := Subtype.ext (by
      rw [internal_eq, hy'2]
      simp only
      rw [map_add, nul_of_mem hV, nul_nul]
      abel)
    obtain ⟨g₀, hg₀, hgball⟩ := hyU
    have hg₀' : M.uproj g₀ = M.uproj (q 0 u) := by
      refine hg₀.trans ?_
      change M.uproj y'.1 = _
      rw [hy'2]
      simp only
      rw [← map_smul]
      exact Comp.comp_uproj_add (nul_mem_utranslations _)
    have hg : g₀ - q 0 u ∈ M.utranslations := by
      have := QuotientAddGroup.eq.1 hg₀'.symm
      rwa [neg_add_eq_sub] at this
    have hunit : (M.toPhase (M.restState y')).2 = σ⁻¹ • (⟨v 0 u, hV⟩ : M.velSpace) := by
      change M.toUnitSpeed (M.internal y'.2) = _
      rw [hint]
      unfold toUnitSpeed
      simp only
      rw [hVn]
    rw [hunit] at hgball
    refine exit_near_visit (x₀ := M.restState x₀) (R := R) (s₀ := s₀) (C := Cn) (η := m * ε)
      (g := g₀ - q 0 u) hs₀ hL hCn0 hCn (fun x hx' => (hgood x hx').2.1)
      (fun x hx' => (hgood x hx').2.2) horb0.1 (hF.orb s hs).1
      (by rw [(hF.orb s hs).2.2]; exact (X s).2.2) (hcoarse s hs) hg hu0 hit.le hV ?_ ?_
    · rw [add_sub_cancel]
      have h1 : dist ((g₀, ⟨v 0 u, hV⟩) : M.LState) (g₀, σ⁻¹ • (⟨v 0 u, hV⟩ : M.velSpace)) <
          R / 4 := by
        rw [Prod.dist_eq]
        refine max_lt (by simp only [dist_self]; positivity) ?_
        simp only
        rw [Subtype.dist_eq, dist_eq_norm, Submodule.coe_smul]
        simp only
        have h2 : v 0 u - σ⁻¹ • v 0 u = (1 - σ⁻¹) • v 0 u := by module
        have h3 : |1 - σ⁻¹| * σ = |σ - 1| := by
          rw [← abs_of_pos hσ0, ← abs_mul, abs_of_pos hσ0]
          congr 1
          field_simp
        rw [h2, norm_smul, Real.norm_eq_abs]
        have h4 := hCn (v 0 u)
        rw [hVn] at h4
        have h5 := hσ1.trans_le (min_le_left _ _)
        rw [lt_div_iff₀ (by positivity)] at h5
        calc |1 - σ⁻¹| * ‖v 0 u‖ ≤ |1 - σ⁻¹| * (Cn * σ) := by gcongr
          _ = Cn * |σ - 1| := by rw [← h3]; ring
          _ < R / 4 := by linarith
      have h2 := Metric.mem_ball.1 hgball
      rw [Metric.mem_ball]
      linarith [dist_triangle ((g₀, ⟨v 0 u, hV⟩) : M.LState)
        (g₀, σ⁻¹ • (⟨v 0 u, hV⟩ : M.velSpace)) (M.restState x₀)]
    · have h1 : ε < R / 4 / W := hε.2.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ hW0] at h1
      have h2 : Cn * (m * ε) * (1 + 2 / min s₀ L) = ε * W := by rw [hW]; ring
      rw [h2]
      linarith
  have hfine := fun s hs => hF.fine (κ := κ) (θ := θ) (L := L) (m₀ := m₀) (S := S) hθ hL hh'0 hm₀'
    (fun i hi hi1 hit s hs => (hvisit i hi hi1 hit s hs).1)
    (fun i hi hi1 hit s hs => by
      rw [hθpow]
      exact (hvisit i hi hi1 (by linarith) s hs).2 hit.le) j hj1 hat (s := s) hs
  rw [hθpow] at hfine
  have hθ00 := hθ₀.1
  have hθ0 := hθ.1
  set B : ℝ := θ₀⁻¹ * θ ^ cnt S j * m * ε with hB
  have hB0 : 0 ≤ B := by have := hε.1; positivity
  have hnear : ∀ u ∈ Icc a (a + Δ), M.massNorm (qp u - q 0 u) ≤ B := fun u hu =>
    hlim u ⟨ha0.trans hu.1, hu.2.trans_lt haΔ'⟩ _ fun s hs =>
      (hfine s hs u ⟨hu.1, by linarith [hu.2, ht₀.2]⟩).trans (by
        have := hℓ.2
        rw [hB]
        gcongr)
  -- the velocities in the free interval
  have hregp := (regularOn_iff _ _ _).1 hpthr.1
  have hflp := comi_flight (q := qp) (v := vp) (a := τ) (d := a + Δ)
    (fun u hu => hregp u ⟨by linarith [hu.1], by linarith [hu.2]⟩) fun u hu => by
      obtain ⟨⟨_, h1⟩, -⟩ := hfree u ⟨by linarith [hu.1], hu.2.le⟩
      exact comi_not_hit_of_strict h1.1.1
  have hfl0 := comi_flight (q := q 0) (v := v 0) (a := τ) (d := a + Δ)
    (fun u hu => hreg0 u ⟨by linarith [hu.1], by linarith [hu.2, ht₀.2]⟩) fun u hu =>
      comi_not_hit_of_strict (hfree u ⟨by linarith [hu.1], hu.2.le⟩).2.2.2
  have hvel := comi_near_velocity (Δ := Δ / 4) (by positivity) (by linarith) hflp hfl0
    (fun u hu => hnear u ⟨by linarith [hu.1], by linarith [hu.2]⟩) τ ⟨le_rfl, by linarith⟩
  -- the final states
  have hkσ : ((j + 1 : ℕ) : ℝ) * h = τ * σ := hstep (j + 1)
  refine ⟨j + 1, by omega, (q 0 τ + τ • D, v 0 τ + D), ?_, (qp τ + τ • D, vp τ + D), ?_, ?_⟩
  · rw [hkσ]
    exact exit_afterPath hthr hy0 hτ0 hτt.le hstr
  · have h1 := Retu.retu_singularSoon_move hsing (nul_mem_utranslations (τ • y.2)) one_pos
    have h2 : M.internal (vp τ + D) = ⟨vp τ, hVp⟩ := Subtype.ext (by
      rw [internal_eq, map_add, nul_of_mem hVp, hD, nul_nul]
      abel)
    rw [one_smul, map_smul] at h1
    change ((qp τ + τ • D, M.internal (vp τ + D)) : M.LState) ∈ _
    rw [h2]
    exact h1
  · have h1 : θ ^ cnt S j ≤ θ⁻¹ * θ ^ cnt S (j + 1) := by
      rw [inv_mul_eq_div, le_div_iff₀ hθ0, ← pow_succ]
      exact pow_le_pow_of_le_one hθ0.le hθ.2.le (cnt_add_le S j 1)
    have h2 : B ≤ (θ₀ * θ)⁻¹ * m * ε * θ ^ cnt S (j + 1) := by
      have := hε.1
      calc B ≤ θ₀⁻¹ * (θ⁻¹ * θ ^ cnt S (j + 1)) * m * ε := by rw [hB]; gcongr
        _ = _ := by rw [mul_inv]; ring
    have h3 : dist ((q 0 τ + τ • D, v 0 τ + D) : Conf ι ν × Conf ι ν) (qp τ + τ • D, vp τ + D) ≤
        Cn * (1 + 8 / Δ) * B := by
      have h4 : 0 ≤ Cn * (8 / Δ) * B := by positivity
      have h5 : 0 ≤ Cn * B := by positivity
      have h6 : Cn * (1 + 8 / Δ) * B = Cn * B + Cn * (8 / Δ) * B := by ring
      rw [dist_comm, Prod.dist_eq, h6]
      refine max_le ?_ ?_
      · simp only
        rw [dist_add_right, dist_eq_norm]
        have := (hCn (qp τ - q 0 τ)).trans (mul_le_mul_of_nonneg_left (hnear τ hτI) hCn0.le)
        linarith
      · simp only
        rw [dist_add_right, dist_eq_norm]
        have := (hCn (vp τ - v 0 τ)).trans (mul_le_mul_of_nonneg_left hvel hCn0.le)
        have h7 : Cn * (2 / (Δ / 4) * B) = Cn * (8 / Δ) * B := by
          field_simp
          ring
        linarith
    rw [hcntS]
    refine h3.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_))
    ring

end Main

end Exun

alias exit_near_singular_uniform := Exun.exit_near_singular_uniform

end Model

end HardBallsBox
