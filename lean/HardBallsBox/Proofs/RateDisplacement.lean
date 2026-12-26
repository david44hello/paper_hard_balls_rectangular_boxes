-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.WallBase

/-!
# The rate of descent along flat vectors and the displacement of companions

Near a state with `-Q(n)/‖w‖ > r` the flat vectors `(p, -B p)`, with `p` the unit vector in the
direction of `w`, show that the function decreases at the rate `r`: the slope `B` is nonnegative and
is bounded by the reciprocal of the first flight time, and the spatial part of a flat vector does not
become longer before the horizon.

The positions of nearby orbits are compared locally in time, and compactness of the time interval
gives the uniform statement. Near a free time the difference of two orbits is an affine function of
the time. Near a hit it is affine before the first and after the second of the two hits, and between
them it is an affine interpolation. The state at a free time is a differentiable function of the
initial state, hence the differences, divided by the scale, converge to the tangent vectors.
-/

public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

namespace Rate

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### The norm of the mass metric -/

theorem rate_mInner_eq (x y : Conf ι ν) :
    M.massInner x y = inner ℝ (M.massIso x) (M.massIso y) := by
  have h : ∀ (z : Conf ι ν) (i : ι), M.massIso z i = √(M.mass i) • z i := fun _ _ => rfl
  rw [PiLp.inner_apply]
  unfold massInner
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h, h, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    Real.mul_self_sqrt (M.mass_pos i).le]

theorem rate_massNorm_eq (x : Conf ι ν) : M.massNorm x = ‖M.massIso x‖ := by
  unfold massNorm
  rw [rate_mInner_eq, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem rate_massNorm_nonneg (x : Conf ι ν) : 0 ≤ M.massNorm x := Real.sqrt_nonneg _

theorem rate_massNorm_sq (x : Conf ι ν) : M.massNorm x ^ 2 = M.massInner x x :=
  Real.sq_sqrt (mInner_self_nonneg x)

theorem rate_massNorm_smul (a : ℝ) (x : Conf ι ν) : M.massNorm (a • x) = |a| * M.massNorm x := by
  rw [rate_massNorm_eq, rate_massNorm_eq, map_smul, norm_smul, Real.norm_eq_abs]

theorem rate_massNorm_add_le (x y : Conf ι ν) :
    M.massNorm (x + y) ≤ M.massNorm x + M.massNorm y := by
  rw [rate_massNorm_eq, rate_massNorm_eq, rate_massNorm_eq, map_add]
  exact norm_add_le _ _

theorem rate_massNorm_zero : M.massNorm (0 : Conf ι ν) = 0 := by
  rw [rate_massNorm_eq, map_zero, norm_zero]

theorem rate_mInner_le (x y : Conf ι ν) : M.massInner x y ≤ M.massNorm x * M.massNorm y := by
  rw [rate_mInner_eq, rate_massNorm_eq, rate_massNorm_eq]
  exact real_inner_le_norm _ _

theorem rate_continuous_massNorm : Continuous fun x : Conf ι ν => M.massNorm x := by
  simp only [rate_massNorm_eq]
  exact (M.massIso.continuous).norm

theorem rate_massNorm_out (c : M.Contact) (q x : Conf ι ν) (h : ‖c.rel q‖ = 2 * M.radius) :
    M.massNorm (c.out q x) = M.massNorm x := by
  unfold massNorm
  rw [mInner_out c q x x h]

/-! ### Short free flights -/

/-- States near an interior state fly freely for a fixed time. -/
theorem rate_free_start {q₀ V₀ : Conf ι ν} (h : M.UStrict q₀) :
    ∃ s₀ > (0 : ℝ), (∀ u ∈ Icc 0 s₀, M.UStrict (q₀ + u • V₀)) ∧
      ∀ᶠ x : Conf ι ν × Conf ι ν in 𝓝 (q₀, V₀), ∀ u ∈ Icc 0 s₀, M.UStrict (x.1 + u • x.2) := by
  have hcont : Continuous fun u : ℝ => q₀ + u • V₀ := by fun_prop
  have h1 : ∀ᶠ u : ℝ in 𝓝 0, q₀ + u • V₀ ∈ {q : Conf ι ν | ∀ c : M.Contact,
      c ∉ (∅ : Set M.Contact) → 2 * M.radius < ‖c.rel q‖} :=
    hcont.continuousAt.eventually ((isOpen_avoid ∅).mem_nhds fun c _ => by
      simpa using h c)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have h3 : ∀ u ∈ Icc 0 (δ / 2), M.UStrict (q₀ + u • V₀) := fun u hu c =>
    h2 (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]; linarith [hu.2]) c (notMem_empty c)
  refine ⟨δ / 2, by positivity, h3, ?_⟩
  have h4 := eventually_flight (M := M) ∅ (q₀ := q₀) (V₀ := V₀) (half_pos hδ)
    fun u hu c _ => h3 u hu c
  have h5 : Continuous fun x : Conf ι ν × Conf ι ν => (x, δ / 2) := by fun_prop
  filter_upwards [h5.continuousAt.eventually h4] with x hx u hu c
  exact hx u hu c (notMem_empty c)

/-- After a regular time there is a free flight without contacts. -/
theorem rate_strict_after {q v : ℝ → Conf ι ν} {t : ℝ} (h : M.RegularAt q v t) :
    ∃ δ > (0 : ℝ), ∀ u ∈ Ioo 0 δ, M.UStrict (q t + u • v t) := by
  obtain ⟨vm, ε, hε, -, -, ⟨-, hs⟩ | ⟨c, hc, hi, hv⟩⟩ := h
  · obtain ⟨δ, hδ, h1, -⟩ := rate_free_start (V₀ := v t) hs
    exact ⟨δ, hδ, fun u hu => h1 u ⟨hu.1.le, hu.2.le⟩⟩
  · have hcont : Continuous fun u : ℝ => q t + u • v t := by fun_prop
    have h1 : ∀ᶠ u : ℝ in 𝓝 0, q t + u • v t ∈ {q : Conf ι ν | ∀ c' : M.Contact,
        c' ∉ ({c} : Set M.Contact) → 2 * M.radius < ‖c'.rel q‖} :=
      hcont.continuousAt.eventually ((isOpen_avoid {c}).mem_nhds fun c' hc' => by
        simpa using hc.2 c' hc')
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨δ, hδ, fun u hu c' => ?_⟩
    by_cases hcc : c' = c
    · subst hcc
      rw [c'.rel_add_smul]
      have hr := M.radius_pos
      refine lt_norm_of_outgoing (by positivity) hc.1 ?_ hu.1
      rw [hv, c'.inner_rel_out _ _ hc.1]
      linarith
    · exact h2 (by rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]; exact hu.2) c' hcc

/-- A regular trajectory can be continued freely for a short time. -/
theorem rate_extend {q v : ℝ → Conf ι ν} {t₁ : ℝ} (ht : 0 ≤ t₁)
    (h : M.IsURegularTrajectoryOn (Icc 0 t₁) q v) :
    ∃ t₂ > t₁, M.IsURegularTrajectoryOn (Icc 0 t₂) q v ∧ M.UStrict (q t₂) := by
  rw [regularOn_iff] at h
  obtain ⟨δ, hδ, hs⟩ := rate_strict_after (h t₁ ⟨ht, le_rfl⟩)
  obtain ⟨vm, ε, hε, -, hr, -⟩ := h t₁ ⟨ht, le_rfl⟩
  have hm : 0 < min ε δ := lt_min hε hδ
  have hsτ : ∀ τ ∈ Ioo t₁ (t₁ + min ε δ), M.UStrict (q τ) := by
    intro τ hτ
    rw [(hr τ ⟨hτ.1.le, hτ.2.trans_le (by linarith [min_le_left ε δ])⟩).2]
    exact hs _ ⟨sub_pos.2 hτ.1, by linarith [hτ.2, min_le_right ε δ]⟩
  refine ⟨t₁ + min ε δ / 2, by linarith, (regularOn_iff _ _ _).2 fun τ hτ => ?_,
    hsτ _ ⟨by linarith, by linarith⟩⟩
  rcases le_or_gt τ t₁ with h1 | h1
  · exact h τ ⟨hτ.1, h1⟩
  have h2 : τ < t₁ + ε := by linarith [hτ.2, min_le_left ε δ]
  obtain ⟨h3, h4⟩ := hr τ ⟨h1.le, h2⟩
  refine ⟨v t₁, min (τ - t₁) (t₁ + ε - τ), lt_min (by linarith) (by linarith), fun u hu => ?_,
    fun u hu => ?_, Or.inl ⟨h3, hsτ τ ⟨h1, by linarith [hτ.2]⟩⟩⟩
  · obtain ⟨h5, h6⟩ := hr u ⟨by linarith [hu.1, min_le_left (τ - t₁) (t₁ + ε - τ)],
      by linarith [hu.2]⟩
    exact ⟨h5, by rw [h6, h4]; module⟩
  · obtain ⟨h5, h6⟩ := hr u ⟨by linarith [hu.1], by
      linarith [hu.2, min_le_right (τ - t₁) (t₁ + ε - τ)]⟩
    exact ⟨by rw [h5, h3], by rw [h6, h4, h3]; module⟩

/-! ### The rate along flat vectors -/

/-- The flat vector over a position variation: its slope is nonnegative, and it is bounded by the
reciprocal of a lower bound of the first flight time before a hit. -/
theorem rate_flat {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows q V s l)
    {s₀ : ℝ} (hs₀ : 0 < s₀) (hs : ∀ a l', l = a :: l' → s₀ ≤ s) {p : Conf ι ν}
    (hp : p ∈ M.velSpace) :
    ∃ u ∈ M.velSpace, (tangentMap q V s l (p, -u)).2 = 0 ∧ 0 ≤ M.massInner p u ∧
      s₀ * M.massNorm u ≤ M.massNorm p := by
  cases l with
  | nil =>
    refine ⟨0, M.velSpace.zero_mem, ?_, by simp, ?_⟩
    · rw [tangentMap_nil, freeMap_apply, neg_zero]
    · rw [rate_massNorm_zero, mul_zero]; exact rate_massNorm_nonneg p
  | cons a l =>
    obtain ⟨B, h1, -, -, h2⟩ := exists_flatSlope hF
    have h3 := hs a l rfl
    have h4 := h2 p hp
    have h5 := mInner_self_nonneg (M := M) (B p)
    have h6 : s₀ * M.massInner (B p) (B p) ≤ M.massInner p (B p) :=
      (mul_le_mul_of_nonneg_right h3 h5).trans h4
    refine ⟨B p, (h1 p hp).1, (h1 p hp).2, (mul_nonneg hs₀.le h5).trans h6, ?_⟩
    rcases (rate_massNorm_nonneg (M := M) (B p)).eq_or_lt with h7 | h7
    · rw [← h7, mul_zero]; exact rate_massNorm_nonneg p
    · have h8 := h6.trans (rate_mInner_le p (B p))
      rw [← rate_massNorm_sq] at h8
      refine le_of_mul_le_mul_right ?_ h7
      calc _ = s₀ * M.massNorm (B p) ^ 2 := by ring
        _ ≤ _ := h8

/-- The spatial part of a flat vector is at all times before the horizon not longer than at the
start. -/
theorem rate_flat_before {q v : ℝ → Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)}
    (hF : Follows (q 0) (v 0) s l) {p u : Conf ι ν}
    (hflat : (tangentMap (q 0) (v 0) s l (p, u)).2 = 0) {t : ℝ} (ht : t < totalTime s l)
    {A : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)} (hA : M.IsTangent q v t A) :
    M.massNorm (A (p, u)).1 ≤ M.massNorm p := by
  obtain ⟨s', l', hF', rfl, rfl⟩ := hA
  obtain ⟨r, k, hk, hcomp⟩ := exists_rest l' _ _ _ _ _ hF' hF ht
  rw [hcomp] at hflat
  have h1 := tangentMap_monotone k _ _ _ hk (tangentMap (q 0) (v 0) s' l' (p, u))
  rw [hflat, mInner_zero_right] at h1
  have h2 := mul_nonneg hk.pos.le
    (mInner_self_nonneg (M := M) (tangentMap (q 0) (v 0) s' l' (p, u)).2)
  exact Real.sqrt_le_sqrt (norm_fst_le l' _ _ _ hF' p u (by linarith))

/-- Near a state with `-Q(n)/‖w‖ > r` the function decreases at the rate `r` along flat vectors, for
every horizon. -/
theorem eventually_hasRate {φ : M.LState → ℝ} {x₁ : M.LState} (hx : x₁ ∈ M.interiorStates)
    (hφ : ContDiffAt ℝ 1 φ x₁) {z w : Conf ι ν} (hz : z ∈ M.velSpace) (hw : w ∈ M.velSpace)
    (hw0 : w ≠ 0)
    (hd : ∀ ξ : M.LState, fderiv ℝ φ x₁ ξ = M.massInner z ξ.1 + M.massInner w ξ.2.1) {r : ℝ}
    (hr : 0 < r) (hrate : r * M.massNorm w < -M.massInner z w) :
    ∀ᶠ x in 𝓝 x₁, HasRate φ r x := by
  -- the unit vector in the direction of `w`
  have hwn : 0 < M.massNorm w := Real.sqrt_pos.2 (mInner_self_pos hw0)
  set p : Conf ι ν := (M.massNorm w)⁻¹ • w with hp
  have hpZ : p ∈ M.velSpace := M.velSpace.smul_mem _ hw
  have hp1 : M.massNorm p = 1 := by
    rw [hp, rate_massNorm_smul, abs_of_pos (inv_pos.2 hwn), inv_mul_cancel₀ hwn.ne']
  have hwp : w = M.massNorm w • p := by rw [hp, smul_smul, mul_inv_cancel₀ hwn.ne', one_smul]
  have hgap : 0 < -M.massInner z p - r := by
    have h1 : M.massInner z p * M.massNorm w = M.massInner z w := by
      rw [hp, mInner_smul_right]; field_simp
    have h2 : r * M.massNorm w < -M.massInner z p * M.massNorm w := by linarith
    linarith [lt_of_mul_lt_mul_right h2 hwn.le]
  -- the first flight
  obtain ⟨s₀, hs₀, -, hfree⟩ := rate_free_start (V₀ := x₁.2.1) hx.1
  -- a bound of the flat vectors
  obtain ⟨C, hC, hCx⟩ := stab_norm_sq_le M
  set K : ℝ := ‖p‖ + √(C * (1 / s₀) ^ 2) + 1 with hK
  have hKpos : 0 < K := by positivity
  have hcont := hφ.continuousAt_fderiv one_ne_zero
  have hnear : ∀ᶠ x in 𝓝 x₁, ‖fderiv ℝ φ x - fderiv ℝ φ x₁‖ < (-M.massInner z p - r) / K := by
    have h1 := Metric.continuousAt_iff'.1 hcont _ (div_pos hgap hKpos)
    filter_upwards [h1] with x hx
    rwa [dist_eq_norm] at hx
  have hproj : Continuous fun x : M.LState => (x.1, x.2.1) := by fun_prop
  have hopen : ∀ᶠ x : M.LState in 𝓝 x₁, ∀ u ∈ Icc 0 s₀, M.UStrict (x.1 + u • x.2.1) :=
    hproj.continuousAt.eventually hfree
  filter_upwards [hnear, hopen] with x hx1 hx2
  intro t₁ ht₁ q v hthr
  obtain ⟨hreg, hq0, hv0⟩ := hthr
  have hs : M.UStrict (q 0) := by
    have := hx2 0 ⟨le_rfl, hs₀.le⟩
    rwa [zero_smul, add_zero, ← hq0] at this
  obtain ⟨t₂, ht₂, hreg₂, hs₂⟩ := rate_extend ht₁.le hreg
  obtain ⟨s, l, -, hF, hT, -, -⟩ := exists_follows_of_regular (ht₁.trans ht₂) hreg₂
    ((ustrict_iff _).1 hs).2 ((ustrict_iff _).1 hs₂).2
  have hfirst : ∀ a l', l = a :: l' → s₀ ≤ s := by
    rintro a l' rfl
    by_contra hlt
    have h1 := hx2 s ⟨hF.1.le, (not_le.1 hlt).le⟩
    rw [← hq0, ← hv0] at h1
    exact stab_not_strict hF.2.2.1 h1
  obtain ⟨u, hu, hflat, hpos, hbd⟩ := rate_flat hF hs₀ hfirst hpZ
  rw [hp1] at hbd
  have hu1 : M.massNorm u ≤ 1 / s₀ := by rwa [le_div_iff₀ hs₀, mul_comm]
  have hun : ‖u‖ ≤ √(C * (1 / s₀) ^ 2) := by
    refine Real.le_sqrt_of_sq_le ((hCx u).trans ?_)
    rw [← rate_massNorm_sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rate_massNorm_nonneg u) hu1 2) hC.le
  set ξ : M.LState := (p, ⟨-u, M.velSpace.neg_mem hu⟩) with hξ
  have hξn : ‖ξ‖ ≤ K := by
    have h1 : ‖ξ‖ = max ‖p‖ ‖-u‖ := rfl
    rw [h1, norm_neg]
    have h2 := norm_nonneg p
    have h3 := Real.sqrt_nonneg (C * (1 / s₀) ^ 2)
    exact max_le (by linarith) (by linarith)
  refine ⟨ξ, ?_, hp1.le, fun t ht A hA => ?_⟩
  · have h1 : fderiv ℝ φ x ξ = fderiv ℝ φ x₁ ξ + (fderiv ℝ φ x - fderiv ℝ φ x₁) ξ := by
      rw [sub_apply]; ring
    have h2 : (fderiv ℝ φ x - fderiv ℝ φ x₁) ξ ≤ -M.massInner z p - r := by
      have h3 := (fderiv ℝ φ x - fderiv ℝ φ x₁).le_opNorm ξ
      rw [Real.norm_eq_abs] at h3
      refine (le_abs_self _).trans (h3.trans ?_)
      calc _ ≤ (-M.massInner z p - r) / K * K :=
            mul_le_mul hx1.le hξn (norm_nonneg _) (div_pos hgap hKpos).le
        _ = _ := div_mul_cancel₀ _ hKpos.ne'
    have h3 : M.massInner w (-u) ≤ 0 := by
      rw [← neg_one_smul ℝ u, mInner_smul_right, hwp, mInner_smul_left]
      have := mul_nonneg hwn.le hpos
      linarith
    rw [h1, hd]
    simp only [hξ]
    linarith
  · have h1 := rate_flat_before hF hflat (by rw [hT]; exact ht.trans_lt ht₂) hA
    rwa [hp1] at h1

/-! ### Orbits seen from a free time -/

theorem rate_shift {q v : ℝ → Conf ι ν} {T τ S : ℝ} (hreg : M.IsURegularTrajectoryOn (Icc 0 T) q v)
    (hτ : 0 ≤ τ) (hS : τ + S ≤ T) :
    M.IsURegularTrajectoryOn (Icc 0 S) (shift q τ) (shift v τ) := by
  intro x hx
  obtain ⟨h1, vm, ε, hε, h2, h3, h4⟩ := hreg (τ + x) ⟨add_nonneg hτ hx.1, by linarith [hx.2]⟩
  refine ⟨h1, vm, ε, hε, fun u hu => ?_, fun u hu => ?_, h4⟩
  · obtain ⟨h5, h6⟩ := h2 (τ + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ⟨h5, h6.trans (by rw [add_sub_add_left_eq_sub]; rfl)⟩
  · obtain ⟨h5, h6⟩ := h3 (τ + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ⟨h5, h6.trans (by rw [add_sub_add_left_eq_sub]; rfl)⟩

/-- A word that is followed from a free time on ends at the state of the trajectory. -/
theorem rate_end {q v : ℝ → Conf ι ν} {T τ : ℝ} (hreg : M.IsURegularTrajectoryOn (Icc 0 T) q v)
    (hτ : 0 ≤ τ) (hs : M.UStrict (q τ)) {s : ℝ} {l : List (M.Contact × ℝ)}
    (hF : Follows (q τ) (v τ) s l) (hT : τ + totalTime s l ≤ T) :
    endState (q τ) (v τ) s l = (q (τ + totalTime s l), v (τ + totalTime s l)) := by
  have h1 := rate_shift hreg hτ hT
  have hF' : Follows (shift q τ 0) (shift v τ 0) s l := by
    rwa [stab_shift_zero, stab_shift_zero]
  have h2 := hF'.stab_endState_eq h1 (by rwa [stab_shift_zero])
  rwa [stab_shift_zero, stab_shift_zero] at h2

/-- A free flight from a free time on, up to and including its last time. -/
theorem rate_flight {q v : ℝ → Conf ι ν} {T τ : ℝ} (hreg : M.IsURegularTrajectoryOn (Icc 0 T) q v)
    (hτ : 0 ≤ τ) (hs : M.UStrict (q τ)) {S : ℝ}
    (hf : ∀ u ∈ Ioo 0 S, M.UStrict (q τ + u • v τ)) (hS : τ + S ≤ T) :
    ∀ u ∈ Icc 0 S, q (τ + u) = q τ + u • v τ := by
  have h1 : ∀ u ∈ Ioo 0 S, q (τ + u) = q τ + u • v τ ∧ v (τ + u) = v τ := by
    intro u hu
    have h2 : Follows (q τ) (v τ) u ([] : List (M.Contact × ℝ)) :=
      ⟨hu.1, fun x hx => hf x ⟨hx.1, hx.2.trans_lt hu.2⟩⟩
    have h3 := rate_end hreg hτ hs h2 (by rw [stab_totalTime_nil]; linarith [hu.2])
    rw [stab_totalTime_nil] at h3
    exact ⟨(congrArg Prod.fst h3).symm, (congrArg Prod.snd h3).symm⟩
  intro u hu
  rcases hu.1.eq_or_lt with rfl | hu0
  · rw [add_zero, zero_smul, add_zero]
  rcases hu.2.eq_or_lt with rfl | huS
  · obtain ⟨vm, ε, hε, hl, -, -⟩ := (regularOn_iff _ _ _).1 hreg (τ + u) ⟨by linarith, hS⟩
    obtain ⟨x, hx1, hx2⟩ := exists_between (max_lt hu0 (sub_lt_self u hε))
    have hx0 : 0 < x := (le_max_left _ _).trans_lt hx1
    have hxε : u - ε < x := (le_max_right _ _).trans_lt hx1
    obtain ⟨h2, h3⟩ := h1 x ⟨hx0, hx2⟩
    obtain ⟨h4, h5⟩ := hl (τ + x) ⟨by linarith, by linarith⟩
    rw [h3] at h4
    rw [h2, ← h4, add_sub_add_left_eq_sub] at h5
    have h6 : q (τ + u) = q τ + x • v τ - (x - u) • v τ := by rw [h5]; abel
    rw [h6]; module
  · exact (h1 u ⟨hu0, huS⟩).1

/-- The positions of an orbit with exactly one hit. -/
theorem rate_one_hit {q v : ℝ → Conf ι ν} {T τ : ℝ}
    (hreg : M.IsURegularTrajectoryOn (Icc 0 T) q v) (hτ : 0 ≤ τ) (hs : M.UStrict (q τ))
    {c : M.Contact} {σ s₁ : ℝ} (hF : Follows (q τ) (v τ) σ [(c, s₁)]) (hT : τ + (σ + s₁) ≤ T) :
    (∀ u ∈ Icc 0 σ, q (τ + u) = q τ + u • v τ) ∧
      ∀ u ∈ Icc σ (σ + s₁), q (τ + u) = (endState (q τ) (v τ) σ [(c, s₁)]).1 -
        (σ + s₁ - u) • (endState (q τ) (v τ) σ [(c, s₁)]).2 := by
  obtain ⟨hσ, h1, h2, h3, hs₁, h4⟩ := hF
  simp only at h2 h3 hs₁ h4
  have hfl := rate_flight hreg hτ hs h1 (by linarith)
  refine ⟨hfl, fun u hu => ?_⟩
  have h5 : (endState (q τ) (v τ) σ [(c, s₁)]).1 -
      (σ + s₁ - u) • (endState (q τ) (v τ) σ [(c, s₁)]).2 =
      q τ + σ • v τ + (u - σ) • c.out (q τ + σ • v τ) (v τ) := by
    simp only [endState]; module
  rw [h5]
  rcases hu.1.eq_or_lt with rfl | hu1
  · rw [hfl σ ⟨hσ.le, le_rfl⟩, sub_self, zero_smul, add_zero]
  · have h6 : Follows (q τ) (v τ) σ [(c, u - σ)] :=
      ⟨hσ, h1, h2, h3, sub_pos.2 hu1, fun x hx => h4 x ⟨hx.1, by linarith [hx.2, hu.2]⟩⟩
    have h7 : totalTime σ [(c, u - σ)] = u := by
      rw [totalTime_cons, stab_totalTime_nil]; ring
    have h8 := rate_end hreg hτ hs h6 (by rw [h7]; linarith [hu.2])
    rw [h7] at h8
    exact (congrArg Prod.fst h8).symm

/-! ### Affine interpolation between two hits -/

theorem rate_affine {f : ℝ → Conf ι ν} {p w : Conf ι ν} {a b u C : ℝ} (hu : u ∈ Icc a b)
    (hf : ∀ x ∈ Icc a b, f x = p + x • w) (ha : M.massNorm (f a) ≤ C)
    (hb : M.massNorm (f b) ≤ C) : M.massNorm (f u) ≤ C := by
  rcases (hu.1.trans hu.2).eq_or_lt with rfl | hab
  · rwa [le_antisymm hu.2 hu.1]
  set θ : ℝ := (u - a) / (b - a) with hθ
  have h0 : 0 < b - a := sub_pos.2 hab
  have h1 : 0 ≤ θ := div_nonneg (sub_nonneg.2 hu.1) h0.le
  have h2 : θ ≤ 1 := (div_le_one h0).2 (by linarith [hu.2])
  have h3 : θ * (b - a) = u - a := div_mul_cancel₀ _ h0.ne'
  have h4 : f u = (1 - θ) • f a + θ • f b := by
    rw [hf u hu, hf a ⟨le_rfl, hab.le⟩, hf b ⟨hab.le, le_rfl⟩]
    have h5 : u = a + θ * (b - a) := by linarith
    nth_rewrite 1 [h5]
    module
  rw [h4]
  refine (rate_massNorm_add_le _ _).trans ?_
  rw [rate_massNorm_smul, rate_massNorm_smul, abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.2 h2)]
  calc _ ≤ (1 - θ) * C + θ * C := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.2 h2))
        (mul_le_mul_of_nonneg_left hb h1)
    _ = C := by ring

/-- Two orbits that both have exactly one hit: the distance of the positions is bounded by the
distances of the prolonged free flights before and after the hits. -/
theorem rate_between {Q Q' : ℝ → Conf ι ν} {y z y₁ z₁ : Conf ι ν × Conf ι ν} {S σ σ' C a b : ℝ}
    (hσ : σ ∈ Ioo a b) (hσ' : σ' ∈ Ioo a b)
    (h1 : ∀ u ∈ Ioo a b, u ≤ σ → Q u = z.1 + u • z.2)
    (h2 : ∀ u ∈ Ioo a b, σ ≤ u → Q u = z₁.1 - (S - u) • z₁.2)
    (h1' : ∀ u ∈ Ioo a b, u ≤ σ' → Q' u = y.1 + u • y.2)
    (h2' : ∀ u ∈ Ioo a b, σ' ≤ u → Q' u = y₁.1 - (S - u) • y₁.2)
    (hD : ∀ u ∈ Ioo a b, M.massNorm ((y - z).1 + u • (y - z).2) ≤ C)
    (hE : ∀ u ∈ Ioo a b, M.massNorm ((y₁ - z₁).1 - (S - u) • (y₁ - z₁).2) ≤ C) :
    ∀ u ∈ Ioo a b, M.massNorm (Q' u - Q u) ≤ C := by
  have hlow : ∀ u ∈ Ioo a b, u ≤ σ → u ≤ σ' → M.massNorm (Q' u - Q u) ≤ C := by
    intro u hu h3 h4
    have h5 : Q' u - Q u = (y - z).1 + u • (y - z).2 := by
      rw [h1 u hu h3, h1' u hu h4, Prod.fst_sub, Prod.snd_sub]; module
    rw [h5]; exact hD u hu
  have hhigh : ∀ u ∈ Ioo a b, σ ≤ u → σ' ≤ u → M.massNorm (Q' u - Q u) ≤ C := by
    intro u hu h3 h4
    have h5 : Q' u - Q u = (y₁ - z₁).1 - (S - u) • (y₁ - z₁).2 := by
      rw [h2 u hu h3, h2' u hu h4, Prod.fst_sub, Prod.snd_sub]; module
    rw [h5]; exact hE u hu
  intro u hu
  rcases le_total u σ with h3 | h3 <;> rcases le_total u σ' with h4 | h4
  · exact hlow u hu h3 h4
  · -- the hit of the second orbit comes first
    have hσσ : σ' ≤ σ := h4.trans h3
    refine rate_affine (f := fun x => Q' x - Q x) (p := y₁.1 - S • y₁.2 - z.1) (w := y₁.2 - z.2)
      ⟨h4, h3⟩ (fun x hx => ?_) (hlow σ' hσ' hσσ le_rfl) (hhigh σ hσ le_rfl hσσ)
    have hxJ : x ∈ Ioo a b := ⟨hσ'.1.trans_le hx.1, hx.2.trans_lt hσ.2⟩
    rw [h1 x hxJ hx.2, h2' x hxJ hx.1]; module
  · have hσσ : σ ≤ σ' := h3.trans h4
    refine rate_affine (f := fun x => Q' x - Q x) (p := y.1 - z₁.1 + S • z₁.2) (w := y.2 - z₁.2)
      ⟨h3, h4⟩ (fun x hx => ?_) (hlow σ hσ le_rfl hσσ) (hhigh σ' hσ' hσσ le_rfl)
    have hxJ : x ∈ Ioo a b := ⟨hσ.1.trans_le hx.1, hx.2.trans_lt hσ'.2⟩
    rw [h2 x hxJ hx.1, h1' x hxJ hx.2]; module
  · exact hhigh u hu h3 h4

/-! ### The state at a free time as a function of the initial state -/

theorem rate_state {q v : ℝ → Conf ι ν} {T : ℝ} (hreg : M.IsURegularTrajectoryOn (Icc 0 T) q v)
    (h0 : M.UStrict (q 0)) {τ : ℝ} (hτ : τ ∈ Ioc 0 T) (hs : M.UStrict (q τ)) :
    ∃ (A : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν))
      (F : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν),
      M.IsTangent q v τ A ∧ HasFDerivAt F (LinearMap.toContinuousLinearMap A) (q 0, v 0) ∧
      F (q 0, v 0) = (q τ, v τ) ∧
      ∀ᶠ x in 𝓝 (q 0, v 0), ∀ q' v' : ℝ → Conf ι ν, M.IsURegularTrajectoryOn (Icc 0 T) q' v' →
        (q' 0, v' 0) = x → (q' τ, v' τ) = F x := by
  have hreg' : ∀ {q' v' : ℝ → Conf ι ν}, M.IsURegularTrajectoryOn (Icc 0 T) q' v' →
      M.IsURegularTrajectoryOn (Icc 0 τ) q' v' := fun h t ht => h t ⟨ht.1, ht.2.trans hτ.2⟩
  obtain ⟨s, l, -, hF, hT, hE, -⟩ := exists_follows_of_regular hτ.1 (hreg' hreg)
    ((ustrict_iff _).1 h0).2 ((ustrict_iff _).1 hs).2
  obtain ⟨F, hd, hF0, hev⟩ := follows_persist_strict hF h0
  refine ⟨_, F, ⟨s, l, hF, hT, rfl⟩, hd, hF0.trans hE, ?_⟩
  filter_upwards [hev] with x ⟨hx0, s', l', _, hF', hT', hE'⟩ q' v' hr hx
  subst hx
  have h1 := hF'.stab_endState_eq (by rw [hT', hT]; exact hreg' hr) hx0
  rw [hT', hT] at h1
  rw [← h1, hE']

/-- The states near the start of a regular trajectory have regular trajectories. -/
theorem rate_exists {q v : ℝ → Conf ι ν} {T : ℝ} (hT : 0 < T)
    (hreg : M.IsURegularTrajectoryOn (Icc 0 T) q v) (h0 : M.UStrict (q 0)) (hs : M.UStrict (q T)) :
    ∀ᶠ x in 𝓝 (q 0, v 0), ∃ q' v' : ℝ → Conf ι ν, M.IsURegularTrajectoryOn (Icc 0 T) q' v' ∧
      (q' 0, v' 0) = x := by
  obtain ⟨s, l, -, hF, hT, -, -⟩ := exists_follows_of_regular hT hreg
    ((ustrict_iff _).1 h0).2 ((ustrict_iff _).1 hs).2
  obtain ⟨F, -, -, hev⟩ := follows_persist_strict hF h0
  filter_upwards [hev] with x ⟨hx0, s', l', _, hF', hT', _⟩
  obtain ⟨q', v', h1, h2, h3, -⟩ := exists_trajectory_of_follows hx0 hF'
  rw [hT', hT] at h1
  exact ⟨q', v', h1, by rw [h2, h3]⟩

/-- Scaled differences are mapped by a differentiable function to scaled differences. -/
theorem rate_lim {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {A : E →L[ℝ] F} {z : E} (hf : HasFDerivAt f A z) {α : Type*}
    {𝓕 : Filter α} {h : α → ℝ} {y : α → E} {η : E} (hy : Tendsto y 𝓕 (𝓝 z))
    (hη : Tendsto (fun a => (h a)⁻¹ • (y a - z)) 𝓕 (𝓝 η)) :
    Tendsto (fun a => (h a)⁻¹ • (f (y a) - f z)) 𝓕 (𝓝 (A η)) := by
  have h1 : Tendsto (fun a => y a - z) 𝓕 (𝓝 0) := by
    have := hy.sub_const z
    rwa [sub_self] at this
  have h2 := hf.hasFDerivWithinAt (s := univ) |>.lim h1 (Eventually.of_forall fun _ => mem_univ _) hη
  simpa only [add_sub_cancel] using h2

/-- The bound of a difference from the bound of the scaled difference. -/
theorem rate_unscale {h c : ℝ} (hh : 0 < h) {d : Conf ι ν} (hd : M.massNorm (h⁻¹ • d) ≤ c) :
    M.massNorm d ≤ c * h := by
  rw [rate_massNorm_smul, abs_of_pos (inv_pos.2 hh)] at hd
  calc M.massNorm d = h⁻¹ * M.massNorm d * h := by field_simp
    _ ≤ c * h := mul_le_mul_of_nonneg_right hd hh.le

/-! ### The comparison near one time -/

section Local

variable {q v : ℝ → Conf ι ν} {T : ℝ} {α : Type*} {𝓕 : Filter α} {h : α → ℝ}
  {x y : α → Conf ι ν × Conf ι ν} {τ c : ℝ} {η : Conf ι ν × Conf ι ν}

theorem rate_scaled (a u : ℝ) (d : Conf ι ν × Conf ι ν) :
    a • (d.1 + u • d.2) = (a • d).1 + u • (a • d).2 := by
  rw [Prod.smul_fst, Prod.smul_snd]; module

theorem rate_scaled_sub (a u : ℝ) (d : Conf ι ν × Conf ι ν) :
    a • (d.1 - u • d.2) = (a • d).1 - u • (a • d).2 := by
  rw [Prod.smul_fst, Prod.smul_snd]; module

/-- Near a time of a free flight. -/
theorem rate_local_free (hreg : M.IsURegularTrajectoryOn (Icc 0 T) q v)
    (hh : ∀ᶠ a in 𝓕, 0 < h a) (hτ : 0 ≤ τ) (hs : M.UStrict (q τ))
    (hy : Tendsto y 𝓕 (𝓝 (q τ, v τ)))
    (hη : Tendsto (fun a => (h a)⁻¹ • (y a - (q τ, v τ))) 𝓕 (𝓝 η))
    (hxy : ∀ᶠ a in 𝓕, ∀ q' v' : ℝ → Conf ι ν, M.IsURegularTrajectoryOn (Icc 0 T) q' v' →
      (q' 0, v' 0) = x a → (q' τ, v' τ) = y a) {S : ℝ} (hS : 0 < S) (hST : τ + S ≤ T)
    (hf : ∀ u ∈ Icc 0 S, M.UStrict (q τ + u • v τ)) {u₀ : ℝ} (hu₀ : u₀ < S)
    (hc : M.massNorm (η.1 + u₀ • η.2) < c) :
    ∀ᶠ w : α × ℝ in 𝓕 ×ˢ 𝓝 (τ + u₀), τ ≤ w.2 → ∀ q' v' : ℝ → Conf ι ν,
      M.IsURegularTrajectoryOn (Icc 0 T) q' v' → (q' 0, v' 0) = x w.1 →
        M.massNorm (q' w.2 - q w.2) ≤ c * h w.1 := by
  -- nearby states fly freely for the same time
  have h1 : ∀ᶠ a in 𝓕, ∀ u ∈ Icc 0 S, M.UStrict ((y a).1 + u • (y a).2) := by
    have h2 := eventually_flight (M := M) ∅ (q₀ := q τ) (V₀ := v τ) hS fun u hu c _ => hf u hu c
    have h3 : Tendsto (fun a => (y a, S)) 𝓕 (𝓝 ((q τ, v τ), S)) :=
      hy.prodMk_nhds tendsto_const_nhds
    filter_upwards [h3.eventually h2] with a ha u hu c
    exact ha u hu c (notMem_empty c)
  have h4 : Tendsto (fun w : α × ℝ => M.massNorm (((h w.1)⁻¹ • (y w.1 - (q τ, v τ))).1 +
      (w.2 - τ) • ((h w.1)⁻¹ • (y w.1 - (q τ, v τ))).2)) (𝓕 ×ˢ 𝓝 (τ + u₀))
      (𝓝 (M.massNorm (η.1 + u₀ • η.2))) := by
    have h5 := hη.comp (tendsto_fst (f := 𝓕) (g := 𝓝 (τ + u₀)))
    have h6 : Tendsto (fun w : α × ℝ => w.2 - τ) (𝓕 ×ˢ 𝓝 (τ + u₀)) (𝓝 u₀) := by
      have := (tendsto_snd (f := 𝓕) (g := 𝓝 (τ + u₀))).sub_const τ
      rwa [add_sub_cancel_left] at this
    exact (rate_continuous_massNorm.tendsto _).comp (((continuous_fst.tendsto _).comp h5).add
      (h6.smul ((continuous_snd.tendsto _).comp h5)))
  have h7 : ∀ᶠ w : α × ℝ in 𝓕 ×ˢ 𝓝 (τ + u₀), w.2 < τ + S :=
    tendsto_snd.eventually (gt_mem_nhds (by linarith))
  filter_upwards [h1.prod_inl (𝓝 (τ + u₀)), hxy.prod_inl (𝓝 (τ + u₀)), hh.prod_inl (𝓝 (τ + u₀)),
    h4.eventually (gt_mem_nhds hc), h7] with w w1 w2 w3 w4 w5 w6 q' v' hr hx
  have h8 := w2 q' v' hr hx
  rw [← h8] at w1 w4
  simp only at w1
  have hu : w.2 - τ ∈ Icc 0 S := ⟨sub_nonneg.2 w6, by linarith⟩
  have hs' : M.UStrict (q' τ) := by simpa using w1 0 ⟨le_rfl, hS.le⟩
  have e1 := rate_flight hreg hτ hs (fun u hu => hf u ⟨hu.1.le, hu.2.le⟩) hST _ hu
  have e2 := rate_flight hr hτ hs' (fun u hu => w1 u ⟨hu.1.le, hu.2.le⟩) hST _ hu
  rw [add_sub_cancel] at e1 e2
  refine rate_unscale w3 ?_
  have e3 : q' w.2 - q w.2 = ((q' τ, v' τ) - (q τ, v τ)).1 +
      (w.2 - τ) • ((q' τ, v' τ) - (q τ, v τ)).2 := by
    rw [e1, e2, Prod.fst_sub, Prod.snd_sub]; module
  rw [e3, rate_scaled]
  exact w4.le

/-- Near a hit. -/
theorem rate_local_hit (hreg : M.IsURegularTrajectoryOn (Icc 0 T) q v)
    (hh : ∀ᶠ a in 𝓕, 0 < h a) (hτ : 0 ≤ τ) (hs : M.UStrict (q τ))
    (hy : Tendsto y 𝓕 (𝓝 (q τ, v τ)))
    (hη : Tendsto (fun a => (h a)⁻¹ • (y a - (q τ, v τ))) 𝓕 (𝓝 η))
    (hxy : ∀ᶠ a in 𝓕, ∀ q' v' : ℝ → Conf ι ν, M.IsURegularTrajectoryOn (Icc 0 T) q' v' →
      (q' 0, v' 0) = x a → (q' τ, v' τ) = y a) {c₀ : M.Contact} {σ s₁ : ℝ}
    (hF : Follows (q τ) (v τ) σ [(c₀, s₁)]) (hST : τ + (σ + s₁) ≤ T)
    (hc : M.massNorm (η.1 + σ • η.2) < c) :
    ∀ᶠ w : α × ℝ in 𝓕 ×ˢ 𝓝 (τ + σ), ∀ q' v' : ℝ → Conf ι ν,
      M.IsURegularTrajectoryOn (Icc 0 T) q' v' → (q' 0, v' 0) = x w.1 →
        M.massNorm (q' w.2 - q w.2) ≤ c * h w.1 := by
  have hσ : 0 < σ := hF.1
  have hs₁ : 0 < s₁ := hF.2.2.2.2.1
  have honly : c₀.Only (q τ + σ • v τ) := hF.2.2.1
  have hinc : inner ℝ (c₀.rel (q τ + σ • v τ)) (c₀.e.relVel (v τ)) < 0 := hF.2.2.2.1
  have hTot : ∀ (σ s₁ : ℝ), totalTime σ [(c₀, s₁)] = σ + s₁ := fun σ s₁ => by
    rw [totalTime_cons, stab_totalTime_nil]
  obtain ⟨F, hd, hF0, hev⟩ := follows_persist_strict hF hs
  rw [hTot] at hev
  -- the hit times converge
  obtain ⟨Lσ, hLσ, -⟩ := c₀.hasFDerivAt_hitTime honly.1 hinc
  have hht : Tendsto (fun a => c₀.hitTime (y a)) 𝓕 (𝓝 σ) := by
    have := hLσ.continuousAt.tendsto.comp hy
    rwa [c₀.hitTime_eq honly.1 hinc] at this
  -- the scaled differences after the hit
  have hη₁ := rate_lim hd hy hη
  rw [hF0] at hη₁
  set z₁ := endState (q τ) (v τ) σ [(c₀, s₁)] with hz₁
  set η₁ := LinearMap.toContinuousLinearMap (tangentMap (q τ) (v τ) σ [(c₀, s₁)]) η with hη₁d
  have hiso : M.massNorm (η₁.1 - (σ + s₁ - σ) • η₁.2) < c := by
    have h1 : η₁ = (c₀.out (q τ + σ • v τ) (η.1 + σ • η.2) +
        s₁ • (c₀.out (q τ + σ • v τ) η.2 + c₀.kick (q τ + σ • v τ) (v τ) (η.1 + σ • η.2)),
        c₀.out (q τ + σ • v τ) η.2 + c₀.kick (q τ + σ • v τ) (v τ) (η.1 + σ • η.2)) := rfl
    rw [h1, add_sub_cancel_left]
    simp only
    rwa [add_sub_cancel_right, rate_massNorm_out _ _ _ honly.1]
  have hD : ∀ᶠ w : α × ℝ in 𝓕 ×ˢ 𝓝 σ, M.massNorm (((h w.1)⁻¹ • (y w.1 - (q τ, v τ))).1 +
      w.2 • ((h w.1)⁻¹ • (y w.1 - (q τ, v τ))).2) < c := by
    have h5 := hη.comp (tendsto_fst (f := 𝓕) (g := 𝓝 σ))
    exact ((rate_continuous_massNorm.tendsto _).comp (((continuous_fst.tendsto _).comp h5).add
      (tendsto_snd.smul ((continuous_snd.tendsto _).comp h5)))).eventually (gt_mem_nhds hc)
  have hE : ∀ᶠ w : α × ℝ in 𝓕 ×ˢ 𝓝 σ, M.massNorm (((h w.1)⁻¹ • (F (y w.1) - z₁)).1 -
      (σ + s₁ - w.2) • ((h w.1)⁻¹ • (F (y w.1) - z₁)).2) < c := by
    have h5 := hη₁.comp (tendsto_fst (f := 𝓕) (g := 𝓝 σ))
    exact ((rate_continuous_massNorm.tendsto _).comp (((continuous_fst.tendsto _).comp h5).sub
      ((tendsto_snd.const_sub (σ + s₁)).smul
        ((continuous_snd.tendsto _).comp h5)))).eventually (gt_mem_nhds hiso)
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 (hD.and hE)
  obtain ⟨κ₀, hκ₀, hball⟩ := Metric.eventually_nhds_iff.1 hpb
  set κ : ℝ := min κ₀ (min σ s₁) with hκ
  have hκpos : 0 < κ := lt_min hκ₀ (lt_min hσ hs₁)
  have hκ1 : κ ≤ κ₀ := min_le_left _ _
  have hκ2 : κ ≤ σ := (min_le_right _ _).trans (min_le_left _ _)
  have hκ3 : κ ≤ s₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hJ : ∀ u ∈ Ioo (σ - κ) (σ + κ), pb u ∧ 0 ≤ u ∧ u ≤ σ + s₁ := fun u hu =>
    ⟨hball (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩),
      by linarith [hu.1], by linarith [hu.2]⟩
  have hσ' : ∀ᶠ a in 𝓕, c₀.hitTime (y a) ∈ Ioo (σ - κ) (σ + κ) :=
    hht.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hw : ∀ᶠ w : α × ℝ in 𝓕 ×ˢ 𝓝 (τ + σ), w.2 ∈ Ioo (τ + σ - κ) (τ + σ + κ) :=
    tendsto_snd.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [hpa.prod_inl (𝓝 (τ + σ)), hσ'.prod_inl (𝓝 (τ + σ)),
    (hy.eventually hev).prod_inl (𝓝 (τ + σ)), hxy.prod_inl (𝓝 (τ + σ)),
    hh.prod_inl (𝓝 (τ + σ)), hw] with w w1 w2 w3 w4 w5 w6 q' v' hr hx
  have h1 := w4 q' v' hr hx
  obtain ⟨hy0, s, l', hl', hF', hT', hE'⟩ := w3
  obtain ⟨⟨c', s'⟩, rfl⟩ := List.length_eq_one_iff.1 (by simpa using congrArg List.length hl')
  obtain rfl : c' = c₀ := by simpa using hl'
  have hsσ : c'.hitTime (y w.1) = s := c'.hitTime_eq hF'.2.2.1.1 hF'.2.2.2.1
  rw [hTot] at hT'
  rw [hsσ] at w2
  have hab' := fun u hu => hab w1 (hJ u hu).1
  simp only at hab'
  rw [← hE', ← h1] at hab'
  rw [← h1] at hF' hy0
  simp only at hF' hy0
  obtain ⟨o1, o2⟩ := rate_one_hit hr hτ hy0 hF' (by rw [hT']; exact hST)
  obtain ⟨p1, p2⟩ := rate_one_hit hreg hτ hs hF hST
  rw [hT'] at o2
  have hfin := rate_between (Q := fun u => q (τ + u)) (Q' := fun u => q' (τ + u))
    (y := (q' τ, v' τ)) (z := (q τ, v τ)) (y₁ := endState (q' τ) (v' τ) s [(c', s')]) (z₁ := z₁)
    (S := σ + s₁) (C := c * h w.1) (a := σ - κ) (b := σ + κ) (σ := σ) (σ' := s)
    ⟨by linarith, by linarith⟩ w2 (fun u hu h2 => p1 u ⟨(hJ u hu).2.1, h2⟩)
    (fun u hu h2 => p2 u ⟨h2, (hJ u hu).2.2⟩) (fun u hu h2 => o1 u ⟨(hJ u hu).2.1, h2⟩)
    (fun u hu h2 => o2 u ⟨h2, (hJ u hu).2.2⟩)
    (fun u hu => rate_unscale w5 (by rw [rate_scaled]; exact (hab' u hu).1.le))
    (fun u hu => rate_unscale w5 (by rw [rate_scaled_sub]; exact (hab' u hu).2.le))
    (w.2 - τ) ⟨by linarith [w6.1], by linarith [w6.2]⟩
  simpa only [add_sub_cancel] using hfin

/-- Before a regular time there is a free time from which the orbit flies freely up to that time, and
the bound of the spatial part of a tangent vector holds up to the end of this flight. -/
theorem rate_before (hreg : M.IsURegularTrajectoryOn (Icc 0 T) q v) (h0 : M.UStrict (q 0)) {t : ℝ}
    (ht : t ∈ Ioc 0 T) {ε : ℝ} (hε : 0 < ε) {vm : Conf ι ν}
    (hl : ∀ u ∈ Ioo (t - ε) t, v u = vm ∧ q u = q t + (u - t) • vm) {m : ℝ}
    {ξ : Conf ι ν × Conf ι ν}
    (hξ : ∀ t' < t, ∀ A, M.IsTangent q v t' A → M.massNorm (A ξ).1 ≤ m) :
    ∃ τ ∈ Ioo 0 t, v τ = vm ∧ q t = q τ + (t - τ) • vm ∧
      (∀ u ∈ Ico 0 (t - τ), M.UStrict (q τ + u • vm)) ∧
      ∃ (A : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν))
        (F : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν),
        HasFDerivAt F (LinearMap.toContinuousLinearMap A) (q 0, v 0) ∧
        F (q 0, v 0) = (q τ, v τ) ∧
        (∀ᶠ x in 𝓝 (q 0, v 0), ∀ q' v' : ℝ → Conf ι ν,
          M.IsURegularTrajectoryOn (Icc 0 T) q' v' → (q' 0, v' 0) = x → (q' τ, v' τ) = F x) ∧
        M.massNorm ((A ξ).1 + (t - τ) • (A ξ).2) ≤ m := by
  obtain ⟨τ, h1, h2⟩ := exists_between (max_lt ht.1 (sub_lt_self t hε))
  have hτ0 : 0 < τ := (le_max_left _ _).trans_lt h1
  have hτε : t - ε < τ := (le_max_right _ _).trans_lt h1
  obtain ⟨hv, hq⟩ := hl τ ⟨hτε, h2⟩
  have hfl : ∀ u ∈ Ico 0 (t - τ), M.UStrict (q τ + u • vm) := by
    intro u hu
    have h3 : τ + u ∈ Ioo (max 0 (t - ε)) t := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h4 : ∀ x ∈ Ioo (max 0 (t - ε)) t, v x = vm ∧ q x = q t + (x - t) • vm := fun x hx =>
      hl x ⟨(le_max_right _ _).trans_lt hx.1, hx.2⟩
    have h5 : q τ + u • vm = q (τ + u) := by rw [(h4 _ h3).2, hq]; module
    rw [h5]
    refine ((regularOn_iff _ _ _).1 hreg (τ + u) ⟨by linarith [hu.1], by
      linarith [h3.2, ht.2]⟩).strict h3.1 fun x hx => ?_
    rw [(h4 x ⟨hx.1, hx.2.trans h3.2⟩).1, (h4 _ h3).1]
  have hsτ : M.UStrict (q τ) := by simpa using hfl 0 ⟨le_rfl, sub_pos.2 h2⟩
  obtain ⟨A, F, hA, hd, hF0, hev⟩ := rate_state hreg h0 ⟨hτ0, h2.le.trans ht.2⟩ hsτ
  refine ⟨τ, ⟨hτ0, h2⟩, hv, by rw [hq]; module, hfl, A, F, hd, hF0, hev, ?_⟩
  -- the bound at the free times before `t`
  have hb : ∀ u ∈ Ioo 0 (t - τ), M.massNorm ((A ξ).1 + u • (A ξ).2) ≤ m := by
    intro u hu
    obtain ⟨s, l, hF, hT, rfl⟩ := hA
    have hE : endState (q 0) (v 0) s l = (q τ, v τ) := by
      have h3 := hF.stab_endState_eq (by
        rw [hT]; exact fun x hx => hreg x ⟨hx.1, hx.2.trans (h2.le.trans ht.2)⟩) h0
      rwa [hT] at h3
    have hG : Follows (endState (q 0) (v 0) s l).1 (endState (q 0) (v 0) s l).2 u
        ([] : List (M.Contact × ℝ)) := by
      rw [hE]
      exact ⟨hu.1, fun x hx => by
        simp only [hv]; exact hfl x ⟨hx.1.le, hx.2.trans_lt hu.2⟩⟩
    obtain ⟨r, k, h4, h5, h6⟩ := hF.stab_append l _ _ _ _ _ hG
    have h7 := hξ (τ + u) (by linarith [hu.2]) _
      ⟨r, k, h4, by rw [h5, hT, stab_totalTime_nil], rfl⟩
    rw [h6] at h7
    exact h7
  have hcont : Continuous fun u : ℝ => M.massNorm ((A ξ).1 + u • (A ξ).2) :=
    rate_continuous_massNorm.comp (by fun_prop)
  exact le_of_tendsto ((hcont.tendsto (t - τ)).mono_left nhdsWithin_le_nhds)
    (Filter.mem_of_superset (Ioo_mem_nhdsLT (sub_pos.2 h2)) hb)

/-- The comparison of orbits on a compact interval of times: if the initial states differ, up to a
smaller error, by `h ξ`, and the spatial part of the tangent vector `ξ` is bounded by `m < c`
along the orbit, then the positions stay within the distance `c h`. -/
theorem rate_core {t₁ : ℝ} (h1T : t₁ < T) (hreg : M.IsURegularTrajectoryOn (Icc 0 T) q v)
    (h0 : M.UStrict (q 0)) (hh : ∀ᶠ a in 𝓕, 0 < h a) (hx : Tendsto x 𝓕 (𝓝 (q 0, v 0)))
    {ξ : Conf ι ν × Conf ι ν}
    (hxξ : Tendsto (fun a => (h a)⁻¹ • (x a - (q 0, v 0))) 𝓕 (𝓝 ξ)) {m : ℝ} (hmc : m < c)
    (hm0 : M.massNorm ξ.1 ≤ m)
    (hm : ∀ t < t₁, ∀ A, M.IsTangent q v t A → M.massNorm (A ξ).1 ≤ m) :
    ∀ᶠ a in 𝓕, ∀ q' v' : ℝ → Conf ι ν, M.IsURegularTrajectoryOn (Icc 0 T) q' v' →
      (q' 0, v' 0) = x a → ∀ t ∈ Icc 0 t₁, M.massNorm (q' t - q t) ≤ c * h a := by
  have key : ∀ t ∈ Icc 0 t₁, ∀ᶠ w : α × ℝ in 𝓕 ×ˢ 𝓝 t, 0 ≤ w.2 → ∀ q' v' : ℝ → Conf ι ν,
      M.IsURegularTrajectoryOn (Icc 0 T) q' v' → (q' 0, v' 0) = x w.1 →
        M.massNorm (q' w.2 - q w.2) ≤ c * h w.1 := by
    intro t ht
    have hT0 : 0 < T := (ht.1.trans ht.2).trans_lt h1T
    have htT : t < T := ht.2.trans_lt h1T
    rcases ht.1.eq_or_lt with rfl | ht0
    · -- the initial time
      obtain ⟨s₀, hs₀, hf, -⟩ := rate_free_start (V₀ := v 0) h0
      have hS : 0 < min s₀ T := lt_min hs₀ hT0
      have h1 := rate_local_free (x := x) (y := x) (η := ξ) (c := c) hreg hh le_rfl h0 hx hxξ
        (Eventually.of_forall fun a q' v' _ h => h) hS (by linarith [min_le_right s₀ T])
        (fun u hu => hf u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩) (u₀ := 0) hS
        (by rw [zero_smul, add_zero]; exact hm0.trans_lt hmc)
      rwa [add_zero] at h1
    have hregt := (regularOn_iff _ _ _).1 hreg t ⟨ht.1, htT.le⟩
    obtain ⟨vm, ε, hε, hl, -, hcase⟩ := id hregt
    obtain ⟨τ, hτ, hvτ, hqt, hfl, A, F, hd, hF0, hev, hbd⟩ := rate_before hreg h0 ⟨ht0, htT.le⟩ hε
      hl (m := m) (ξ := ξ) fun t' ht' => hm t' (ht'.trans_le ht.2)
    have hsτ : M.UStrict (q τ) := by simpa using hfl 0 ⟨le_rfl, sub_pos.2 hτ.2⟩
    have hy : Tendsto (fun a => F (x a)) 𝓕 (𝓝 (q τ, v τ)) := by
      have := hd.continuousAt.tendsto.comp hx
      rwa [hF0] at this
    have hη := rate_lim hd hx hxξ
    rw [hF0] at hη
    have hxy := hx.eventually hev
    rcases hcase with ⟨-, hst⟩ | ⟨c₀, honly, hinc, hv⟩
    · -- a free time
      obtain ⟨s₀, hs₀, hf, -⟩ := rate_free_start (V₀ := vm) hst
      have hS : 0 < min s₀ (T - t) := lt_min hs₀ (sub_pos.2 htT)
      have h1 := rate_local_free (x := x) (c := c) hreg hh hτ.1.le hsτ hy hη hxy
        (S := t - τ + min s₀ (T - t)) (add_pos (sub_pos.2 hτ.2) hS)
        (by linarith [min_le_right s₀ (T - t)]) (fun u hu => by
          rw [hvτ]
          rcases lt_or_ge u (t - τ) with h2 | h2
          · exact hfl u ⟨hu.1, h2⟩
          · have h3 := hf (u - (t - τ)) ⟨sub_nonneg.2 h2, by
              linarith [hu.2, min_le_left s₀ (T - t)]⟩
            rw [hqt] at h3
            rwa [show q τ + u • vm = q τ + (t - τ) • vm + (u - (t - τ)) • vm by module])
        (u₀ := t - τ) (by linarith) (hbd.trans_lt hmc)
      rw [add_sub_cancel] at h1
      have h2 : ∀ᶠ w : α × ℝ in 𝓕 ×ˢ 𝓝 t, τ < w.2 :=
        tendsto_snd.eventually (lt_mem_nhds hτ.2)
      filter_upwards [h1, h2] with w w1 w2 _
      exact w1 w2.le
    · -- a hit
      obtain ⟨δ, hδ, hs'⟩ := rate_strict_after hregt
      have hmin : 0 < min δ (T - t) := lt_min hδ (sub_pos.2 htT)
      have hFo : Follows (q τ) (v τ) (t - τ) [(c₀, min δ (T - t) / 2)] := by
        rw [hvτ]
        refine ⟨sub_pos.2 hτ.2, fun u hu => hfl u ⟨hu.1.le, hu.2⟩, ?_, ?_, half_pos hmin, ?_⟩
        · rwa [← hqt]
        · rwa [← hqt]
        · intro u hu
          simp only at hu ⊢
          rw [← hqt, ← hv]
          exact hs' u ⟨hu.1, by linarith [hu.2, min_le_left δ (T - t)]⟩
      have h1 := rate_local_hit (x := x) (c := c) hreg hh hτ.1.le hsτ hy hη hxy hFo
        (by linarith [min_le_right δ (T - t)]) (hbd.trans_lt hmc)
      rw [add_sub_cancel] at h1
      filter_upwards [h1] with w w1 _
      exact w1
  have h2 := isCompact_Icc.mem_prod_nhdsSet_of_forall key
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 h2
  filter_upwards [hpa] with a ha q' v' hr hxa t ht
  exact hab ha (subset_of_mem_nhdsSet hpb ht) ht.1 q' v' hr hxa

end Local

/-! ### Companions of an orbit near a wall -/

/-- The positions along a regular orbit depend continuously on the initial state, uniformly in time. -/
theorem orbit_continuity {p : M.LState} (hp : M.UStrict p.1) {t₁ : ℝ} (ht : 0 < t₁)
    {q v : ℝ → Conf ι ν} (h : M.Through (Icc 0 t₁) q v p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 p, ∃ q' v', M.Through (Icc 0 t₁) q' v' x ∧
      ∀ t ∈ Icc 0 t₁, M.massNorm (q' t - q t) ≤ ε := by
  obtain ⟨hreg, hq0, hv0⟩ := h
  obtain ⟨T, hT, hregT, hsT⟩ := rate_extend ht.le hreg
  rw [← hq0] at hp
  have hproj : Continuous fun x : M.LState => (x.1, x.2.1) := by fun_prop
  have hx : Tendsto (fun x : M.LState => (x.1, x.2.1)) (𝓝 p) (𝓝 (q 0, v 0)) := by
    rw [hq0, hv0]; exact hproj.tendsto p
  have hxξ : Tendsto (fun x : M.LState => (1 : ℝ)⁻¹ • ((x.1, x.2.1) - (q 0, v 0))) (𝓝 p)
      (𝓝 (0 : Conf ι ν × Conf ι ν)) := by
    simp only [inv_one, one_smul]
    have := hx.sub_const (q 0, v 0)
    rwa [sub_self] at this
  have h1 := rate_core (h := fun _ => (1 : ℝ)) (c := ε) (m := 0) hT hregT hp
    (Eventually.of_forall fun _ => one_pos) hx hxξ hε (by
      rw [Prod.fst_zero, rate_massNorm_zero]) (fun t _ A _ => by
      rw [map_zero, Prod.fst_zero, rate_massNorm_zero])
  filter_upwards [h1, hx.eventually (rate_exists (ht.trans hT) hregT hp hsT)]
    with x x1 ⟨q', v', hr, hx0⟩
  refine ⟨q', v', ⟨fun t ht' => hr t ⟨ht'.1, ht'.2.trans hT.le⟩, congrArg Prod.fst hx0,
    congrArg Prod.snd hx0⟩, fun t ht' => ?_⟩
  simpa only [mul_one] using x1 q' v' hr hx0 t ht'

/-- If the spatial part of a tangent vector stays bounded by `1` along a regular orbit, the positions
of the orbits that start in its direction stay within the distance `c h`, for every `c > 1`. -/
theorem displacement_bound {p : M.LState} (hp : M.UStrict p.1) {t₁ : ℝ} (ht : 0 < t₁)
    {q v : ℝ → Conf ι ν} (h : M.Through (Icc 0 t₁) q v p) {ξ : M.LState}
    (hξ0 : M.massNorm ξ.1 ≤ 1)
    (hξ : ∀ t ≤ t₁, ∀ A, M.IsTangent q v t A → M.massNorm (A (ξ.1, ξ.2.1)).1 ≤ 1) {c : ℝ}
    (hc : 1 < c) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ q' v', M.Through (Icc 0 t₁) q' v' (p + a • ξ) ∧
      ∀ t ∈ Icc 0 t₁, M.massNorm (q' t - q t) ≤ c * a := by
  obtain ⟨hreg, hq0, hv0⟩ := h
  obtain ⟨T, hT, hregT, hsT⟩ := rate_extend ht.le hreg
  rw [← hq0] at hp
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  have hline : ∀ a : ℝ, ((p + a • ξ).1, (p + a • ξ).2.1) =
      (q 0, v 0) + a • ((ξ.1, ξ.2.1) : Conf ι ν × Conf ι ν) := fun a => by
    rw [hq0, hv0]; rfl
  have hx : Tendsto (fun a : ℝ => ((p + a • ξ).1, (p + a • ξ).2.1)) (𝓝[>] 0)
      (𝓝 (q 0, v 0)) := by
    simp only [hline]
    have h1 : Continuous fun a : ℝ => (q 0, v 0) + a • ((ξ.1, ξ.2.1) : Conf ι ν × Conf ι ν) := by
      fun_prop
    have h2 := h1.tendsto 0
    rw [zero_smul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hxξ : Tendsto (fun a : ℝ => a⁻¹ • (((p + a • ξ).1, (p + a • ξ).2.1) - (q 0, v 0)))
      (𝓝[>] 0) (𝓝 ((ξ.1, ξ.2.1) : Conf ι ν × Conf ι ν)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hpos] with a ha
    rw [hline, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  have h1 := rate_core (h := fun a : ℝ => a) (c := c) (m := 1) hT hregT hp hpos hx hxξ hc hξ0
    fun t ht' => hξ t ht'.le
  filter_upwards [h1, hx.eventually (rate_exists (ht.trans hT) hregT hp hsT)]
    with a a1 ⟨q', v', hr, hx0⟩
  exact ⟨q', v', ⟨fun t ht' => hr t ⟨ht'.1, ht'.2.trans hT.le⟩, congrArg Prod.fst hx0,
    congrArg Prod.snd hx0⟩, a1 q' v' hr hx0⟩

end Rate

alias eventually_hasRate := Rate.eventually_hasRate
alias orbit_continuity := Rate.orbit_continuity
alias displacement_bound := Rate.displacement_bound

end Model

end HardBallsBox
