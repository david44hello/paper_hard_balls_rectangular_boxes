-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.Mass
public import HardBallsBox.Proofs.FlowDerivative
public import HardBallsBox.Top

/-!
# Free rays

A finite list of resonances decides whether a line on a torus visits a given ball, a regular
half-orbit whose collisions stop is free from the beginning, and the velocities of the free
half-orbits lie in finitely many subspaces.
-/

public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators

/-! ### Lines on the unit torus -/

section Torus

variable {ν : ℕ}

/-- The Euclidean norm is at most the sum of the absolute values of the coordinates. -/
theorem norm_le_sum_abs (z : EuclideanSpace ℝ (Fin ν)) : ‖z‖ ≤ ∑ s, |z s| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun s _ => abs_nonneg _, ?_⟩
  simpa using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun s => |z s|)
    fun s _ => abs_nonneg _

/-- A line on the unit torus. -/
noncomputable def torusLine (a b : Fin ν → ℝ) (t : ℝ) : UnitAddTorus (Fin ν) :=
  fun s => ((a s + t * b s : ℝ) : UnitAddCircle)

theorem continuous_torusLine (a b : Fin ν → ℝ) : Continuous (torusLine a b) := by
  unfold torusLine
  refine continuous_pi fun s => ?_
  exact (AddCircle.continuous_mk' (1 : ℝ)).comp (by fun_prop)

theorem mFourier_torusLine (n : Fin ν → ℤ) (a b : Fin ν → ℝ) (t : ℝ) :
    UnitAddTorus.mFourier n (torusLine a b t) =
      Complex.exp (2 * Real.pi * Complex.I * ((∑ s, n s * a s : ℝ) : ℂ)) *
        Complex.exp ((2 * Real.pi * Complex.I * ((∑ s, n s * b s : ℝ) : ℂ)) * t) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusLine, AddCircle.fourier_coe_apply]
  rw [← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- The Haar probability measure of the unit torus. -/
noncomputable def torusHaar (ν : ℕ) : Measure (UnitAddTorus (Fin ν)) :=
  Measure.pi fun _ => AddCircle.haarAddCircle

instance : IsProbabilityMeasure (torusHaar ν) := by unfold torusHaar; infer_instance

instance : (torusHaar ν).IsAddHaarMeasure := by unfold torusHaar; infer_instance

theorem integral_mFourier_eq_zero {n : Fin ν → ℤ} (hn : n ≠ 0) :
    ∫ x, UnitAddTorus.mFourier n x ∂torusHaar ν = 0 := by
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.1 hn
  have hs : (n s₀ : ℝ) ≠ 0 := by exact_mod_cast hs₀
  -- a translation that changes the sign of the monomial
  set b : Fin ν → ℝ := Pi.single s₀ (2 * (n s₀ : ℝ))⁻¹ with hb
  have h1 : UnitAddTorus.mFourier n (torusLine b 0 0) = -1 := by
    rw [mFourier_torusLine]
    have h2 : ∑ s, (n s : ℝ) * b s = 1 / 2 := by
      rw [Finset.sum_eq_single s₀]
      · rw [hb, Pi.single_eq_same]; field_simp
      · intro s _ hs'; rw [hb, Pi.single_eq_of_ne hs', mul_zero]
      · simp
    rw [h2]
    have h3 : (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = Real.pi * Complex.I := by
      push_cast; ring
    rw [h3, Complex.exp_pi_mul_I]
    simp
  have hmul : ∀ x, UnitAddTorus.mFourier n (x + torusLine b 0 0) =
      -UnitAddTorus.mFourier n x := by
    intro x
    have : UnitAddTorus.mFourier n (x + torusLine b 0 0) =
        UnitAddTorus.mFourier n x * UnitAddTorus.mFourier n (torusLine b 0 0) := by
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, AddCircle.fourier_apply,
        smul_add, AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]
    rw [this, h1, mul_neg_one]
  have h4 := integral_add_right_eq_self (μ := torusHaar ν)
    (fun x => UnitAddTorus.mFourier n x) (torusLine b 0 0)
  simp only [hmul, integral_neg] at h4
  exact self_eq_neg.1 h4.symm

/-- Outside finitely many resonances the time averages of a trigonometric polynomial along a line
tend to its mean. -/
theorem exists_resonances_of_mem_span {p : C(UnitAddTorus (Fin ν), ℂ)}
    (hp : p ∈ Submodule.span ℂ (range (UnitAddTorus.mFourier (d := Fin ν)))) :
    ∃ K : Finset (Fin ν → ℤ), 0 ∉ K ∧ ∀ a b : Fin ν → ℝ, (∀ n ∈ K, ∑ s, n s * b s ≠ 0) →
      Tendsto (fun S : ℝ => (S : ℂ)⁻¹ * ∫ t in (0 : ℝ)..S, p (torusLine a b t)) atTop
        (𝓝 (∫ x, p x ∂torusHaar ν)) := by
  classical
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨n, rfl⟩ := hp
    rcases eq_or_ne n 0 with rfl | hn
    · refine ⟨∅, by simp, fun a b _ => ?_⟩
      simp only [UnitAddTorus.mFourier_zero, one_apply, integral_const, probReal_univ,
        one_smul, intervalIntegral.integral_const, sub_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
      have : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
      simp [this]
    · refine ⟨{n}, by simpa using hn.symm, fun a b hb => ?_⟩
      have hb' : ∑ s, (n s : ℝ) * b s ≠ 0 := hb n (by simp)
      rw [integral_mFourier_eq_zero hn]
      set c : ℂ := 2 * Real.pi * Complex.I * ((∑ s, n s * b s : ℝ) : ℂ) with hc
      have hc0 : c ≠ 0 := by
        have : ((∑ s, n s * b s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hb'
        have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        rw [hc]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) this
      have hre : ∀ S : ℝ, ‖Complex.exp (c * S)‖ = 1 := by
        intro S
        have : c * S = ((2 * Real.pi * (∑ s, n s * b s) * S : ℝ) : ℂ) * Complex.I := by
          rw [hc]; push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      have hre' : ‖Complex.exp (2 * Real.pi * Complex.I * ((∑ s, n s * a s : ℝ) : ℂ))‖ = 1 := by
        have : 2 * Real.pi * Complex.I * ((∑ s, n s * a s : ℝ) : ℂ) =
            ((2 * Real.pi * (∑ s, n s * a s) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      have hlim : Tendsto (fun S : ℝ => S⁻¹ * (2 / ‖c‖)) atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.mul_const (2 / ‖c‖)
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
      simp only [mFourier_torusLine]
      rw [intervalIntegral.integral_const_mul, ← hc, integral_exp_mul_complex hc0, norm_mul,
        norm_mul, hre', one_mul, norm_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hS.le]
      gcongr
      calc _ ≤ ‖Complex.exp (c * S)‖ + ‖Complex.exp (c * ((0 : ℝ) : ℂ))‖ := norm_sub_le _ _
        _ = 2 := by rw [hre, hre]; norm_num
  | zero => exact ⟨∅, by simp, fun a b _ => by simp⟩
  | add p p' _ _ ih ih' =>
    obtain ⟨K, hK, h⟩ := ih
    obtain ⟨K', hK', h'⟩ := ih'
    refine ⟨K ∪ K', by simp [hK, hK'], fun a b hb => ?_⟩
    have h1 := (h a b fun n hn => hb n (Finset.mem_union_left _ hn)).add
      (h' a b fun n hn => hb n (Finset.mem_union_right _ hn))
    have hi : ∀ f : C(UnitAddTorus (Fin ν), ℂ), Integrable (fun x => f x) (torusHaar ν) :=
      fun f => f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp only [add_apply]
    rw [integral_add (hi p) (hi p')]
    refine h1.congr fun S => ?_
    rw [intervalIntegral.integral_add, mul_add]
    · exact (p.continuous.comp (continuous_torusLine a b)).intervalIntegrable _ _
    · exact (p'.continuous.comp (continuous_torusLine a b)).intervalIntegrable _ _
  | smul c p _ ih =>
    obtain ⟨K, hK, h⟩ := ih
    refine ⟨K, hK, fun a b hb => ?_⟩
    have h1 := (h a b hb).const_mul c
    simp only [smul_apply, smul_eq_mul]
    rw [integral_const_mul]
    refine h1.congr fun S => ?_
    rw [intervalIntegral.integral_const_mul]; ring

/-- Outside finitely many resonances every line of the unit torus enters a given neighbourhood of
zero at a positive time. -/
theorem exists_resonances_unit {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : Finset (Fin ν → ℤ), 0 ∉ K ∧ ∀ a b : Fin ν → ℝ, (∀ n ∈ K, ∑ s, n s * b s ≠ 0) →
      ∃ t > 0, dist (torusLine a b t) 0 < δ := by
  -- the bump and its mean
  set g : UnitAddTorus (Fin ν) → ℝ := fun x => max 0 (δ - dist x 0) with hg
  have hgc : Continuous g := by rw [hg]; fun_prop
  set m : ℝ := ∫ x, g x ∂torusHaar ν with hm
  have hm0 : 0 < m := by
    refine hgc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0)
      (HasCompactSupport.of_compactSpace _) (fun x => le_max_left _ _) ?_
    simp [hg, hδ.ne', hδ.le]
  let G : C(UnitAddTorus (Fin ν), ℂ) := ⟨fun x => (g x : ℂ), Complex.continuous_ofReal.comp hgc⟩
  have hGm : ∫ x, G x ∂torusHaar ν = (m : ℂ) := by
    rw [hm]; exact integral_ofReal
  have hG : G ∈ (Submodule.span ℂ (range (UnitAddTorus.mFourier (d := Fin ν)))).topologicalClosure
      := by rw [UnitAddTorus.span_mFourier_closure_eq_top]; trivial
  obtain ⟨p, hp, hpG⟩ := Metric.mem_closure_iff.1 hG (m / 4) (by positivity)
  obtain ⟨K, hK, h⟩ := exists_resonances_of_mem_span hp
  have hpG' : ∀ x, ‖p x - G x‖ ≤ m / 4 := by
    intro x
    rw [← dist_eq_norm, dist_comm]
    exact (ContinuousMap.dist_apply_le_dist x).trans hpG.le
  refine ⟨K, hK, fun a b hb => ?_⟩
  by_contra hcon
  push Not at hcon
  have h1 : ∀ t > 0, ‖p (torusLine a b t)‖ ≤ m / 4 := by
    intro t ht
    have h2 : G (torusLine a b t) = 0 := by
      have : g (torusLine a b t) = 0 := by
        rw [hg]; exact max_eq_left (by linarith [hcon t ht])
      change ((g (torusLine a b t) : ℝ) : ℂ) = 0
      rw [this]; simp
    simpa [h2] using hpG' (torusLine a b t)
  have h3 : ‖∫ x, p x ∂torusHaar ν‖ ≤ m / 4 := by
    refine le_of_tendsto (h a b hb).norm ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
    have h4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := S)
      (f := fun t => p (torusLine a b t)) (C := m / 4) fun t ht => by
        rw [uIoc_of_le hS.le] at ht; exact h1 t ht.1
    rw [sub_zero, abs_of_pos hS] at h4
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hS.le,
      inv_mul_le_iff₀ hS]
    linarith
  have hi : ∀ f : C(UnitAddTorus (Fin ν), ℂ), Integrable (fun x => f x) (torusHaar ν) :=
    fun f => f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h5 : ‖∫ x, p x ∂torusHaar ν - ∫ x, G x ∂torusHaar ν‖ ≤ m / 4 := by
    rw [← integral_sub (hi p) (hi G)]
    simpa using norm_integral_le_of_norm_le_const (μ := torusHaar ν)
      (Eventually.of_forall hpG')
  have h6 : ‖(m : ℂ)‖ = m := by rw [Complex.norm_real, Real.norm_of_nonneg hm0.le]
  have h7 := norm_sub_le (∫ x, p x ∂torusHaar ν) (∫ x, p x ∂torusHaar ν - ∫ x, G x ∂torusHaar ν)
  rw [sub_sub_cancel, hGm, h6, ← hGm] at h7
  linarith

/-- A small distance on the unit torus is a small distance to a lattice point. -/
theorem abs_sub_round_lt {c : Fin ν → ℝ} {δ : ℝ}
    (h : dist (fun s => (c s : UnitAddCircle) : UnitAddTorus (Fin ν)) 0 < δ) (s : Fin ν) :
    |c s - round (c s)| < δ := by
  have h1 := (dist_le_pi_dist (fun s => (c s : UnitAddCircle) : UnitAddTorus (Fin ν)) 0 s).trans_lt h
  rwa [Pi.zero_apply, dist_zero_right, UnitAddCircle.norm_eq] at h1

end Torus

/-- A finite list of resonances decides whether a line on a torus visits a given ball: outside the
finitely many hyperplanes every line enters the ball at arbitrarily late times. -/
theorem exists_finite_resonances {ν : ℕ} (P : Fin ν → ℝ) (hP : ∀ s, 0 < P s)
    (x₀ : EuclideanSpace ℝ (Fin ν)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ K : Finset (Fin ν → ℤ), 0 ∉ K ∧ ∀ x u : EuclideanSpace ℝ (Fin ν),
      (∀ n ∈ K, ∑ s, n s * (u s / P s) ≠ 0) → ∀ T : ℝ, ∃ t > T, ∃ n : Fin ν → ℤ,
        ‖x + t • u - x₀ - WithLp.toLp 2 (fun s => n s * P s)‖ < ρ := by
  have hS : 0 < ∑ s, P s + 1 := by
    have := Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) => (hP s).le
    linarith
  obtain ⟨K, hK, h⟩ := exists_resonances_unit (ν := ν) (δ := ρ / (∑ s, P s + 1)) (by positivity)
  refine ⟨K, hK, fun x u hu T => ?_⟩
  obtain ⟨t, ht, hd⟩ := h (fun s => (x s + T * u s - x₀ s) / P s) (fun s => u s / P s) hu
  refine ⟨T + t, by linarith, fun s => round ((x s + T * u s - x₀ s) / P s + t * (u s / P s)), ?_⟩
  refine (norm_le_sum_abs _).trans_lt ?_
  have h1 : ∀ s, |(x + (T + t) • u - x₀ - WithLp.toLp 2 (fun s =>
      (round ((x s + T * u s - x₀ s) / P s + t * (u s / P s)) : ℝ) * P s)
        : EuclideanSpace ℝ (Fin ν)) s| ≤ ρ / (∑ s, P s + 1) * P s := by
    intro s
    have h2 := abs_sub_round_lt hd s
    have h3 : (x + (T + t) • u - x₀ - WithLp.toLp 2 (fun s =>
        (round ((x s + T * u s - x₀ s) / P s + t * (u s / P s)) : ℝ) * P s)
          : EuclideanSpace ℝ (Fin ν)) s =
        ((x s + T * u s - x₀ s) / P s + t * (u s / P s) -
          round ((x s + T * u s - x₀ s) / P s + t * (u s / P s))) * P s := by
      have := (hP s).ne'
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sub_mul]
      congr 1
      field_simp
      ring
    rw [h3, abs_mul, abs_of_pos (hP s)]
    exact mul_le_mul_of_nonneg_right h2.le (hP s).le
  calc _ ≤ ∑ s, ρ / (∑ s, P s + 1) * P s := Finset.sum_le_sum fun s _ => h1 s
    _ = ρ * (∑ s, P s) / (∑ s, P s + 1) := by rw [← Finset.mul_sum]; ring
    _ < ρ := by rw [div_lt_iff₀ hS]; nlinarith

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν)

/-! ### Recurrence -/

/-- Straight motion on the torus is recurrent. -/
theorem exists_recurrence (w : Conf ι ν) {η : ℝ} (hη : 0 < η) (T : ℝ) :
    ∃ t > T, ∃ N : ι → Fin ν → ℤ, ‖t • w - (fun i => M.shiftVec (N i) : Conf ι ν)‖ < η := by
  have hP := fun s => M.period_pos s
  have hS : 0 < ∑ s, M.period s + 1 := by
    have := Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) => (hP s).le
    linarith
  set δ : ℝ := η / (∑ s, M.period s + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  let x : ι → UnitAddTorus (Fin ν) := fun i s => ((w i s / M.period s : ℝ) : UnitAddCircle)
  have h1 : MapClusterPt 0 atTop (fun k : ℕ => k • x) := mapClusterPt_zero_atTop_nsmul x
  obtain ⟨k, hk, hkT⟩ := ((h1.frequently (Metric.ball_mem_nhds 0 hδ0)).and_eventually
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop T)).exists
  refine ⟨k, hkT, fun i s => round ((k : ℝ) * (w i s / M.period s)), ?_⟩
  rw [pi_norm_lt_iff hη]
  intro i
  refine (norm_le_sum_abs _).trans_lt ?_
  have h2 : ∀ s, |(k : ℝ) * (w i s / M.period s) - round ((k : ℝ) * (w i s / M.period s))| < δ := by
    refine abs_sub_round_lt (c := fun s => (k : ℝ) * (w i s / M.period s)) ?_
    have h3 : (fun s => (((k : ℝ) * (w i s / M.period s) : ℝ) : UnitAddCircle) :
        UnitAddTorus (Fin ν)) = (k • x) i := by
      funext s
      change _ = k • ((w i s / M.period s : ℝ) : UnitAddCircle)
      rw [← nsmul_eq_mul]
      rfl
    rw [h3]
    exact (dist_le_pi_dist (k • x) 0 i).trans_lt hk
  have h4 : ∀ s, |(((k : ℝ) • w - (fun i => M.shiftVec fun s =>
      round ((k : ℝ) * (w i s / M.period s)) : Conf ι ν)) i) s| ≤ δ * M.period s := by
    intro s
    have h5 : (((k : ℝ) • w - (fun i => M.shiftVec fun s =>
        round ((k : ℝ) * (w i s / M.period s)) : Conf ι ν)) i) s =
        ((k : ℝ) * (w i s / M.period s) - round ((k : ℝ) * (w i s / M.period s))) *
          M.period s := by
      have := (hP s).ne'
      simp only [Pi.sub_apply, Pi.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        shiftVec, sub_mul]
      congr 1
      field_simp
    rw [h5, abs_mul, abs_of_pos (hP s)]
    exact mul_le_mul_of_nonneg_right (h2 s).le (hP s).le
  calc _ ≤ ∑ s, δ * M.period s := Finset.sum_le_sum fun s _ => h4 s
    _ = η * (∑ s, M.period s) / (∑ s, M.period s + 1) := by rw [← Finset.mul_sum, hδ]; ring
    _ < η := by rw [div_lt_iff₀ hS]; nlinarith

variable {M}

/-- The relative position in terms of the relative projection. -/
theorem urel_eq (e : M.Symbol) (q : Conf ι ν) (n : Fin ν → ℤ) :
    M.urel q e.i e.j e.ε n = e.relVel q - M.shiftVec n := by
  ext s; rfl

/-- Lattice translations of the balls change the relative position by a lattice vector. -/
theorem relVel_shift (e : M.Symbol) (N : ι → Fin ν → ℤ) :
    e.relVel (fun i => M.shiftVec (N i)) =
      M.shiftVec fun s => N e.i s - (e.ε s : ℤ) * N e.j s := by
  ext s
  rw [relVel_apply]
  simp only [shiftVec]
  push_cast
  ring

/-- An admissible configuration stays outside the cylinders after a lattice translation. -/
theorem UAdmissible.le_norm_shift {q : Conf ι ν} (h : M.UAdmissible q) (e : M.Symbol)
    (N : ι → Fin ν → ℤ) (n : Fin ν → ℤ) :
    2 * M.radius ≤ ‖e.relVel (q - fun i => M.shiftVec (N i)) - M.shiftVec n‖ := by
  have h1 := h e.i e.j e.ne e.ε e.parity fun s => n s + (N e.i s - (e.ε s : ℤ) * N e.j s)
  rw [urel_eq] at h1
  convert h1 using 2
  rw [map_sub, relVel_shift]
  ext s
  simp only [shiftVec, PiLp.sub_apply]
  push_cast
  ring

/-- A straight half-line of admissible configurations cannot start at the boundary of a cylinder
with a velocity that points strictly away from it. -/
theorem not_ray_of_outgoing (e : M.Symbol) (n : Fin ν → ℤ) {q₀ w : Conf ι ν}
    (hq : ‖e.relVel q₀ - M.shiftVec n‖ = 2 * M.radius)
    (hw : 0 < inner ℝ (e.relVel q₀ - M.shiftVec n) (e.relVel w)) :
    ¬ ∀ t ≥ (0 : ℝ), M.UAdmissible (q₀ + t • w) := by
  intro hadm
  have hr := M.radius_pos
  set y := e.relVel q₀ - M.shiftVec n with hy
  -- the point slightly before the contact lies strictly inside
  obtain ⟨δ, hδ, hin⟩ : ∃ δ > (0 : ℝ), ‖y + (-δ) • e.relVel w‖ < 2 * M.radius := by
    set A := inner ℝ y (e.relVel w) with hA
    set B := ‖e.relVel w‖ ^ 2 with hB
    have hB0 : 0 ≤ B := by positivity
    refine ⟨A / (B + 1), by positivity, ?_⟩
    rw [← sq_lt_sq₀ (norm_nonneg _) (by positivity), norm_add_smul_sq, hq, ← hA, ← hB]
    have h1 : 0 < A / (B + 1) := by positivity
    have h2 : A / (B + 1) * B < A := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    nlinarith [mul_pos h1 hw, mul_lt_mul_of_pos_left h2 h1]
  -- this is an open condition
  have hopen : IsOpen {q : Conf ι ν | ‖e.relVel q - M.shiftVec n‖ < 2 * M.radius} :=
    isOpen_lt (((LinearMap.continuous_of_finiteDimensional e.relVel).sub continuous_const).norm)
      continuous_const
  have hmem : q₀ + (-δ) • w ∈ {q : Conf ι ν | ‖e.relVel q - M.shiftVec n‖ < 2 * M.radius} := by
    have : e.relVel (q₀ + (-δ) • w) - M.shiftVec n = y + (-δ) • e.relVel w := by
      rw [map_add, map_smul, hy]; abel
    change ‖_‖ < _
    rw [this]; exact hin
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hopen _ hmem
  obtain ⟨t, ht, N, hN⟩ := M.exists_recurrence w hη δ
  have h3 : q₀ + (t - δ) • w - (fun i => M.shiftVec (N i)) ∈ Metric.ball (q₀ + (-δ) • w) η := by
    rw [Metric.mem_ball, dist_eq_norm]
    convert hN using 2
    rw [sub_smul, neg_smul]; abel
  exact absurd (hball h3) (not_lt.2 ((hadm (t - δ) (by linarith)).le_norm_shift e N n))

/-! ### Collisions -/

/-- The mass inner product with a combination of the generators. -/
theorem mInner_sum_gen (e : M.Symbol) (w : Conf ι ν) (z : EuclideanSpace ℝ (Fin ν)) :
    M.massInner w (∑ s, z s • e.gen s) = inner ℝ z (e.relVel w) := by
  rw [← massForm_apply, map_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, massForm_apply, mInner_gen, ← relVel_apply]
  simp [mul_comm]

/-- A reflected velocity differs from the incoming one and points strictly outward. -/
theorem UCollision.outgoing {q v : ℝ → Conf ι ν} {t : ℝ} {e : M.Symbol} {vm : Conf ι ν}
    (h : M.UCollision q v t e vm) :
    v t ≠ vm ∧ ∃ n, ‖e.relVel (q t) - M.shiftVec n‖ = 2 * M.radius ∧
      0 < inner ℝ (e.relVel (q t) - M.shiftVec n) (e.relVel (v t)) := by
  obtain ⟨n, hact, hneg, hv⟩ := h
  set g : Conf ι ν := ∑ s, M.urel (q t) e.i e.j e.ε n s • e.gen s with hg
  set u := M.unormal (q t) e n with hu
  have hug : u = (M.massNorm g)⁻¹ • g := rfl
  have hu0 : u ≠ 0 := by
    intro h0; rw [h0, mInner_zero_right] at hneg; exact lt_irrefl _ hneg
  have hg0 : g ≠ 0 := by
    intro h0; rw [hug, h0, smul_zero] at hu0; exact hu0 rfl
  have hN : 0 < M.massNorm g := Real.sqrt_pos.2 (mInner_self_pos hg0)
  have huu : M.massInner u u = 1 := by
    rw [hug, mInner_smul_left, mInner_smul_right]
    have : M.massInner g g = M.massNorm g * M.massNorm g :=
      (Real.mul_self_sqrt (mInner_self_nonneg g)).symm
    rw [this]
    field_simp
  have hpos : 0 < M.massInner (v t) u := by
    rw [hv, reflect, mInner_sub_left, mInner_smul_left, huu]; linarith
  refine ⟨fun h0 => by rw [h0] at hpos; linarith, n, ?_, ?_⟩
  · rw [← urel_eq]; exact ((hact e n).2 ⟨rfl, rfl⟩).2
  · rw [hug, mInner_smul_right, hg, mInner_sum_gen, urel_eq] at hpos
    exact pos_of_mul_pos_right hpos (inv_nonneg.2 hN.le)

/-- Without collisions the motion is straight. -/
theorem ray_of_symbolsOn_eq_empty {q v : ℝ → Conf ι ν} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hreg : M.IsURegularTrajectoryOn (Ici 0) q v) (h : M.symbolsOn (Ioi t₀) q v = ∅) :
    ∀ t ≥ t₀, v t = v t₀ ∧ q t = q t₀ + (t - t₀) • v t₀ := by
  have hloc : ∀ t ∈ Ici t₀, ∃ ε > 0, ∀ u ∈ Ici t₀, |u - t| < ε →
      v u = v t ∧ q u = q t + (u - t) • v t := by
    intro t ht
    obtain ⟨_, vm, ε, hε, h1, h2, h3⟩ := hreg t (ht₀.trans ht)
    refine ⟨ε, hε, fun u hu hut => ?_⟩
    rw [abs_lt] at hut
    rcases le_or_gt t u with htu | htu
    · exact h2 u ⟨htu, by linarith⟩
    have hv : v t = vm := by
      rcases h3 with h3 | ⟨e, he⟩
      · exact h3.1
      have : e ∈ M.symbolsOn (Ioi t₀) q v :=
        ⟨t, lt_of_le_of_lt hu htu, vm, ⟨ε, hε, fun u hu => (h1 u hu).1⟩, he⟩
      rw [h] at this; exact this.elim
    rw [hv]
    exact h1 u ⟨by linarith, htu⟩
  let f : Ici t₀ → Conf ι ν × Conf ι ν := fun t => (v t, q t - (t : ℝ) • v t)
  have hf : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    obtain ⟨ε, hε, h1⟩ := hloc t t.2
    refine Metric.eventually_nhds_iff.2 ⟨ε, hε, fun u hu => ?_⟩
    obtain ⟨h2, h3⟩ := h1 u u.2 hu
    refine Prod.ext h2 ?_
    change q u - (u : ℝ) • v u = q t - (t : ℝ) • v t
    rw [h2, h3, sub_smul]; abel
  have : PreconnectedSpace (Ici t₀) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ici
  intro t ht
  have h4 := hf.apply_eq_of_preconnectedSpace ⟨t, ht⟩ ⟨t₀, self_mem_Ici⟩
  have h5 : v t = v t₀ := congrArg Prod.fst h4
  have h6 : q t - t • v t = q t₀ - t₀ • v t₀ := congrArg Prod.snd h4
  refine ⟨h5, ?_⟩
  rw [h5] at h6
  rw [sub_smul, eq_add_of_sub_eq h6]; abel

variable (M)

/-- A regular forward half-orbit whose collisions stop is free from the beginning. -/
theorem free_of_eventually_free (hν : 2 ≤ ν) (q v : ℝ → Conf ι ν)
    (hreg : M.IsURegularTrajectoryOn (Ici 0) q v) (T : ℝ) (hT : M.symbolsOn (Ioi T) q v = ∅) :
    M.symbolsOn (Ioi 0) q v = ∅ := by
  by_contra hne
  -- the set of the collision times
  set A : Set ℝ := {t | 0 < t ∧ ∃ e vm, (∃ ε > 0, ∀ u ∈ Ioo (t - ε) t, v u = vm) ∧
    M.UCollision q v t e vm} with hA
  have hAne : A.Nonempty := by
    obtain ⟨e, t, ht, vm, h1, h2⟩ := Set.ne_empty_iff_nonempty.1 hne
    exact ⟨t, ht, e, vm, h1, h2⟩
  have hAT : ∀ t ∈ A, t ≤ T := by
    rintro t ⟨_, e, vm, h1, h2⟩
    by_contra hlt
    have : e ∈ M.symbolsOn (Ioi T) q v := ⟨t, not_le.1 hlt, vm, h1, h2⟩
    rw [hT] at this; exact this
  have hbdd : BddAbove A := ⟨T, hAT⟩
  set t₀ := sSup A with ht₀
  have ht₀0 : 0 < t₀ := by
    obtain ⟨t, ht⟩ := hAne
    exact ht.1.trans_le (le_csSup hbdd ht)
  -- the last collision exists, since collision times are isolated
  have hmem : t₀ ∈ A := by
    obtain ⟨_, vm, ε, hε, h1, _⟩ := hreg t₀ ht₀0.le
    obtain ⟨t, ht, hlt⟩ := exists_lt_of_lt_csSup hAne (show t₀ - ε < sSup A by linarith)
    rcases (le_csSup hbdd ht).eq_or_lt with h | h
    · rwa [ht₀, ← h]
    exfalso
    obtain ⟨_, e, vm', ⟨ε', hε', h2⟩, hc⟩ := ht
    set u := max (t - ε' / 2) ((t₀ - ε + t) / 2) with hu
    have hut : u < t := max_lt (by linarith) (by linarith)
    have hu1 : t - ε' < u := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hu2 : t₀ - ε < u := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    refine hc.outgoing.1 ?_
    rw [(h1 t ⟨hlt, h⟩).1, ← (h1 u ⟨hu2, hut.trans h⟩).1, h2 u ⟨hu1, hut⟩]
  have hray := ray_of_symbolsOn_eq_empty ht₀0.le hreg (by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro e ⟨t, ht, vm, h1, h2⟩
    exact absurd (le_csSup hbdd (show t ∈ A from ⟨ht₀0.trans ht, e, vm, h1, h2⟩)) (not_le.2 ht))
  obtain ⟨_, e, vm, _, hc⟩ := hmem
  obtain ⟨_, n, hn, hpos⟩ := hc.outgoing
  refine not_ray_of_outgoing e n hn hpos fun t ht => ?_
  have h3 := (hray (t₀ + t) (by linarith)).2
  rw [add_sub_cancel_left] at h3
  rw [← h3]
  exact (hreg (t₀ + t) (by simp only [mem_Ici]; linarith)).1

/-! ### Resonant velocities -/

variable {M}

/-- The resonance functional of a symbol and a frequency. -/
noncomputable def resForm (e : M.Symbol) (n : Fin ν → ℤ) : Conf ι ν →ₗ[ℝ] ℝ where
  toFun w := ∑ s, n s * (e.relVel w s / M.period s)
  map_add' u w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [map_add, PiLp.add_apply]; ring
  map_smul' c w := by
    rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_smul, PiLp.smul_apply, smul_eq_mul]; ring

theorem resForm_apply (e : M.Symbol) (n : Fin ν → ℤ) (w : Conf ι ν) :
    resForm e n w = ∑ s, n s * (e.relVel w s / M.period s) := by unfold resForm; rfl

/-- A nonzero frequency gives a nonzero functional of the relative velocity. -/
theorem exists_resForm_ne_zero {n : Fin ν → ℤ} (hn : n ≠ 0) :
    ∃ z : EuclideanSpace ℝ (Fin ν), ∀ (e : M.Symbol) (w : Conf ι ν), e.relVel w = z →
      resForm e n w ≠ 0 := by
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.1 hn
  refine ⟨EuclideanSpace.single s₀ 1, fun e w hw => ?_⟩
  have h1 : (n s₀ : ℝ) ≠ 0 := by exact_mod_cast hs₀
  have h2 := (M.period_pos s₀).ne'
  rw [resForm_apply, hw, Finset.sum_eq_single s₀]
  · simpa using ⟨by exact_mod_cast hs₀, h2⟩
  · intro s _ hs; simp [hs]
  · simp

variable (M) in
/-- The velocity of a half-orbit with finitely many collisions is resonant for every symbol. -/
theorem exists_resonances_of_free (hν : 2 ≤ ν) :
    ∃ K : Finset (Fin ν → ℤ), 0 ∉ K ∧ ∀ q v : ℝ → Conf ι ν,
      M.IsURegularTrajectoryOn (Ici 0) q v → ∀ T : ℝ, M.symbolsOn (Ioi T) q v = ∅ →
        ∀ e : M.Symbol, ∃ n ∈ K, resForm e n (v 0) = 0 := by
  have hr := M.radius_pos
  obtain ⟨K, hK, h⟩ := exists_finite_resonances M.period M.period_pos 0
    (show 0 < 2 * M.radius by linarith)
  refine ⟨K, hK, fun q v hreg T hT e => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht, n, hn⟩ := h (e.relVel (q 0)) (e.relVel (v 0))
    (fun n hn => by rw [← resForm_apply]; exact hcon n hn) 0
  have hray := ray_of_symbolsOn_eq_empty le_rfl hreg
    (M.free_of_eventually_free hν q v hreg T hT) t ht.le
  have h1 := (hreg t ht.le).1 e.i e.j e.ne e.ε e.parity n
  rw [urel_eq, hray.2, sub_zero, map_add, map_smul] at h1
  rw [sub_zero] at hn
  exact absurd hn (not_lt.2 h1)

/-- Two functionals that are independent on a subspace cut out codimension two. -/
theorem finrank_inf_ker_add_two_le (V : Submodule ℝ (Conf ι ν)) (f g : Conf ι ν →ₗ[ℝ] ℝ)
    {w₁ w₂ : Conf ι ν} (h₁ : w₁ ∈ V) (h₂ : w₂ ∈ V) (hf : f w₁ ≠ 0) (hg₁ : g w₁ = 0)
    (hg : g w₂ ≠ 0) :
    Module.finrank ℝ ↥(V ⊓ (LinearMap.ker f ⊓ LinearMap.ker g)) + 2 ≤ Module.finrank ℝ V := by
  set φ : V →ₗ[ℝ] ℝ × ℝ := (f.prod g).comp V.subtype with hφ
  have hsurj : LinearMap.range φ = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨a, b⟩
    refine ⟨((a - b / g w₂ * f w₂) / f w₁) • ⟨w₁, h₁⟩ + (b / g w₂) • ⟨w₂, h₂⟩, ?_⟩
    ext
    · simp [hφ]; field_simp; ring
    · simp [hφ, hg₁]; field_simp
  have h1 := φ.finrank_range_add_finrank_ker
  rw [hsurj, finrank_top, Module.finrank_prod, Module.finrank_self] at h1
  have h2 : V ⊓ (LinearMap.ker f ⊓ LinearMap.ker g) = (LinearMap.ker φ).map V.subtype := by
    ext w
    simp [hφ, and_left_comm]
  rw [h2, Submodule.finrank_map_subtype_eq]
  omega

/-- A velocity in `𝒵` for which one ball moves relative to all others. -/
theorem exists_single_relVel (a : ι) (z : EuclideanSpace ℝ (Fin ν)) :
    ∃ w ∈ M.velSpace, ∀ e : M.Symbol, e.ε = 1 →
      (e.i = a → e.relVel w = z) ∧ (e.i ≠ a → e.j ≠ a → e.relVel w = 0) := by
  have hm : 0 < ∑ i, M.mass i := Finset.sum_pos (fun i _ => M.mass_pos i) ⟨a, Finset.mem_univ a⟩
  refine ⟨fun i => (if i = a then z else 0) - (M.mass a / ∑ i, M.mass i) • z, fun s _ => ?_,
    fun e he => ⟨fun h => ?_, fun h h' => ?_⟩⟩
  · have h1 : ∀ i, M.mass i * ((if i = a then z else 0) - (M.mass a / ∑ i, M.mass i) • z) s =
        (if i = a then M.mass a * z s else 0) - M.mass i * (M.mass a / (∑ i, M.mass i) * z s) := by
      intro i
      by_cases hi : i = a <;> simp [hi, mul_sub]
    simp only [h1]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_ite_eq' Finset.univ a]
    simp only [Finset.mem_univ, ite_true]
    field_simp
    ring
  · have h2 : e.j ≠ a := fun h2 => e.ne (h.trans h2.symm)
    ext s
    simp [relVel_apply, he, h, h2]
  · ext s
    simp [relVel_apply, he, h, h']

variable (M)

/-- Lemma 4.1: for three or more balls, the velocities of the regular forward half-orbits with
finitely many collisions lie in finitely many subspaces of codimension at least two. -/
theorem exists_free_ray_subspaces (hν : 2 ≤ ν) (hN : 3 ≤ Fintype.card ι) :
    ∃ 𝓗 : Set (Submodule ℝ (Conf ι ν)), 𝓗.Finite ∧
      (∀ H ∈ 𝓗, H ≤ M.velSpace ∧ Module.finrank ℝ H + 2 ≤ Module.finrank ℝ M.velSpace) ∧
      ∀ q v : ℝ → Conf ι ν, M.IsURegularTrajectoryOn (Ici 0) q v → v 0 ∈ M.velSpace →
        ∀ T : ℝ, M.symbolsOn (Ioi T) q v = ∅ → ∃ H ∈ 𝓗, v 0 ∈ H := by
  obtain ⟨K, hK, h⟩ := M.exists_resonances_of_free hν
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.1 hN
  let e : M.Symbol := ⟨a, b, 1, hab, fun _ _ => rfl⟩
  let e' : M.Symbol := ⟨b, c, 1, hbc, fun _ _ => rfl⟩
  refine ⟨(fun p : (Fin ν → ℤ) × (Fin ν → ℤ) =>
    M.velSpace ⊓ (LinearMap.ker (resForm e p.1) ⊓ LinearMap.ker (resForm e' p.2))) ''
      (K ×ˢ K : Finset _), (Finset.finite_toSet _).image _, ?_, ?_⟩
  · rintro _ ⟨⟨n, n'⟩, hn, rfl⟩
    obtain ⟨hn, hn'⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hn)
    refine ⟨inf_le_left, ?_⟩
    obtain ⟨z, hz⟩ := exists_resForm_ne_zero (M := M) (n := n) fun h0 => hK (h0 ▸ hn)
    obtain ⟨z', hz'⟩ := exists_resForm_ne_zero (M := M) (n := n') fun h0 => hK (h0 ▸ hn')
    obtain ⟨w, hw, hw'⟩ := exists_single_relVel (M := M) a z
    refine finrank_inf_ker_add_two_le M.velSpace _ _ hw
      (normalSpace_le e' (lift_mem e' z')) (hz e w ((hw' e rfl).1 rfl)) ?_
      (hz' e' _ (relVel_lift' e' z'))
    rw [resForm_apply, (hw' e' rfl).2 hab.symm hac.symm]
    simp
  · intro q v hreg hv T hT
    obtain ⟨n, hn, h1⟩ := h q v hreg T hT e
    obtain ⟨n', hn', h2⟩ := h q v hreg T hT e'
    exact ⟨_, ⟨(n, n'), Finset.mem_coe.2 (Finset.mem_product.2 ⟨hn, hn'⟩), rfl⟩, hv, h1, h2⟩

/-- An integer combination of the relative velocities of a pair defines a resonance hyperplane. -/
theorem isResonance_resForm (e : M.Symbol) {n : Fin ν → ℤ} (hn : n ≠ 0) :
    M.IsResonance (M.velSpace ⊓ LinearMap.ker (resForm e n)) :=
  Or.inr ⟨e, n, hn, fun v => by rw [Submodule.mem_inf, LinearMap.mem_ker, resForm_apply]⟩

/-- The case of two balls: finitely many proper subspaces, which are resonance hyperplanes. -/
theorem exists_free_ray_hyperplanes (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) :
    ∃ 𝓗 : Set (Submodule ℝ (Conf ι ν)), 𝓗.Finite ∧ (∀ H ∈ 𝓗, H < M.velSpace ∧ M.IsResonance H) ∧
      ∀ q v : ℝ → Conf ι ν, M.IsURegularTrajectoryOn (Ici 0) q v → v 0 ∈ M.velSpace →
        ∀ T : ℝ, M.symbolsOn (Ioi T) q v = ∅ → ∃ H ∈ 𝓗, v 0 ∈ H := by
  obtain ⟨K, hK, h⟩ := M.exists_resonances_of_free hν
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.1 hN
  let e : M.Symbol := ⟨a, b, 1, hab, fun _ _ => rfl⟩
  refine ⟨(fun n => M.velSpace ⊓ LinearMap.ker (resForm e n)) '' K,
    K.finite_toSet.image _, ?_, ?_⟩
  · rintro _ ⟨n, hn, rfl⟩
    have hn0 : n ≠ 0 := fun h0 => hK (h0 ▸ hn)
    obtain ⟨z, hz⟩ := exists_resForm_ne_zero (M := M) hn0
    refine ⟨lt_of_le_of_ne inf_le_left fun h0 => ?_, M.isResonance_resForm e hn0⟩
    have h1 : e.lift z ∈ M.velSpace := normalSpace_le e (lift_mem e z)
    rw [← h0] at h1
    exact hz e _ (relVel_lift' e z) h1.2
  · intro q v hreg hv T hT
    obtain ⟨n, hn, h1⟩ := h q v hreg T hT e
    exact ⟨_, ⟨n, hn, rfl⟩, hv, h1⟩

end Model

end HardBallsBox
