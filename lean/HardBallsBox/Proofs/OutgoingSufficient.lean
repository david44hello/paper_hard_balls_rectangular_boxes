-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.TailBase
public import HardBallsBox.Proofs.NonCoincidence
public import HardBallsBox.Proofs.SingularChart
public import HardBallsBox.Proofs.PhysicalChart
public import HardBallsBox.Proofs.VirtualKernel
public import HardBallsBox.Proofs.Locus
public import HardBallsBox.Proofs.Onsp
public import HardBallsBox.Proofs.PhaseNull
public import HardBallsBox.Proofs.Stable

/-!
# Rich forward orbits of outgoing singular states are almost surely sufficient

The outgoing singular states of a fixed type are, near each of them, the zero set of three analytic
equations with independent derivatives, hence the image of an analytic chart. The states whose word
has a neutral space of dimension larger than one are the zeros of an analytic function on the chart.
For a rich word this function does not vanish on any open part of the section, by the theorem on rich
words and the non-coincidence of the exceptional locus with the singular flow-out. The zero set of
an analytic function that does not vanish identically is a Lebesgue null set.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology Module
open scoped BigOperators ENNReal NNReal ContDiff

namespace Model

namespace Outs

/-! ### Zero sets of analytic functions -/

section Analytic

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [MeasurableSpace K] [BorelSpace K]

/-- The zero set of a function with a nonvanishing derivative is locally a null set. -/
theorem outs_null_hypersurface (μ : Measure K) [μ.IsAddHaarMeasure] {φ : K → ℝ} {x₀ : K}
    (hφ : ContDiffAt ℝ 1 φ x₀) (hd : fderiv ℝ φ x₀ ≠ 0) :
    ∃ O ∈ 𝓝 x₀, μ (O ∩ {x | φ x = 0}) = 0 := by
  set φ' := fderiv ℝ φ x₀ with hφ'
  obtain ⟨e₀, he₀⟩ : ∃ e, φ' e ≠ 0 := by
    by_contra! h
    exact hd (ContinuousLinearMap.ext h)
  set e : K := (φ' e₀)⁻¹ • e₀ with he
  have he1 : φ' e = 1 := by rw [he, map_smul, smul_eq_mul, inv_mul_cancel₀ he₀]
  set Φ : K → K := fun x => x + (φ x - φ' x) • e with hΦ
  have hΦφ : ∀ x, φ' (Φ x) = φ x := by
    intro x
    simp only [hΦ, map_add, map_smul, he1, smul_eq_mul, mul_one]; ring
  have hcd : ContDiffAt ℝ 1 Φ x₀ :=
    contDiffAt_id.add ((hφ.sub φ'.contDiff.contDiffAt).smul contDiffAt_const)
  have hder : HasFDerivAt Φ ((ContinuousLinearEquiv.refl ℝ K : K ≃L[ℝ] K) : K →L[ℝ] K) x₀ := by
    have h1 := (hφ.differentiableAt one_ne_zero).hasFDerivAt
    have h2 := (hasFDerivAt_id x₀).add ((h1.sub φ'.hasFDerivAt).smul_const e)
    refine h2.congr_fderiv ?_
    ext w
    simp [← hφ']
  set Ψ := hcd.localInverse hder one_ne_zero with hΨ
  have hΨd : ∀ᶠ y in 𝓝 (Φ x₀), DifferentiableAt ℝ Ψ y :=
    ((hcd.to_localInverse hder one_ne_zero).eventually (by simp)).mono
      fun y hy => hy.differentiableAt one_ne_zero
  have hinv : ∀ᶠ x in 𝓝 x₀, Ψ (Φ x) = x :=
    (hcd.hasStrictFDerivAt hder one_ne_zero).eventually_left_inverse
  have hS := hcd.continuousAt.eventually hΨd
  refine ⟨_, inter_mem hS hinv, ?_⟩
  have hker : μ (LinearMap.ker φ'.toLinearMap : Set K) = 0 := by
    refine Measure.addHaar_submodule μ _ fun h => he₀ ?_
    have : e₀ ∈ LinearMap.ker φ'.toLinearMap := by rw [h]; trivial
    exact this
  have h3 : μ (Ψ '' ({y | DifferentiableAt ℝ Ψ y} ∩ (LinearMap.ker φ'.toLinearMap : Set K))) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
      (fun y hy => hy.1.differentiableWithinAt) (measure_mono_null inter_subset_right hker)
  refine measure_mono_null ?_ h3
  rintro x ⟨⟨hx1, hx2⟩, hx3⟩
  exact ⟨Φ x, ⟨hx1, (hΦφ x).trans hx3⟩, hx2⟩

/-- An analytic function on a ball that does not vanish identically has a null zero set. -/
theorem outs_null_zeros (μ : Measure K) [μ.IsAddHaarMeasure] {h : K → ℝ} {k₀ : K} {r : ℝ}
    (hh : AnalyticOnNhd ℝ h (Metric.ball k₀ r)) (hne : ∃ y ∈ Metric.ball k₀ r, h y ≠ 0) :
    μ {k ∈ Metric.ball k₀ r | h k = 0} = 0 := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense K
  -- the zero sets of the iterated derivatives at points where the next derivative does not vanish
  have h1 : ∀ e ∈ D, ∀ i : ℕ, μ {k ∈ Metric.ball k₀ r | locusDeriv h e i k = 0 ∧
      fderiv ℝ (locusDeriv h e i) k ≠ 0} = 0 := by
    intro e _ i
    refine measure_null_of_locally_null _ fun x hx => ?_
    obtain ⟨O, hO, hO0⟩ := outs_null_hypersurface μ
      ((locusDeriv_analyticOnNhd hh e i x hx.1).contDiffAt) hx.2.2
    refine ⟨O ∩ {k ∈ Metric.ball k₀ r | locusDeriv h e i k = 0 ∧
      fderiv ℝ (locusDeriv h e i) k ≠ 0}, ?_, ?_⟩
    · exact inter_mem (mem_nhdsWithin_of_mem_nhds hO) self_mem_nhdsWithin
    · refine measure_mono_null ?_ hO0
      rintro k ⟨hk1, hk2⟩
      exact ⟨hk1, hk2.2.1⟩
  have h2 : μ (⋃ e ∈ D, ⋃ i : ℕ, {k ∈ Metric.ball k₀ r | locusDeriv h e i k = 0 ∧
      fderiv ℝ (locusDeriv h e i) k ≠ 0}) = 0 :=
    (measure_biUnion_null_iff hDc).2 fun e he => measure_iUnion_null fun i => h1 e he i
  refine measure_mono_null ?_ h2
  rintro x ⟨hx, hx0⟩
  -- some directional derivative does not vanish at `x`
  obtain ⟨e, he, j, hj⟩ : ∃ e ∈ D, ∃ j, locusDeriv h e j x ≠ 0 := by
    by_contra! hcon
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball x hx
    have h3 : ∀ e ∈ D, ‖e‖ < δ → h (x + e) = 0 := by
      intro e he heδ
      have h4 := locusDeriv_eq_zero_of_forall (s := 1) Metric.isOpen_ball hh (x := x) (e := e)
        (fun θ hθ => hsub ?_) (hcon e he)
      · simpa using h4
      · rw [mem_ball_iff_norm, add_sub_cancel_left, mul_one, norm_smul, Real.norm_of_nonneg hθ.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans_lt heδ
    have h5 : ∀ y ∈ Metric.ball x δ, h y = 0 := by
      intro y hy
      by_contra hy0
      have hcy : ContinuousAt (fun e => h (x + e)) (y - x) := by
        have h6 : ContinuousAt h (x + (y - x)) := by
          rw [add_sub_cancel]; exact (hh y (hsub hy)).continuousAt
        exact ContinuousAt.comp (g := h) (f := fun e => x + e) h6 (by fun_prop)
      have h7 : ∀ᶠ e in 𝓝 (y - x), h (x + e) ≠ 0 :=
        hcy.eventually_ne (by rw [add_sub_cancel]; exact hy0)
      have h8 : ∀ᶠ e : K in 𝓝 (y - x), ‖e‖ < δ :=
        continuous_norm.continuousAt.eventually
          (gt_mem_nhds (by rwa [mem_ball_iff_norm] at hy))
      obtain ⟨e, heD, he⟩ := hDd.inter_nhds_nonempty (h7.and h8)
      exact he.1 (h3 e heD he.2)
    obtain ⟨y, hy, hy0⟩ := hne
    refine hy0 (hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball k₀ r).isPreconnected hx ?_ hy)
    filter_upwards [Metric.ball_mem_nhds x hδ] with y hy using h5 y hy
  classical
  have hex : ∃ j, locusDeriv h e j x ≠ 0 := ⟨j, hj⟩
  set m := Nat.find hex with hm
  have hm1 : locusDeriv h e m x ≠ 0 := Nat.find_spec hex
  have hm0 : m ≠ 0 := fun h0 => by rw [h0] at hm1; exact hm1 hx0
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hmi : locusDeriv h e i x = 0 := by
    by_contra h9
    exact Nat.find_min hex (show i < Nat.find hex by omega) h9
  rw [hi] at hm1
  refine mem_iUnion₂.2 ⟨e, he, mem_iUnion.2 ⟨i, hx, hmi, fun h9 => hm1 ?_⟩⟩
  change fderiv ℝ (locusDeriv h e i) x e = 0
  rw [h9]; rfl

end Analytic

section Section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- On the zero set of analytic equations with a surjective derivative, the zeros of an analytic
function that does not vanish on any open part of it near `x₀` are a null set, near `x₀`, in the
dimension of the zero set. -/
theorem outs_null_section {f : E → F} {g : E → ℝ} {x₀ : E} (hf : ContDiffAt ℝ ω f x₀)
    (h0 : f x₀ = 0) (hsurj : Function.Surjective (fderiv ℝ f x₀)) (hg : ContDiffAt ℝ ω g x₀)
    (hne : ∃ᶠ y in 𝓝 x₀, f y = 0 ∧ g y ≠ 0) {d : ℝ}
    (hdim : d = (finrank ℝ E : ℝ) - finrank ℝ F) :
    ∃ O ∈ 𝓝 x₀, μH[d] {x ∈ O | f x = 0 ∧ g x = 0} = 0 := by
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hst := hf.hasStrictFDerivAt_fderiv hω
  set f' := fderiv ℝ f x₀ with hf'
  have hrange : f'.range = ⊤ := LinearMap.range_eq_top.2 hsurj
  obtain ⟨P, hP⟩ : f'.ker.ClosedComplemented :=
    Submodule.ClosedComplemented.of_finiteDimensional _
  set D : ImplicitFunctionData ℝ E F f'.ker :=
    { leftFun := f
      leftDeriv := f'
      rightFun := P
      rightDeriv := P
      pt := x₀
      hasStrictFDerivAt_leftFun := hst
      hasStrictFDerivAt_rightFun := P.hasStrictFDerivAt
      range_leftDeriv := hrange
      range_rightDeriv := LinearMap.range_eq_of_proj hP
      isCompl_ker := LinearMap.isCompl_of_proj hP } with hD
  set k₀ := P x₀ with hk₀
  set ψ : f'.ker → E := D.implicitFunction (f x₀) with hψ
  have hleft : ∀ᶠ x in 𝓝 x₀, f x = f x₀ ↔ ψ (P x) = x :=
    D.leftFun_eq_iff_implicitFunction
  have hψ0 : ψ k₀ = x₀ := hleft.self_of_nhds.1 rfl
  have hψc : ContDiffAt ℝ ω ψ k₀ := by
    have h1 : ContDiffAt ℝ ω D.implicitFunction.uncurry (D.prodFun D.pt) :=
      D.contDiffAt_implicitFunction hf P.contDiff.contDiffAt hω
    rw [D.prodFun_apply] at h1
    exact ContDiffAt.comp (g := D.implicitFunction.uncurry) (f := fun k => (f x₀, k)) k₀ h1
      (contDiffAt_const.prodMk contDiffAt_id)
  have hh : AnalyticAt ℝ (g ∘ ψ) k₀ :=
    (ContDiffAt.comp k₀ (by rw [hψ0]; exact hg) hψc).analyticAt
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hh.eventually_analyticAt
  obtain ⟨L, t, ht, hL⟩ := (hψc.of_le (by simp)).exists_lipschitzOnWith
  have hcr : ContinuousAt P x₀ := P.continuous.continuousAt
  have hO : ∀ᶠ x in 𝓝 x₀, (f x = f x₀ ↔ ψ (P x) = x) ∧
      P x ∈ Metric.ball k₀ r ∧ P x ∈ t :=
    hleft.and ((hcr.eventually (Metric.ball_mem_nhds k₀ hr)).and (hcr.eventually ht))
  refine ⟨_, hO, ?_⟩
  have hnonzero : ∃ y ∈ Metric.ball k₀ r, (g ∘ ψ) y ≠ 0 := by
    obtain ⟨y, ⟨hy0, hy1⟩, hy2, hy3, -⟩ := (hne.and_eventually hO).exists
    refine ⟨_, hy3, ?_⟩
    rw [Function.comp_apply, hy2.1 (hy0.trans h0.symm)]
    exact hy1
  have hfin : d = (finrank ℝ f'.ker : ℝ) := by
    have h1 := f'.toLinearMap.finrank_range_add_finrank_ker
    have h2 : finrank ℝ (LinearMap.range f'.toLinearMap) = finrank ℝ F := by
      rw [show LinearMap.range f'.toLinearMap = ⊤ from hrange, finrank_top]
    rw [h2] at h1
    rw [hdim, ← h1]; push_cast
    exact add_sub_cancel_left _ _
  have hnull : μH[d] ({k ∈ Metric.ball k₀ r | (g ∘ ψ) k = 0} ∩ t) = 0 := by
    refine measure_mono_null inter_subset_left ?_
    rw [hfin]
    exact outs_null_zeros _ hball hnonzero
  have hd0 : 0 ≤ d := by rw [hfin]; positivity
  have h3 := (hL.mono inter_subset_right).hausdorffMeasure_image_le (s :=
    {k ∈ Metric.ball k₀ r | (g ∘ ψ) k = 0} ∩ t) hd0
  rw [hnull, mul_zero] at h3
  refine measure_mono_null ?_ (nonpos_iff_eq_zero.1 h3)
  rintro x ⟨⟨hx1, hx2, hx3⟩, hx4, hx5⟩
  have hx6 := hx1.1 (hx4.trans h0.symm)
  exact ⟨P x, ⟨⟨hx2, by rw [Function.comp_apply, hx6]; exact hx5⟩, hx3⟩, hx6⟩

end Section

/-! ### The equations of the section -/

section Equations

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

variable (M) in
/-- The types of simple singularities: a tangency with one contact, or a double contact. -/
abbrev OutsKind : Type _ := M.Contact ⊕ (M.Contact × M.Contact)

/-- The two equations of the positions and velocities at a singularity of a given type. -/
@[expose] noncomputable def outsGeom : OutsKind M → Conf ι ν × Conf ι ν → ℝ × ℝ
  | .inl c, z => (‖c.rel z.1‖ ^ 2 - (2 * M.radius) ^ 2, inner ℝ (c.rel z.1) (c.e.relVel z.2))
  | .inr p, z => (‖p.1.rel z.1‖ ^ 2 - (2 * M.radius) ^ 2, ‖p.2.rel z.1‖ ^ 2 - (2 * M.radius) ^ 2)

/-- The state has a simple singularity of the given type. -/
@[expose] def OutsAt : OutsKind M → Conf ι ν × Conf ι ν → Prop
  | .inl c, z => ‖c.rel z.1‖ = 2 * M.radius ∧ inner ℝ (c.rel z.1) (c.e.relVel z.2) = 0 ∧
      c.e.relVel z.2 ≠ 0
  | .inr p, z => ‖p.1.rel z.1‖ = 2 * M.radius ∧ ‖p.2.rel z.1‖ = 2 * M.radius ∧
      LinearIndependent ℝ ![p.1.e.lift (p.1.rel z.1), p.2.e.lift (p.2.rel z.1)] ∧
      0 < inner ℝ (p.1.rel z.1) (p.1.e.relVel z.2) ∧ 0 < inner ℝ (p.2.rel z.1) (p.2.e.relVel z.2)

theorem outs_exists_kind {q V : Conf ι ν} (h : M.SimpleSingular q V) :
    ∃ k : OutsKind M, OutsAt k (q, V) := by
  rcases h with ⟨c, h1, h2, h3⟩ | ⟨c₁, c₂, -, h1, h2, -, h3, h4, h5⟩
  · exact ⟨.inl c, h1.1, h2, h3⟩
  · exact ⟨.inr (c₁, c₂), h1, h2, h3, h4, h5⟩

theorem OutsAt.geom {k : OutsKind M} {z : Conf ι ν × Conf ι ν} (h : OutsAt k z) :
    outsGeom k z = 0 := by
  rcases k with c | ⟨c₁, c₂⟩
  · obtain ⟨h1, h2, -⟩ := h
    simp only [outsGeom, h1, h2, sub_self]; rfl
  · obtain ⟨h1, h2, -⟩ := h
    simp only [outsGeom] at h1 h2 ⊢
    simp only [h1, h2, sub_self]; rfl

variable (M) in
/-- The three equations of the section of the singular states of energy `1/2`. -/
@[expose] noncomputable def outsEq (k : OutsKind M) (z : Conf ι ν × Conf ι ν) : ℝ × ℝ × ℝ :=
  (M.kinetic z.2 - 1 / 2, outsGeom k z)

theorem outs_contDiff_kinetic : ContDiff ℝ ω fun z : Conf ι ν × Conf ι ν => M.kinetic z.2 := by
  unfold kinetic massInner
  refine contDiff_const.mul (ContDiff.sum fun i _ => contDiff_const.mul ?_)
  have h : ContDiff ℝ ω fun z : Conf ι ν × Conf ι ν => z.2 i := by fun_prop
  exact h.inner ℝ h

theorem outs_contDiff_eq (k : OutsKind M) : ContDiff ℝ ω (outsEq M k) := by
  refine (outs_contDiff_kinetic.sub contDiff_const).prodMk ?_
  rcases k with c | ⟨c₁, c₂⟩
  · exact (((c.sing_contDiff_rel).norm_sq ℝ).sub contDiff_const).prodMk
      ((c.sing_contDiff_rel).inner ℝ c.sing_contDiff_relVel)
  · exact (((c₁.sing_contDiff_rel).norm_sq ℝ).sub contDiff_const).prodMk
      (((c₂.sing_contDiff_rel).norm_sq ℝ).sub contDiff_const)

theorem outs_line_kinetic (V w : Conf ι ν) :
    HasDerivAt (fun t : ℝ => M.kinetic (V + t • w)) (M.massInner V w) 0 := by
  have h1 : ∀ t : ℝ, M.kinetic (V + t • w) =
      M.kinetic V + t * M.massInner V w + t ^ 2 * M.kinetic w := by
    intro t
    unfold kinetic
    rw [mInner_add_left, mInner_add_right, mInner_add_right, mInner_smul_left, mInner_smul_right,
      mInner_smul_left, mInner_smul_right, mInner_comm w V]
    ring
  have h2 : HasDerivAt (fun t : ℝ => M.kinetic V + t * M.massInner V w + t ^ 2 * M.kinetic w)
      (0 + 1 * M.massInner V w + (2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1 * M.kinetic w) 0 :=
    ((hasDerivAt_const _ _).add ((hasDerivAt_id (0 : ℝ)).mul_const _)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const _)
  rw [funext h1]
  exact h2.congr_deriv (by simp)

theorem outs_line_rel (c : M.Contact) (q p : Conf ι ν) :
    HasDerivAt (fun t : ℝ => c.rel (q + t • p)) (c.e.relVel p) 0 := by
  have h1 : ∀ t : ℝ, c.rel (q + t • p) = c.rel q + t • c.e.relVel p := c.rel_add_smul q p
  rw [funext h1]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (c.e.relVel p)).const_add (c.rel q)

theorem outs_line_relVel (e : M.Symbol) (V w : Conf ι ν) :
    HasDerivAt (fun t : ℝ => e.relVel (V + t • w)) (e.relVel w) 0 := by
  have h1 : ∀ t : ℝ, e.relVel (V + t • w) = e.relVel V + t • e.relVel w := fun t => by
    rw [map_add, map_smul]
  rw [funext h1]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e.relVel w)).const_add (e.relVel V)

/-- The derivatives of the two equations. -/
@[expose] noncomputable def outsGeomD : OutsKind M → Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν → ℝ × ℝ
  | .inl c, z, ξ => (2 * inner ℝ (c.rel z.1) (c.e.relVel ξ.1),
      inner ℝ (c.rel z.1) (c.e.relVel ξ.2) + inner ℝ (c.e.relVel ξ.1) (c.e.relVel z.2))
  | .inr p, z, ξ => (2 * inner ℝ (p.1.rel z.1) (p.1.e.relVel ξ.1),
      2 * inner ℝ (p.2.rel z.1) (p.2.e.relVel ξ.1))

theorem outs_fderiv_eq (k : OutsKind M) (z ξ : Conf ι ν × Conf ι ν) :
    fderiv ℝ (outsEq M k) z ξ = (M.massInner z.2 ξ.2, outsGeomD k z ξ) := by
  have h1 : HasFDerivAt (outsEq M k) (fderiv ℝ (outsEq M k) z) (z + (0 : ℝ) • ξ) := by
    rw [zero_smul, add_zero]
    exact ((outs_contDiff_eq k).differentiable (by simp) z).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => z + t • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add z
  have h3 : HasDerivAt (fun t : ℝ => outsEq M k (z + t • ξ)) (fderiv ℝ (outsEq M k) z ξ) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := outsEq M k) (f := fun t : ℝ => z + t • ξ) (0 : ℝ) h1 h2
  refine h3.unique ?_
  have hsq : ∀ c : M.Contact, HasDerivAt
      (fun t : ℝ => ‖c.rel (z.1 + t • ξ.1)‖ ^ 2 - (2 * M.radius) ^ 2)
      (2 * inner ℝ (c.rel z.1) (c.e.relVel ξ.1)) 0 := by
    intro c
    have h4 := (outs_line_rel c z.1 ξ.1).norm_sq.sub_const ((2 * M.radius) ^ 2)
    simpa using h4
  refine ((outs_line_kinetic z.2 ξ.2).sub_const (1 / 2)).prodMk ?_
  rcases k with c | ⟨c₁, c₂⟩
  · refine (hsq c).prodMk ?_
    have h4 := (outs_line_rel c z.1 ξ.1).inner ℝ (outs_line_relVel c.e z.2 ξ.2)
    simpa using h4
  · exact (hsq c₁).prodMk (hsq c₂)

/-- The derivative of the three equations is surjective, already on velocities in `𝒵`. -/
theorem outs_surjective {k : OutsKind M} {z : Conf ι ν × Conf ι ν} (h : OutsAt k z)
    (hV : z.2 ∈ M.velSpace) (hK : M.kinetic z.2 = 1 / 2) (a : ℝ × ℝ × ℝ) :
    ∃ ξ : Conf ι ν × Conf ι ν, ξ.2 ∈ M.velSpace ∧ fderiv ℝ (outsEq M k) z ξ = a := by
  have hr := M.radius_pos
  have hE : M.massInner z.2 z.2 = 1 := by unfold kinetic at hK; linarith
  obtain ⟨a₀, a₁, a₂⟩ := a
  rcases k with c | ⟨c₁, c₂⟩
  · obtain ⟨h1, h2, h3⟩ := h
    set y := c.rel z.1 with hy
    set U := c.e.relVel z.2 with hU
    have hy2 : inner ℝ y y = (2 * M.radius) ^ 2 := by rw [real_inner_self_eq_norm_sq, h1]
    have hU2 : inner ℝ U U ≠ 0 := inner_self_ne_zero.2 h3
    refine ⟨(c.e.lift ((a₁ / (2 * (2 * M.radius) ^ 2)) • y + (a₂ / inner ℝ U U) • U),
      a₀ • z.2), M.velSpace.smul_mem _ hV, ?_⟩
    rw [outs_fderiv_eq]
    simp only [outsGeomD, ← hy, ← hU, mInner_smul_right, hE, relVel_lift, map_smul,
      inner_add_right, inner_add_left, real_inner_smul_right, real_inner_smul_left, h2, hy2]
    refine Prod.ext (by simp) (Prod.ext ?_ ?_)
    · simp only [mul_zero, add_zero]; field_simp
    · simp only [mul_zero, zero_add]; field_simp
  · obtain ⟨h1, h2, h3, -, -⟩ := h
    simp only at h1 h2 h3
    set u₁ := c₁.e.lift (c₁.rel z.1) with hu₁
    set u₂ := c₂.e.lift (c₂.rel z.1) with hu₂
    -- the pairings with the two independent normals take arbitrary values
    obtain ⟨p, hp₁, hp₂⟩ : ∃ p : Conf ι ν, M.massInner p u₁ = a₁ / 2 * c₁.e.redMass ∧
        M.massInner p u₂ = a₂ / 2 * c₂.e.redMass := by
      have hu : ∀ x y : ℝ, x • u₁ + y • u₂ = 0 → x = 0 ∧ y = 0 :=
        fun x y hxy => LinearIndependent.pair_iff.1 h3 x y hxy
      have hG : 0 < M.massInner u₁ u₁ * M.massInner u₂ u₂ - M.massInner u₁ u₂ ^ 2 := by
        have h4 : u₂ ≠ 0 := fun h0 => one_ne_zero (hu 0 1 (by rw [h0]; simp)).2
        have h5 : 0 < M.massInner u₂ u₂ := mInner_self_pos h4
        have h6 : (M.massInner u₂ u₂) • u₁ + (-M.massInner u₁ u₂) • u₂ ≠ 0 :=
          fun h0 => h5.ne' (hu _ _ h0).1
        have h7 := mInner_self_pos (M := M) h6
        simp only [mInner_add_left, mInner_add_right, mInner_smul_left, mInner_smul_right,
          mInner_comm u₂ u₁] at h7
        by_contra hcon
        have h8 := mul_nonneg h5.le (sub_nonneg.2 (not_lt.1 hcon))
        nlinarith
      set G := M.massInner u₁ u₁ * M.massInner u₂ u₂ - M.massInner u₁ u₂ ^ 2 with hGdef
      set b₁ := a₁ / 2 * c₁.e.redMass
      set b₂ := a₂ / 2 * c₂.e.redMass
      refine ⟨((b₁ * M.massInner u₂ u₂ - b₂ * M.massInner u₁ u₂) / G) • u₁ +
        ((b₂ * M.massInner u₁ u₁ - b₁ * M.massInner u₁ u₂) / G) • u₂, ?_, ?_⟩
      · rw [mInner_add_left, mInner_smul_left, mInner_smul_left, mInner_comm u₂ u₁]
        field_simp
        rw [hGdef]; ring
      · rw [mInner_add_left, mInner_smul_left, mInner_smul_left]
        field_simp
        rw [hGdef]; ring
    refine ⟨(p, a₀ • z.2), M.velSpace.smul_mem _ hV, ?_⟩
    rw [outs_fderiv_eq]
    have hr₁ := (redMass_pos c₁.e).ne'
    have hr₂ := (redMass_pos c₂.e).ne'
    rw [hu₁, mInner_lift] at hp₁
    rw [hu₂, mInner_lift] at hp₂
    simp only [outsGeomD, mInner_smul_right, hE]
    refine Prod.ext (by simp) (Prod.ext ?_ ?_)
    · simp only
      rw [real_inner_comm]
      have : inner ℝ (c₁.e.relVel p) (c₁.rel z.1) = a₁ / 2 :=
        mul_left_cancel₀ hr₁ (by rw [hp₁]; ring)
      rw [this]; ring
    · simp only
      rw [real_inner_comm]
      have : inner ℝ (c₂.e.relVel p) (c₂.rel z.1) = a₂ / 2 :=
        mul_left_cancel₀ hr₂ (by rw [hp₂]; ring)
      rw [this]; ring

end Equations

/-! ### The chart of the flow-out of the singularities of one type -/

section Chart

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- Near the state that is reached from a simple singular state of a given type by a free flight, the
states with a nearby singularity of the same type in their past are the zeros of an analytic
function with the conormal `(α, -σ α)`, where `σ` is the time since the singularity. -/
theorem outs_chart {k : OutsKind M} {z₀ : Conf ι ν × Conf ι ν} (hk : OutsAt k z₀) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (W : Set (Conf ι ν × Conf ι ν)) (φ σ : Conf ι ν × Conf ι ν → ℝ) (c : M.Contact),
      IsOpen W ∧ (z₀.1 + ε • z₀.2, z₀.2) ∈ W ∧ AnalyticOnNhd ℝ φ W ∧
      φ (z₀.1 + ε • z₀.2, z₀.2) = 0 ∧ ContinuousAt σ (z₀.1 + ε • z₀.2, z₀.2) ∧
      σ (z₀.1 + ε • z₀.2, z₀.2) = ε ∧
      ∀ x ∈ W, φ x = 0 → 0 < σ x ∧ outsGeom k (x.1 - σ x • x.2, x.2) = 0 ∧
        ∃ α ∈ M.velSpace, α ≠ 0 ∧
        (∀ ξ, fderiv ℝ φ x ξ = M.massInner α (ξ.1 - σ x • ξ.2)) ∧
        c.e.relVel x.2 ≠ 0 ∧ ‖c.rel (x.1 - σ x • x.2)‖ = 2 * M.radius := by
  have hr := M.radius_pos
  set x₀ : Conf ι ν × Conf ι ν := (z₀.1 + ε • z₀.2, z₀.2) with hx₀
  have hback : x₀.1 - ε • x₀.2 = z₀.1 := by rw [hx₀]; exact add_sub_cancel_right _ _
  rcases k with c | ⟨c₁, c₂⟩
  · -- a tangency
    obtain ⟨hn, htan, hU⟩ := hk
    rw [← hback] at hn htan
    have ht : c.singTime x₀ = ε := c.singTime_eq hU htan
    have hcσ := c.continuousAt_singTime (x := x₀) hU
    have e1 : ∀ᶠ x in 𝓝 x₀, 0 < c.singTime x := hcσ.eventually (lt_mem_nhds (by rwa [ht]))
    have e2 : ∀ᶠ x : Conf ι ν × Conf ι ν in 𝓝 x₀, c.e.relVel x.2 ≠ 0 :=
      (c.sing_contDiff_relVel (N := 0)).continuous.continuousAt.eventually_ne hU
    obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 (e1.and e2)
    refine ⟨W, c.singPoly, c.singTime, c, hWo, hxW, fun x _ => ?_, ?_, hcσ, ht, ?_⟩
    · exact (c.contDiff_singPoly (N := ω)).contDiffAt.analyticAt
    · rw [c.singPoly_eq_zero_iff (x := x₀) hU, ht]; exact hn
    intro x hx h0
    obtain ⟨hpos, hUx⟩ := hW x hx
    have hnx := (c.singPoly_eq_zero_iff hUx).1 h0
    have hin := c.singTime_inner hUx
    refine ⟨hpos, ?_, (2 * ‖c.e.relVel x.2‖ ^ 2 / c.e.redMass) •
        c.e.lift (c.rel (x.1 - c.singTime x • x.2)), ?_, ?_, fun ξ => ?_, hUx, hnx⟩
    · exact OutsAt.geom (k := .inl c) ⟨hnx, hin, hUx⟩
    · exact M.velSpace.smul_mem _ (normalSpace_le _ (lift_mem _ _))
    · intro h1
      have h2 := (smul_eq_zero.1 h1).resolve_left (by have := redMass_pos c.e; positivity)
      have h3 := relVel_lift c.e (c.rel (x.1 - c.singTime x • x.2))
      rw [h2, map_zero] at h3
      rw [← h3, norm_zero] at hnx
      linarith
    · rw [c.fderiv_singPoly hUx h0, sing_mInner_smul_lift]
      have := (redMass_pos c.e).ne'
      field_simp
  · -- a double contact
    obtain ⟨hn₁, hn₂, hli, ho₁, ho₂⟩ := hk
    simp only at hn₁ hn₂ hli ho₁ ho₂
    rw [← hback] at hn₁ hn₂ hli ho₁ ho₂
    obtain ⟨ht₁, ha₁, hd₁, hev₁⟩ := c₁.singBack_props (x := x₀) hn₁ ho₁
    obtain ⟨ht₂, ha₂, hd₂, hev₂⟩ := c₂.singBack_props (x := x₀) hn₂ ho₂
    have e1 : ∀ᶠ x in 𝓝 x₀, 0 < c₁.singBack x :=
      ha₁.continuousAt.eventually (lt_mem_nhds (by rwa [ht₁]))
    have hcl : ∀ (c : M.Contact), AnalyticAt ℝ c.singBack x₀ →
        ContinuousAt (fun x : Conf ι ν × Conf ι ν => c.e.lift (c.rel (x.1 - c.singBack x • x.2)))
          x₀ := by
      intro c hc
      refine (liftL c.e).continuous.continuousAt.comp (c.continuous_rel.continuousAt.comp ?_)
      exact continuousAt_fst.sub (hc.continuousAt.smul continuousAt_snd)
    have e2 : ∀ᶠ x : Conf ι ν × Conf ι ν in 𝓝 x₀, LinearIndependent ℝ
        ![c₁.e.lift (c₁.rel (x.1 - c₁.singBack x • x.2)),
          c₂.e.lift (c₂.rel (x.1 - c₂.singBack x • x.2))] := by
      have h1 : ContinuousAt (fun x : Conf ι ν × Conf ι ν =>
          ![c₁.e.lift (c₁.rel (x.1 - c₁.singBack x • x.2)),
            c₂.e.lift (c₂.rel (x.1 - c₂.singBack x • x.2))]) x₀ := by
        rw [continuousAt_pi]
        intro i
        fin_cases i
        · exact hcl c₁ ha₁
        · exact hcl c₂ ha₂
      refine h1.eventually (isOpen_setOfPred_linearIndependent.mem_nhds ?_)
      change LinearIndependent ℝ ![c₁.e.lift (c₁.rel (x₀.1 - c₁.singBack x₀ • x₀.2)),
        c₂.e.lift (c₂.rel (x₀.1 - c₂.singBack x₀ • x₀.2))]
      rw [ht₁, ht₂]
      exact hli
    obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1
      ((e1.and e2).and ((hev₁.and hev₂).and
        (ha₁.eventually_analyticAt.and ha₂.eventually_analyticAt)))
    refine ⟨W, fun x => c₁.singBack x - c₂.singBack x, c₁.singBack, c₁, hWo, hxW,
      fun x hx => ?_, ?_, ha₁.continuousAt, ht₁, ?_⟩
    · obtain ⟨-, -, h1, h2⟩ := hW x hx
      exact h1.sub h2
    · simp only [ht₁, ht₂, sub_self]
    intro x hx h0
    obtain ⟨⟨hpos, hlix⟩, ⟨⟨m₁, o₁⟩, ⟨m₂, o₂⟩⟩, a₁, a₂⟩ := hW x hx
    have h12 : c₂.singBack x = c₁.singBack x := (sub_eq_zero.1 h0).symm
    rw [h12] at hlix m₂ o₂
    set s := c₁.singBack x with hs
    have hU₁ : c₁.e.relVel x.2 ≠ 0 := by
      intro h1; rw [h1, inner_zero_right] at o₁; exact lt_irrefl _ o₁
    obtain ⟨-, -, d₁, -⟩ := c₁.singBack_props m₁ o₁
    obtain ⟨-, -, d₂, -⟩ := c₂.singBack_props m₂ o₂
    have hr₁ := redMass_pos c₁.e
    refine ⟨hpos, OutsAt.geom (k := .inr (c₁, c₂)) ⟨m₁, m₂, hlix, o₁, o₂⟩,
      (c₁.e.redMass * inner ℝ (c₁.rel (x.1 - s • x.2)) (c₁.e.relVel x.2))⁻¹ •
          c₁.e.lift (c₁.rel (x.1 - s • x.2)) -
        (c₂.e.redMass * inner ℝ (c₂.rel (x.1 - s • x.2)) (c₂.e.relVel x.2))⁻¹ •
          c₂.e.lift (c₂.rel (x.1 - s • x.2)), ?_, ?_, fun ξ => ?_, hU₁, m₁⟩
    · exact M.velSpace.sub_mem (M.velSpace.smul_mem _ (normalSpace_le _ (lift_mem _ _)))
        (M.velSpace.smul_mem _ (normalSpace_le _ (lift_mem _ _)))
    · intro h1
      have h2 := (LinearIndependent.pair_iff.1 hlix)
        (c₁.e.redMass * inner ℝ (c₁.rel (x.1 - s • x.2)) (c₁.e.relVel x.2))⁻¹
        (-(c₂.e.redMass * inner ℝ (c₂.rel (x.1 - s • x.2)) (c₂.e.relVel x.2))⁻¹)
        (by rw [neg_smul, ← sub_eq_add_neg]; exact h1)
      exact (by positivity : (c₁.e.redMass *
        inner ℝ (c₁.rel (x.1 - s • x.2)) (c₁.e.relVel x.2))⁻¹ ≠ 0) h2.1
    · rw [mInner_sub_left, ← d₁, ← d₂]
      have h3 := (a₁.differentiableAt.hasFDerivAt.sub a₂.differentiableAt.hasFDerivAt).fderiv
      exact DFunLike.congr_fun h3 ξ

end Chart

/-! ### Generic states on the flow-out -/

section Generic

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν} {n : ℕ}
  (cs : Fin n → M.Contact)

/-- On a connected chart of a word every hypersurface with conormals of the form `(α, -σ α)`, on which
a contact is active at the time `-σ`, contains near each of its points a state whose neutral
dimension is the minimum over the chart. -/
theorem outs_generic {U : Set (Conf ι ν × Conf ι ν)} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hf : ∀ x ∈ U, FollowsWord cs x) {x₀ : Conf ι ν × Conf ι ν} (hx₀ : x₀ ∈ U)
    {W : Set (Conf ι ν × Conf ι ν)} {φ σ : Conf ι ν × Conf ι ν → ℝ} {c : M.Contact}
    (hW : IsOpen W) (hxW : x₀ ∈ W) (hφ : AnalyticOnNhd ℝ φ W) (h0 : φ x₀ = 0)
    (hchart : ∀ x ∈ W, φ x = 0 → 0 < σ x ∧ ∃ α ∈ M.velSpace, α ≠ 0 ∧
      (∀ ξ, fderiv ℝ φ x ξ = M.massInner α (ξ.1 - σ x • ξ.2)) ∧
      c.e.relVel x.2 ≠ 0 ∧ ‖c.rel (x.1 - σ x • x.2)‖ = 2 * M.radius)
    {O : Set (Conf ι ν × Conf ι ν)} (hO : O ∈ 𝓝 x₀) :
    ∃ x ∈ O, x ∈ U ∧ x ∈ W ∧ φ x = 0 ∧ ∀ y ∈ U, neutralDim cs x ≤ neutralDim cs y := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨y₀, hy₀, hmin⟩ : ∃ y₀ ∈ U, ∀ y ∈ U, neutralDim cs y₀ ≤ neutralDim cs y := by
    have hne : (neutralDim cs '' U).Nonempty := ⟨_, x₀, hx₀, rfl⟩
    obtain ⟨y₀, hy₀, h1⟩ := Nat.sInf_mem hne
    exact ⟨y₀, hy₀, fun y hy => h1 ▸ Nat.sInf_le ⟨y, hy, rfl⟩⟩
  have hW₁ : IsOpen (W ∩ U ∩ interior O) := (hW.inter hU).inter isOpen_interior
  have hx₁ : x₀ ∈ W ∩ U ∩ interior O := ⟨⟨hxW, hx₀⟩, mem_interior_iff_mem_nhds.2 hO⟩
  have hdφ : ∀ x ∈ W ∩ U ∩ interior O, φ x = 0 → fderiv ℝ φ x ≠ 0 := by
    intro x hx hx0 hd
    obtain ⟨_, α, _, hα, hfd, _⟩ := hchart x hx.1.1 hx0
    have h1 : (0 : ℝ) = M.massInner α (α - σ x • (0 : Conf ι ν)) := by
      rw [← hfd (α, 0), hd]; rfl
    rw [smul_zero, sub_zero] at h1
    exact (mInner_self_pos (M := M) hα).ne h1
  obtain ⟨m, hm, x₁, hx₁W, hx₁0, hd, d, hexact⟩ := exists_exact_prefix cs hU hUc hf hW₁
    (fun x hx => hx.1.2) (hφ.mono fun x hx => hx.1.1) hdφ hx₁ h0 hy₀ (by
      intro x hx hx0
      obtain ⟨y, hy, hlt⟩ := hcon x (interior_subset hx.2) hx.1.2 hx.1.1 hx0
      exact (hmin y hy).trans_lt hlt)
  have hcon₁ : ∀ᶠ x in 𝓝 x₁, φ x = 0 → ∃ (σ : ℝ) (α : Conf ι ν), α ≠ 0 ∧
      ∀ ξ, fderiv ℝ φ x ξ = M.massInner α (ξ.1 - σ • ξ.2) := by
    filter_upwards [hW₁.mem_nhds hx₁W] with x hx hx0
    obtain ⟨_, α, _, hα, hfd, _⟩ := hchart x hx.1.1 hx0
    exact ⟨σ x, α, hα, hfd⟩
  obtain ⟨h, hh, hhm, ω₀, hret⟩ := exists_retained_prefix cs (hf x₁ hx₁W.1.2) hm
    (hφ x₁ hx₁W.1.1) hx₁0 hcon₁ hd hexact
  obtain ⟨x₂, ⟨hx₂W, hx₂d⟩, hx₂0, htest, hrank⟩ :=
    hret _ (inter_mem (hW₁.mem_nhds hx₁W) (eventually_eventually_nhds.2 hd))
  have hx₂d' : ∀ᶠ x in 𝓝 x₂, ∀ k ≤ m,
      finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x) k) =
        finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x₁) k) := hx₂d
  refine retained_prefix_false cs (hf x₂ hx₂W.1.2) hh hhm hm (hφ x₂ hx₂W.1.1) hx₂0 c ?_ ?_
    htest hrank
  · filter_upwards [hW.mem_nhds hx₂W.1.1] with x hx hx0
    exact ⟨σ x, hchart x hx hx0⟩
  · filter_upwards [hx₂d'] with x hx k hk
    rw [hx k hk, hx₂d'.self_of_nhds k hk]

/-- Rescaling the velocity and common translations of positions and velocities do not change the
neutral dimension. -/
theorem outs_neutralDim_move {q V k k' : Conf ι ν} {μ : ℝ} (hμ : 0 < μ) (hk : Final.NoncNull M k)
    (hk' : Final.NoncNull M k') (h : FollowsWord cs (q, V)) :
    neutralDim cs (q + k', μ • V + k) = neutralDim cs (q, V) := by
  obtain ⟨h1, s, l, hF, hl⟩ := id h
  have h2 := Final.nonc_follows hμ l q V s k k' hk hk' hF
  have hl' := (Final.noncScale_fst μ l).trans hl
  have h' : FollowsWord cs (q + k', μ • V + k) :=
    ⟨(Final.nonc_ustrict_add _ hk').2 h1, s / μ, Final.noncScale μ l, h2.1, hl'⟩
  unfold neutralDim
  rw [vneutral_pmap cs h hF hl, vneutral_pmap cs h' h2.1 hl']
  change finrank ℝ (Word.neutral (wordOf (q + k') (μ • V + k) (s / μ) (Final.noncScale μ l))
    (μ • V + k)) = _
  rw [h2.2, Final.nonc_neutral hμ.ne' hk]

theorem outs_wordOf_prolong (q V : Conf ι ν) (δ s : ℝ) (l : List (M.Contact × ℝ)) :
    wordOf q V (δ + s) l = wordOf (q + δ • V) V s l := by
  have key : q + (δ + s) • V = q + δ • V + s • V := by module
  cases l with
  | nil => rfl
  | cons a l => simp only [wordOf, key]

/-- A free flight before the first hit does not change the neutral dimension. -/
theorem outs_neutralDim_flight {U : Set (Conf ι ν × Conf ι ν)} (hUc : Convex ℝ U)
    (hf : ∀ x ∈ U, FollowsWord cs x) {q V : Conf ι ν} {δ : ℝ} (h1 : (q, V) ∈ U)
    (h2 : (q + δ • V, V) ∈ U) : neutralDim cs (q + δ • V, V) = neutralDim cs (q, V) := by
  have key : ∀ (q : Conf ι ν) (δ : ℝ), 0 < δ → (q, V) ∈ U → (q + δ • V, V) ∈ U →
      neutralDim cs (q + δ • V, V) = neutralDim cs (q, V) := by
    intro q δ hδ h1 h2
    have hfree : ∀ u ∈ Ioc 0 δ, M.UStrict (q + u • V) := by
      intro u hu
      have h3 := hUc.add_smul_sub_mem h1 h2 (t := u / δ)
        ⟨div_nonneg hu.1.le hδ.le, (div_le_one hδ).2 hu.2⟩
      have h4 : (q, V) + (u / δ) • ((q + δ • V, V) - (q, V)) = (q + u • V, V) := by
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, add_sub_cancel_left, smul_smul]
          rw [div_mul_cancel₀ _ hδ.ne']
        · simp
      rw [h4] at h3
      exact (hf _ h3).1
    obtain ⟨-, s, l, hF, hl⟩ := hf _ h2
    have hF' := (Follows.prolong hδ hfree hF).1
    unfold neutralDim
    rw [vneutral_pmap cs (hf _ h1) hF' hl, vneutral_pmap cs (hf _ h2) hF hl]
    change finrank ℝ (Word.neutral (wordOf (q + δ • V) V s l) V) =
      finrank ℝ (Word.neutral (wordOf q V (δ + s) l) V)
    rw [outs_wordOf_prolong]
  rcases lt_trichotomy δ 0 with h | h | h
  · have h3 : q + δ • V + (-δ) • V = q := by module
    have h4 := key (q + δ • V) (-δ) (neg_pos.2 h) h2 (by rw [h3]; exact h1)
    rw [h3] at h4
    exact h4.symm
  · rw [h, zero_smul, add_zero]
  · exact key q δ h h1 h2

theorem outs_geom_move {k : OutsKind M} {q V κ : Conf ι ν} (hκ : Final.NoncNull M κ) (a : ℝ)
    (h : outsGeom k (q, V) = 0) : outsGeom k (q, a • (V - κ)) = 0 := by
  rcases k with c | ⟨c₁, c₂⟩
  · simp only [outsGeom, Prod.mk_eq_zero] at h ⊢
    refine ⟨h.1, ?_⟩
    rw [map_smul, map_sub, hκ c.e, sub_zero, real_inner_smul_right, h.2, mul_zero]
  · exact h

/-- Near a singular state of a given type from which a word starts whose neutral space is a line for
states arbitrarily near, there is a singular state of the same type, of energy `1/2`, with this
property. -/
theorem outs_dense {k : OutsKind M} {z₀ : Conf ι ν × Conf ι ν} (hk : OutsAt k z₀)
    (hV : z₀.2 ∈ M.velSpace) (hK : M.kinetic z₀.2 = 1 / 2) {ε : ℝ} (hε : 0 < ε)
    (hf : FollowsWord cs (z₀.1 + ε • z₀.2, z₀.2))
    (hfr : ∃ᶠ y in 𝓝 (z₀.1 + ε • z₀.2, z₀.2), neutralDim cs y = 1)
    {N : Set (Conf ι ν × Conf ι ν)} (hN : N ∈ 𝓝 z₀) :
    ∃ z ∈ N, z.2 ∈ M.velSpace ∧ M.kinetic z.2 = 1 / 2 ∧ outsGeom k z = 0 ∧
      neutralDim cs (z.1 + ε • z.2, z.2) ≤ 1 := by
  obtain ⟨W, φ, σ, c, hWo, hxW, hφ, h0, hσc, hσ0, hchart⟩ := outs_chart hk hε
  set p₀ : Conf ι ν × Conf ι ν := (z₀.1 + ε • z₀.2, z₀.2) with hp₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_followsWord cs) p₀ hf
  set κ : Conf ι ν × Conf ι ν → Conf ι ν := fun x => Final.noncShift M x.2 with hκ
  set μ : Conf ι ν × Conf ι ν → ℝ := fun x => M.massNorm (x.2 - κ x) with hμ
  set w : Conf ι ν × Conf ι ν → Conf ι ν := fun x => (μ x)⁻¹ • (x.2 - κ x) with hw
  have hκ0 : κ p₀ = 0 := Final.noncShift_eq_zero hV
  have hμ0 : μ p₀ = 1 := by
    simp only [hμ, hκ0, sub_zero]; exact Final.nonc_massNorm_of_kinetic hK
  have hw0 : w p₀ = z₀.2 := by simp only [hw, hκ0, hμ0, sub_zero, inv_one, one_smul]; rfl
  have hκc : Continuous κ := Final.continuous_noncShift.comp continuous_snd
  have hdc : Continuous fun x : Conf ι ν × Conf ι ν => x.2 - κ x := continuous_snd.sub hκc
  have hμc : Continuous μ := Final.continuous_nonc_massNorm.comp hdc
  have hwc : ContinuousAt w p₀ :=
    (hμc.continuousAt.inv₀ (by rw [hμ0]; exact one_ne_zero)).smul hdc.continuousAt
  have hbc : ContinuousAt (fun x : Conf ι ν × Conf ι ν => x.1 - σ x • x.2) p₀ :=
    continuousAt_fst.sub (hσc.smul continuousAt_snd)
  have hb0 : p₀.1 - σ p₀ • p₀.2 = z₀.1 := by rw [hσ0, hp₀]; exact add_sub_cancel_right _ _
  have e1 : ∀ᶠ x in 𝓝 p₀, (x.1 - σ x • x.2, w x) ∈ N := by
    have h1 : ContinuousAt (fun x : Conf ι ν × Conf ι ν => (x.1 - σ x • x.2, w x)) p₀ :=
      hbc.prodMk hwc
    refine h1.eventually (?_ : N ∈ 𝓝 (p₀.1 - σ p₀ • p₀.2, w p₀))
    rw [hb0, hw0]; exact hN
  have e2 : ∀ᶠ x in 𝓝 p₀, (x.1 + (-σ x) • κ x, w x) ∈ Metric.ball p₀ r := by
    have h1 : ContinuousAt (fun x : Conf ι ν × Conf ι ν => (x.1 + (-σ x) • κ x, w x)) p₀ :=
      (continuousAt_fst.add (hσc.neg.smul hκc.continuousAt)).prodMk hwc
    refine h1.eventually (?_ : Metric.ball p₀ r ∈ 𝓝 (p₀.1 + (-σ p₀) • κ p₀, w p₀))
    rw [hκ0, hw0, smul_zero, add_zero]
    exact Metric.ball_mem_nhds _ hr
  have e3 : ∀ᶠ x in 𝓝 p₀, (x.1 - σ x • x.2 + ε • w x, w x) ∈ Metric.ball p₀ r := by
    have h1 : ContinuousAt (fun x : Conf ι ν × Conf ι ν => (x.1 - σ x • x.2 + ε • w x, w x)) p₀ :=
      (hbc.add (hwc.const_smul ε)).prodMk hwc
    refine h1.eventually (?_ : Metric.ball p₀ r ∈ 𝓝 (p₀.1 - σ p₀ • p₀.2 + ε • w p₀, w p₀))
    rw [hb0, hw0]
    exact Metric.ball_mem_nhds _ hr
  have e4 : ∀ᶠ x in 𝓝 p₀, x.2 - κ x ≠ 0 := by
    refine hdc.continuousAt.eventually_ne ?_
    intro h1
    have h2 : μ p₀ = 0 := by simp only [hμ, h1, massNorm, mInner_zero_left, Real.sqrt_zero]
    rw [hμ0] at h2; exact one_ne_zero h2
  obtain ⟨x, ⟨⟨hx1, hx2⟩, hx3, hx4⟩, hxU, hxW', hx0, hmin⟩ := outs_generic cs Metric.isOpen_ball
    (convex_ball p₀ r).isPreconnected hball (Metric.mem_ball_self hr) hWo hxW hφ h0
    (fun x hx hx0 => ⟨(hchart x hx hx0).1, (hchart x hx hx0).2.2⟩) ((e1.and e2).and (e3.and e4))
  obtain ⟨y, hy1, hyU⟩ := (hfr.and_eventually (Metric.ball_mem_nhds p₀ hr)).exists
  have hdim : neutralDim cs x ≤ 1 := hy1 ▸ hmin y hyU
  have hμx : 0 < μ x := Final.nonc_massNorm_pos hx4
  have hnull : Final.NoncNull M (κ x) := Final.noncNull_shift x.2
  refine ⟨_, hx1, M.velSpace.smul_mem _ (Final.nonc_sub_shift_mem x.2),
    Final.nonc_kinetic_unit hx4, outs_geom_move hnull _ (hchart x hxW' hx0).2.1, ?_⟩
  -- first the rescaling and the translation, then a free flight
  have h1 : neutralDim cs (x.1 + (-σ x) • κ x, w x) = neutralDim cs x := by
    have h2 := outs_neutralDim_move cs (q := x.1) (V := x.2) (inv_pos.2 hμx)
      (Final.noncNull_smul (-(μ x)⁻¹) hnull) (Final.noncNull_smul (-σ x) hnull) (hball hxU)
    have h3 : (μ x)⁻¹ • x.2 + (-(μ x)⁻¹) • κ x = w x := by simp only [hw]; module
    rw [h3] at h2
    exact h2
  have h4 : x.1 + (-σ x) • κ x + (ε - σ x * μ x) • w x = x.1 - σ x • x.2 + ε • w x := by
    have h5 : μ x • w x = x.2 - κ x := by
      simp only [hw]; rw [smul_smul, mul_inv_cancel₀ hμx.ne', one_smul]
    rw [sub_smul, mul_smul, h5]; module
  have h6 := outs_neutralDim_flight cs (convex_ball p₀ r) hball hx2 (δ := ε - σ x * μ x)
    (by rw [h4]; exact hx3)
  rw [h4, h1] at h6
  exact h6.trans_le hdim

end Generic

/-! ### Rich forward orbits follow rich words -/

section Rich

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

theorem outs_hasONSP_mono {T T' : Set M.Symbol} (hT : T ⊆ T') (h : M.HasONSP T) :
    M.HasONSP T' := by
  rintro ⟨B₁, B₂, h1, h2, h3, h4, h5⟩
  exact h ⟨B₁, B₂, h1, h2, h3, h4, fun e he => h5 e (hT he)⟩

/-- Box-rich sets of symbols have the orthogonal non-splitting property. -/
theorem outs_hasONSP_of_boxRich (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) {T : Set M.Symbol}
    (h : M.BoxRich T) : M.HasONSP T := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases hN.eq_or_lt with hN2 | hN3
  · have hne : T.Nonempty := by
      obtain ⟨a, b, hab⟩ : ∃ a b : ι, a ≠ b := Fintype.exists_pair_of_one_lt_card (by omega)
      rcases (h1 a b).cases_head with h4 | ⟨_, ⟨e, he, _⟩, _⟩
      · exact absurd h4 hab
      · exact ⟨e, he⟩
    have hspan := (iSup_normalSpace_eq_iff M hν hN2.symm T).2 ⟨h2, fun _ => hne⟩
    by_contra h4
    obtain ⟨h5, h6, h7⟩ := (not_hasONSP_iff M hν hN2.symm T hspan).1 h4
    exact h3 ⟨hN2.symm, h5, h6, h7⟩
  · exact (hasONSP_iff M hν hN3 T).2 ⟨h1, h2⟩

/-- Two words that follow each other join to one word, whose contacts are those of the first word and
then those of the second one. -/
theorem outs_append (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s s' : ℝ)
    (l' : List (M.Contact × ℝ)), Follows q V s l →
    Follows (endState q V s l).1 (endState q V s l).2 s' l' →
    ∃ (r : ℝ) (k : List (M.Contact × ℝ)), Follows q V r k ∧
      totalTime r k = totalTime s l + totalTime s' l' ∧
      k.map Prod.fst = l.map Prod.fst ++ l'.map Prod.fst := by
  induction l with
  | nil =>
    intro q V s s' l' hF hF'
    simp only [endState] at hF'
    refine ⟨s + s', l', (hF'.prolong hF.1 hF.2).1, ?_, rfl⟩
    unfold totalTime; simp; ring
  | cons a l ih =>
    intro q V s s' l' hF hF'
    obtain ⟨hs, h1, h2, h3, h4⟩ := hF
    obtain ⟨r, k, h5, h6, h7⟩ := ih _ _ _ _ _ h4 hF'
    refine ⟨s, (a.1, r) :: k, ⟨hs, h1, h2, h3, h5⟩, ?_, ?_⟩
    · rw [totalTime_cons, totalTime_cons, h6]; ring
    · simp only [List.map_cons, List.cons_append, h7]

/-- A forward orbit with rich blocks arbitrarily late follows words with any number of consecutive
rich blocks. -/
theorem outs_rich_word {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Ici 0) q v)
    (h0 : M.IsFree q 0) (hrich : ∀ a > (0 : ℝ), ∃ b > a, M.HasONSP (M.symbolsOn (Ioc a b) q v))
    (C : ℕ) : ∃ T > (0 : ℝ), M.IsFree q T ∧ ∃ (s : ℝ) (l : List (M.Contact × ℝ)),
      Follows (q 0) (v 0) s l ∧ totalTime s l = T ∧ ∃ m : ℕ → ℕ, Monotone m ∧ m C ≤ l.length ∧
        ∀ k < C, M.HasONSP {e | ∃ (i : ℕ) (c : M.Contact), m k ≤ i ∧ i < m (k + 1) ∧
          (l.map Prod.fst)[i]? = some c ∧ c.e = e} := by
  induction C with
  | zero =>
    obtain ⟨T, hT, hfree⟩ := stab_exists_free_between hreg le_rfl one_pos
    obtain ⟨s, l, -, hF, hTt, -⟩ := exists_follows_of_regular hT.1 (fun τ hτ => hreg τ hτ.1) h0 hfree
    exact ⟨T, hT.1, hfree, s, l, hF, hTt, fun _ => 0, monotone_const, Nat.zero_le _,
      fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ C ih =>
    obtain ⟨T, hT, hfree, s, l, hF, hTt, m, hm, hmC, hblocks⟩ := ih
    obtain ⟨b, hb, hbr⟩ := hrich T hT
    obtain ⟨b', hb', hfree'⟩ := stab_exists_free_between hreg (hT.le.trans hb.le) (lt_add_one b)
    have hTb' : T < b' := hb.trans hb'.1
    have hreg' := hreg.stab_shift hT.le
    have hfree'' : M.IsFree (shift q T) (b' - T) := by
      unfold IsFree shift; rw [add_sub_cancel]; exact hfree'
    obtain ⟨s', l', -, hF', hTt', -, hsym⟩ := exists_follows_of_regular (sub_pos.2 hTb')
      (fun τ hτ => hreg' τ hτ.1) hfree.stab_shift hfree''
    have hend : endState (q 0) (v 0) s l = (q T, v T) := by
      have h1 := hF.stab_endState_eq (fun τ hτ => hreg τ hτ.1) (h0.stab_strict hreg le_rfl)
      rwa [hTt] at h1
    rw [stab_shift_zero, stab_shift_zero] at hF'
    obtain ⟨r, k, h1, h2, h3⟩ := outs_append l _ _ _ s' l' hF (by rw [hend]; exact hF')
    have hlen : k.length = l.length + l'.length := by
      have h4 := congrArg List.length h3
      simpa using h4
    refine ⟨b', hT.trans hTb', hfree', r, k, h1, by rw [h2, hTt, hTt']; ring,
      fun j => if j ≤ C then m j else k.length, ?_, by simp, ?_⟩
    · intro i j hij
      by_cases hj : j ≤ C
      · simp only [hj, hij.trans hj, ite_true]; exact hm hij
      · by_cases hi : i ≤ C
        · simp only [hj, hi, ite_true, ite_false]
          have := hm hi
          omega
        · simp only [hj, hi, ite_false]; exact le_rfl
    · intro j hj
      rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with hjC | rfl
      · refine outs_hasONSP_mono ?_ (hblocks j hjC)
        rintro e ⟨i, c, hi1, hi2, hi3, hi4⟩
        refine ⟨i, c, ?_, ?_, ?_, hi4⟩
        · simpa [hjC.le] using hi1
        · simpa [Nat.succ_le_iff.2 hjC] using hi2
        · obtain ⟨hi5, -⟩ := List.getElem?_eq_some_iff.1 hi3
          rw [h3, List.getElem?_append_left hi5]; exact hi3
      · refine outs_hasONSP_mono ?_ hbr
        intro e he
        have h4 : e ∈ M.symbolsOn (Ioc 0 (b' - T)) (shift q T) (shift v T) := by
          rw [mem_symbolsOn_iff hreg (J := Ioc T b) (fun τ hτ => (hT.trans hτ.1).le)] at he
          obtain ⟨τ, hτ, c, hc, hcn⟩ := he
          rw [mem_symbolsOn_iff hreg' (J := Ioc 0 (b' - T)) (fun τ hτ => le_of_lt hτ.1)]
          refine ⟨τ - T, ⟨sub_pos.2 hτ.1, by linarith [hτ.2, hb'.1]⟩, c, hc, ?_⟩
          unfold shift; rw [add_sub_cancel]; exact hcn
        obtain ⟨a, ha, hae⟩ := (hsym e).1 h4
        obtain ⟨i, hi, hia⟩ := List.getElem_of_mem ha
        refine ⟨l.length + i, a.1, ?_, ?_, ?_, hae⟩
        · simp only [le_refl, ite_true]; omega
        · simp only [Nat.not_succ_le_self, ite_false]; omega
        · rw [h3, List.getElem?_append_right (by simp)]
          simp [hi, hia]

/-- By the theorem on rich words, a state with a rich forward orbit follows a word whose neutral space
is a line for states arbitrarily near. -/
theorem outs_rich_state (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hrich : M.RichWordsTheorem)
    {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Ici 0) q v) (h0 : M.IsFree q 0)
    (hvZ : v 0 ∈ M.velSpace) (hv : v 0 ≠ 0)
    (hR : ∀ a > (0 : ℝ), ∃ b > a, M.BoxRich (M.symbolsOn (Ioc a b) q v)) :
    ∃ T > (0 : ℝ), ∃ (n : ℕ) (cs : Fin n → M.Contact) (s : ℝ) (l : List (M.Contact × ℝ)),
      Follows (q 0) (v 0) s l ∧ totalTime s l = T ∧ l.map Prod.fst = List.ofFn cs ∧
      FollowsWord cs (q 0, v 0) ∧ ∃ᶠ y in 𝓝 (q 0, v 0), neutralDim cs y = 1 := by
  obtain ⟨C, hC⟩ := hrich hν
  obtain ⟨T, hT, -, s, l, hF, hTt, m, hm, hmC, hblocks⟩ := outs_rich_word hreg h0
    (fun a ha => let ⟨b, hb, h⟩ := hR a ha; ⟨b, hb, outs_hasONSP_of_boxRich hν hN h⟩) C
  set L := l.map Prod.fst with hL
  have hLl : L.length = l.length := by simp [hL]
  have hcs : l.map Prod.fst = List.ofFn (fun i : Fin L.length => L[i]) :=
    List.ofFn_getElem.symm
  have hw : FollowsWord (fun i : Fin L.length => L[i]) (q 0, v 0) :=
    ⟨h0.stab_strict hreg le_rfl, s, l, hF, hcs⟩
  refine ⟨T, hT, L.length, fun i => L[i], s, l, hF, hTt, hcs, hw,
    hC _ _ _ hw hvZ hv ⟨m, hm, by omega, fun k hk => outs_hasONSP_mono ?_ (hblocks k hk)⟩⟩
  rintro e ⟨i, c, hi1, hi2, hi3, hi4⟩
  obtain ⟨hi5, hi6⟩ := List.getElem?_eq_some_iff.1 hi3
  exact ⟨⟨i, hi5⟩, hi1, hi2, by simp only [Fin.getElem_fin, hi6]; exact hi4⟩

variable {n : ℕ} (cs : Fin n → M.Contact)

theorem outs_mem_vneutral {x : Conf ι ν × Conf ι ν} (hV : x.2 ∈ M.velSpace) :
    x.2 ∈ vneutral (fun i => (cs i).e) (pmap cs x) n := by
  rw [vs_mem_vneutral]
  exact ⟨hV, fun i _ => Submodule.mem_span_singleton_self _⟩

theorem outs_one_le_neutralDim {x : Conf ι ν × Conf ι ν} (hV : x.2 ∈ M.velSpace) (h0 : x.2 ≠ 0) :
    1 ≤ neutralDim cs x := by
  unfold neutralDim
  rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
  intro h
  have h1 := outs_mem_vneutral cs hV
  rw [h, Submodule.mem_bot] at h1
  exact h0 h1

/-- When the neutral dimension of the word of a state is one, the neutral space of the word is the line of
the velocity. -/
theorem outs_neutral_eq_span {x : Conf ι ν × Conf ι ν} (hV : x.2 ∈ M.velSpace) (h0 : x.2 ≠ 0)
    (hw : FollowsWord cs x) {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows x.1 x.2 s l)
    (hl : l.map Prod.fst = List.ofFn cs) (h1 : neutralDim cs x = 1) :
    Word.neutral (wordOf x.1 x.2 s l) x.2 = Submodule.span ℝ {x.2} := by
  rw [← vneutral_pmap cs hw hF hl]
  symm
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · rw [Submodule.span_singleton_le_iff_mem]
    exact outs_mem_vneutral cs hV
  · rw [finrank_span_singleton h0]
    exact h1.le

end Rich

/-! ### The null set for a fixed word -/

section Null

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν} {n : ℕ}
  (cs : Fin n → M.Contact)

variable (M) in
/-- The inclusion of the lifted states. -/
@[expose] noncomputable def outsIncl : M.LState →L[ℝ] (Conf ι ν × Conf ι ν) :=
  (ContinuousLinearMap.fst ℝ (Conf ι ν) M.velSpace).prod
    (M.velSpace.subtypeL.comp (ContinuousLinearMap.snd ℝ (Conf ι ν) M.velSpace))

theorem outsIncl_apply (x : M.LState) : outsIncl M x = (x.1, x.2.1) := rfl

theorem outsIncl_isometry : Isometry (outsIncl M) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rfl

variable (M) in
/-- The free flight for the time `ε`, from lifted states. -/
@[expose] noncomputable def outsFlight (ε : ℝ) : M.LState →L[ℝ] (Conf ι ν × Conf ι ν) :=
  (ContinuousLinearMap.fst ℝ (Conf ι ν) M.velSpace +
    ε • M.velSpace.subtypeL.comp (ContinuousLinearMap.snd ℝ (Conf ι ν) M.velSpace)).prod
    (M.velSpace.subtypeL.comp (ContinuousLinearMap.snd ℝ (Conf ι ν) M.velSpace))

theorem outsFlight_apply (ε : ℝ) (x : M.LState) :
    outsFlight M ε x = (x.1 + ε • x.2.1, x.2.1) := rfl

theorem outs_isOpen_dom (ε : ℝ) :
    IsOpen {x : M.LState | FollowsWord cs (outsFlight M ε x) ∧ x.2 ≠ 0} :=
  ((isOpen_followsWord cs).preimage (outsFlight M ε).continuous).inter
    (isOpen_ne_fun continuous_snd continuous_const)

/-- One analytic function tests whether the neutral space is larger than the line of the velocity. -/
theorem outs_rank_test (ε : ℝ) : ∃ g : M.LState → ℝ,
    AnalyticOnNhd ℝ g {x | FollowsWord cs (outsFlight M ε x) ∧ x.2 ≠ 0} ∧
    ∀ x : M.LState, FollowsWord cs (outsFlight M ε x) → x.2 ≠ 0 →
      (g x = 0 ↔ 1 < neutralDim cs (outsFlight M ε x)) := by
  obtain ⟨A, hA, hker⟩ := exists_analytic_neutral (M := M) (fun i => (cs i).e) n
  have hdim : ∀ x : M.LState, FollowsWord cs (outsFlight M ε x) →
      finrank ℝ (LinearMap.ker (A (pmap cs (outsFlight M ε x))).toLinearMap) =
        neutralDim cs (outsFlight M ε x) := by
    intro x hx
    rw [hker _ (pmap_props cs hx).2.1]; rfl
  obtain ⟨g, hg, hg'⟩ := exists_analytic_rank_test (E := M.LState)
    (U := {x | FollowsWord cs (outsFlight M ε x) ∧ x.2 ≠ 0})
    (A := fun x => A (pmap cs (outsFlight M ε x))) (d := 1) (by
      rintro x ⟨hx, -⟩
      obtain ⟨h1, h2, -⟩ := pmap_props cs hx
      have h3 : AnalyticAt ℝ (fun x => pmap cs (outsFlight M ε x)) x :=
        AnalyticAt.comp (g := pmap cs) (f := outsFlight M ε) h1
          ((outsFlight M ε).analyticAt x)
      exact AnalyticAt.comp (g := A) (f := fun x => pmap cs (outsFlight M ε x))
        (hA _ fun i hi => (h2 i hi).1) h3) (by
      rintro x ⟨hx, hx0⟩
      rw [hdim x hx]
      exact outs_one_le_neutralDim cs x.2.2 fun h => hx0 (Subtype.ext h))
  exact ⟨g, hg, fun x hx hx0 => by rw [hg' x ⟨hx, hx0⟩, hdim x hx]⟩

theorem outs_ne_zero_of_kinetic {V : Conf ι ν} (h : M.kinetic V = 1 / 2) : V ≠ 0 := by
  rintro rfl
  simp [kinetic] at h

variable (M) in
/-- The states of the section of a given type whose word from the time `ε` on has a neutral space that
is a line for states arbitrarily near, but not for the state itself. -/
@[expose] def outsBad (k : OutsKind M) (ε : ℝ) : Set M.LState :=
  {x | M.kinetic x.2.1 = 1 / 2 ∧ OutsAt k (outsIncl M x) ∧ FollowsWord cs (outsFlight M ε x) ∧
    (∃ᶠ y in 𝓝 (outsFlight M ε x), neutralDim cs y = 1) ∧ neutralDim cs (outsFlight M ε x) ≠ 1}

theorem outs_bad_null (k : OutsKind M) {ε : ℝ} (hε : 0 < ε) :
    μH[(finrank ℝ (Conf ι ν) + finrank ℝ M.velSpace : ℝ) - 3] (outsBad M cs k ε) = 0 := by
  refine measure_null_of_locally_null _ fun x₀ hx₀ => ?_
  obtain ⟨hK, hk, hw, hfr, -⟩ := hx₀
  have hV0 : x₀.2 ≠ 0 := fun h => outs_ne_zero_of_kinetic hK (by rw [h]; rfl)
  obtain ⟨g, hg, hg'⟩ := outs_rank_test cs (M := M) ε
  set P : Set M.LState := {x | FollowsWord cs (outsFlight M ε x) ∧ x.2 ≠ 0} with hP
  have hPo : IsOpen P := outs_isOpen_dom cs ε
  have hxP : x₀ ∈ P := ⟨hw, hV0⟩
  set f : M.LState → ℝ × ℝ × ℝ := fun x => outsEq M k (outsIncl M x) with hf
  have hfc : ContDiff ℝ ω f := (outs_contDiff_eq k).comp (outsIncl M).contDiff
  have hf0 : ∀ x : M.LState, M.kinetic x.2.1 = 1 / 2 → outsGeom k (outsIncl M x) = 0 →
      f x = 0 := by
    intro x h1 h2
    simp only [hf, outsEq, h2]
    rw [outsIncl_apply]
    simp only [h1, sub_self]; rfl
  have hfd : fderiv ℝ f x₀ = (fderiv ℝ (outsEq M k) (outsIncl M x₀)).comp (outsIncl M) := by
    have h1 := ((outs_contDiff_eq k).differentiable (by simp) (outsIncl M x₀)).hasFDerivAt
    exact (h1.comp x₀ (outsIncl M).hasFDerivAt).fderiv
  have hsurj : Function.Surjective (fderiv ℝ f x₀) := by
    intro a
    obtain ⟨ξ, hξ, hξa⟩ := outs_surjective hk x₀.2.2 hK a
    exact ⟨(ξ.1, ⟨ξ.2, hξ⟩), by rw [hfd]; exact hξa⟩
  have hne : ∃ᶠ y in 𝓝 x₀, f y = 0 ∧ g y ≠ 0 := by
    rw [frequently_iff]
    intro U hU
    have hUP : U ∩ P ∈ 𝓝 x₀ := inter_mem hU (hPo.mem_nhds hxP)
    rw [(outsIncl_isometry (M := M)).isUniformInducing.isInducing.nhds_eq_comap, mem_comap] at hUP
    obtain ⟨N, hN, hNU⟩ := hUP
    obtain ⟨z, hzN, hzV, hzK, hzg, hzd⟩ := outs_dense cs hk x₀.2.2 hK hε hw hfr hN
    have hy : ((z.1, ⟨z.2, hzV⟩) : M.LState) ∈ U ∩ P := hNU hzN
    refine ⟨_, hy.1, hf0 _ hzK hzg, fun h1 => ?_⟩
    have h2 := (hg' _ hy.2.1 hy.2.2).1 h1
    exact absurd h2 (not_lt.2 hzd)
  obtain ⟨O, hO, hO0⟩ := outs_null_section (f := f) (g := g) hfc.contDiffAt
    (hf0 x₀ hK hk.geom) hsurj (hg x₀ hxP).contDiffAt hne
    (d := (finrank ℝ (Conf ι ν) + finrank ℝ M.velSpace : ℝ) - 3) (by
      have h1 : finrank ℝ M.LState = finrank ℝ (Conf ι ν) + finrank ℝ M.velSpace :=
        Module.finrank_prod
      have h2 : finrank ℝ (ℝ × ℝ × ℝ) = 3 := by simp
      rw [h1, h2]; push_cast; ring)
  refine ⟨O ∩ outsBad M cs k ε, inter_mem (mem_nhdsWithin_of_mem_nhds hO) self_mem_nhdsWithin,
    measure_mono_null ?_ hO0⟩
  rintro x ⟨hxO, hxK, hxk, hxw, -, hxd⟩
  have hx0 : x.2 ≠ 0 := fun h => outs_ne_zero_of_kinetic hxK (by rw [h]; rfl)
  have h1 := outs_one_le_neutralDim cs (x := outsFlight M ε x) x.2.2
    fun h => hx0 (Subtype.ext h)
  exact ⟨hxO, hf0 x hxK hxk.geom, (hg' x hxw hx0).2 (by omega)⟩

end Null

/-! ### Conclusion -/

section Conclusion

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- Almost every simple outgoing singular state with a regular and rich forward orbit has a sufficient
one. -/
theorem outgoing_rich_sufficient_ae (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    (hrich : M.RichWordsTheorem) :
    M.SectionNull {x ∈ M.outgoingSection | (∃ q v, M.IsForwardOrbit q v x ∧ M.RichForward q v) ∧
      ¬ M.ForwardSufficient x} := by
  have hcount : Countable M.Contact := Brid.countable_contact M
  unfold SectionNull
  set d : ℝ := (finrank ℝ (Conf ι ν) + finrank ℝ M.velSpace : ℝ) - 3 with hd
  have hnull : μH[d] (⋃ j : ℕ × (Σ n : ℕ, Fin n → M.Contact) × OutsKind M,
      outsIncl M '' outsBad M j.2.1.2 j.2.2 (1 / ((j.1 : ℝ) + 1))) = 0 := by
    refine measure_iUnion_null fun j => ?_
    have h1 := outs_bad_null j.2.1.2 j.2.2 (M := M) (ε := 1 / ((j.1 : ℝ) + 1)) (by positivity)
    have h2 := (outsIncl_isometry (M := M)).lipschitzWith.hausdorffMeasure_image_le (d := d) ?_
      (outsBad M j.2.1.2 j.2.2 (1 / ((j.1 : ℝ) + 1)))
    · rw [h1, mul_zero] at h2
      exact nonpos_iff_eq_zero.1 h2
    · have h3 : finrank ℝ (Conf ι ν) = Fintype.card ι * ν := by
        simp [Module.finrank_pi_fintype]
      have h4 : 4 ≤ finrank ℝ (Conf ι ν) := by rw [h3]; exact Nat.mul_le_mul hN hν
      have h5 : (4 : ℝ) ≤ finrank ℝ (Conf ι ν) := by exact_mod_cast h4
      have h6 : (0 : ℝ) ≤ finrank ℝ M.velSpace := Nat.cast_nonneg _
      rw [hd]; linarith
  refine measure_mono_null ?_ hnull
  rintro x ⟨⟨hxV, hxK, hxs⟩, ⟨q, v, ⟨hx, ⟨ε₀, hε₀, hfree⟩, hreg⟩, hR⟩, hns⟩
  obtain ⟨N, hN'⟩ := exists_nat_one_div_lt hε₀
  set ε : ℝ := 1 / ((N : ℝ) + 1) with hε
  have hεpos : 0 < ε := by positivity
  obtain ⟨k, hk⟩ := outs_exists_kind hxs
  subst hx
  simp only at hxV hxK hk
  obtain ⟨hvε, hqε⟩ := hfree ε ⟨hεpos.le, hN'⟩
  -- the orbit from the time `ε` on
  have hreg' : M.IsURegularTrajectoryOn (Ici 0) (shift q ε) (shift v ε) := by
    intro τ hτ
    have hτ' : 0 < ε + τ := add_pos_of_pos_of_nonneg hεpos hτ
    obtain ⟨h1, vm, δ, hδ, h2, h3, h4⟩ := hreg (ε + τ) hτ'
    refine ⟨h1, vm, δ, hδ, fun u hu => ?_, fun u hu => ?_, h4⟩
    · obtain ⟨h5, h6⟩ := h2 (ε + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      exact ⟨h5, h6.trans (by rw [add_sub_add_left_eq_sub]; rfl)⟩
    · obtain ⟨h5, h6⟩ := h3 (ε + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      exact ⟨h5, h6.trans (by rw [add_sub_add_left_eq_sub]; rfl)⟩
  have hstrict : M.UStrict (q ε) := by
    refine ((regularOn_iff _ _ _).1 hreg ε hεpos).strict hεpos fun w hw => ?_
    rw [hvε, (hfree w ⟨hw.1.le, hw.2.trans hN'⟩).1]
  have hfreeε : M.IsFree q ε := ((ustrict_iff _).1 hstrict).2
  have hz : (shift q ε 0, shift v ε 0) = (q 0 + ε • v 0, v 0) := by
    rw [stab_shift_zero, stab_shift_zero, hqε, hvε]
  have hv0 : v 0 ≠ 0 := outs_ne_zero_of_kinetic hxK
  obtain ⟨T, hT, n, cs, s, l, hF, hTt, hl, hw, hfr⟩ := outs_rich_state hν hN hrich hreg'
    hfreeε.stab_shift (by rw [stab_shift_zero, hvε]; exact hxV)
    (by rw [stab_shift_zero, hvε]; exact hv0) (by
      intro a ha
      obtain ⟨b, hb, hbr⟩ := hR (ε + a)
      refine ⟨b - ε, by linarith, ?_⟩
      have h1 : M.symbolsOn (Ioc a (b - ε)) (shift q ε) (shift v ε) =
          M.symbolsOn (Ioc (ε + a) b) q v := by
        ext e
        rw [mem_symbolsOn_iff hreg (J := Ioc (ε + a) b)
          (fun τ hτ => (add_pos hεpos ha).trans hτ.1),
          mem_symbolsOn_iff hreg' (J := Ioc a (b - ε)) (fun τ hτ => (ha.trans hτ.1).le)]
        constructor
        · rintro ⟨τ, hτ, c, hc, hcn⟩
          exact ⟨ε + τ, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, c, hc, hcn⟩
        · rintro ⟨τ, hτ, c, hc, hcn⟩
          refine ⟨τ - ε, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, c, hc, ?_⟩
          unfold shift; rw [add_sub_cancel]; exact hcn
      rw [h1]; exact hbr)
  rw [stab_shift_zero, stab_shift_zero] at hF hw hfr
  have hflight : outsFlight M ε (q 0, ⟨v 0, hxV⟩) = (q ε, v ε) := by
    rw [outsFlight_apply, hqε, hvε]
  refine mem_iUnion.2 ⟨(N, ⟨n, cs⟩, k), (q 0, ⟨v 0, hxV⟩), ⟨hxK, hk, ?_, ?_, ?_⟩, rfl⟩
  · change FollowsWord cs (outsFlight M ε (q 0, ⟨v 0, hxV⟩))
    rw [hflight]; exact hw
  · change ∃ᶠ y in 𝓝 (outsFlight M ε (q 0, ⟨v 0, hxV⟩)), neutralDim cs y = 1
    rw [hflight]; exact hfr
  · change neutralDim cs (outsFlight M ε (q 0, ⟨v 0, hxV⟩)) ≠ 1
    rw [hflight]
    intro h1
    refine hns ⟨q, v, ⟨rfl, ⟨ε₀, hε₀, hfree⟩, hreg⟩, ε, ε + T, hεpos, by linarith, hfreeε,
      s, l, hF, by rw [hTt]; ring, ?_⟩
    exact outs_neutral_eq_span cs (x := (q ε, v ε)) (by rw [hvε]; exact hxV)
      (by rw [hvε]; exact hv0) hw hF hl h1

end Conclusion

end Outs

alias outgoing_rich_sufficient_ae := Outs.outgoing_rich_sufficient_ae

end Model

end HardBallsBox
