-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.ReductionBase
public import HardBallsBox.Proofs.ExclusionBase
public import HardBallsBox.Proofs.ThinOrbit
public import HardBallsBox.Proofs.Clusters
public import HardBallsBox.Proofs.Antipodal
public import HardBallsBox.Proofs.BalancedAll
public import HardBallsBox.Proofs.SignFlips
public import HardBallsBox.Proofs.Slices
public import HardBallsBox.Proofs.SingularNonrich
public import HardBallsBox.Proofs.PastSingularCover
public import HardBallsBox.Proofs.WithinBase
public import HardBallsBox.Proofs.BalancedWindow
public import HardBallsBox.Proofs.BalancedNeutral
public import HardBallsBox.Proofs.SlimSets

/-!
# Singular trajectories that are rich in no direction form a slim set

A state after a simple singularity with a poor future lies, near each such state, on one analytic
hypersurface whose conormals have a negative quadratic form: the hypersurface of the past
singularity, transported along the flow for a rational time. The part of it whose orbit uses, after
a given time, only the symbols of one of the three kinds of non-rich tails is closed. It contains no
relatively open piece of the hypersurface: almost every state of such a piece would have a regular
forward orbit that finally uses only these symbols, but these orbits form a thin set. For balanced
parities one uses that by one-sided exclusion for the smaller system the piece contains, after a
change of signs, a state with a sufficient window, and that this is an open condition. Hence the
part has topological codimension at least two. Countably many such parts cover the states after a
singularity with a poor future, and time reversal gives the states before a singularity.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal ContDiff

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

namespace Sg19

/-! ### Hypersurfaces whose conormals have entries in `𝒵` -/

variable (M) in
/-- A linear form that is represented by two vectors of `𝒵` with a negative inner product. -/
@[expose] def SlimNeg (L : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ) : Prop :=
  ∃ z ∈ M.velSpace, ∃ w ∈ M.velSpace, M.massInner z w < 0 ∧
    ∀ ξ : Conf ι ν × Conf ι ν, L ξ = M.massInner z ξ.1 + M.massInner w ξ.2

theorem SlimNeg.negForm {L : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ} (h : SlimNeg M L) : M.NegForm L := by
  obtain ⟨z, -, w, -, h1, h2⟩ := h
  exact ⟨z, w, h1, h2⟩

theorem SlimNeg.ne_zero {L : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ} (h : SlimNeg M L) : L ≠ 0 := by
  obtain ⟨z, -, w, -, h1, h2⟩ := h
  rintro rfl
  have h3 := h2 (w, 0)
  simp only [mInner_zero_right, add_zero] at h3
  exact h1.ne h3.symm

variable (M) in
/-- An analytic hypersurface `φ = 0` of interior states in the open set `W`, whose conormals have a
negative quadratic form. -/
structure SlimHyp (W : Set (Conf ι ν × Conf ι ν)) (φ : Conf ι ν × Conf ι ν → ℝ) : Prop where
  isOpen : IsOpen W
  strict : ∀ x ∈ W, M.UStrict x.1
  analytic : AnalyticOnNhd ℝ φ W
  neg : ∀ x ∈ W, φ x = 0 → SlimNeg M (fderiv ℝ φ x)

theorem SlimHyp.mono {W W' : Set (Conf ι ν × Conf ι ν)} {φ : Conf ι ν × Conf ι ν → ℝ}
    (h : SlimHyp M W φ) (hW' : IsOpen W') (hsub : W' ⊆ W) : SlimHyp M W' φ :=
  ⟨hW', fun x hx => h.strict x (hsub hx), h.analytic.mono hsub, fun x hx => h.neg x (hsub hx)⟩

/-- A hypersurface that is not empty is not a null set in its dimension: otherwise it would not
separate the two sides. -/
theorem SlimHyp.pos {W : Set (Conf ι ν × Conf ι ν)} {φ : Conf ι ν × Conf ι ν → ℝ}
    (h : SlimHyp M W φ) {x₀ : Conf ι ν × Conf ι ν} (hx₀ : x₀ ∈ W) (h0 : φ x₀ = 0) :
    μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1] {x ∈ W | φ x = 0} ≠ 0 := by
  intro hnull
  obtain ⟨r, hr, hrW⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (h.isOpen.mem_nhds hx₀)
  have hcont : ContinuousOn φ (Metric.closedBall x₀ r) := fun x hx =>
    (h.analytic x (hrW hx)).continuousAt.continuousWithinAt
  set A : Set (Conf ι ν × Conf ι ν) := {x ∈ Metric.closedBall x₀ r | φ x = 0} with hA
  have hAc : IsClosed A := by
    exact hcont.preimage_isClosed_of_isClosed Metric.isClosed_closedBall
      (isClosed_singleton (x := (0 : ℝ)))
  have hAS : A ⊆ {x ∈ W | φ x = 0} := fun x hx => ⟨hrW hx.1, hx.2⟩
  have hA0 : μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1] A = 0 :=
    measure_mono_null hAS hnull
  have hcon := Slim.isPreconnected_convex_diff_of_null hAc hA0 (Metric.isOpen_ball (x := x₀) (ε := r))
    (convex_ball x₀ r)
  -- both signs occur in the ball
  have hd0 : fderiv ℝ φ x₀ ≠ 0 := (h.neg x₀ hx₀ h0).ne_zero
  obtain ⟨ξ, hξ⟩ : ∃ ξ, fderiv ℝ φ x₀ ξ ≠ 0 := by
    by_contra! h1
    exact hd0 (ContinuousLinearMap.ext h1)
  have key : ∀ (s : ℝ) (η : Conf ι ν × Conf ι ν), 0 < s * fderiv ℝ φ x₀ η →
      ∃ x ∈ Metric.ball x₀ r, 0 < s * φ x := by
    intro s η hs
    have hline : HasDerivAt (fun t : ℝ => s * φ (x₀ + t • η)) (s * fderiv ℝ φ x₀ η) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => x₀ + t • η) η 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add x₀
      have h2 : HasFDerivAt φ (fderiv ℝ φ x₀) (x₀ + (0 : ℝ) • η) := by
        simpa using (h.analytic x₀ hx₀).differentiableAt.hasFDerivAt
      exact (h2.comp_hasDerivAt (0 : ℝ) h1).const_mul s
    have hball : ∀ᶠ t : ℝ in 𝓝 0, x₀ + t • η ∈ Metric.ball x₀ r := by
      have h1 : Continuous fun t : ℝ => x₀ + t • η := by fun_prop
      refine h1.continuousAt.eventually_mem ?_
      simpa using Metric.ball_mem_nhds x₀ hr
    have h2 := (hline.tendsto_slope_zero_right.eventually (lt_mem_nhds hs)).and
      ((hball.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)
    obtain ⟨t, h3, h4, h5⟩ := h2.exists
    refine ⟨_, h4, ?_⟩
    simp only [zero_add, zero_smul, add_zero, h0, mul_zero, sub_zero, smul_eq_mul] at h3
    exact (mul_pos_iff_of_pos_left (inv_pos.2 h5)).1 h3
  have hsq : 0 < fderiv ℝ φ x₀ ξ * fderiv ℝ φ x₀ ξ := mul_self_pos.2 hξ
  obtain ⟨x₁, hx₁, h1⟩ := key 1 (fderiv ℝ φ x₀ ξ • ξ) (by
    rw [map_smul, smul_eq_mul, one_mul]; exact hsq)
  obtain ⟨x₂, hx₂, h2⟩ := key (-1) ((-fderiv ℝ φ x₀ ξ) • ξ) (by
    rw [map_smul, smul_eq_mul]; linarith)
  have hm₁ : x₁ ∈ Metric.ball x₀ r \ A := ⟨hx₁, fun h3 => by rw [h3.2] at h1; linarith⟩
  have hm₂ : x₂ ∈ Metric.ball x₀ r \ A := ⟨hx₂, fun h3 => by rw [h3.2] at h2; linarith⟩
  obtain ⟨x₃, hx₃, h3⟩ := hcon.intermediate_value hm₂ hm₁
    (hcont.mono (sdiff_subset.trans Metric.ball_subset_closedBall))
    (show (0 : ℝ) ∈ Icc (φ x₂) (φ x₁) from ⟨by linarith, by linarith⟩)
  exact hx₃.2 ⟨Metric.ball_subset_closedBall hx₃.1, h3⟩

/-! ### Transport along the flow -/

variable (M) in
/-- The state `x` leads to the state `y` along a regular segment of the length `T`. -/
@[expose] def SlimLeads (T : ℝ) (x y : Conf ι ν × Conf ι ν) : Prop :=
  ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows x.1 x.2 s l ∧ totalTime s l = T ∧
    endState x.1 x.2 s l = y

theorem SlimLeads.strict_end {T : ℝ} {x y : Conf ι ν × Conf ι ν} (h : SlimLeads M T x y) :
    M.UStrict y.1 := by
  obtain ⟨s, l, hF, -, rfl⟩ := h
  exact hF.stab_strict_end

/-- The state at the beginning of a segment is determined by the state at the end and the length. -/
theorem SlimLeads.unique {T : ℝ} {x x' y : Conf ι ν × Conf ι ν} (hx : M.UStrict x.1)
    (hx' : M.UStrict x'.1) (h : SlimLeads M T x y) (h' : SlimLeads M T x' y) : x = x' := by
  obtain ⟨s, l, hF, hT, hE⟩ := h
  obtain ⟨s', l', hF', hT', hE'⟩ := h'
  obtain ⟨s₁, l₁, g1, g2, g3, -⟩ := Rfam.follows_reverse l _ _ _ hx hF
  obtain ⟨s₂, l₂, g1', g2', g3', -⟩ := Rfam.follows_reverse l' _ _ _ hx' hF'
  rw [hE] at g1 g3
  rw [hE'] at g1' g3'
  obtain ⟨rfl, rfl⟩ := g1.stab_unique _ _ _ _ _ _ g1' (by rw [g2, g2', hT, hT'])
  have h1 := g3.symm.trans g3'
  rw [Prod.mk.injEq] at h1
  exact Prod.ext h1.1 (neg_injective h1.2)

/-- A conormal with entries in `𝒵` is carried along a word to such a conormal, whose quadratic form is
not larger. -/
theorem slim_conormal (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → ∀ z ∈ M.velSpace, ∀ w ∈ M.velSpace, ∃ z' ∈ M.velSpace, ∃ w' ∈ M.velSpace,
      (∀ ξ, M.massInner z' (tangentMap q V s l ξ).1 + M.massInner w' (tangentMap q V s l ξ).2 =
        M.massInner z ξ.1 + M.massInner w ξ.2) ∧ M.massInner z' w' ≤ M.massInner z w := by
  induction l with
  | nil =>
    intro q V s hF z hz w hw
    obtain ⟨h1, h2⟩ := conormal_free (M := M) s z w
    refine ⟨z, hz, w - s • z, M.velSpace.sub_mem hw (M.velSpace.smul_mem _ hz), fun ξ => h1 ξ, ?_⟩
    have h3 : M.massInner z (w - s • z) = M.massInner z w - s * M.massInner z z := h2
    rw [h3]
    have := mul_nonneg hF.1.le (mInner_self_nonneg (M := M) z)
    linarith
  | cons a l ih =>
    intro q V s hF z hz w hw
    obtain ⟨hs, -, h1, h2, h3⟩ := hF
    obtain ⟨h4, h5⟩ := conormal_free (M := M) s z w
    obtain ⟨h6, h7, -, h8⟩ := conormal_collision a.1 (q + s • V) V z (w - s • z) h1.1 h2
    have hw1 : a.1.out (q + s • V) (w - s • z) ∈ M.velSpace :=
      out_mem _ _ (M.velSpace.sub_mem hw (M.velSpace.smul_mem _ hz))
    have hz1 : a.1.out (q + s • V) z -
        a.1.theta (q + s • V) V (a.1.out (q + s • V) (w - s • z)) ∈ M.velSpace :=
      M.velSpace.sub_mem (out_mem _ _ hz) (by rw [theta_apply]; exact kick_mem _ _ _ _)
    obtain ⟨z', hz', w', hw', h9, h10⟩ := ih _ _ _ h3 _ hz1 _ hw1
    refine ⟨z', hz', w', hw', fun ξ => ?_, h10.trans ?_⟩
    · have h11 := h9 (a.1.tangent (q + s • V) V (freeMap ι ν s ξ))
      exact h11.trans ((h6 _).trans (h4 ξ))
    · have h11 := h8 (a.1.out (q + s • V) (w - s • z))
      have h12 := mul_nonneg hs.le (mInner_self_nonneg (M := M) z)
      have h13 : M.massInner (a.1.out (q + s • V) z -
          a.1.theta (q + s • V) V (a.1.out (q + s • V) (w - s • z)))
          (a.1.out (q + s • V) (w - s • z)) = M.massInner z (w - s • z) -
            M.massInner (a.1.theta (q + s • V) V (a.1.out (q + s • V) (w - s • z)))
              (a.1.out (q + s • V) (w - s • z)) := h7
      have h14 : M.massInner z (w - s • z) = M.massInner z w - s * M.massInner z z := h5
      linarith

/-- A hypersurface is carried along the flow for a fixed time to a hypersurface near the state that is
reached. -/
theorem SlimHyp.transport [Nonempty ι] {W : Set (Conf ι ν × Conf ι ν)}
    {φ : Conf ι ν × Conf ι ν → ℝ} (h : SlimHyp M W φ) {T : ℝ} {x₁ y₁ : Conf ι ν × Conf ι ν}
    (hx₁W : x₁ ∈ W) (hL : SlimLeads M T x₁ y₁) :
    ∃ (W' : Set (Conf ι ν × Conf ι ν)) (φ' : Conf ι ν × Conf ι ν → ℝ), SlimHyp M W' φ' ∧
      y₁ ∈ W' ∧ ∀ y ∈ W', ∃ x ∈ W, φ x = φ' y ∧ SlimLeads M T x y := by
  obtain ⟨s, l, hF₁, rfl, rfl⟩ := hL
  have hx₁s := h.strict x₁ hx₁W
  set E : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν :=
    fun y => Twop.endFun (l.map Prod.fst) (y, totalTime s l) with hEdef
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hEs : ContDiffAt ℝ ω E x₁ :=
    ContDiffAt.comp x₁ (g := Twop.endFun (l.map Prod.fst))
      (f := fun y : Conf ι ν × Conf ι ν => (y, totalTime s l))
      (Wmea.analytic_endFun l _ _ _ hF₁ _) (contDiffAt_id.prodMk contDiffAt_const)
  have hev := Wmea.eventually_end hx₁s hF₁
  -- the derivative is invertible
  obtain ⟨-, s₁, l₁, hF₁', hT₁, hE₁, hD₁⟩ := hev.self_of_nhds
  obtain ⟨rfl, rfl⟩ := hF₁'.stab_unique _ _ _ _ _ _ hF₁ hT₁
  let e' : (Conf ι ν × Conf ι ν) ≃L[ℝ] (Conf ι ν × Conf ι ν) :=
    (LinearEquiv.ofInjectiveEndo _ (tangentMap_injective hF₁)).toContinuousLinearEquiv
  have he' : (e' : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν)) =
      LinearMap.toContinuousLinearMap (tangentMap x₁.1 x₁.2 s₁ l₁) :=
    ContinuousLinearMap.ext fun y => rfl
  have hGd : HasFDerivAt E (e' : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν)) x₁ := by
    rw [he']
    exact hD₁
  let e := hEs.toOpenPartialHomeomorph E hGd hω
  have hx₁e : x₁ ∈ e.source := hEs.mem_toOpenPartialHomeomorph_source hGd hω
  have hsymm : ContDiffAt ℝ ω e.symm (E x₁) := hEs.to_localInverse hGd hω
  rw [hE₁]
  change ∃ W' φ', SlimHyp M W' φ' ∧ E x₁ ∈ W' ∧ _
  set x₀ := E x₁ with hx₀
  have hex₀ : e.symm x₀ = x₁ := e.left_inv hx₁e
  have hxt : x₀ ∈ e.target := e.map_source hx₁e
  -- a neighbourhood of the new state
  set Good : Set (Conf ι ν × Conf ι ν) := {y | M.UStrict y.1 ∧ ∃ (s' : ℝ)
    (l' : List (M.Contact × ℝ)), Follows y.1 y.2 s' l' ∧ totalTime s' l' = totalTime s₁ l₁ ∧
      endState y.1 y.2 s' l' = E y ∧
      HasFDerivAt E (LinearMap.toContinuousLinearMap (tangentMap y.1 y.2 s' l')) y} with hGood
  have hGoodn : Good ∈ 𝓝 x₁ := hev
  have hnear : ∀ᶠ y in 𝓝 x₀, y ∈ e.target ∧ e.symm y ∈ W ∧ e.symm y ∈ Good ∧
      AnalyticAt ℝ e.symm y := by
    have h1 : Tendsto e.symm (𝓝 x₀) (𝓝 x₁) := by
      have := hsymm.continuousAt.tendsto
      rwa [hex₀] at this
    exact (show ∀ᶠ y in 𝓝 x₀, y ∈ e.target from e.open_target.mem_nhds hxt).and
      ((show ∀ᶠ y in 𝓝 x₀, e.symm y ∈ W from h1.eventually (h.isOpen.mem_nhds hx₁W)).and
        ((show ∀ᶠ y in 𝓝 x₀, e.symm y ∈ Good from h1.eventually hGoodn).and
          hsymm.analyticAt.eventually_analyticAt))
  obtain ⟨W', hW'sub, hW', hx₀W'⟩ := mem_nhds_iff.1 hnear
  have hlead : ∀ y ∈ W', SlimLeads M (totalTime s₁ l₁) (e.symm y) y := by
    intro y hy
    obtain ⟨hyt, -, ⟨-, s', l', hF', hT', hE', -⟩, -⟩ := hW'sub hy
    have h2 : E (e.symm y) = y := e.right_inv hyt
    exact ⟨s', l', hF', hT', hE'.trans h2⟩
  refine ⟨W', fun y => φ (e.symm y), ⟨hW', fun y hy => (hlead y hy).strict_end, fun y hy =>
    AnalyticAt.comp (g := φ) (f := e.symm) (h.analytic _ (hW'sub hy).2.1) (hW'sub hy).2.2.2,
    fun y hy hy0 => ?_⟩, hx₀W', fun y hy => ⟨e.symm y, (hW'sub hy).2.1, rfl, hlead y hy⟩⟩
  obtain ⟨hyt, hyW, ⟨-, s', l', hF', hT', -, hD'⟩, hys⟩ := hW'sub hy
  obtain ⟨z, hz, w, hw, hzw, hzd⟩ := h.neg _ hyW hy0
  obtain ⟨z', hz', w', hw', h1, h2⟩ := slim_conormal l' _ _ _ hF' z hz w hw
  refine ⟨z', hz', w', hw', h2.trans_lt hzw, fun ξ => ?_⟩
  have hsd := hys.differentiableAt.hasFDerivAt
  have h3 : HasFDerivAt (fun y => φ (e.symm y)) _ y :=
    (h.analytic _ hyW).differentiableAt.hasFDerivAt.comp y hsd
  rw [h3.fderiv]
  set η := fderiv ℝ e.symm y ξ with hη
  change fderiv ℝ φ (e.symm y) η = _
  rw [hzd]
  -- the inverse of the derivative
  have h4 : HasFDerivAt (fun y => E (e.symm y)) _ y := hD'.comp y hsd
  have h5 : (fun y => E (e.symm y)) =ᶠ[𝓝 y] id := by
    filter_upwards [e.open_target.mem_nhds hyt] with y' hy'
    exact e.right_inv hy'
  have h6 := h4.unique ((hasFDerivAt_id y).congr_of_eventuallyEq h5)
  have h7 : tangentMap (e.symm y).1 (e.symm y).2 s' l' η = ξ :=
    congrArg (fun L : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν) => L ξ) h6
  rw [← h1 η, h7]

/-! ### Hits with other symbols after a given time -/

variable (M) in
/-- The states from which a regular word leads, after the time `a`, to a hit with a symbol outside
`P`. -/
@[expose] def SlimLate (P : Set M.Symbol) (a : ℝ) : Set (Conf ι ν × Conf ι ν) :=
  {x | M.UStrict x.1 ∧ ∃ T > a, ∃ y, SlimLeads M T x y ∧
    ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows y.1 y.2 s l ∧ ∃ c ∈ l, c.1.e ∉ P}

theorem slimLate_anti (P : Set M.Symbol) {a a' : ℝ} (h : a ≤ a') :
    SlimLate M P a' ⊆ SlimLate M P a := by
  rintro x ⟨hx, T, hT, h1⟩
  exact ⟨hx, T, h.trans_lt hT, h1⟩

theorem isOpen_slimLate (P : Set M.Symbol) (a : ℝ) : IsOpen (SlimLate M P a) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx, T, hT, y, ⟨s₀, l₀, hF₀, hT₀, hE₀⟩, s, l, hF, c, hc, hcP⟩
  obtain ⟨G, hG, hG0, hGn⟩ := follows_persist_strict hF₀ hx
  have hy : M.UStrict y.1 := hE₀ ▸ hF₀.stab_strict_end
  obtain ⟨F, -, -, hev⟩ := follows_persist_strict hF hy
  have h1 : Tendsto G (𝓝 x) (𝓝 y) := by
    have := hG.continuousAt.tendsto
    rwa [hG0, hE₀] at this
  filter_upwards [hGn, h1.eventually hev] with x' h2 h3
  obtain ⟨g1, s', l', -, g3, g4, g5⟩ := h2
  obtain ⟨-, s'', l'', k1, k2, -⟩ := h3
  have h4 : c.1 ∈ l''.map Prod.fst := k1 ▸ List.mem_map_of_mem hc
  obtain ⟨c', hc', h5⟩ := List.mem_map.1 h4
  exact ⟨g1, T, hT, G x', ⟨s', l', g3, g4.trans hT₀, g5⟩, s'', l'', k2, c', hc', by rwa [h5]⟩

/-- The states at the end have the same relative positions and velocities when the initial states have
them. -/
theorem slim_end_sameRel (l : List (M.Contact × ℝ)) : ∀ (q V q' V' : Conf ι ν) (s : ℝ),
    Rfam.SameRel M q q' → Rfam.SameRel M V V' →
    Rfam.SameRel M (endState q V s l).1 (endState q' V' s l).1 ∧
      Rfam.SameRel M (endState q V s l).2 (endState q' V' s l).2 := by
  induction l with
  | nil =>
    intro q V q' V' s hq hV
    exact ⟨hq.flight hV s, hV⟩
  | cons a l ih =>
    intro q V q' V' s hq hV
    exact ih _ _ _ _ _ (hq.flight hV s) ((hq.flight hV s).out hV a.1)

/-- A common drift does not change the contacts. -/
theorem slimLate_congr {P : Set M.Symbol} {a : ℝ} {q V V' : Conf ι ν} (hV : Rfam.SameRel M V V')
    (h : (q, V) ∈ SlimLate M P a) : (q, V') ∈ SlimLate M P a := by
  obtain ⟨hx, T, hT, y, ⟨s₀, l₀, hF₀, hT₀, rfl⟩, s, l, hF, h1⟩ := h
  have hq : Rfam.SameRel M q q := fun _ => rfl
  obtain ⟨h2, h3⟩ := slim_end_sameRel l₀ q V q V' s₀ hq hV
  exact ⟨hx, T, hT, _, ⟨s₀, l₀, (Rfam.follows_congr l₀ _ _ _ _ _ hq hV hF₀).1, hT₀, rfl⟩, s, l,
    (Rfam.follows_congr l _ _ _ _ _ h2 h3 hF).1, h1⟩

/-- An orbit that uses only the symbols in `P` after the time `a` belongs to a state that is not in the
open set. -/
theorem slim_not_late {P : Set M.Symbol} {a : ℝ} (ha : 0 ≤ a) {x : Conf ι ν × Conf ι ν}
    {q v : ℝ → Conf ι ν} (hq : M.OrbitOf (Ici 0) q v x) (hP : M.symbolsOn (Ioi a) q v ⊆ P) :
    x ∉ SlimLate M P a := by
  rintro ⟨hx, T, hT, y, ⟨s₀, l₀, hF₀, rfl, rfl⟩, s, l, hF, c, hc, hcP⟩
  obtain ⟨hreg, rfl⟩ := hq
  have h1 := hF₀.stab_endState_eq (fun τ hτ => hreg τ hτ.1) hx
  have hT0 : 0 ≤ totalTime s₀ l₀ := ha.trans hT.le
  have hs := hF₀.stab_strict_end
  simp only at hs hF
  rw [h1] at hF hs
  have hreg' := hreg.stab_shift hT0
  have h2 := (Wmea.word_symbols (x := (q (totalTime s₀ l₀), v (totalTime s₀ l₀))) hs
    ⟨hreg', by rw [stab_shift_zero, stab_shift_zero]⟩ hF c.1.e).2 ⟨c, hc, rfl⟩
  obtain ⟨τ, hτ, c', hc', h3⟩ := (mem_symbolsOn_iff hreg' (J := Ioc 0 (totalTime s l))
    (fun u hu => hu.1.le) _).1 h2
  refine hcP (hP ((mem_symbolsOn_iff hreg (J := Ioi a) (fun u hu => ha.trans (le_of_lt hu)) _).2
    ⟨totalTime s₀ l₀ + τ, ?_, c', hc', h3⟩))
  exact lt_of_lt_of_le hT (le_add_of_nonneg_right hτ.1.le)

/-- Conversely, an orbit of a state outside the open set uses only the symbols in `P` after the time
`a`. -/
theorem slim_symbols {P : Set M.Symbol} {a : ℝ} (ha : 0 ≤ a) {x : Conf ι ν × Conf ι ν}
    (hx : M.UStrict x.1) {q v : ℝ → Conf ι ν} (hq : M.OrbitOf (Ici 0) q v x)
    (h : x ∉ SlimLate M P a) : M.symbolsOn (Ioi a) q v ⊆ P := by
  intro e he
  by_contra heP
  obtain ⟨τ, hτ, c, hc, hcτ⟩ := (mem_symbolsOn_iff hq.1 (J := Ioi a)
    (fun u hu => ha.trans (le_of_lt hu)) e).1 he
  obtain ⟨t, ht, hfree⟩ := stab_exists_free_between hq.1 ha hτ
  have ht0 : 0 < t := ha.trans_lt ht.1
  obtain ⟨s₀, l₀, hF₀, hT₀, hE₀⟩ := Wmea.exists_word hx hq ht0 hfree
  obtain ⟨t', ht', hfree'⟩ := stab_exists_free_between hq.1 (ht0.trans ht.2).le (lt_add_one τ)
  have hreg' := hq.1.stab_shift ht0.le
  have hs : M.UStrict (q t) := hfree.stab_strict hq.1 ht0.le
  have horb : M.OrbitOf (Ici 0) (shift q t) (shift v t) (q t, v t) :=
    ⟨hreg', by rw [stab_shift_zero, stab_shift_zero]⟩
  have htt : 0 < t' - t := by linarith [ht.2, ht'.1]
  obtain ⟨s, l, hF, hT, -⟩ := Wmea.exists_word (x := (q t, v t)) hs horb htt (by
    unfold IsFree shift
    rw [add_sub_cancel]
    exact hfree')
  obtain ⟨c', hc', hce⟩ := (Wmea.word_symbols (x := (q t, v t)) hs horb hF e).1
    ((mem_symbolsOn_iff hreg' (J := Ioc 0 (totalTime s l)) (fun u hu => hu.1.le) e).2 ⟨τ - t, ⟨by linarith [ht.2], by
      rw [hT]; linarith [ht'.1]⟩, c, hc, by unfold shift; rw [add_sub_cancel]; exact hcτ⟩)
  exact h ⟨hx, t, ht.1, (q t, v t), ⟨s₀, l₀, hF₀, hT₀, hE₀⟩, s, l, hF, c', hc', by rwa [hce]⟩

/-! ### Pieces of hypersurfaces contain states with other symbols -/

variable (M) in
/-- Every hypersurface contains a state from which a word leads, after a given time, to a hit with a
symbol outside `P`. -/
@[expose] def SlimEscapes (P : Set M.Symbol) : Prop :=
  ∀ (W : Set (Conf ι ν × Conf ι ν)) (φ : Conf ι ν × Conf ι ν → ℝ), SlimHyp M W φ →
    (∃ x ∈ W, φ x = 0) → ∀ a : ℝ, ∃ x ∈ W, φ x = 0 ∧ x ∈ SlimLate M P a

/-- When the orbits that use only symbols in `P` form a thin set, every hypersurface contains states
with other symbols. -/
theorem slimEscapes_of_thin {P : Set M.Symbol}
    (hno : M.Thin {x | M.UStrict x.1 ∧ ¬ ∃ q v, M.OrbitOf (Ici 0) q v x})
    (hP : M.Thin (M.Within P)) : SlimEscapes M P := by
  rintro W φ h ⟨x₀, hx₀, h0⟩ a
  by_contra! hcon
  have hneg : ∀ x ∈ W, φ x = 0 → M.NegForm (fderiv ℝ φ x) := fun x hx hx0 =>
    (h.neg x hx hx0).negForm
  refine h.pos hx₀ h0 (measure_mono_null ?_ (measure_union_null
    (hno W φ h.isOpen h.strict h.analytic hneg)
    (thin_finallyWithin hP W φ h.isOpen h.strict h.analytic hneg)))
  rintro x ⟨hxW, hx0⟩
  by_cases hq : ∃ q v, M.OrbitOf (Ici 0) q v x
  · obtain ⟨q, v, hq'⟩ := hq
    exact Or.inr ⟨hxW, hx0, h.strict x hxW, q, v, hq', max a 0, slim_symbols (le_max_right _ _)
      (h.strict x hxW) hq' fun h1 => hcon x hxW hx0 (slimLate_anti P (le_max_left _ _) h1)⟩
  · exact Or.inl ⟨hxW, hx0, h.strict x hxW, hq⟩

/-! ### Sufficient windows -/

/-- A sufficient window persists for the states nearby. -/
theorem slim_window_open (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {x : Conf ι ν × Conf ι ν}
    (hx : M.UStrict x.1) (h : M.HasWindow x) : ∀ᶠ y in 𝓝 x, M.HasWindow y := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have h0 : M.internalFun x.2 ≠ 0 := by
    intro h1
    have h2 := Avog.speed_pos_of_window hν hN h
    rw [speed, h1] at h2
    simp [massNorm] at h2
  obtain ⟨s, l, hF, hn⟩ := h
  set cs : Fin l.length → M.Contact := fun i => (l.get i).1 with hcs
  have hl : l.map Prod.fst = List.ofFn cs := by
    rw [hcs]
    conv_lhs => rw [← List.ofFn_get l, List.map_ofFn]
    rfl
  have hw : FollowsWord cs x := ⟨hx, s, l, hF, hl⟩
  have hdim : neutralDim cs x = 1 := by
    rw [Rfam.neutralDim_eq hw hF hl, hn]
    exact finrank_span_singleton h0
  obtain ⟨g, hg, hg'⟩ := Outs.outs_rank_test (M := M) cs 0
  have hfl : ∀ y : M.LState, Outs.outsFlight M 0 y = (y.1, y.2.1) := fun y => by
    rw [Outs.outsFlight_apply, zero_smul, add_zero]
  have hsame : ∀ V : Conf ι ν, Rfam.SameRel M V (M.internalFun V) := fun V e =>
    (Bneu.bneu_internal_sameRel M V e).symm
  have hrest : ∀ y : Conf ι ν × Conf ι ν, FollowsWord cs y → M.internalFun y.2 ≠ 0 →
      (g (M.restState y) = 0 ↔ 1 < neutralDim cs y) := by
    intro y hy hy0
    obtain ⟨h1, h2⟩ := Rfam.followsWord_congr (hsame y.2) (show FollowsWord cs (y.1, y.2) from hy)
    have h3 : Outs.outsFlight M 0 (M.restState y) = (y.1, M.internalFun y.2) := hfl _
    have h4 := hg' (M.restState y) (by rw [h3]; exact h1) fun h5 => hy0 (congrArg Subtype.val h5)
    rw [h3, h2] at h4
    exact h4
  have hxs : g (M.restState x) ≠ 0 := by
    intro h1
    have h2 := (hrest x hw h0).1 h1
    omega
  have hgc : ContinuousAt g (M.restState x) := by
    refine (hg (M.restState x) ⟨?_, fun h5 => h0 (congrArg Subtype.val h5)⟩).continuousAt
    rw [hfl]
    exact (Rfam.followsWord_congr (hsame x.2) (show FollowsWord cs (x.1, x.2) from hw)).1
  have hrc : Continuous fun y : Conf ι ν × Conf ι ν => M.restState y :=
    (Avoi.restLin M).continuous_of_finiteDimensional
  have e1 : ∀ᶠ y in 𝓝 x, g (M.restState y) ≠ 0 :=
    (ContinuousAt.comp (g := g) (f := fun y => M.restState y) hgc hrc.continuousAt).eventually_ne hxs
  have e2 : ∀ᶠ y : Conf ι ν × Conf ι ν in 𝓝 x, M.internalFun y.2 ≠ 0 :=
    (((Bneu.bneu_internal_continuous M).comp continuous_snd).continuousAt).eventually_ne h0
  have e3 : ∀ᶠ y in 𝓝 x, FollowsWord cs y := (isOpen_followsWord cs).mem_nhds hw
  filter_upwards [e1, e2, e3] with y h1 h2 h3
  have h4 : ¬ 1 < neutralDim cs y := fun h5 => h1 ((hrest y h3 h2).2 h5)
  have h5 : 1 ≤ neutralDim cs y := by
    have h6 := Rfam.one_le_neutralDim cs (x := (y.1, M.internalFun y.2))
      (Bneu.bneu_internal_mem M y.2) h2
    rwa [(Rfam.followsWord_congr (hsame y.2) (show FollowsWord cs (y.1, y.2) from h3)).2] at h6
  have h6 := Bneu.bneu_span (p := y.1) (V := y.2) h3 (by change neutralDim cs y = 1; omega) h2
  obtain ⟨-, s', l', hF', hl'⟩ := id h3
  refine ⟨s', l', hF', ?_⟩
  rw [← vneutral_pmap cs h3 hF' hl']
  exact h6

/-- A state with a sufficient window at the time zero has one at a slightly later time. -/
theorem slim_windowLater {x : Conf ι ν × Conf ι ν} (hx : M.UStrict x.1) {q v : ℝ → Conf ι ν}
    (hq : M.OrbitOf (Ici 0) q v x) (h : M.HasWindow x) : M.WindowLater x := by
  obtain ⟨s, l, hF, hn⟩ := h
  have hs := hF.pos
  have hb : 0 < s / 2 := half_pos hs
  have hbs : s / 2 < s := half_lt_self hs
  have hF₀ : Follows x.1 x.2 (s / 2) ([] : List (M.Contact × ℝ)) :=
    ⟨hb, fun u hu => Rfam.follows_free hF u ⟨hu.1, hu.2.trans_lt hbs⟩⟩
  have h1 : (x.1 + (s / 2) • x.2, x.2) = (q (s / 2), v (s / 2)) := by
    obtain ⟨hreg, rfl⟩ := hq
    have h2 := hF₀.stab_endState_eq (fun τ hτ => hreg τ hτ.1) hx
    rw [stab_totalTime_nil] at h2
    exact h2
  obtain ⟨h2, -, h3⟩ := Rfam.follows_advance hb hbs hF
  refine ⟨q, v, hq, s / 2, hb, ?_, ?_⟩
  · have h4 := hF₀.stab_strict_end
    have h5 : x.1 + (s / 2) • x.2 = q (s / 2) := congrArg Prod.fst h1
    have h6 : M.UStrict (x.1 + (s / 2) • x.2) := h4
    rw [h5] at h6
    exact ((ustrict_iff _).1 h6).2
  · rw [← h1]
    refine ⟨s - s / 2, l, h2, ?_⟩
    simp only
    rw [h3]
    exact hn

/-- By one-sided exclusion for the smaller system every hypersurface contains states whose parities on
the axes in `S` are not balanced by the given signs after a given time. -/
theorem slimEscapes_balanced (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hin : SemialgebraicGraphs)
    (hno : M.Thin {x | M.UStrict x.1 ∧ ¬ ∃ q v, M.OrbitOf (Ici 0) q v x})
    {S : Finset (Fin ν)} (hS : S ⊆ M.box) (hne : S.Nonempty)
    (hs : (M.sub Finset.univ S hS).Settled) (hx : (M.sub Finset.univ S hS).OneSidedExclusion)
    (σ : Fin ν → ι → ℤˣ) : SlimEscapes M (M.balancedSymbols S σ) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hcard : 2 ≤ Fintype.card (Finset.univ : Finset ι) := by
    rwa [Fintype.card_coe, Finset.card_univ]
  rintro W φ h ⟨x₀, hx₀, h0⟩ a₀
  suffices hsuff : ∀ a : ℝ, 0 ≤ a → ∃ x ∈ W, φ x = 0 ∧ x ∈ SlimLate M (M.balancedSymbols S σ) a by
    obtain ⟨x, hxW, hx0, h1⟩ := hsuff (max a₀ 0) (le_max_right _ _)
    exact ⟨x, hxW, hx0, slimLate_anti _ (le_max_left _ _) h1⟩
  intro a ha
  by_contra! hcon
  set M' := M.sub Finset.univ S hS with hM'
  set Ψ := Bwin.flipStates hS σ with hΨ
  -- a state of the hypersurface with a regular forward orbit
  obtain ⟨x₁, hx₁W, hx₁0, q, v, hq⟩ : ∃ x ∈ W, φ x = 0 ∧ ∃ q v, M.OrbitOf (Ici 0) q v x := by
    by_contra! h1
    refine h.pos hx₀ h0 (measure_mono_null ?_ (hno W φ h.isOpen h.strict h.analytic
      fun x hx hx0 => (h.neg x hx hx0).negForm))
    rintro x ⟨hxW, hx0⟩
    exact ⟨hxW, hx0, h.strict x hxW, fun ⟨q, v, h2⟩ => h1 x hxW hx0 q v h2⟩
  obtain ⟨b, hb, hfree⟩ := stab_exists_free_between hq.1 ha (lt_add_one a)
  obtain ⟨s, l, hF, hT, hE⟩ := Wmea.exists_word (h.strict x₁ hx₁W) hq (ha.trans_lt hb.1) hfree
  obtain ⟨W', φ', h', hy₁, hback⟩ := h.transport hx₁W ⟨s, l, hF, hT, rfl⟩
  have hx₁s := h.strict x₁ hx₁W
  have hy₁0 : φ' (endState x₁.1 x₁.2 s l) = 0 := by
    obtain ⟨x, hxW, h1, h2⟩ := hback _ hy₁
    rw [← h1, h2.unique (h.strict x hxW) hx₁s ⟨s, l, hF, hT, rfl⟩, hx₁0]
  -- all symbols of the zeros after the transport are balanced
  have hsym : ∀ y ∈ W', φ' y = 0 → ∀ (s : ℝ) (l : List (M.Contact × ℝ)), Follows y.1 y.2 s l →
      ∀ c ∈ l, c.1.e ∈ M.balancedSymbols S σ := by
    intro y hy hy0 s l hF c hc
    by_contra h1
    obtain ⟨x, hxW, h2, h3⟩ := hback y hy
    exact hcon x hxW (h2.trans hy0) ⟨h.strict x hxW, b, hb.1, y, h3, s, l, hF, c, hc, h1⟩
  have hwithin : ∀ y ∈ W', φ' y = 0 → ∀ q v, M.OrbitOf (Ici 0) q v y →
      M.symbolsOn (Ioi 0) q v ⊆ M.balancedSymbols S σ := by
    intro y hy hy0 q v hq
    refine slim_symbols le_rfl (h'.strict y hy) hq ?_
    rintro ⟨-, T, hT, z, ⟨s₁, l₁, g1, -, rfl⟩, s₂, l₂, g2, c, hc, hcP⟩
    obtain ⟨r, k, k1, -, k3, -⟩ := Rfam.follows_append l₁ _ _ _ _ _ g1 g2
    have h1 : c.1 ∈ k.map Prod.fst := by
      rw [k3]
      exact List.mem_append_right _ (List.mem_map_of_mem hc)
    obtain ⟨c', hc', h2⟩ := List.mem_map.1 h1
    exact hcP (h2 ▸ hsym y hy hy0 r k k1 c' hc')
  -- the hypersurface in the smaller system
  have hstrict : ∀ q, M.UStrict q → M'.UStrict (signFlips S σ q) := by
    intro q hq
    rw [← Bwin.flipEmbedding_map hS σ]
    exact (Bwin.flipEmbedding hS σ).map_strict hq
  obtain ⟨z₀, hz₀, hz₀0, hwin⟩ := hx (Ψ.symm ⁻¹' W') (fun y => φ' (Ψ.symm y))
    (h'.isOpen.preimage Ψ.symm.continuous) (by
      intro y hy
      have h1 := hstrict _ (h'.strict _ hy)
      have h2 : y = (signFlips S σ (Ψ.symm y).1, signFlips S σ (Ψ.symm y).2) := by
        rw [← Bwin.flipStates_apply hS σ, ← hΨ, Ψ.apply_symm_apply]
      rw [h2]
      exact h1)
    (fun y hy => AnalyticAt.comp (g := φ') (f := Ψ.symm) (h'.analytic _ hy)
      (Ψ.symm.toContinuousLinearMap.analyticAt y)) (by
      intro y hy hy0
      obtain ⟨z, -, w, -, hzw, hL⟩ := h'.neg _ hy hy0
      refine ⟨signFlips S σ z, signFlips S σ w, by rwa [Bwin.massInner_signFlips], fun ξ => ?_⟩
      have h1 : fderiv ℝ (fun y => φ' (Ψ.symm y)) y =
          (fderiv ℝ φ' (Ψ.symm y)).comp (Ψ.symm : _ →L[ℝ] _) :=
        ((h'.analytic _ hy).differentiableAt.hasFDerivAt.comp y Ψ.symm.hasFDerivAt).fderiv
      have h2 : ξ = (signFlips S σ (Ψ.symm ξ).1, signFlips S σ (Ψ.symm ξ).2) := by
        rw [← Bwin.flipStates_apply hS σ, ← hΨ, Ψ.apply_symm_apply]
      rw [h1]
      change fderiv ℝ φ' (Ψ.symm y) (Ψ.symm ξ) = _
      rw [hL]
      conv_rhs => rw [h2]
      rw [Bwin.massInner_signFlips, Bwin.massInner_signFlips])
    ⟨Ψ (endState x₁.1 x₁.2 s l), by rwa [mem_preimage, Ψ.symm_apply_apply], by
      rw [Ψ.symm_apply_apply]; exact hy₁0⟩
  -- the states nearby have a sufficient window
  have hz₀s : M'.UStrict z₀.1 := by
    have h1 := hstrict _ (h'.strict _ hz₀)
    have h2 : z₀ = (signFlips S σ (Ψ.symm z₀).1, signFlips S σ (Ψ.symm z₀).2) := by
      rw [← Bwin.flipStates_apply hS σ, ← hΨ, Ψ.apply_symm_apply]
    rw [h2]
    exact h1
  have hev : ∀ᶠ y in 𝓝 (Ψ.symm z₀), M'.HasWindow (Ψ y) := by
    refine Ψ.continuous.continuousAt.eventually ?_
    rw [Ψ.apply_symm_apply]
    exact slim_window_open (by omega) hcard hz₀s hwin
  obtain ⟨O, hO, hOo, hzO⟩ := eventually_nhds_iff.1 hev
  have h'' := h'.mono (h'.isOpen.inter hOo) inter_subset_left
  have hneg : ∀ x ∈ W' ∩ O, φ' x = 0 → M.NegForm (fderiv ℝ φ' x) := fun x hx hx0 =>
    (h''.neg x hx hx0).negForm
  refine h''.pos ⟨hz₀, hzO⟩ hz₀0 (measure_mono_null ?_ (measure_union_null
    (hno _ φ' h''.isOpen h''.strict h''.analytic hneg)
    (thin_balanced_window hν hN hin hS hne hs σ _ φ' h''.isOpen h''.strict h''.analytic hneg)))
  rintro y ⟨⟨hyW, hyO⟩, hy0⟩
  have hys := h'.strict y hyW
  by_cases hq : ∃ q v, M.OrbitOf (Ici 0) q v y
  · obtain ⟨q, v, hq⟩ := hq
    have h1 := hwithin y hyW hy0 q v hq
    refine Or.inr ⟨⟨hyW, hyO⟩, hy0, ⟨hys, q, v, hq, h1⟩, ?_⟩
    have h2 : q 0 = y.1 := congrArg Prod.fst hq.2
    have h3 := (flips_trajectory hq.1 hS
      ((Bwin.symbolsOn_Ici_subset hq.1 (h2 ▸ hys)).trans h1)).1
    have h4 := hO y hyO
    rw [hΨ, Bwin.flipStates_apply hS σ] at h4
    exact slim_windowLater (M := M') (hstrict _ hys) (q := fun t => signFlips S σ (q t))
      (v := fun t => signFlips S σ (v t)) ⟨h3, by simp only [← hq.2]⟩ h4
  · exact Or.inl ⟨⟨hyW, hyO⟩, hy0, hys, hq⟩

/-! ### Closed pieces of the hypersurfaces in the space of lifted states -/

/-- A vector of `𝒵` does not see the common drift. -/
theorem slim_mInner_internal [Nonempty ι] {w : Conf ι ν} (hw : w ∈ M.velSpace) (u : Conf ι ν) :
    M.massInner w (M.internalFun u) = M.massInner w u := by
  obtain ⟨m, hm⟩ := Avoi.internal_add_common (M := M) u
  have h1 : M.massInner w (Avoi.common M m) = 0 := by
    have h2 : M.massInner w (Avoi.common M m) =
        ∑ s, (if s ∈ M.box then 0 else m s) * ∑ i, M.mass i * w i s := by
      unfold massInner
      simp only [PiLp.inner_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Avoi.common_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    rw [h2]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : s ∈ M.box
    · rw [ite_eq_left hs, zero_mul]
    · rw [hw s hs, mul_zero]
  have h3 : M.massInner w u = M.massInner w (M.internalFun u) + M.massInner w (Avoi.common M m) := by
    rw [← mInner_add_right]
    exact congrArg (M.massInner w) hm
  rw [h3, h1, add_zero]

variable (M) in
/-- The part, near `y₀`, of the hypersurface `φ = 0` in the space of lifted states of the states from
which no word leads, after the time `a`, to a hit with a symbol outside `P`. -/
@[expose] def slimPiece (φ : Conf ι ν × Conf ι ν → ℝ) (y₀ : M.LState) (r : ℝ) (P : Set M.Symbol)
    (a : ℝ) : Set M.LState :=
  {y ∈ Metric.closedBall y₀ r | φ (y.1, y.2.1) = 0 ∧ ((y.1, y.2.1) : Conf ι ν × Conf ι ν) ∉
    SlimLate M P a}

/-- These parts are closed null sets of topological codimension at least two. -/
theorem slim_piece (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) {W : Set (Conf ι ν × Conf ι ν)}
    {φ : Conf ι ν × Conf ι ν → ℝ} (h : SlimHyp M W φ) {y₀ : M.LState} {r : ℝ}
    (hr : ∀ y ∈ Metric.closedBall y₀ r, ((y.1, y.2.1) : Conf ι ν × Conf ι ν) ∈ W)
    {P : Set M.Symbol} (hP : SlimEscapes M P) (a : ℝ) :
    M.CodimTwo (slimPiece M φ y₀ r P a) ∧
      (Measure.addHaar : Measure M.LState) (slimPiece M φ y₀ r P a) = 0 := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  set J : M.LState →L[ℝ] (Conf ι ν × Conf ι ν) := Outs.outsIncl M with hJ
  have hJa : ∀ y : M.LState, J y = (y.1, y.2.1) := fun y => rfl
  set ψ : M.LState → ℝ := fun y => φ (J y) with hψ
  set V : Set M.LState := J ⁻¹' W with hV
  have hVo : IsOpen V := h.isOpen.preimage J.continuous
  have hψa : AnalyticOnNhd ℝ ψ V := fun y hy =>
    AnalyticAt.comp (g := φ) (f := J) (h.analytic _ hy) (J.analyticAt y)
  have hψd : ∀ y ∈ V, fderiv ℝ ψ y = (fderiv ℝ φ (J y)).comp J := fun y hy =>
    ((h.analytic _ hy).differentiableAt.hasFDerivAt.comp y J.hasFDerivAt).fderiv
  have hd : ∀ y ∈ V, ψ y = 0 → fderiv ℝ ψ y ≠ 0 := by
    intro y hy hy0 h1
    obtain ⟨z, hz, w, hw, hzw, hL⟩ := h.neg _ hy hy0
    have h2 := congrArg (fun L : M.LState →L[ℝ] ℝ => L (w, 0)) (hψd y hy)
    rw [h1] at h2
    have h3 : fderiv ℝ φ (J y) (w, 0) = 0 := h2.symm
    rw [hL] at h3
    simp only [mInner_zero_right, add_zero] at h3
    exact hzw.ne h3
  have hsub : slimPiece M φ y₀ r P a ⊆ V := fun y hy => hr y hy.1
  have hzero : ∀ y ∈ slimPiece M φ y₀ r P a, ψ y = 0 := fun y hy => hy.2.1
  have hclosed : IsClosed (slimPiece M φ y₀ r P a) := by
    have h1 : ContinuousOn ψ (Metric.closedBall y₀ r) := fun y hy =>
      (hψa y (hr y hy)).continuousAt.continuousWithinAt
    have h2 := h1.preimage_isClosed_of_isClosed Metric.isClosed_closedBall
      (isClosed_singleton (x := (0 : ℝ)))
    have h3 : IsClosed (J ⁻¹' (SlimLate M P a)ᶜ) :=
      (isOpen_slimLate P a).isClosed_compl.preimage J.continuous
    have h4 : slimPiece M φ y₀ r P a =
        (Metric.closedBall y₀ r ∩ ψ ⁻¹' {0}) ∩ J ⁻¹' (SlimLate M P a)ᶜ := by
      ext y
      constructor
      · rintro ⟨g1, g2, g3⟩; exact ⟨⟨g1, g2⟩, g3⟩
      · rintro ⟨⟨g1, g2⟩, g3⟩; exact ⟨g1, g2, g3⟩
    rw [h4]
    exact h2.inter h3
  refine ⟨codimTwo_of_hypersurface hν hN hVo (fun y hy => (hψa y hy).contDiffAt.contDiffWithinAt)
    hd hclosed hsub hzero ?_, ?_⟩
  · -- the hypersurface contains near each of its points states with other symbols
    rintro O hO ⟨y₁, ⟨hy₁O, hy₁V⟩, hy₁0⟩
    set R : (Conf ι ν × Conf ι ν) →L[ℝ] M.LState :=
      LinearMap.toContinuousLinearMap (Avoi.restLin M) with hR
    have hRa : ∀ x, R x = (x.1, M.internal x.2) := fun x => rfl
    have hJR : ∀ x, J (R x) = (x.1, M.internalFun x.2) := fun x => rfl
    have hRJ : R (J y₁) = y₁ := by
      refine Prod.ext rfl (Subtype.ext ?_)
      change M.internalFun y₁.2.1 = y₁.2.1
      funext i
      ext s
      rw [Bneu.bneu_internal_apply]
      by_cases hs : s ∈ M.box
      · rw [ite_eq_left hs, sub_zero]
      · rw [ite_eq_right hs, y₁.2.2 s hs, zero_div, sub_zero]
    have hhyp : SlimHyp M (R ⁻¹' (O ∩ V)) fun x => ψ (R x) := by
      refine ⟨(hO.inter hVo).preimage R.continuous, fun x hx => h.strict (J (R x)) hx.2, fun x hx =>
        AnalyticAt.comp (g := ψ) (f := R) (hψa _ hx.2) (R.analyticAt x), fun x hx hx0 => ?_⟩
      obtain ⟨z, hz, w, hw, hzw, hL⟩ := h.neg _ hx.2 hx0
      refine ⟨z, hz, w, hw, hzw, fun ξ => ?_⟩
      have h1 : fderiv ℝ (fun x => ψ (R x)) x = (fderiv ℝ ψ (R x)).comp R :=
        ((hψa _ hx.2).differentiableAt.hasFDerivAt.comp x R.hasFDerivAt).fderiv
      rw [h1, hψd _ hx.2]
      change fderiv ℝ φ (J (R x)) (J (R ξ)) = _
      rw [hL, hJR]
      simp only
      rw [slim_mInner_internal hw]
    obtain ⟨x, hxW, hx0, hxl⟩ := hP _ _ hhyp ⟨J y₁, by
      rw [mem_preimage, hRJ]; exact ⟨hy₁O, hy₁V⟩, by simp only [hRJ]; exact hy₁0⟩ a
    refine ⟨R x, hxW, hx0, fun h1 => h1.2.2 ?_⟩
    exact slimLate_congr (q := x.1) (V := x.2)
      (fun e => (Bneu.bneu_internal_sameRel M x.2 e).symm) hxl
  · refine measure_null_of_locally_null _ fun y hy => ?_
    obtain ⟨O, hO, h1⟩ := Outs.outs_null_hypersurface (Measure.addHaar : Measure M.LState)
      (hψa y (hsub hy)).contDiffAt (hd y (hsub hy) (hzero y hy))
    have h2 : slimPiece M φ y₀ r P a ∩ O ⊆ O ∩ {y | ψ y = 0} := fun y' hy' =>
      ⟨hy'.2, hzero y' hy'.1⟩
    exact ⟨_, inter_mem_nhdsWithin _ hO, measure_mono_null h2 h1⟩

/-! ### Countable covers by closed null sets of codimension two -/

variable (M) in
/-- The set is covered by countably many closed null sets of topological codimension at least two. -/
@[expose] def SlimCov (Z : Set M.LState) : Prop :=
  ∃ C : ℕ → Set M.LState, (∀ k, M.CodimTwo (C k) ∧
    (Measure.addHaar : Measure M.LState) (C k) = 0) ∧ Z ⊆ ⋃ k, C k

theorem SlimCov.mono {Z Z' : Set M.LState} (h : SlimCov M Z) (hsub : Z' ⊆ Z) : SlimCov M Z' := by
  obtain ⟨C, h1, h2⟩ := h
  exact ⟨C, h1, hsub.trans h2⟩

theorem slimCov_one {A : Set M.LState} (h : M.CodimTwo A)
    (h0 : (Measure.addHaar : Measure M.LState) A = 0) : SlimCov M A :=
  ⟨fun _ => A, fun _ => ⟨h, h0⟩, fun _ hx => mem_iUnion.2 ⟨0, hx⟩⟩

theorem slimCov_empty : SlimCov M (∅ : Set M.LState) :=
  slimCov_one ⟨isClosed_empty, interior_empty, fun G _ h => by rwa [sdiff_empty]⟩ measure_empty

theorem slimCov_iUnion {κ : Type*} [Countable κ] {Z : κ → Set M.LState}
    (h : ∀ i, SlimCov M (Z i)) : SlimCov M (⋃ i, Z i) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · rw [iUnion_of_empty]
    exact slimCov_empty
  choose C hC hCs using h
  obtain ⟨g, hg⟩ := exists_surjective_nat (κ × ℕ)
  refine ⟨fun k => C (g k).1 (g k).2, fun k => hC _ _, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hCs i hi)
  obtain ⟨k, hk⟩ := hg (i, n)
  exact mem_iUnion.2 ⟨k, by rw [hk]; exact hn⟩

/-- It is sufficient to cover the parts of the set near each of its points. -/
theorem slimCov_of_local {Z : Set M.LState}
    (h : ∀ x ∈ Z, ∃ U ∈ 𝓝 x, SlimCov M (Z ∩ U)) : SlimCov M Z := by
  choose! U hU hcov using h
  obtain ⟨t, hts, htc, hZ⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := U)
    fun x hx => mem_nhdsWithin_of_mem_nhds (hU x hx)
  have : Countable t := htc.to_subtype
  refine (slimCov_iUnion (κ := t) (Z := fun x => Z ∩ U x) fun x => hcov x (hts x.2)).mono ?_
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hZ hx)
  exact mem_iUnion.2 ⟨⟨y, hy⟩, hx, hxy⟩

/-- Time reversal carries such covers to such covers. -/
theorem SlimCov.rev {Z : Set M.LState} (h : SlimCov M Z) : SlimCov M (rev ⁻¹' Z) := by
  obtain ⟨C, h1, h2⟩ := h
  obtain ⟨f, hf⟩ := Tran.exists_revEquiv M
  have hfr : (f.toHomeomorph : M.LState → M.LState) = Model.rev := funext hf
  refine ⟨fun k => Model.rev ⁻¹' C k, fun k => ⟨⟨?_, ?_, fun G hG hGc => ?_⟩,
    Tran.null_rev (h1 k).2⟩, fun x hx => ?_⟩
  · rw [← hfr]
    exact (h1 k).1.1.preimage f.toHomeomorph.continuous
  · rw [← hfr, ← f.toHomeomorph.preimage_interior, (h1 k).1.2.1, preimage_empty]
  · rw [← hfr]
    have h3 := (h1 k).1.2.2 (f.toHomeomorph '' G) (f.toHomeomorph.isOpenMap G hG)
      (hGc.image _ f.toHomeomorph.continuous.continuousOn)
    have h4 : G \ f.toHomeomorph ⁻¹' C k = f.toHomeomorph ⁻¹' (f.toHomeomorph '' G \ C k) := by
      rw [preimage_sdiff, f.toHomeomorph.injective.preimage_image]
    rw [h4, f.toHomeomorph.isPreconnected_preimage]
    exact h3
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (h2 hx)
    exact mem_iUnion.2 ⟨k, hk⟩

/-! ### The hypersurfaces of the past singularities -/

/-- The open set of the chart for the past singularities of one type. -/
def slimSet : Outs.OutsKind M → Set (Conf ι ν × Conf ι ν)
  | .inl c => interior {x | M.UStrict x.1 ∧ c.e.relVel x.2 ≠ 0 ∧ 0 < c.singTime x}
  | .inr p => interior {x | M.UStrict x.1 ∧ 0 < p.1.singBack x ∧
      (‖p.1.rel (x.1 - p.1.singBack x • x.2)‖ = 2 * M.radius ∧
        0 < inner ℝ (p.1.rel (x.1 - p.1.singBack x • x.2)) (p.1.e.relVel x.2)) ∧
      (‖p.2.rel (x.1 - p.2.singBack x • x.2)‖ = 2 * M.radius ∧
        0 < inner ℝ (p.2.rel (x.1 - p.2.singBack x • x.2)) (p.2.e.relVel x.2)) ∧
      LinearIndependent ℝ ![p.1.e.lift (p.1.rel (x.1 - p.1.singBack x • x.2)),
        p.2.e.lift (p.2.rel (x.1 - p.2.singBack x • x.2))]}

/-- The analytic function that vanishes at the states with a past singularity of the given type. -/
noncomputable def slimFun : Outs.OutsKind M → Conf ι ν × Conf ι ν → ℝ
  | .inl c => c.singPoly
  | .inr p => fun x => p.1.singBack x - p.2.singBack x

theorem slim_neg {L : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ} {α : Conf ι ν} {σ : ℝ} (hσ : 0 < σ)
    (hαZ : α ∈ M.velSpace) (hα : α ≠ 0) (h : ∀ ξ, L ξ = M.massInner α (ξ.1 - σ • ξ.2)) :
    SlimNeg M L := by
  refine ⟨α, hαZ, (-σ) • α, M.velSpace.smul_mem _ hαZ, ?_, fun ξ => ?_⟩
  · rw [mInner_smul_right]
    have := mInner_self_pos (M := M) hα
    nlinarith
  · rw [h, mInner_sub_right, mInner_smul_right, mInner_smul_left]
    ring

theorem slim_lift_mem (e : M.Symbol) (z : EuclideanSpace ℝ (Fin ν)) : e.lift z ∈ M.velSpace :=
  normalSpace_le _ (lift_mem _ _)

/-- The states with a past singularity of a given type form a hypersurface with negative conormals. -/
theorem slim_chart_hyp (k : Outs.OutsKind M) : SlimHyp M (slimSet k) (slimFun k) := by
  rcases k with c | ⟨c₁, c₂⟩
  · refine ⟨isOpen_interior, fun x hx => (interior_subset hx).1,
      fun x _ => ((c.contDiff_singPoly (N := ω)).contDiffAt).analyticAt, fun x hx h0 => ?_⟩
    obtain ⟨-, hU, hpos⟩ := interior_subset hx
    change c.singPoly x = 0 at h0
    change SlimNeg M (fderiv ℝ c.singPoly x)
    have hr := M.radius_pos
    have hn := (c.singPoly_eq_zero_iff hU).1 h0
    refine slim_neg (α := (2 * ‖c.e.relVel x.2‖ ^ 2 / c.e.redMass) •
      c.e.lift (c.rel (x.1 - c.singTime x • x.2))) hpos
      (M.velSpace.smul_mem _ (slim_lift_mem _ _)) ?_ fun ξ => ?_
    · intro h1
      have h2 := (smul_eq_zero.1 h1).resolve_left (by have := redMass_pos c.e; positivity)
      have h3 := relVel_lift c.e (c.rel (x.1 - c.singTime x • x.2))
      rw [h2, map_zero] at h3
      rw [← h3, norm_zero] at hn
      linarith
    · rw [c.fderiv_singPoly hU h0, sing_mInner_smul_lift]
      have := (redMass_pos c.e).ne'
      field_simp
  · refine ⟨isOpen_interior, fun x hx => (interior_subset hx).1, fun x hx => ?_,
      fun x hx h0 => ?_⟩
    · obtain ⟨-, -, ⟨m₁, o₁⟩, ⟨m₂, o₂⟩, -⟩ := interior_subset hx
      exact (c₁.singBack_props m₁ o₁).2.1.sub (c₂.singBack_props m₂ o₂).2.1
    obtain ⟨-, hpos, ⟨m₁, o₁⟩, ⟨m₂, o₂⟩, hli⟩ := interior_subset hx
    change c₁.singBack x - c₂.singBack x = 0 at h0
    change SlimNeg M (fderiv ℝ (fun x => c₁.singBack x - c₂.singBack x) x)
    simp only at hpos m₁ o₁ m₂ o₂ hli
    have h12 : c₂.singBack x = c₁.singBack x := (sub_eq_zero.1 h0).symm
    obtain ⟨-, a₁, d₁, -⟩ := c₁.singBack_props m₁ o₁
    obtain ⟨-, a₂, d₂, -⟩ := c₂.singBack_props m₂ o₂
    rw [h12] at hli d₂ o₂ m₂
    set s := c₁.singBack x with hs
    have hr₁ := redMass_pos c₁.e
    refine slim_neg (α :=
      (c₁.e.redMass * inner ℝ (c₁.rel (x.1 - s • x.2)) (c₁.e.relVel x.2))⁻¹ •
          c₁.e.lift (c₁.rel (x.1 - s • x.2)) -
        (c₂.e.redMass * inner ℝ (c₂.rel (x.1 - s • x.2)) (c₂.e.relVel x.2))⁻¹ •
          c₂.e.lift (c₂.rel (x.1 - s • x.2))) hpos (M.velSpace.sub_mem
            (M.velSpace.smul_mem _ (slim_lift_mem _ _))
            (M.velSpace.smul_mem _ (slim_lift_mem _ _))) ?_ fun ξ => ?_
    · intro h1
      have h2 := (LinearIndependent.pair_iff.1 hli)
        (c₁.e.redMass * inner ℝ (c₁.rel (x.1 - s • x.2)) (c₁.e.relVel x.2))⁻¹
        (-(c₂.e.redMass * inner ℝ (c₂.rel (x.1 - s • x.2)) (c₂.e.relVel x.2))⁻¹)
        (by rw [neg_smul, ← sub_eq_add_neg]; exact h1)
      exact (by positivity : (c₁.e.redMass *
        inner ℝ (c₁.rel (x.1 - s • x.2)) (c₁.e.relVel x.2))⁻¹ ≠ 0) h2.1
    · rw [mInner_sub_left, ← d₁, ← d₂]
      have h3 := (a₁.differentiableAt.hasFDerivAt.sub a₂.differentiableAt.hasFDerivAt).fderiv
      exact DFunLike.congr_fun h3 ξ

/-- Every state in the first flight after a simple singularity lies on one of these hypersurfaces. -/
theorem slim_chart_mem {x₀ : Conf ι ν × Conf ι ν} (h : M.PastSingular x₀) :
    ∃ k : Outs.OutsKind M, x₀ ∈ slimSet k ∧ slimFun k x₀ = 0 := by
  obtain ⟨σ₀, hσ₀, hfree, hsing⟩ := h
  have hx : M.UStrict x₀.1 := by simpa using hfree 0 ⟨le_rfl, hσ₀⟩
  have hstrict : ∀ᶠ x : Conf ι ν × Conf ι ν in 𝓝 x₀, M.UStrict x.1 :=
    continuousAt_fst.eventually ((Brid.isOpen_uStrict M).mem_nhds hx)
  rcases hsing with ⟨c, honly, htan, hU⟩ | ⟨c₁, c₂, hne, hn₁, hn₂, hoth, hli, ho₁, ho₂⟩
  · have ht : c.singTime x₀ = σ₀ := c.singTime_eq hU htan
    refine ⟨.inl c, mem_interior_iff_mem_nhds.2 ?_, ?_⟩
    · filter_upwards [hstrict, (c.sing_contDiff_relVel (N := 0)).continuous.continuousAt.eventually_ne hU,
        (c.continuousAt_singTime hU).eventually (lt_mem_nhds (by rwa [ht]))] with x h1 h2 h3
      exact ⟨h1, h2, h3⟩
    · change c.singPoly x₀ = 0
      rw [c.singPoly_eq_zero_iff hU, ht]; exact honly.1
  · obtain ⟨ht₁, ha₁, hd₁, hev₁⟩ := c₁.singBack_props hn₁ ho₁
    obtain ⟨ht₂, ha₂, hd₂, hev₂⟩ := c₂.singBack_props hn₂ ho₂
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
    refine ⟨.inr (c₁, c₂), mem_interior_iff_mem_nhds.2 ?_, ?_⟩
    · filter_upwards [hstrict, ha₁.continuousAt.eventually (lt_mem_nhds (by rwa [ht₁])), hev₁, hev₂,
        e2] with x h1 h2 h3 h4 h5
      exact ⟨h1, h2, h3, h4, h5⟩
    · change c₁.singBack x₀ - c₂.singBack x₀ = 0
      rw [ht₁, ht₂, sub_self]

/-! ### The cover -/

/-- The states that left a singularity of the type `k`, up to the first flight after it, a time `T` ago
and whose orbit uses only symbols in `P` after the time `a` have such a cover. -/
theorem slim_cover_part (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (k : Outs.OutsKind M) (T : ℝ)
    {P : Set M.Symbol} (hP : SlimEscapes M P) (a : ℝ) :
    SlimCov M {y | (∃ z ∈ slimSet k, slimFun k z = 0 ∧ SlimLeads M T z (y.1, y.2.1)) ∧
      ((y.1, y.2.1) : Conf ι ν × Conf ι ν) ∉ SlimLate M P a} := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hk := slim_chart_hyp k
  refine slimCov_of_local fun y₀ hy₀ => ?_
  obtain ⟨⟨z₀, hz₀, -, hL₀⟩, -⟩ := hy₀
  obtain ⟨W', φ', h', hy₀W, hback⟩ := hk.transport hz₀ hL₀
  have hJ : Continuous fun y : M.LState => ((y.1, y.2.1) : Conf ι ν × Conf ι ν) := by fun_prop
  obtain ⟨r, hr, hrW⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((h'.isOpen.preimage hJ).mem_nhds (show y₀ ∈ _ from hy₀W))
  obtain ⟨h1, h2⟩ := slim_piece hν hN h' (y₀ := y₀) (r := r) (fun y hy => hrW hy) hP a
  refine ⟨Metric.closedBall y₀ r, Metric.closedBall_mem_nhds _ hr, (slimCov_one h1 h2).mono ?_⟩
  rintro y ⟨⟨⟨z, hz, hz0, hL⟩, hlate⟩, hyr⟩
  refine ⟨hyr, ?_, hlate⟩
  obtain ⟨x, hx, h3, h4⟩ := hback _ (hrW hyr)
  rw [← h3, h4.unique (hk.strict x hx) (hk.strict z hz) hL, hz0]

/-- The types of the tails that are not rich: two clusters, balanced parities, or one antipodal pair. -/
abbrev SlimTail (ι : Type*) (ν : ℕ) : Type _ :=
  Finset ι ⊕ (Finset (Fin ν) × (Fin ν → ι → ℤˣ)) ⊕ (Fin ν → ℤˣ)

variable (M) in
/-- The symbols of a type of tails. -/
@[expose] def slimSymbols : SlimTail ι ν → Set M.Symbol
  | .inl V => M.clusterSymbols V
  | .inr (.inl p) => M.balancedSymbols p.1 p.2
  | .inr (.inr ε₀) => M.antipodalSymbols ε₀

/-- A state after a singularity with a poor future left the first flight after it a rational time ago,
and its forward orbit is not rich. -/
theorem slim_poor_source {m a : ℕ} {x : M.LState} (hx : x ∈ Srch.SrchPoor M m a) :
    (∃ (T : ℚ) (k : Outs.OutsKind M), ∃ z ∈ slimSet k, slimFun k z = 0 ∧
      SlimLeads M T z (x.1, x.2.1)) ∧
      ∃ q v, M.OrbitOf (Ici 0) q v (x.1, x.2.1) ∧ ¬ M.RichForward q v := by
  obtain ⟨⟨hx1, hx2⟩, q, v, t₀, -, ht₀, hq, hv, hreg, ⟨ε, hε, hfl⟩, hsing, hpoor⟩ := hx
  refine ⟨?_, q, v, ⟨(regularOn_iff _ _ _).2 fun t ht => hreg t (ht₀.trans_le ht),
    Prod.ext hq hv⟩, fun h => ?_⟩
  · obtain ⟨δ, hδ, hδ0, hδs⟩ := Srch.srch_free_right ht₀ (fun u hu => hreg u hu.1) hε
      fun u hu => (hfl u hu).1
    obtain ⟨T, hT1, hT2⟩ := exists_rat_btwn (sub_lt_self (-t₀) (lt_min hδ hε))
    have hTδ : -t₀ - (T : ℝ) < δ := by linarith [min_le_left δ ε]
    have hTε : -t₀ - (T : ℝ) < ε := by linarith [min_le_right δ ε]
    have hT0 : (0 : ℝ) < T := by linarith [min_le_left δ ε]
    have hflT : ∀ u ∈ Ico (0 : ℝ) ε, v (t₀ + u) = v t₀ ∧ q (t₀ + u) = q t₀ + u • v t₀ := by
      intro u hu
      have h1 := hfl (t₀ + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rwa [add_sub_cancel_left] at h1
    obtain ⟨g1, g2⟩ := hflT (-t₀ - T) ⟨by linarith, hTε⟩
    have h0 : t₀ + (-t₀ - (T : ℝ)) = -T := by ring
    rw [h0] at g1 g2
    obtain ⟨s, l, hF, hT, hE, -⟩ := Srch.srch_word (q := q) (v := v) (a := -(T : ℝ)) (b := 0)
      (by linarith) (fun t ht => hreg t (by linarith [ht.1])) (by rw [hq]; exact hx1)
    have hpast : M.PastSingular (q (-(T : ℝ)), v (-(T : ℝ))) := by
      refine ⟨-t₀ - T, by linarith, fun u hu => ?_, ?_⟩
      · have h1 : q (-(T : ℝ)) - u • v (-(T : ℝ)) = q (t₀ + (-t₀ - T - u)) := by
          rw [(hflT (-t₀ - T - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).2, g1, g2]
          module
        simp only
        rw [h1]
        exact hδs _ ⟨by linarith [hu.2], by linarith [hu.1]⟩
      · simp only
        rw [g1, g2, add_sub_cancel_right]
        exact hsing
    obtain ⟨k, hk, hk0⟩ := slim_chart_mem hpast
    exact ⟨T, k, _, hk, hk0, s, l, hF, by rw [hT]; ring, by rw [hE, hq, hv]⟩
  · obtain ⟨b, hb, hb'⟩ := h a
    exact hpoor b hb hb'

/-- The states after a singularity with a poor future have such a cover. -/
theorem slim_cover_poor (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hin : SemialgebraicGraphs)
    (hno : M.Thin {x | M.UStrict x.1 ∧ ¬ ∃ q v, M.OrbitOf (Ici 0) q v x})
    (hs : M.SmallerSettled) (hx : M.SmallerExcluded) (m a : ℕ) :
    SlimCov M (Srch.SrchPoor M m a) := by
  classical
  have : Countable M.Contact := Brid.countable_contact M
  let Z : Outs.OutsKind M × ℚ × SlimTail ι ν × ℕ → Set M.LState := fun i =>
    if SlimEscapes M (slimSymbols M i.2.2.1) then
      {y | (∃ z ∈ slimSet i.1, slimFun i.1 z = 0 ∧ SlimLeads M (i.2.1 : ℝ) z (y.1, y.2.1)) ∧
        ((y.1, y.2.1) : Conf ι ν × Conf ι ν) ∉ SlimLate M (slimSymbols M i.2.2.1) (i.2.2.2 : ℝ)}
    else ∅
  refine (slimCov_iUnion (Z := Z) fun i => ?_).mono fun x hxp => ?_
  · by_cases h : SlimEscapes M (slimSymbols M i.2.2.1)
    · simp only [Z, h, ite_true]
      exact slim_cover_part hν hN _ _ h _
    · simp only [Z, h, ite_false]
      exact slimCov_empty
  obtain ⟨⟨T, k, z, hz, hz0, hL⟩, q, v, hq, hpoor⟩ := slim_poor_source hxp
  have hreg : M.IsURegularTrajectoryOn (Ioi 0) q v := fun t ht => hq.1 t (le_of_lt ht)
  have hcard : 2 ≤ (Finset.univ : Finset ι).card := by rwa [Finset.card_univ]
  obtain ⟨b, hb, hcase⟩ := nonrich_cases hreg hpoor
  obtain ⟨K, hK, hKb⟩ : ∃ K : SlimTail ι ν, SlimEscapes M (slimSymbols M K) ∧
      M.symbolsOn (Ioi b) q v ⊆ slimSymbols M K := by
    rcases hcase with ⟨V, hV, hV', h1⟩ | ⟨S, hS, σ, hne, h1, -⟩ | ⟨hN2, hbox, hm, ε₀, h1⟩
    · exact ⟨.inl V, slimEscapes_of_thin hno (thin_cluster hν hin hs hV hV'), h1⟩
    · exact ⟨.inr (.inl (S, σ)), slimEscapes_balanced hν hN hin hno hS hne
        (hs _ S hS hcard (Or.inr hne)) (hx _ S hS hcard (Or.inr hne)) σ, h1⟩
    · exact ⟨.inr (.inr ε₀), slimEscapes_of_thin hno (thin_antipodal hν hin hs hN2 hbox hm ε₀), h1⟩
  obtain ⟨n, hn⟩ := exists_nat_ge b
  refine mem_iUnion.2 ⟨(k, T, K, n), ?_⟩
  simp only [Z, hK, ite_true]
  exact ⟨⟨z, hz, hz0, hL⟩, slim_not_late (Nat.cast_nonneg n) hq
    ((Srch.srch_symbolsOn_mono (Ioi_subset_Ioi hn) q v).trans hKb)⟩

/-- The states on a singular trajectory that is rich in no direction are covered by countably many closed
null sets of topological codimension at least two. -/
theorem exists_singular_cover_of_exclusion (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    (hM : M.Nondegenerate) (hin : SemialgebraicGraphs) {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hcoll : M.CollisionBound N₀ ε₀) (hs : M.SmallerSettled) (hx : M.SmallerExcluded) :
    ∃ C : ℕ → Set M.LState, (∀ k, M.CodimTwo (C k) ∧
      (Measure.addHaar : Measure M.LState) (C k) = 0) ∧
      ∀ x ∈ M.interiorStates, (∀ k, x ∉ C k) → ∀ q v t₀, M.IsSingularTrajectory q v t₀ →
        (q 0, v 0) = (x.1, x.2.1) → M.RichForward q v ∨ M.RichBackward q v := by
  have hno := thin_no_orbit hν hN hM hε₀ hcoll
  have h1 : SlimCov M (⋃ i : ℕ × ℕ, Srch.SrchPoor M i.1 i.2) :=
    slimCov_iUnion fun i => slim_cover_poor hν hN hin hno hs hx i.1 i.2
  obtain ⟨C, hC, hCs⟩ : SlimCov M (⋃ b : Bool, if b then ⋃ i : ℕ × ℕ, Srch.SrchPoor M i.1 i.2 else
      rev ⁻¹' ⋃ i : ℕ × ℕ, Srch.SrchPoor M i.1 i.2) := by
    refine slimCov_iUnion fun b => ?_
    cases b
    · simpa using h1.rev
    · simpa using h1
  refine ⟨C, hC, fun x hxi hxC q v t₀ hsing h0 => ?_⟩
  by_contra hcon
  rw [not_or] at hcon
  rcases lt_trichotomy t₀ 0 with ht | ht | ht
  · obtain ⟨m, a, h2⟩ := Srch.srch_poor_fwd hxi ht hsing h0 hcon.1
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hCs (mem_iUnion.2 ⟨true, by
      simpa using ⟨m, a, h2⟩⟩ : x ∈ _))
    exact hxC k hk
  · subst ht
    obtain ⟨-, -, V, ε, -, -, -, hb⟩ := hsing
    exact Srch.srch_singular_not_strict hb.1 (by
      rw [show q 0 = x.1 from (Prod.ext_iff.1 h0).1]; exact hxi.1)
  · obtain ⟨m, a, h2⟩ := Srch.srch_poor_rev hxi ht hsing h0 hcon.2
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hCs (mem_iUnion.2 ⟨false, by
      simpa using ⟨m, a, h2⟩⟩ : x ∈ _))
    exact hxC k hk

end Sg19

alias exists_singular_cover_of_exclusion := Sg19.exists_singular_cover_of_exclusion

end Model

end HardBallsBox
