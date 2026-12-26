-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.LeafBase
public import HardBallsBox.Proofs.LeafPrefix
public import HardBallsBox.Proofs.AvoidingNull
public import HardBallsBox.Proofs.WithinBase
public import HardBallsBox.Proofs.CutVolume
public import HardBallsBox.Proofs.BaireWall

/-!
# One side of time, carried back along a word

The passage along a fixed word during a fixed time is an analytic local diffeomorphism that
preserves the volume. It carries conormals with a negative quadratic form forwards to such conormals, and
conormals with a positive quadratic form backwards to such conormals. Hence the closed set, the flat
spaces and the leaves at a state give the same data at an earlier state.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal ContDiff

namespace Model

namespace Ldpx

/-! ### Smallness near hypersurfaces under a change of variables -/

section Small

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The property of being small near given hypersurfaces is pulled back by an injective Lipschitz
map with a derivative of determinant one. -/
theorem ldpx_smallNear (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → E} {x₀ y₀ : E} {r R : ℝ}
    (hr : 0 < r) {L : ℝ≥0} (hL : LipschitzOnWith L f (Metric.closedBall x₀ r))
    (hinj : InjOn f (Metric.closedBall x₀ r))
    (hd : ∀ x ∈ Metric.ball x₀ r, ∃ A : E →L[ℝ] E, HasFDerivAt f A x ∧ |A.det| = 1)
    (hmaps : MapsTo f (Metric.closedBall x₀ r) (Metric.ball y₀ R)) {Bad Bad' : ℝ → Set E}
    {H H' : ℕ → Set E} (hH : ∀ i, ∀ x ∈ Metric.closedBall x₀ r, f x ∈ H i → x ∈ H' i)
    (hdim : ∀ i, (H i).Nonempty → (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) - 1)
    (hbad : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x ∈ Metric.ball x₀ r, x ∈ Bad' ε → f x ∈ Bad ε)
    (h : SmallNear μ (Metric.ball y₀ R) Bad H) : SmallNear μ (Metric.ball x₀ r) Bad' H' := by
  have hsub : Metric.ball x₀ r ⊆ Metric.closedBall x₀ r := Metric.ball_subset_closedBall
  have hμ : ∀ A ⊆ Metric.ball x₀ r, μ A ≤ μ (f '' A) := fun A hA =>
    Cuts.cut_measure_le_image μ Metric.isOpen_ball (hinj.mono hsub) hd hA
  obtain ⟨⟨K₀, hK₀⟩, h2⟩ := h
  refine ⟨⟨K₀, ?_⟩, fun F hF hanti hnull δ hδ => ?_⟩
  · filter_upwards [hK₀, hbad] with ε h1 hb
    refine ((hμ _ inter_subset_left).trans (measure_mono ?_)).trans h1
    rintro _ ⟨x, ⟨hx, hxb⟩, rfl⟩
    exact ⟨hmaps (hsub hx), hb x hx hxb⟩
  · have hcl : ∀ j, IsClosed (f '' (F j ∩ Metric.closedBall x₀ r)) := fun j =>
      (((isCompact_closedBall x₀ r).inter_left (hF j)).image_of_continuousOn
        (hL.continuousOn.mono inter_subset_right)).isClosed
    have hz : ∀ i, μH[(Module.finrank ℝ E : ℝ) - 1] {y ∈ H i ∩ closure (Metric.ball y₀ R) |
        ∀ j, y ∈ f '' (F j ∩ Metric.closedBall x₀ r)} = 0 := by
      intro i
      rcases (H i).eq_empty_or_nonempty with he | hne
      · refine measure_mono_null (t := ∅) ?_ measure_empty
        rintro y ⟨⟨hy, -⟩, -⟩
        rw [he] at hy
        exact hy
      · have hsub' : {x ∈ H' i ∩ closure (Metric.ball x₀ r) | ∀ j, x ∈ F j} ⊆
            Metric.closedBall x₀ r := fun x hx => Metric.closure_ball_subset_closedBall hx.1.2
        have h1 := (hL.mono hsub').hausdorffMeasure_image_le (hdim i hne)
        rw [hnull i, mul_zero] at h1
        refine measure_mono_null ?_ (nonpos_iff_eq_zero.1 h1)
        rintro y ⟨⟨hy, -⟩, hyF⟩
        obtain ⟨x, ⟨-, hx⟩, rfl⟩ := hyF 0
        refine ⟨x, ⟨⟨hH i x hx hy, ?_⟩, fun j => ?_⟩, rfl⟩
        · rwa [closure_ball x₀ hr.ne']
        · obtain ⟨x', ⟨hx'F, hx'⟩, hxx⟩ := hyF j
          rwa [← hinj hx' hx hxx]
    obtain ⟨j, hj⟩ := h2 (fun j => f '' (F j ∩ Metric.closedBall x₀ r)) hcl
      (fun i j hij => image_mono (inter_subset_inter_left _ (hanti hij))) hz δ hδ
    refine ⟨j, ?_⟩
    filter_upwards [hj, hbad] with ε h1 hb
    refine ((hμ _ (inter_subset_left.trans inter_subset_left)).trans (measure_mono ?_)).trans h1
    rintro _ ⟨x, ⟨⟨hx, hxF⟩, hxb⟩, rfl⟩
    exact ⟨⟨hmaps (hsub hx), ⟨x, ⟨hxF, hsub hx⟩, rfl⟩⟩, hb x hx hxb⟩

end Small

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### The passage along a word as a chart -/

/-- An analytic local diffeomorphism that is the passage along the word `cs` during the time `b`. -/
structure LdpxChart (cs : List M.Contact) (b : ℝ)
    (e : OpenPartialHomeomorph (Conf ι ν × Conf ι ν) (Conf ι ν × Conf ι ν)) : Prop where
  strict : ∀ x ∈ e.source, M.UStrict x.1
  analytic : ∀ x ∈ e.source, AnalyticAt ℝ e x
  word : ∀ x ∈ e.source, ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows x.1 x.2 s l ∧
    l.map Prod.fst = cs ∧ totalTime s l = b ∧ endState x.1 x.2 s l = e x ∧
    HasFDerivAt e (LinearMap.toContinuousLinearMap (tangentMap x.1 x.2 s l)) x
  symm_analytic : ∀ y ∈ e.target, AnalyticAt ℝ e.symm y

/-- Near a state that follows a word the passage along the word is a chart. -/
theorem ldpx_exists_chart {x₀ y₀ : Conf ι ν × Conf ι ν} (hx : M.UStrict x₀.1) {cs : List M.Contact}
    {b : ℝ} (hw : AlongWord cs b x₀ y₀) :
    ∃ e : OpenPartialHomeomorph (Conf ι ν × Conf ι ν) (Conf ι ν × Conf ι ν),
      x₀ ∈ e.source ∧ LdpxChart cs b e := by
  obtain ⟨s, l, hF, rfl, rfl, -⟩ := hw
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨OpenPartialHomeomorph.refl _, mem_univ _, ⟨fun x _ => ?_, fun x _ => analyticAt_id,
      fun x _ => ⟨s, l, ?_, rfl, rfl, Subsingleton.elim _ _, ?_⟩, fun y _ => analyticAt_id⟩⟩
    · rwa [Subsingleton.elim x x₀]
    · rwa [Subsingleton.elim x x₀]
    · convert hasFDerivAt_of_subsingleton _ x using 1
      exact ContinuousLinearMap.ext fun y => Subsingleton.elim _ _
  set E : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν :=
    fun y => Twop.endFun (l.map Prod.fst) (y, totalTime s l) with hEdef
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hEs : ContDiffAt ℝ ω E x₀ :=
    ContDiffAt.comp x₀ (g := Twop.endFun (l.map Prod.fst))
      (f := fun y : Conf ι ν × Conf ι ν => (y, totalTime s l))
      (Wmea.analytic_endFun l _ _ _ hF _) (contDiffAt_id.prodMk contDiffAt_const)
  have hev := Wmea.eventually_end hx hF
  obtain ⟨-, s₁, l₁, hF₁, hT₁, -, hD₁⟩ := hev.self_of_nhds
  obtain ⟨rfl, rfl⟩ := hF₁.stab_unique _ _ _ _ _ _ hF hT₁
  let e' : (Conf ι ν × Conf ι ν) ≃L[ℝ] (Conf ι ν × Conf ι ν) :=
    (LinearEquiv.ofInjectiveEndo _ (tangentMap_injective hF)).toContinuousLinearEquiv
  have he' : (e' : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν)) =
      LinearMap.toContinuousLinearMap (tangentMap x₀.1 x₀.2 s₁ l₁) :=
    ContinuousLinearMap.ext fun y => rfl
  have hGd : HasFDerivAt E (e' : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν)) x₀ := by
    rw [he']
    exact hD₁
  let e := hEs.toOpenPartialHomeomorph E hGd hω
  have hxe : x₀ ∈ e.source := hEs.mem_toOpenPartialHomeomorph_source hGd hω
  have hsymm : ContDiffAt ℝ ω e.symm (E x₀) := hEs.to_localInverse hGd hω
  obtain ⟨F, -, -, hev'⟩ := follows_persist_strict hF hx
  have hall : ∀ᶠ x in 𝓝 x₀, (M.UStrict x.1 ∧ ∃ (s : ℝ) (l : List (M.Contact × ℝ)),
      Follows x.1 x.2 s l ∧ l.map Prod.fst = l₁.map Prod.fst ∧ totalTime s l = totalTime s₁ l₁ ∧
      endState x.1 x.2 s l = E x ∧
      HasFDerivAt E (LinearMap.toContinuousLinearMap (tangentMap x.1 x.2 s l)) x) ∧
      AnalyticAt ℝ E x ∧ AnalyticAt ℝ e.symm (E x) := by
    refine Eventually.and ?_ (hEs.analyticAt.eventually_analyticAt.and
      (hEs.continuousAt.eventually hsymm.analyticAt.eventually_analyticAt))
    filter_upwards [hev, hev'] with x h1 h2
    obtain ⟨hxs, s', l', hF', hT', hE', hD'⟩ := h1
    obtain ⟨-, s'', l'', hl'', hF'', hT'', -⟩ := h2
    obtain ⟨rfl, rfl⟩ := hF'.stab_unique _ _ _ _ _ _ hF'' (hT'.trans hT''.symm)
    exact ⟨hxs, s', l', hF', hl'', hT', hE', hD'⟩
  obtain ⟨V, hVsub, hV, hxV⟩ := mem_nhds_iff.1 hall
  refine ⟨e.restrOpen V hV, ⟨hxe, hxV⟩, ⟨fun x hx => (hVsub hx.2).1.1, fun x hx => (hVsub hx.2).2.1,
    fun x hx => (hVsub hx.2).1.2, fun y hy => ?_⟩⟩
  have h1 : y ∈ e.target ∧ e.symm y ∈ V := by
    have h2 := (e.restrOpen V hV).map_target hy
    have h3 := (e.restrOpen V hV).right_inv hy
    refine ⟨?_, h2.2⟩
    have h4 := e.map_source h2.1
    rwa [show e ((e.restrOpen V hV).symm y) = y from h3] at h4
  have h2 := (hVsub h1.2).2.2
  rwa [show E (e.symm y) = y from e.right_inv h1.1] at h2

section Chart

variable {cs : List M.Contact} {b : ℝ}
  {e : OpenPartialHomeomorph (Conf ι ν × Conf ι ν) (Conf ι ν × Conf ι ν)}

/-- Two words with the same total time lead to the same state. -/
theorem ldpx_along_unique {x y z : Conf ι ν × Conf ι ν} (h : AlongWord cs b x y)
    (h' : AlongWord cs b x z) : y = z := by
  obtain ⟨s, l, hF, -, hT, rfl⟩ := h
  obtain ⟨s', l', hF', -, hT', rfl⟩ := h'
  obtain ⟨rfl, rfl⟩ := hF.stab_unique _ _ _ _ _ _ hF' (hT.trans hT'.symm)
  rfl

theorem LdpxChart.along (he : LdpxChart cs b e) {x : Conf ι ν × Conf ι ν} (hx : x ∈ e.source) :
    AlongWord cs b x (e x) := by
  obtain ⟨s, l, hF, hl, hT, hE, -⟩ := he.word x hx
  exact ⟨s, l, hF, hl, hT, hE⟩

theorem LdpxChart.mem_prefixSet (he : LdpxChart cs b e) {x : Conf ι ν × Conf ι ν}
    (hx : x ∈ e.source) (S : Set (Conf ι ν × Conf ι ν)) : x ∈ prefixSet cs b S ↔ e x ∈ S :=
  ⟨fun h => h _ (he.along hx), fun h _ hy => ldpx_along_unique (he.along hx) hy ▸ h⟩

theorem LdpxChart.differentiableAt (he : LdpxChart cs b e) {x : Conf ι ν × Conf ι ν}
    (hx : x ∈ e.source) : DifferentiableAt ℝ e x := (he.analytic x hx).differentiableAt

/-- The flat space of the initial state consists of the parallel displacements that stay parallel
and arrive in the flat space of the final state. -/
theorem LdpxChart.mem_prefixSpace (he : LdpxChart cs b e) {x : Conf ι ν × Conf ι ν}
    (hx : x ∈ e.source) (N : Conf ι ν × Conf ι ν → Submodule ℝ (Conf ι ν)) (w : Conf ι ν) :
    w ∈ prefixSpace cs b N x ↔
      (fderiv ℝ e x (w, 0)).1 ∈ N (e x) ∧ (fderiv ℝ e x (w, 0)).2 = 0 := by
  obtain ⟨s, l, hF, hl, hT, hE, hD⟩ := he.word x hx
  have h : ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows x.1 x.2 s l ∧ l.map Prod.fst = cs ∧
      totalTime s l = b := ⟨s, l, hF, hl, hT⟩
  obtain ⟨hF', -, hT'⟩ := h.choose_spec.choose_spec
  obtain ⟨h1, h2⟩ := hF'.stab_unique _ _ _ _ _ _ hF (hT'.trans hT.symm)
  rw [prefixSpace, dite_eq_left h, hD.fderiv, ← hE]
  generalize h.choose_spec.choose = l' at *
  generalize h.choose = s' at *
  subst h1 h2
  rfl

/-- Conormals with a negative form stay such conormals after the passage. -/
theorem LdpxChart.neg_image (he : LdpxChart cs b e) {K : Set (Conf ι ν × Conf ι ν)}
    (hK : M.IsNegHypersurface K) :
    ∃ K', M.IsNegHypersurface K' ∧ ∀ x ∈ K, x ∈ e.source → e x ∈ K' := by
  obtain ⟨W, φ, hW, -, hφ, hd, rfl⟩ := hK
  refine ⟨_, ⟨e.target ∩ e.symm ⁻¹' W, fun y => φ (e.symm y), e.isOpen_inter_preimage_symm hW,
    ?_, ?_, ?_, rfl⟩, ?_⟩
  · rintro y ⟨hy, -⟩
    obtain ⟨s, l, hF, -, -, hE, -⟩ := he.word _ (e.map_target hy)
    have h1 := hF.stab_strict_end
    rwa [hE, e.right_inv hy] at h1
  · rintro y ⟨hy, hyW⟩
    exact AnalyticAt.comp (g := φ) (f := e.symm) (hφ _ hyW) (he.symm_analytic y hy)
  · rintro y ⟨hy, hyW⟩ hy0
    obtain ⟨s, l, hF, -, -, -, hD⟩ := he.word _ (e.map_target hy)
    obtain ⟨z, w, hzw, hzd⟩ := hd _ hyW hy0
    obtain ⟨z', w', h1, h2⟩ := Wmea.transport_conormal l _ _ _ hF z w
    refine ⟨z', w', h2.trans_lt hzw, fun ξ => ?_⟩
    have hsd := (he.symm_analytic y hy).differentiableAt.hasFDerivAt
    have h3 : HasFDerivAt (fun y => φ (e.symm y)) _ y :=
      (hφ _ hyW).differentiableAt.hasFDerivAt.comp y hsd
    rw [h3.fderiv]
    set η := fderiv ℝ e.symm y ξ with hη
    change fderiv ℝ φ (e.symm y) η = _
    rw [hzd]
    have h4 : HasFDerivAt (fun y => e (e.symm y)) _ y := hD.comp y hsd
    have h5 : (fun y => e (e.symm y)) =ᶠ[𝓝 y] id := by
      filter_upwards [e.open_target.mem_nhds hy] with y' hy'
      exact e.right_inv hy'
    have h6 := h4.unique ((hasFDerivAt_id y).congr_of_eventuallyEq h5)
    have h7 : tangentMap (e.symm y).1 (e.symm y).2 s l η = ξ :=
      congrArg (fun L : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν) => L ξ) h6
    rw [← h1 η, h7]
  · rintro x ⟨hxW, hx0⟩ hx
    have h1 := e.left_inv hx
    refine ⟨⟨e.map_source hx, ?_⟩, ?_⟩
    · rwa [mem_preimage, h1]
    · change φ (e.symm (e x)) = 0
      rwa [h1]

/-- A conormal with a positive form at the end of a word is pulled back to such a conormal. -/
theorem ldpx_pos_pullback {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)}
    (hF : Follows q V s l) {z' w' : Conf ι ν} (hzw : 0 < M.massInner z' w') :
    ∃ z w : Conf ι ν, 0 < M.massInner z w ∧ ∀ ξ, M.massInner z' (tangentMap q V s l ξ).1 +
      M.massInner w' (tangentMap q V s l ξ).2 = M.massInner z ξ.1 + M.massInner w ξ.2 := by
  let L : (Conf ι ν × Conf ι ν) →ₗ[ℝ] ℝ :=
    ((M.massForm z').comp (LinearMap.fst ℝ _ _) + (M.massForm w').comp (LinearMap.snd ℝ _ _)).comp
      (tangentMap q V s l)
  have hL : ∀ ξ, L ξ = M.massInner z' (tangentMap q V s l ξ).1 +
      M.massInner w' (tangentMap q V s l ξ).2 := fun ξ => rfl
  obtain ⟨z, hz⟩ := wall_riesz (M := M) (L.comp (LinearMap.inl ℝ _ _))
  obtain ⟨w, hw⟩ := wall_riesz (M := M) (L.comp (LinearMap.inr ℝ _ _))
  have hLzw : ∀ ξ, L ξ = M.massInner z ξ.1 + M.massInner w ξ.2 := by
    intro ξ
    have h1 : ξ = LinearMap.inl ℝ (Conf ι ν) (Conf ι ν) ξ.1 +
        LinearMap.inr ℝ (Conf ι ν) (Conf ι ν) ξ.2 := by simp
    have h2 := congrArg L h1
    rw [map_add] at h2
    exact h2.trans (congrArg₂ (· + ·) (hz ξ.1) (hw ξ.2))
  obtain ⟨z'', w'', h1, h2⟩ := Wmea.transport_conormal l _ _ _ hF z w
  have hsurj := LinearMap.injective_iff_surjective.1 (tangentMap_injective hF)
  have h3 : ∀ η : Conf ι ν × Conf ι ν, M.massInner z'' η.1 + M.massInner w'' η.2 =
      M.massInner z' η.1 + M.massInner w' η.2 := by
    intro η
    obtain ⟨ξ, rfl⟩ := hsurj η
    rw [h1, ← hLzw, hL]
  have h4 : z'' = z' := by
    rw [← sub_eq_zero, ← mInner_self_eq_zero (M := M), mInner_sub_left, sub_eq_zero]
    simpa using h3 (z'' - z', 0)
  have h5 : w'' = w' := by
    rw [← sub_eq_zero, ← mInner_self_eq_zero (M := M), mInner_sub_left, sub_eq_zero]
    simpa using h3 (0, w'' - w')
  subst h4 h5
  exact ⟨z, w, hzw.trans_le h2, fun ξ => by rw [← hL, hLzw]⟩

/-- The states that are carried to a hypersurface with a positive form are such a hypersurface. -/
theorem LdpxChart.pos_preimage (he : LdpxChart cs b e) {H : Set (Conf ι ν × Conf ι ν)}
    (hH : M.IsPosHypersurface H) : M.IsPosHypersurface (e.source ∩ e ⁻¹' H) := by
  obtain ⟨W, φ, hW, -, hφ, hd, rfl⟩ := hH
  refine ⟨e.source ∩ e ⁻¹' W, fun x => φ (e x), e.isOpen_inter_preimage hW, ?_, ?_, ?_, ?_⟩
  · exact fun x hx => he.strict x hx.1
  · exact fun x hx => AnalyticAt.comp (g := φ) (f := e) (hφ _ hx.2) (he.analytic x hx.1)
  · rintro x ⟨hx, hxW⟩ hx0
    obtain ⟨s, l, hF, -, -, -, hD⟩ := he.word x hx
    obtain ⟨z', w', hzw, hzd⟩ := hd _ hxW hx0
    obtain ⟨z, w, h1, h2⟩ := ldpx_pos_pullback hF hzw
    refine ⟨z, w, h1, fun ξ => ?_⟩
    have h3 : HasFDerivAt (fun x => φ (e x)) _ x :=
      (hφ _ hxW).differentiableAt.hasFDerivAt.comp x hD
    rw [h3.fderiv, ← h2]
    exact hzd _
  · ext x
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

/-- The passage preserves the volume. -/
theorem LdpxChart.det (he : LdpxChart cs b e) {x : Conf ι ν × Conf ι ν} (hx : x ∈ e.source) :
    ∃ A : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν), HasFDerivAt e A x ∧ |A.det| = 1 := by
  obtain ⟨s, l, hF, -, -, -, hD⟩ := he.word x hx
  refine ⟨_, hD, ?_⟩
  change |LinearMap.det (tangentMap x.1 x.2 s l)| = 1
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [LinearMap.det_eq_one_of_subsingleton, abs_one]
  · exact Cuts.cut_det_tangentMap l _ _ _ hF

/-- The flat spaces of the initial states depend in a closed way on the state. -/
theorem LdpxChart.flat_closed (he : LdpxChart cs b e)
    {N : Conf ι ν × Conf ι ν → Submodule ℝ (Conf ι ν)} {x : Conf ι ν × Conf ι ν} (hx : x ∈ e.source)
    (hN : ∀ (y : ℕ → Conf ι ν × Conf ι ν) (w : ℕ → Conf ι ν) (w₀ : Conf ι ν),
      Tendsto y atTop (𝓝 (e x)) → (∀ n, w n ∈ N (y n)) → Tendsto w atTop (𝓝 w₀) → w₀ ∈ N (e x))
    {y : ℕ → Conf ι ν × Conf ι ν} {w : ℕ → Conf ι ν} {w₀ : Conf ι ν} (hy : Tendsto y atTop (𝓝 x))
    (hw : ∀ n, w n ∈ prefixSpace cs b N (y n)) (hw₀ : Tendsto w atTop (𝓝 w₀)) :
    w₀ ∈ prefixSpace cs b N x := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hy.eventually (e.open_source.mem_nhds hx))
  have hy' : Tendsto (fun n => y (n + n₀)) atTop (𝓝 x) := hy.comp (tendsto_add_atTop_nat n₀)
  have hw₀' : Tendsto (fun n => w (n + n₀)) atTop (𝓝 w₀) := hw₀.comp (tendsto_add_atTop_nat n₀)
  have hmem : ∀ n, (fderiv ℝ e (y (n + n₀)) (w (n + n₀), 0)).1 ∈ N (e (y (n + n₀))) ∧
      (fderiv ℝ e (y (n + n₀)) (w (n + n₀), 0)).2 = 0 := fun n =>
    (he.mem_prefixSpace (hn₀ _ (Nat.le_add_left _ _)) N _).1 (hw _)
  have hc : ContinuousAt (fderiv ℝ e) x := (he.analytic x hx).fderiv.continuousAt
  have hc' : Tendsto (fun n => fderiv ℝ e (y (n + n₀))) atTop (𝓝 (fderiv ℝ e x)) :=
    hc.tendsto.comp hy'
  have hlim : Tendsto (fun n => fderiv ℝ e (y (n + n₀)) (w (n + n₀), 0)) atTop
      (𝓝 (fderiv ℝ e x (w₀, 0))) :=
    ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Conf ι ν × Conf ι ν)
      (F := Conf ι ν × Conf ι ν)).continuous.tendsto (fderiv ℝ e x, (w₀, 0))).comp
      (hc'.prodMk_nhds (hw₀'.prodMk_nhds tendsto_const_nhds))
  rw [he.mem_prefixSpace hx]
  refine ⟨hN (fun n => e (y (n + n₀))) (fun n => (fderiv ℝ e (y (n + n₀)) (w (n + n₀), 0)).1) _
    ((he.analytic x hx).continuousAt.tendsto.comp hy') (fun n => (hmem n).1)
    ((continuous_fst.tendsto _).comp hlim), ?_⟩
  refine tendsto_nhds_unique ((continuous_snd.tendsto _).comp hlim) ?_
  exact (tendsto_const_nhds (x := (0 : Conf ι ν))).congr fun n => (hmem n).2.symm

end Chart

/-- The space of states has a positive dimension when there is a hypersurface with a positive form.
-/
theorem ldpx_dim_nonneg {H : Set (Conf ι ν × Conf ι ν)} (hH : M.IsPosHypersurface H)
    (hne : H.Nonempty) : (0 : ℝ) ≤ (Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1 := by
  obtain ⟨W, φ, -, -, -, hd, rfl⟩ := hH
  obtain ⟨x, hx, hx0⟩ := hne
  obtain ⟨z, w, hzw, -⟩ := hd x hx hx0
  have hz : z ≠ 0 := by
    rintro rfl
    rw [mInner_zero_left] at hzw
    exact lt_irrefl _ hzw
  have : Nontrivial (Conf ι ν × Conf ι ν) := ⟨(z, 0), 0, fun h => hz (congrArg Prod.fst h)⟩
  have h2 : (1 : ℝ) ≤ Module.finrank ℝ (Conf ι ν × Conf ι ν) := by
    exact_mod_cast (Module.finrank_pos (R := ℝ) (M := Conf ι ν × Conf ι ν))
  linarith

/-- The data of one side of time are carried from a state back to an earlier one, along a word for
which the flat spaces have a constant dimension. -/
theorem leafData_prefix {S : Set (Conf ι ν × Conf ι ν)}
    {N : Conf ι ν × Conf ι ν → Submodule ℝ (Conf ι ν)} {x₀ y₀ : Conf ι ν × Conf ι ν} {c C₀ ρ : ℝ}
    (h : M.LeafData S N y₀ ρ c C₀) (hx : M.UStrict x₀.1) {cs : List M.Contact} {b : ℝ}
    (hw : AlongWord cs b x₀ y₀)
    (hr : ∀ᶠ x in 𝓝 x₀, Module.finrank ℝ (prefixSpace cs b N x) =
      Module.finrank ℝ (prefixSpace cs b N x₀)) :
    ∃ ρ' c' C' : ℝ, M.LeafData (prefixSet cs b S) (prefixSpace cs b N) x₀ ρ' c' C' := by
  obtain ⟨c', hc', C', a, ha, r₀, hr₀, hleaf⟩ :=
    leaf_prefix h.slope_pos h.pos hx hw h.flat_closed hr
  obtain ⟨e, hxe, he⟩ := ldpx_exists_chart hx hw
  obtain rfl : e x₀ = y₀ := ldpx_along_unique (he.along hxe) hw
  obtain ⟨L, t, ht, hL⟩ := ((he.analytic x₀ hxe).contDiffAt (n := 1)).exists_lipschitzOnWith
  obtain ⟨L', t', ht', hL'⟩ :=
    ((he.symm_analytic _ (e.map_source hxe)).contDiffAt (n := 1)).exists_lipschitzOnWith
  have hc : ContinuousAt e x₀ := (he.analytic x₀ hxe).continuousAt
  -- a small ball around the initial state
  obtain ⟨ρ₁, hρ₁, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (inter_mem (e.open_source.mem_nhds hxe) ht)
      (inter_mem (hc.preimage_mem_nhds ht')
        (inter_mem (hc.preimage_mem_nhds (Metric.ball_mem_nhds _ h.pos)) hleaf)))
  have hsource : ∀ x ∈ Metric.closedBall x₀ ρ₁, x ∈ e.source := fun x hx => (hsub hx).1.1
  have hball : ∀ x ∈ Metric.ball x₀ ρ₁, x ∈ Metric.closedBall x₀ ρ₁ := fun x hx =>
    Metric.ball_subset_closedBall hx
  have hcont : ContinuousOn e (Metric.ball x₀ ρ₁) :=
    e.continuousOn.mono fun x hx => hsource x (hball x hx)
  refine ⟨ρ₁, c', C', ⟨hρ₁, hc', fun x hx => he.strict x (hsource x (hball x hx)), ?_, ?_, ?_, ?_⟩⟩
  · -- the set is closed near the initial state
    have h1 := hcont.isOpen_inter_preimage Metric.isOpen_ball h.isOpen_diff
    convert h1 using 1
    ext x
    refine ⟨fun hx => ⟨hx.1, (hsub (hball x hx.1)).2.2.1, fun hxS => hx.2 ?_⟩, fun hx => ⟨hx.1,
      fun hxS => hx.2.2 ?_⟩⟩
    · exact (he.mem_prefixSet (hsource x (hball x hx.1)) S).2 hxS
    · exact (he.mem_prefixSet (hsource x (hball x hx.1)) S).1 hxS
  · -- the set is null on hypersurfaces with a negative form
    intro K hK
    obtain ⟨K', hK', hKK⟩ := he.neg_image hK
    have hnull := h.thin K' hK'
    rcases K.eq_empty_or_nonempty with rfl | ⟨x₁, hx₁⟩
    · refine measure_mono_null (t := ∅) ?_ measure_empty
      rintro x ⟨⟨hx, -⟩, -⟩
      exact hx
    · have hdim : (0 : ℝ) ≤ (Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1 := by
        obtain ⟨W, φ, -, -, -, hd, rfl⟩ := hK
        exact Wmea.dim_nonneg (hd x₁ hx₁.1 hx₁.2)
      have h1 := (hL'.mono (inter_subset_right
        (s := {y ∈ K' ∩ Metric.ball (e x₀) ρ | y ∈ S}))).hausdorffMeasure_image_le hdim
      rw [measure_mono_null inter_subset_left hnull, mul_zero] at h1
      refine measure_mono_null ?_ (nonpos_iff_eq_zero.1 h1)
      rintro x ⟨⟨hxK, hx⟩, hxS⟩
      have h2 := hsub (hball x hx)
      exact ⟨e x, ⟨⟨⟨hKK x hxK h2.1.1, h2.2.2.1⟩, (he.mem_prefixSet h2.1.1 S).1 hxS⟩, h2.2.1⟩,
        e.left_inv h2.1.1⟩
  · -- the flat spaces
    intro x hx y w w₀ hy hyw hw₀
    have h2 := hsub (hball x hx)
    exact he.flat_closed h2.1.1 (h.flat_closed (e x) h2.2.2.1) hy hyw hw₀
  · -- the leaves
    obtain ⟨H, hH, ρ₀, hρ₀, hsmall⟩ := h.leaves
    obtain ⟨ρ₂, hρ₂, hsub₂⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (hc.preimage_mem_nhds (Metric.ball_mem_nhds (e x₀) hρ₀))
    refine ⟨fun i => e.source ∩ e ⁻¹' H i, fun i => he.pos_preimage (hH i), min ρ₁ ρ₂,
      lt_min hρ₁ hρ₂, fun r hr K hK => ?_⟩
    have hr1 : Metric.closedBall x₀ r ⊆ Metric.closedBall x₀ ρ₁ :=
      Metric.closedBall_subset_closedBall (hr.2.trans (min_le_left _ _))
    have hr2 : Metric.closedBall x₀ r ⊆ Metric.closedBall x₀ ρ₂ :=
      Metric.closedBall_subset_closedBall (hr.2.trans (min_le_right _ _))
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, K / a * ε ∈ Ioo 0 r₀ := by
      have h1 : Tendsto (fun ε : ℝ => K / a * ε) (𝓝 0) (𝓝 0) := by
        have h2 : Continuous fun ε : ℝ => K / a * ε := by fun_prop
        simpa using h2.tendsto 0
      filter_upwards [self_mem_nhdsWithin,
        (h1.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hr₀)] with ε h2 h3
      exact ⟨mul_pos (div_pos hK ha) h2, h3⟩
    have hbad : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x ∈ Metric.ball x₀ r,
        x ∈ {x | ¬ M.LeafAt (prefixSet cs b S) (prefixSpace cs b N) c' C' x (K * ε)} →
          e x ∈ {y | ¬ M.LeafAt S N c C₀ y (K / a * ε)} := by
      filter_upwards [hev] with ε hε x hx hbad hgood
      have h2 := hsub (hr1 (Metric.ball_subset_closedBall hx))
      refine hbad ?_
      have h3 := h2.2.2.2 _ hε _ (he.along h2.1.1) hgood
      rwa [show a * (K / a * ε) = K * ε by field_simp] at h3
    have hmaps : MapsTo e (Metric.closedBall x₀ r) (Metric.ball (e x₀) ρ₀) :=
      fun x hx => hsub₂ (hr2 hx)
    have hLr : LipschitzOnWith L e (Metric.closedBall x₀ r) :=
      hL.mono fun x hx => (hsub (hr1 hx)).1.2
    have hinj : InjOn e (Metric.closedBall x₀ r) :=
      e.injOn.mono fun x hx => hsource x (hr1 hx)
    have hdet : ∀ x ∈ Metric.ball x₀ r, ∃ A : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν),
        HasFDerivAt e A x ∧ |A.det| = 1 := fun x hx =>
      he.det (hsource x (hr1 (Metric.ball_subset_closedBall hx)))
    have hHH : ∀ i, ∀ x ∈ Metric.closedBall x₀ r, e x ∈ H i → x ∈ e.source ∩ e ⁻¹' H i :=
      fun i x hx hxi => ⟨hsource x (hr1 hx), hxi⟩
    exact ldpx_smallNear Measure.addHaar hr.1 hLr hinj hdet hmaps hHH
      (fun i hi => ldpx_dim_nonneg (hH i) hi) hbad
      (hsmall ρ₀ ⟨hρ₀, le_rfl⟩ (K / a) (div_pos hK ha))

end Ldpx

alias leafData_prefix := Ldpx.leafData_prefix

end Model

end HardBallsBox
