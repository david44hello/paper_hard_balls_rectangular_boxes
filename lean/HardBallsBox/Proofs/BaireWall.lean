-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.PhaseNull
public import HardBallsBox.Proofs.Components
public import HardBallsBox.Proofs.Locus
public import HardBallsBox.Proofs.Mass

/-!
# Baire's theorem for the states that are not locally ergodic

The states of an open set that are not locally ergodic form a relatively closed set. If it is
nonempty and covered by countably many locally closed pieces, one of them contains a relatively
open part. A piece of codimension two is impossible, since it does not separate a ball. Hence the
piece is part of a smooth hypersurface, whose two sides belong to one component each, but not to
the same one; then every state of the hypersurface is not locally ergodic. At a generic point the
zero set of the analytic function coincides with the hypersurface.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal ContDiff

section General

/-- Baire's theorem for a locally closed set that is covered by countably many locally closed
sets: one of them contains a nonempty relatively open part. -/
theorem wall_baire {X κ : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [Countable κ] {F : Set X} (hF : IsLocallyClosed F) (hne : F.Nonempty) {S : κ → Set X}
    (hS : ∀ i, IsLocallyClosed (S i)) (hcov : F ⊆ ⋃ i, S i) :
    ∃ i G, IsOpen G ∧ (F ∩ G).Nonempty ∧ F ∩ G ⊆ S i := by
  have : LocallyCompactSpace F := hF.locallyCompactSpace
  have : Nonempty F := hne.to_subtype
  obtain ⟨i, p, hp⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun i => closure ((↑) ⁻¹' S i : Set F)) (fun _ => isClosed_closure)
    (eq_univ_of_forall fun x => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov x.2)
      exact mem_iUnion.2 ⟨i, subset_closure hi⟩)
  obtain ⟨O, Z, hO, hZ, hOZ⟩ := hS i
  obtain ⟨q, hq, hqS⟩ := mem_closure_iff.1 (interior_subset hp) _ isOpen_interior hp
  obtain ⟨V, hV, hV'⟩ := isOpen_induced_iff.1
    (isOpen_interior (s := closure ((↑) ⁻¹' S i : Set F)))
  refine ⟨i, V ∩ O, hV.inter hO, ⟨q, q.2, ?_, ?_⟩, ?_⟩
  · have : q ∈ ((↑) ⁻¹' V : Set F) := by rw [hV']; exact hq
    exact this
  · have : (q : X) ∈ O ∩ Z := hOZ ▸ hqS
    exact this.1
  · rintro y ⟨hyF, hyV, hyO⟩
    have h1 : (⟨y, hyF⟩ : F) ∈ interior (closure ((↑) ⁻¹' S i : Set F)) := by
      rw [← hV']; exact hyV
    have h2 : closure ((↑) ⁻¹' S i : Set F) ⊆ (↑) ⁻¹' Z :=
      closure_minimal (fun z hz => by
        have : (z : X) ∈ O ∩ Z := hOZ ▸ hz
        exact this.2) (hZ.preimage continuous_subtypeVal)
    rw [hOZ]
    exact ⟨hyO, h2 (interior_subset h1)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Near a regular point of `φ` there are arbitrarily small open sets in which both sides of the
hypersurface `φ = 0` are connected and the hypersurface is a null set. -/
theorem wall_box [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {φ : E → ℝ} {x₀ : E} (hφ : ContDiffAt ℝ 1 φ x₀) (hd : fderiv ℝ φ x₀ ≠ 0)
    {G : Set E} (hG : G ∈ 𝓝 x₀) :
    ∃ W, IsOpen W ∧ x₀ ∈ W ∧ W ⊆ G ∧ IsPreconnected (W ∩ {x | 0 < φ x}) ∧
      IsPreconnected (W ∩ {x | φ x < 0}) ∧ μ (W ∩ {x | φ x = 0}) = 0 := by
  set L := fderiv ℝ φ x₀ with hL
  obtain ⟨e, he⟩ : ∃ e, L e = 1 := by
    obtain ⟨e, he⟩ : ∃ e, L e ≠ 0 := by
      by_contra! h
      exact hd (ContinuousLinearMap.ext h)
    exact ⟨(L e)⁻¹ • e, by simp [he]⟩
  set Ψ : E → E := fun y => y + (φ y - L y) • e with hΨ
  have hLΨ : ∀ y, L (Ψ y) = φ y := fun y => by simp [hΨ, he]
  have hΨc : ContDiffAt ℝ 1 Ψ x₀ := by
    have := L.contDiff (n := 1)
    exact contDiffAt_id.add ((hφ.sub this.contDiffAt).smul contDiffAt_const)
  have hΨd : HasFDerivAt Ψ ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) x₀ := by
    have h1 : HasFDerivAt φ L x₀ := (hφ.differentiableAt one_ne_zero).hasFDerivAt
    have h2 := (hasFDerivAt_id x₀).add ((h1.sub L.hasFDerivAt).smul_const e)
    refine h2.congr_fderiv ?_
    ext v
    simp
  have hΨs : HasStrictFDerivAt Ψ ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) x₀ :=
    hΨc.hasStrictFDerivAt hΨd one_ne_zero
  set P := hΨs.toOpenPartialHomeomorph Ψ with hP
  have hPΨ : ∀ y, P y = Ψ y := fun y => rfl
  have hsrc : x₀ ∈ P.source := hΨs.mem_toOpenPartialHomeomorph_source
  have htgt : P x₀ ∈ P.target := P.map_source hsrc
  have hinv : P.symm (P x₀) = x₀ := P.left_inv hsrc
  have hsymm : ContDiffAt ℝ 1 P.symm (P x₀) :=
    P.contDiffAt_symm htgt (f₀' := ContinuousLinearEquiv.refl ℝ E) (by rw [hinv]; exact hΨd)
      (by rw [hinv]; exact hΨc)
  have hev : ∀ᶠ y in 𝓝 (P x₀), y ∈ P.target ∧ P.symm y ∈ G ∧ DifferentiableAt ℝ P.symm y := by
    refine (P.open_target.eventually_mem htgt).and (Eventually.and ?_ ?_)
    · exact hsymm.continuousAt.eventually (by rw [hinv]; exact hG)
    · exact (hsymm.eventually (by simp)).mono fun y hy => hy.differentiableAt one_ne_zero
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set B := Metric.ball (P x₀) r with hB
  have hBt : B ⊆ P.target := fun y hy => (hball y hy).1
  have himg : ∀ q : ℝ → Prop, (P.source ∩ P ⁻¹' B) ∩ {x | q (φ x)} =
      P.symm '' (B ∩ {y | q (L y)}) := by
    intro q
    rw [P.symm_image_eq_source_inter_preimage (inter_subset_left.trans hBt)]
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, hPΨ, hLΨ, and_assoc]
  have hcont : ContinuousOn P.symm B := P.continuousOn_symm.mono hBt
  refine ⟨P.source ∩ P ⁻¹' B, P.isOpen_inter_preimage Metric.isOpen_ball,
    ⟨hsrc, Metric.mem_ball_self hr⟩, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨hx, hxB⟩
    have := (hball _ hxB).2.1
    rwa [P.left_inv hx] at this
  · rw [himg fun t => 0 < t]
    refine IsPreconnected.image (Convex.isPreconnected ?_) _ (hcont.mono inter_subset_left)
    exact (convex_ball _ _).inter (convex_halfSpace_gt L.toLinearMap.isLinear 0)
  · rw [himg fun t => t < 0]
    refine IsPreconnected.image (Convex.isPreconnected ?_) _ (hcont.mono inter_subset_left)
    exact (convex_ball _ _).inter (convex_halfSpace_lt L.toLinearMap.isLinear 0)
  · rw [himg fun t => t = 0]
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
      (fun y hy => (hball y hy.1).2.2.differentiableWithinAt) ?_
    refine measure_mono_null inter_subset_right ?_
    refine Measure.addHaar_submodule μ (LinearMap.ker L.toLinearMap) fun h => ?_
    have h1 : e ∈ LinearMap.ker L.toLinearMap := h ▸ Submodule.mem_top
    have h2 : L e = 0 := h1
    rw [he] at h2
    exact one_ne_zero h2

omit [FiniteDimensional ℝ E] in
/-- A function takes positive values arbitrarily near a regular zero. -/
theorem wall_frequently_pos {φ : E → ℝ} {x : E} (h0 : φ x = 0) (hd : fderiv ℝ φ x ≠ 0) :
    ∃ᶠ y in 𝓝 x, 0 < φ y := by
  intro h
  refine hd (IsLocalMax.fderiv_eq_zero ?_)
  filter_upwards [h] with y hy
  rw [h0]
  exact not_lt.1 hy

omit [FiniteDimensional ℝ E] in
/-- A function takes negative values arbitrarily near a regular zero. -/
theorem wall_frequently_neg {φ : E → ℝ} {x : E} (h0 : φ x = 0) (hd : fderiv ℝ φ x ≠ 0) :
    ∃ᶠ y in 𝓝 x, φ y < 0 := by
  intro h
  refine hd (IsLocalMin.fderiv_eq_zero ?_)
  filter_upwards [h] with y hy
  rw [h0]
  exact not_lt.1 hy

/-- A zero of an analytic function that does not vanish near it is a regular zero of one of
countably many repeated directional derivatives. -/
theorem wall_exists_regular_zero {O : Set E} (hO : IsOpen O) {g : E → ℝ}
    (hg : AnalyticOnNhd ℝ g O) {x : E} (hx : x ∈ O) (hgx : g x = 0)
    (hne : ∃ᶠ y in 𝓝 x, g y ≠ 0) :
    ∃ n k, locusDeriv g (TopologicalSpace.denseSeq E n) k x = 0 ∧
      fderiv ℝ (locusDeriv g (TopologicalSpace.denseSeq E n) k) x ≠ 0 := by
  classical
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO x hx
  have hopen : IsOpen {v : E | x + v ∈ Metric.ball x r ∧ g (x + v) ≠ 0} := by
    rw [isOpen_iff_mem_nhds]
    rintro v ⟨hv, hgv⟩
    have hc : ContinuousAt (fun v => x + v) v := by fun_prop
    exact (hc.eventually (Metric.isOpen_ball.mem_nhds hv)).and
      ((ContinuousAt.comp (f := fun v => x + v) (g := g) (hg _ (hball hv)).continuousAt
        hc).eventually_ne hgv)
  have hnon : {v : E | x + v ∈ Metric.ball x r ∧ g (x + v) ≠ 0}.Nonempty := by
    obtain ⟨y, hy, hyb⟩ := (hne.and_eventually (Metric.ball_mem_nhds x hr)).exists
    exact ⟨y - x, by simpa using hyb, by simpa using hy⟩
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq E).exists_mem_open hopen hnon
  set e := TopologicalSpace.denseSeq E n with he
  have hex : ∃ k, locusDeriv g e k x ≠ 0 := by
    by_contra! h
    refine hn.2 ?_
    have := locusDeriv_eq_zero_of_forall hO hg (x := x) (e := e) (s := 1) (fun θ hθ => ?_) h
    · simpa using this
    · refine hball ?_
      have h1 := hn.1
      rw [mem_ball_iff_norm] at h1 ⊢
      simp only [add_sub_cancel_left, mul_one] at h1 ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans_lt h1
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
    have := Nat.find_spec hex
    rw [h] at this
    exact this hgx
  refine ⟨n, m, ?_, fun h => ?_⟩
  · have := Nat.find_min hex (m := m) (by omega)
    exact not_not.1 this
  · have := Nat.find_spec hex
    rw [hm] at this
    refine this ?_
    change fderiv ℝ (locusDeriv g e m) x e = 0
    rw [h]
    rfl

omit [FiniteDimensional ℝ E] in
/-- The derivative of an analytic function stays different from zero near a regular point. -/
theorem wall_eventually_fderiv_ne_zero {φ : E → ℝ} {x : E} (hφ : AnalyticAt ℝ φ x)
    (hd : fderiv ℝ φ x ≠ 0) : ∀ᶠ y in 𝓝 x, fderiv ℝ φ y ≠ 0 :=
  hφ.fderiv.continuousAt.eventually_ne hd

omit [FiniteDimensional ℝ E] in
/-- The regular zeros of an analytic function `φ` in an open set at which a continuous function `g`
vanishes form a locally closed set. -/
theorem wall_isLocallyClosed_piece {O : Set E} (hO : IsOpen O) {g φ : E → ℝ}
    (hg : ContinuousOn g O) (hφ : AnalyticOnNhd ℝ φ O) :
    IsLocallyClosed {x | x ∈ O ∧ g x = 0 ∧ φ x = 0 ∧ fderiv ℝ φ x ≠ 0} := by
  have h1 : IsOpen (O ∩ (fderiv ℝ φ) ⁻¹' {0}ᶜ) :=
    ContinuousOn.isOpen_inter_preimage
      (fun x hx => (hφ x hx).fderiv.continuousAt.continuousWithinAt) hO isOpen_compl_singleton
  have h2 : ContinuousOn (fun x => (g x, φ x)) (O ∩ (fderiv ℝ φ) ⁻¹' {0}ᶜ) :=
    (hg.prodMk hφ.continuousOn).mono inter_subset_left
  obtain ⟨Z, hZ, hZ'⟩ := continuousOn_iff_isClosed.1 h2 _ (isClosed_singleton (x := (0, 0)))
  refine ⟨_, Z, h1, hZ, ?_⟩
  rw [inter_comm, ← hZ']
  ext x
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff, Prod.mk.injEq,
    mem_compl_iff]
  tauto

end General

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- Every linear function on the configurations is represented by the mass inner product. -/
theorem wall_riesz (l : Conf ι ν →ₗ[ℝ] ℝ) : ∃ z : Conf ι ν, ∀ p, l p = M.massInner z p := by
  have hnd : M.massForm.Nondegenerate := by
    refine ⟨fun u h => ?_, fun u h => ?_⟩
    · exact mInner_self_eq_zero.1 (h u)
    · exact mInner_self_eq_zero.1 (h u)
  refine ⟨(LinearMap.BilinForm.toDual M.massForm hnd).symm l, fun p => ?_⟩
  have := LinearMap.BilinForm.apply_toDual_symm_apply (hB := hnd) l p
  rw [← this, massForm_apply]

/-- A linear function on the lifted states that vanishes on the common translations along the
periodic axes is given by a pair of vectors of `𝒵`. -/
theorem wall_conormal (l : M.LState →L[ℝ] ℝ)
    (hl : ∀ s ∉ M.box, l ((fun _ => EuclideanSpace.single s (1 : ℝ)), 0) = 0) :
    ∃ n : Conf ι ν × Conf ι ν, n.1 ∈ M.velSpace ∧ n.2 ∈ M.velSpace ∧
      ∀ ξ : M.LState, l ξ = M.massInner n.1 ξ.1 + M.massInner n.2 ξ.2.1 := by
  obtain ⟨z, hz⟩ := wall_riesz (M := M) (l.toLinearMap.comp (LinearMap.inl ℝ _ _))
  obtain ⟨l₂, hl₂⟩ := LinearMap.exists_extend (l.toLinearMap.comp (LinearMap.inr ℝ (Conf ι ν) _))
  obtain ⟨w', hw'⟩ := wall_riesz (M := M) l₂
  obtain ⟨w, hw, hww⟩ := M.exists_decomp M.velSpace w'
  refine ⟨(z, w), fun s hs => ?_, hw, fun ξ => ?_⟩
  · have h1 := hz (fun _ => EuclideanSpace.single s (1 : ℝ))
    have h2 := hl s hs
    simp only [LinearMap.comp_apply, LinearMap.inl_apply, ContinuousLinearMap.coe_coe] at h1
    rw [h2] at h1
    rw [h1, massInner]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [EuclideanSpace.inner_single_right]
  · have h1 := hz ξ.1
    have h2 : l₂ ξ.2.1 = l (0, ξ.2) := by
      have := LinearMap.congr_fun hl₂ ξ.2
      simpa using this
    have h3 := hww ξ.2.1 ξ.2.2
    rw [mInner_sub_left, sub_eq_zero] at h3
    simp only [LinearMap.comp_apply, LinearMap.inl_apply, ContinuousLinearMap.coe_coe] at h1
    have h4 : ξ = (ξ.1, 0) + (0, ξ.2) := by simp
    rw [h4, map_add, h1, ← h2, hw' ξ.2.1, h3]
    simp

omit [LinearOrder ι] in
/-- The complement of an invariant set is invariant. -/
theorem wall_invariant_compl {T : ℝ → M.UPhase → M.UPhase} {E : Set M.UPhase}
    (hE : IsInvariant T E) : IsInvariant T Eᶜ :=
  ⟨hE.1.compl, fun t => by rw [preimage_compl]; exact (hE.2 t).compl⟩

theorem wall_oneComponent_mono {T : ℝ → M.UPhase → M.UPhase} {O O' : Set M.LState}
    (h : OneComponent T O) (hs : O' ⊆ O) : OneComponent T O' := fun E hE =>
  (h E hE).imp (measure_mono_null (inter_subset_inter_left _ hs))
    (measure_mono_null (sdiff_subset_sdiff_left hs))

/-- Either an open set belongs to one component, or an invariant set separates the two sides of a
null hypersurface in it, when each side belongs to one component. -/
theorem wall_separation {T : ℝ → M.UPhase → M.UPhase} {W : Set M.LState} {φ : M.LState → ℝ}
    (hp : OneComponent T (W ∩ {x | 0 < φ x})) (hn : OneComponent T (W ∩ {x | φ x < 0}))
    (h0 : (Measure.addHaar : Measure M.LState) (W ∩ {x | φ x = 0}) = 0) :
    OneComponent T W ∨ ∃ E, IsInvariant T E ∧
      (Measure.addHaar : Measure M.LState) ((W ∩ {x | 0 < φ x}) \ M.toPhase ⁻¹' E) = 0 ∧
      (Measure.addHaar : Measure M.LState) ((W ∩ {x | φ x < 0}) ∩ M.toPhase ⁻¹' E) = 0 := by
  by_contra! h
  refine h.1 fun E hE => ?_
  have hunion : ∀ S : Set M.LState,
      (Measure.addHaar : Measure M.LState) ((W ∩ {x | 0 < φ x}) ∩ S) = 0 →
      (Measure.addHaar : Measure M.LState) ((W ∩ {x | φ x < 0}) ∩ S) = 0 →
      (Measure.addHaar : Measure M.LState) (W ∩ S) = 0 := by
    intro S h1 h2
    refine measure_mono_null ?_ (measure_union_null (measure_union_null h1 h2) h0)
    rintro x ⟨hx, hxS⟩
    rcases lt_trichotomy (φ x) 0 with h | h | h
    · exact Or.inl (Or.inr ⟨⟨hx, h⟩, hxS⟩)
    · exact Or.inr ⟨hx, h⟩
    · exact Or.inl (Or.inl ⟨⟨hx, h⟩, hxS⟩)
  rcases hp E hE with h1 | h1 <;> rcases hn E hE with h2 | h2
  · exact Or.inl (hunion _ h1 h2)
  · refine absurd ?_ (h.2 Eᶜ (wall_invariant_compl hE) ?_)
    · rwa [preimage_compl, ← sdiff_eq]
    · rwa [preimage_compl, sdiff_compl]
  · exact absurd h2 (h.2 E hE h1)
  · rw [sdiff_eq] at h1 h2
    exact Or.inr (by rw [sdiff_eq]; exact hunion _ h1 h2)

/-- No state of a hypersurface whose sides are separated by an invariant set is locally ergodic. -/
theorem wall_not_locallyErgodic {T : ℝ → M.UPhase → M.UPhase} {W : Set M.LState}
    (hW : IsOpen W) {φ : M.LState → ℝ} (hφ : ContinuousOn φ W) {E : Set M.UPhase}
    (hE : IsInvariant T E)
    (hp : (Measure.addHaar : Measure M.LState) ((W ∩ {x | 0 < φ x}) \ M.toPhase ⁻¹' E) = 0)
    (hn : (Measure.addHaar : Measure M.LState) ((W ∩ {x | φ x < 0}) ∩ M.toPhase ⁻¹' E) = 0)
    {x : M.LState} (hx : x ∈ W) (h0 : φ x = 0) (hd : fderiv ℝ φ x ≠ 0) :
    ¬ LocallyErgodic T x := by
  rintro ⟨O, hO, hxO, -, hone⟩
  have hpos : (Measure.addHaar : Measure M.LState) (O ∩ (W ∩ {x | 0 < φ x})) ≠ 0 := by
    refine (IsOpen.measure_pos _ (hO.inter (hφ.isOpen_inter_preimage hW isOpen_Ioi)) ?_).ne'
    obtain ⟨y, hy, hyO, hyW⟩ := ((wall_frequently_pos h0 hd).and_eventually
      ((hO.eventually_mem hxO).and (hW.eventually_mem hx))).exists
    exact ⟨y, hyO, hyW, hy⟩
  have hneg : (Measure.addHaar : Measure M.LState) (O ∩ (W ∩ {x | φ x < 0})) ≠ 0 := by
    refine (IsOpen.measure_pos _ (hO.inter (hφ.isOpen_inter_preimage hW isOpen_Iio)) ?_).ne'
    obtain ⟨y, hy, hyO, hyW⟩ := ((wall_frequently_neg h0 hd).and_eventually
      ((hO.eventually_mem hxO).and (hW.eventually_mem hx))).exists
    exact ⟨y, hyO, hyW, hy⟩
  rcases hone E hE with h | h
  · refine hpos (measure_mono_null ?_ (measure_union_null h hp))
    rintro y ⟨hyO, hyW⟩
    by_cases hyE : y ∈ M.toPhase ⁻¹' E
    · exact Or.inl ⟨hyO, hyE⟩
    · exact Or.inr ⟨hyW, hyE⟩
  · refine hneg (measure_mono_null ?_ (measure_union_null h hn))
    rintro y ⟨hyO, hyW⟩
    by_cases hyE : y ∈ M.toPhase ⁻¹' E
    · exact Or.inr ⟨hyW, hyE⟩
    · exact Or.inl ⟨hyO, hyE⟩

theorem wall_isOpen_locallyErgodic (T : ℝ → M.UPhase → M.UPhase) :
    IsOpen {x : M.LState | LocallyErgodic T x} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨O, hO, hx, hi, h⟩
  exact mem_of_superset (hO.mem_nhds hx) fun y hy => ⟨O, hO, hy, hi, h⟩

omit [LinearOrder ι] in
/-- A function that vanishes along a curve has a vanishing derivative in its direction. -/
theorem wall_fderiv_eq_zero {φ : M.LState → ℝ} {x ξ : M.LState} (hd : DifferentiableAt ℝ φ x)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), φ (x + t • ξ) = 0) : fderiv ℝ φ x ξ = 0 := by
  have h2 : HasDerivAt (fun t : ℝ => x + t • ξ) ((1 : ℝ) • ξ) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add x
  have h1 : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • ξ) := by simpa using hd.hasFDerivAt
  have h3 := h1.comp_hasDerivAt (0 : ℝ) h2
  have h4 : (φ ∘ fun t : ℝ => x + t • ξ) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := h
  have h5 := h3.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h4)
  simpa using h5

omit [Fintype ι] [LinearOrder ι] in
/-- A common translation along a periodic axis is divided out. -/
theorem wall_common_translation {s : Fin ν} (hs : s ∉ M.box) (t : ℝ) :
    (t • (fun _ => EuclideanSpace.single s (1 : ℝ)) : Conf ι ν) ∈ M.utranslations := by
  refine ⟨fun s' hs' i => ⟨0, ?_⟩, fun s' _ => ⟨if s' = s then t else 0, fun i => ⟨0, ?_⟩⟩⟩
  · have : s' ≠ s := fun h => hs (h ▸ hs')
    simp [this]
  · by_cases h : s' = s <;> simp [h]

/-- A hypersurface that consists, in an open set, exactly of the states that are not locally ergodic,
is a wall as soon as its sides belong to different components. -/
theorem wall_of_locus {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (hν : 1 ≤ ν)
    (hN : 2 ≤ Fintype.card ι) {W : Set M.LState} (hW : IsOpen W) (hWi : W ⊆ M.interiorStates)
    {φ : M.LState → ℝ} (hφ : AnalyticOnNhd ℝ φ W) (hne : ∃ x ∈ W, φ x = 0)
    (hd : ∀ x ∈ W, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hlocus : ∀ x ∈ W, φ x = 0 ↔ ¬ LocallyErgodic T x)
    (hsep : ∃ E, IsInvariant T E ∧
      (Measure.addHaar : Measure M.LState) ((W ∩ {x | 0 < φ x}) \ M.toPhase ⁻¹' E) = 0 ∧
      (Measure.addHaar : Measure M.LState) ((W ∩ {x | φ x < 0}) ∩ M.toPhase ⁻¹' E) = 0)
    (hp : OneComponent T (W ∩ {x | 0 < φ x})) (hn : OneComponent T (W ∩ {x | φ x < 0})) :
    ∃ n, IsWall T W φ n := by
  have hnear : ∀ x ∈ W, ∀ ξ : M.LState, ∀ᶠ t in 𝓝 (0 : ℝ), x + t • ξ ∈ W := by
    intro x hx ξ
    have hc : Continuous fun t : ℝ => x + t • ξ := by fun_prop
    exact hc.continuousAt.eventually (hW.mem_nhds (by simpa using hx))
  have hflow : ∀ x ∈ W, φ x = 0 → ∀ᶠ t in 𝓝 (0 : ℝ), φ (x + t • ((x.2.1, 0) : M.LState)) = 0 := by
    intro x hx h0
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hnear x hx (x.2.1, 0))
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    rw [hlocus _ (hball t ht)]
    intro hle
    refine (hlocus x hx).1 h0 ?_
    have h1 := (locallyErgodic_invariant hT hν hN hle).1 (-t) fun u hu => ?_
    · convert h1 using 1
      ext1 <;> simp
    · have h2 : t + u ∈ Metric.ball (0 : ℝ) δ := by
        rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht ⊢
        refine lt_of_le_of_lt ?_ ht
        rw [mem_uIcc] at hu
        rcases hu with hu | hu
        · rw [abs_of_nonpos (by linarith : t ≤ 0), abs_le]; constructor <;> linarith
        · rw [abs_of_nonneg (by linarith : 0 ≤ t), abs_le]; constructor <;> linarith
      have h3 := (hWi (hball _ h2)).1
      convert h3 using 1
      simp [add_smul, add_assoc]
  have hspeed : ∀ x ∈ W, φ x = 0 → ∀ᶠ t in 𝓝 (0 : ℝ), φ (x + t • ((0, x.2) : M.LState)) = 0 := by
    intro x hx h0
    filter_upwards [hnear x hx (0, x.2), lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht ht1
    rw [hlocus _ ht]
    intro hle
    refine (hlocus x hx).1 h0 ?_
    have ht2 : 0 < 1 + t := by linarith
    have h1 := (locallyErgodic_invariant hT hν hN hle).2.1 (1 + t)⁻¹ (inv_pos.2 ht2)
    convert h1 using 1
    ext1
    · simp
    · have : x.2 + t • x.2 = (1 + t) • x.2 := by rw [add_smul, one_smul]
      simp [this, smul_smul, inv_mul_cancel₀ ht2.ne']
  have htrans : ∀ x ∈ W, φ x = 0 → ∀ s ∉ M.box, ∀ᶠ t in 𝓝 (0 : ℝ),
      φ (x + t • (((fun _ => EuclideanSpace.single s (1 : ℝ)), 0) : M.LState)) = 0 := by
    intro x hx h0 s hs
    filter_upwards [hnear x hx ((fun _ => EuclideanSpace.single s (1 : ℝ)), 0)] with t ht
    rw [hlocus _ ht]
    intro hle
    refine (hlocus x hx).1 h0 ?_
    have h1 := (locallyErgodic_invariant hT hν hN hle).2.2 _ (wall_common_translation hs (-t))
    convert h1 using 1
    ext1
    · simp only [Prod.fst_add, Prod.smul_fst, neg_smul]
      abel
    · simp
  have hcon : ∀ x, ∃ n : Conf ι ν × Conf ι ν, x ∈ W → φ x = 0 →
      n ≠ 0 ∧ n.1 ∈ M.velSpace ∧ n.2 ∈ M.velSpace ∧
      M.massInner n.1 x.2.1 = 0 ∧ M.massInner n.2 x.2.1 = 0 ∧
      ∀ ξ : M.LState, fderiv ℝ φ x ξ = M.massInner n.1 ξ.1 + M.massInner n.2 ξ.2.1 := by
    intro x
    by_cases hx : x ∈ W ∧ φ x = 0
    · obtain ⟨hx, h0⟩ := hx
      have hdiff := (hφ x hx).differentiableAt
      obtain ⟨n, h1, h2, h3⟩ := wall_conormal (fderiv ℝ φ x)
        fun s hs => wall_fderiv_eq_zero hdiff (htrans x hx h0 s hs)
      refine ⟨n, fun _ _ => ⟨?_, h1, h2, ?_, ?_, h3⟩⟩
      · rintro rfl
        exact hd x hx h0 (ContinuousLinearMap.ext fun ξ => by simp [h3 ξ])
      · have := h3 (x.2.1, 0)
        rw [wall_fderiv_eq_zero hdiff (hflow x hx h0)] at this
        simpa using this.symm
      · have := h3 (0, x.2)
        rw [wall_fderiv_eq_zero hdiff (hspeed x hx h0)] at this
        simpa using this.symm
    · exact ⟨0, fun h h' => absurd ⟨h, h'⟩ hx⟩
  choose n hn' using hcon
  refine ⟨n, hW, hWi, fun x hx => ((hφ x hx).contDiffAt).contDiffWithinAt, hne, hn', ?_, hsep,
    hp, hn⟩
  intro x hx h0
  filter_upwards [hflow x hx h0] with t ht
  convert ht using 2
  ext1 <;> simp

/-- A set of codimension two cannot contain, in an open set, a nonempty set of all the states that
are not locally ergodic. -/
theorem wall_codimTwo {T : ℝ → M.UPhase → M.UPhase} {C G : Set M.LState} (hC : M.CodimTwo C)
    (hC0 : (Measure.addHaar : Measure M.LState) C = 0) (hG : IsOpen G)
    (hGi : G ⊆ M.interiorStates) (h : ∀ x ∈ G, ¬ LocallyErgodic T x → x ∈ C) :
    ∀ x ∈ G, LocallyErgodic T x := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hG x hx
  refine ⟨Metric.ball x r, Metric.isOpen_ball, Metric.mem_ball_self hr, hball.trans hGi, ?_⟩
  have h1 : OneComponent T (Metric.ball x r \ C) := by
    refine oneComponent_of_locallyErgodic (Metric.isOpen_ball.sdiff hC.1)
      (hC.2.2 _ Metric.isOpen_ball (convex_ball x r).isPreconnected) fun y hy => ?_
    by_contra hny
    exact hy.2 (h y (hball hy.1) hny)
  intro E hE
  have h2 : ∀ S : Set M.LState,
      (Measure.addHaar : Measure M.LState) ((Metric.ball x r \ C) ∩ S) = 0 →
      (Measure.addHaar : Measure M.LState) (Metric.ball x r ∩ S) = 0 := by
    intro S hS
    refine measure_mono_null ?_ (measure_union_null hS hC0)
    rintro y ⟨hy, hyS⟩
    by_cases hyC : y ∈ C
    · exact Or.inr hyC
    · exact Or.inl ⟨⟨hy, hyC⟩, hyS⟩
  refine (h1 E hE).imp (h2 _) fun h3 => ?_
  rw [sdiff_eq] at h3 ⊢
  exact h2 _ h3

namespace Bair

/-- Baire's theorem for the states that are not locally ergodic: if they are covered, in the open set
`U`, by countably many closed null sets of codimension two and by the zero sets of countably many
analytic functions that vanish on no open set, then either there are none, or one of these zero
sets coincides with a wall in some open subset. -/
theorem exists_wall {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (hν : 1 ≤ ν)
    (hN : 2 ≤ Fintype.card ι) {U : Set M.LState} (hU : IsOpen U) (hUi : U ⊆ M.interiorStates)
    {C : ℕ → Set M.LState}
    (hC : ∀ k, M.CodimTwo (C k) ∧ (Measure.addHaar : Measure M.LState) (C k) = 0)
    {O : ℕ → Set M.LState} {g : ℕ → M.LState → ℝ} (hO : ∀ j, IsOpen (O j))
    (hg : ∀ j, AnalyticOnNhd ℝ (g j) (O j))
    (hne : ∀ j, ∀ x ∈ O j, ∃ᶠ y in 𝓝 x, g j y ≠ 0)
    (hcover : ∀ x ∈ U, ¬ LocallyErgodic T x → (∃ k, x ∈ C k) ∨ ∃ j, x ∈ O j ∧ g j x = 0) :
    (∀ x ∈ U, LocallyErgodic T x) ∨
      ∃ j W φ n, IsWall T W φ n ∧ W ⊆ U ∩ O j ∧ ∀ x ∈ W, φ x = 0 ↔ g j x = 0 := by
  refine or_iff_not_imp_left.2 fun hnot => ?_
  push Not at hnot
  set F : Set M.LState := U ∩ {x | LocallyErgodic T x}ᶜ with hF
  have hFl : IsLocallyClosed F :=
    ⟨U, _, hU, (wall_isOpen_locallyErgodic T).isClosed_compl, rfl⟩
  -- the countably many pieces
  set h : ℕ × ℕ × ℕ → M.LState → ℝ := fun p =>
    locusDeriv (g p.1) (TopologicalSpace.denseSeq M.LState p.2.1) p.2.2 with hh
  have hha : ∀ p, AnalyticOnNhd ℝ (h p) (O p.1) := fun p => locusDeriv_analyticOnNhd (hg _) _ _
  set S : ℕ ⊕ (ℕ × ℕ × ℕ) → Set M.LState := fun i => Sum.elim C (fun p =>
    {x | x ∈ O p.1 ∧ g p.1 x = 0 ∧ h p x = 0 ∧ fderiv ℝ (h p) x ≠ 0}) i with hSdef
  have hS : ∀ i, IsLocallyClosed (S i) := by
    rintro (k | p)
    · exact (hC k).1.1.isLocallyClosed
    · exact wall_isLocallyClosed_piece (hO p.1) (hg p.1).continuousOn (hha p)
  have hcov : F ⊆ ⋃ i, S i := by
    rintro x ⟨hxU, hx⟩
    rcases hcover x hxU hx with ⟨k, hk⟩ | ⟨j, hj, hgj⟩
    · exact mem_iUnion.2 ⟨Sum.inl k, hk⟩
    · obtain ⟨n, k, h1, h2⟩ := wall_exists_regular_zero (hO j) (hg j) hj hgj (hne j x hj)
      exact mem_iUnion.2 ⟨Sum.inr (j, n, k), hj, hgj, h1, h2⟩
  obtain ⟨i, G, hG, ⟨x₀, ⟨hx₀U, hx₀⟩, hx₀G⟩, hsub⟩ := wall_baire hFl hnot hS hcov
  rcases i with k | p
  · exact absurd (wall_codimTwo (hC k).1 (hC k).2 (hU.inter hG) (inter_subset_left.trans hUi)
      (fun x hx hnx => hsub ⟨⟨hx.1, hnx⟩, hx.2⟩) x₀ ⟨hx₀U, hx₀G⟩) hx₀
  · have hsub' : ∀ x ∈ U ∩ G, ¬ LocallyErgodic T x →
        x ∈ O p.1 ∧ g p.1 x = 0 ∧ h p x = 0 ∧ fderiv ℝ (h p) x ≠ 0 :=
      fun x hx hnx => hsub ⟨⟨hx.1, hnx⟩, hx.2⟩
    obtain ⟨hx₀O, -, hφ₀, hd₀⟩ := hsub' x₀ ⟨hx₀U, hx₀G⟩ hx₀
    obtain ⟨W, hW, hx₀W, hWs', hc₁, hc₂, hnull⟩ := wall_box (Measure.addHaar : Measure M.LState)
      (hha p x₀ hx₀O).contDiffAt hd₀ (inter_mem
        (((hU.inter hG).inter (hO p.1)).mem_nhds ⟨⟨hx₀U, hx₀G⟩, hx₀O⟩)
        (wall_eventually_fderiv_ne_zero (hha p x₀ hx₀O) hd₀))
    have hWs : W ⊆ (U ∩ G) ∩ O p.1 := fun x hx => (hWs' hx).1
    have hdW : ∀ x ∈ W, fderiv ℝ (h p) x ≠ 0 := fun x hx => (hWs' hx).2
    have hφW : AnalyticOnNhd ℝ (h p) W := fun x hx => hha p x (hWs hx).2
    have hφc : ContinuousOn (h p) W := fun x hx => (hφW x hx).continuousAt.continuousWithinAt
    have hle : ∀ x ∈ W, h p x ≠ 0 → LocallyErgodic T x := by
      intro x hx hne'
      by_contra hnx
      exact hne' (hsub' x (hWs hx).1 hnx).2.2.1
    have hpos : OneComponent T (W ∩ {x | 0 < h p x}) :=
      oneComponent_of_locallyErgodic (hφc.isOpen_inter_preimage hW isOpen_Ioi) hc₁
        fun x hx => hle x hx.1 (ne_of_gt hx.2)
    have hneg : OneComponent T (W ∩ {x | h p x < 0}) :=
      oneComponent_of_locallyErgodic (hφc.isOpen_inter_preimage hW isOpen_Iio) hc₂
        fun x hx => hle x hx.1 (ne_of_lt hx.2)
    rcases wall_separation hpos hneg hnull with hone | ⟨E, hE, hE₁, hE₂⟩
    · exact absurd ⟨W, hW, hx₀W, fun x hx => hUi (hWs hx).1.1, hone⟩ hx₀
    have hlocus : ∀ x ∈ W, h p x = 0 ↔ ¬ LocallyErgodic T x := fun x hx =>
      ⟨fun h0 => wall_not_locallyErgodic hW hφc hE hE₁ hE₂ hx h0 (hdW x hx),
        fun hnx => (hsub' x (hWs hx).1 hnx).2.2.1⟩
    have hgW : ∀ x ∈ W, h p x = 0 → g p.1 x = 0 := fun x hx h0 =>
      (hsub' x (hWs hx).1 ((hlocus x hx).1 h0)).2.1
    obtain ⟨x₁, ⟨hφ₁, hex⟩, hx₁W⟩ := ((exists_exact_locus hW hφW
      (fun x hx => hg p.1 x (hWs hx).2) hx₀W hφ₀ hd₀ hgW (hne p.1 x₀ hx₀O)).and_eventually
        (hW.eventually_mem hx₀W)).exists
    obtain ⟨V, hVs, hV, hx₁V⟩ := eventually_nhds_iff.1 (hex.and (hW.eventually_mem hx₁W))
    have hVW : V ⊆ W := fun x hx => (hVs x hx).2
    have hside : ∀ Q : Set M.LState, V ∩ Q ⊆ W ∩ Q := fun Q => inter_subset_inter_left _ hVW
    obtain ⟨n, hn⟩ := wall_of_locus hT hν hN hV (fun x hx => hUi (hWs (hVW hx)).1.1)
      (fun x hx => hφW x (hVW hx)) ⟨x₁, hx₁V, hφ₁⟩ (fun x hx _ => hdW x (hVW hx))
      (fun x hx => hlocus x (hVW hx))
      ⟨E, hE, measure_mono_null (sdiff_subset_sdiff_left (hside _)) hE₁,
        measure_mono_null (inter_subset_inter_left _ (hside _)) hE₂⟩
      (wall_oneComponent_mono hpos (hside _)) (wall_oneComponent_mono hneg (hside _))
    exact ⟨p.1, V, h p, n, hn, fun x hx => ⟨(hWs (hVW hx)).1.1, (hWs (hVW hx)).2⟩,
      fun x hx => ⟨hgW x (hVW hx), (hVs x hx).1⟩⟩

end Bair

alias exists_wall := Bair.exists_wall

end Model

end HardBallsBox
