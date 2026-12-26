-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.ReductionBase
public import HardBallsBox.Proofs.AnsatzFlowout
public import HardBallsBox.Proofs.SignFlips
public import HardBallsBox.Proofs.PastSingularCover
public import HardBallsBox.Proofs.TailKinds
public import HardBallsBox.Proofs.OutgoingSufficient
public import HardBallsBox.Proofs.Slices
public import HardBallsBox.Proofs.AvoidingVolume
public import HardBallsBox.Proofs.RankFamily

/-!
# Past singular states with a balanced forward orbit

The parities on the axis `s` are balanced along the forward orbit, and a change of signs leads to the
smaller system in which this axis is periodic. The states without a sufficient window in the smaller
system form a null set that is invariant under the common translations on this axis. When all contacts
of the past singularity are balanced, then the singularity belongs to the smaller system. Otherwise
the conormal of the singular hypersurface has, on a dense part of it, a component along the common
translations, so that the projection along this direction shows that the exceptional part is null.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology Module
open scoped BigOperators ENNReal NNReal ContDiff

namespace Model

namespace Pbal

/-! ### Null sets that are invariant in one direction -/

section Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- A property of almost every point holds at the images of almost every point under a surjective linear
map. -/
theorem pbal_ae_linear (μ : Measure E) [μ.IsAddHaarMeasure] (κ : Measure F) [κ.IsAddHaarMeasure]
    {L : E →ₗ[ℝ] F} (hL : Function.Surjective L) {P : F → Prop} (h : ∀ᵐ y ∂κ, P y) :
    ∀ᵐ x ∂μ, P (L x) := by
  obtain ⟨c, -, hc⟩ := L.exists_map_addHaar_eq_smul_addHaar μ κ hL
  have h1 : ∀ᵐ y ∂(μ.map L), P y := by
    rw [hc]
    exact Measure.smul_absolutelyContinuous.ae_le h
  exact ae_of_ae_map (LinearMap.continuous_of_finiteDimensional _).aemeasurable h1

/-- Preimages of null sets under linear isomorphisms are null in every dimension. -/
theorem pbal_null_equiv (L : E ≃L[ℝ] F) {d : ℝ} (hd : 0 ≤ d) {S : Set F} (h : μH[d] S = 0) :
    μH[d] (L ⁻¹' S) = 0 := by
  have h1 := L.antilipschitzWith.hausdorffMeasure_preimage_le hd S
  rw [h, mul_zero] at h1
  exact nonpos_iff_eq_zero.1 h1

/-- Linear coordinates in which a given vector is the unit vector of the last axis. -/
theorem pbal_exists_coordinates {w : E} (hw : w ≠ 0) :
    ∃ (m : ℕ) (L : ((Fin m → ℝ) × ℝ) ≃L[ℝ] E), L (0, 1) = w := by
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (Submodule.span ℝ {w})
  let e₁ : (Fin (finrank ℝ K) → ℝ) ≃ₗ[ℝ] K := LinearEquiv.ofFinrankEq _ _ (by simp)
  let e₂ : ℝ ≃ₗ[ℝ] Submodule.span ℝ {w} := LinearEquiv.toSpanNonzeroSingleton ℝ E w hw
  let e : ((Fin (finrank ℝ K) → ℝ) × ℝ) ≃ₗ[ℝ] E :=
    (e₁.prodCongr e₂).trans (Submodule.prodEquivOfIsCompl K _ hK.symm)
  refine ⟨finrank ℝ K, e.toContinuousLinearEquiv, ?_⟩
  change ((e₁ 0 : K) : E) + ((e₂ 1 : Submodule.span ℝ {w}) : E) = w
  simp [e₂]

/-- The part of a level set in a null set that is invariant in the direction `w` is null where the
derivative does not vanish on `w`. -/
theorem pbal_null_transverse (μ : Measure E) [μ.IsAddHaarMeasure] {B : Set E} (hB : μ B = 0) {w : E}
    (hinv : ∀ x ∈ B, ∀ t : ℝ, x + t • w ∈ B) {W : Set E} (hW : IsOpen W) {φ : E → ℝ}
    (hφ : ContDiffOn ℝ 1 φ W) :
    μH[(finrank ℝ E : ℝ) - 1] {x ∈ W | φ x = 0 ∧ x ∈ B ∧ fderiv ℝ φ x w ≠ 0} = 0 := by
  rcases eq_or_ne w 0 with rfl | hw
  · have h1 : {x ∈ W | φ x = 0 ∧ x ∈ B ∧ fderiv ℝ φ x 0 ≠ 0} = ∅ := by
      ext x; simp
    rw [h1, measure_empty]
  obtain ⟨m, L, hL⟩ := pbal_exists_coordinates hw
  have hdim : finrank ℝ E = m + 1 := by
    rw [← L.toLinearEquiv.finrank_eq, finrank_prod, finrank_fin_fun, finrank_self]
  have hLa : ∀ (k : Fin m → ℝ) (t : ℝ), L (k, t) = L (k, 0) + t • w := by
    intro k t
    rw [← hL, ← map_smul, ← map_add]
    simp
  set N : Set (Fin m → ℝ) := {k | L (k, 0) ∈ B} with hN
  have hpre : L ⁻¹' B = N ×ˢ (univ : Set ℝ) := by
    ext ⟨k, t⟩
    simp only [mem_preimage, mem_prod, mem_univ, and_true, hN, mem_ofPred_eq]
    constructor
    · intro h
      have h1 := hinv _ h (-t)
      rwa [hLa, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero] at h1
    · intro h
      rw [hLa]
      exact hinv _ h t
  have hN0 : (volume : Measure (Fin m → ℝ)) N = 0 := by
    have h1 : ∀ᵐ x ∂((volume : Measure (Fin m → ℝ)).prod (volume : Measure ℝ)), L x ∉ B :=
      pbal_ae_linear _ μ (L := L.toLinearEquiv.toLinearMap) L.surjective
        (P := fun y => y ∉ B) (measure_eq_zero_iff_ae_notMem.1 hB)
    have h2 : ((volume : Measure (Fin m → ℝ)).prod (volume : Measure ℝ)) (L ⁻¹' B) = 0 :=
      measure_eq_zero_iff_ae_notMem.2 h1
    rw [hpre, Measure.prod_prod, mul_eq_zero] at h2
    exact h2.resolve_right (by simp)
  have hφL : ContDiffOn ℝ 1 (φ ∘ L) (L ⁻¹' W) :=
    hφ.comp L.contDiff.contDiffOn (mapsTo_preimage _ _)
  have h3 := null_of_projection (volume : Measure (Fin m → ℝ)) hN0
    (hW.preimage L.continuous) hφL
    (B := L ⁻¹' {x ∈ W | φ x = 0 ∧ x ∈ B ∧ fderiv ℝ φ x w ≠ 0}) (fun x hx => hx.1)
    (fun x hx => by
      obtain ⟨h4, h5, h6, h7⟩ := hx
      refine ⟨h5, ?_, 1, ?_⟩
      · have : x ∈ L ⁻¹' B := h6
        rw [hpre] at this
        exact this.1
      · have h8 : HasFDerivAt φ (fderiv ℝ φ (L x)) (L x) :=
          ((hφ.contDiffAt (hW.mem_nhds h4)).differentiableAt one_ne_zero).hasFDerivAt
        have h9 : HasFDerivAt (φ ∘ L) ((fderiv ℝ φ (L x)).comp (L : _ →L[ℝ] E)) x :=
          h8.comp x L.hasFDerivAt
        rw [h9.fderiv]
        change fderiv ℝ φ (L x) (L (0, 1)) ≠ 0
        rw [hL]
        exact h7)
  have hdim' : (finrank ℝ ((Fin m → ℝ) × ℝ) : ℝ) = finrank ℝ E := by
    rw [L.toLinearEquiv.finrank_eq]
  rw [hdim'] at h3
  have hd0 : (0 : ℝ) ≤ (finrank ℝ E : ℝ) - 1 := by rw [hdim]; push_cast; simp
  have h4 := pbal_null_equiv L.symm hd0 h3
  convert h4 using 2
  ext x
  simp only [mem_preimage, ContinuousLinearEquiv.apply_symm_apply]

/-- The part of an analytic hypersurface in a null set that is invariant in the direction `w` is locally
null, when no open part of the hypersurface is tangent to `w`. -/
theorem pbal_null_hypersurface (μ : Measure E) [μ.IsAddHaarMeasure] {B : Set E} (hB : μ B = 0) {w : E}
    (hinv : ∀ x ∈ B, ∀ t : ℝ, x + t • w ∈ B) {φ : E → ℝ} {x₀ : E} (hφ : AnalyticAt ℝ φ x₀)
    (h0 : φ x₀ = 0) (hd : fderiv ℝ φ x₀ ≠ 0)
    (hne : ∃ᶠ y in 𝓝 x₀, φ y = 0 ∧ fderiv ℝ φ y w ≠ 0) :
    ∃ O ∈ 𝓝 x₀, μH[(finrank ℝ E : ℝ) - 1] {x ∈ O | φ x = 0 ∧ x ∈ B} = 0 := by
  have hsurj : Function.Surjective (fderiv ℝ φ x₀) :=
    LinearMap.surjective (f := (fderiv ℝ φ x₀).toLinearMap)
      fun h => hd (ContinuousLinearMap.ext fun v => LinearMap.congr_fun h v)
  have hg : ContDiffAt ℝ ω (fun y => fderiv ℝ φ y w) x₀ :=
    (hφ.fderiv.contDiffAt).clm_apply contDiffAt_const
  obtain ⟨O, hO, hO0⟩ := Outs.outs_null_section hφ.contDiffAt h0 hsurj hg hne
    (d := (finrank ℝ E : ℝ) - 1) (by simp)
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 hφ.eventually_analyticAt
  have h1 := pbal_null_transverse μ hB hinv hWo (φ := φ)
    fun x hx => (hW x hx).contDiffAt.contDiffWithinAt
  refine ⟨O ∩ W, inter_mem hO (hWo.mem_nhds hxW), measure_mono_null ?_ (measure_union_null hO0 h1)⟩
  rintro x ⟨⟨hx1, hx2⟩, hx3, hx4⟩
  by_cases hx5 : fderiv ℝ φ x w = 0
  · exact Or.inl ⟨hx1, hx3, hx5⟩
  · exact Or.inr ⟨hx2, hx3, hx4, hx5⟩

end Analysis

/-! ### The conormals of the singular hypersurfaces -/

section Conormals

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- The tangent states have on each open part a conormal with a component along `T`, when `T` is not
neutral for the contact. -/
theorem pbal_tangency (c : M.Contact) {T : Conf ι ν} (hT : c.e.relVel T ≠ 0)
    {x₀ : Conf ι ν × Conf ι ν} {ε : ℝ} (hn : ‖c.rel (x₀.1 - ε • x₀.2)‖ = 2 * M.radius)
    (ht : inner ℝ (c.rel (x₀.1 - ε • x₀.2)) (c.e.relVel x₀.2) = 0) (hU : c.e.relVel x₀.2 ≠ 0) :
    c.singPoly x₀ = 0 ∧ fderiv ℝ c.singPoly x₀ ≠ 0 ∧
      ∃ᶠ x in 𝓝 x₀, c.singPoly x = 0 ∧ fderiv ℝ c.singPoly x (T, 0) ≠ 0 := by
  have hr := M.radius_pos
  -- the polynomial and its derivative at a tangent state
  have key : ∀ (x : Conf ι ν × Conf ι ν) (s : ℝ), ‖c.rel (x.1 - s • x.2)‖ = 2 * M.radius →
      inner ℝ (c.rel (x.1 - s • x.2)) (c.e.relVel x.2) = 0 → c.e.relVel x.2 ≠ 0 →
      c.singPoly x = 0 ∧ ∀ p : Conf ι ν, fderiv ℝ c.singPoly x (p, 0) =
        2 * ‖c.e.relVel x.2‖ ^ 2 * inner ℝ (c.rel (x.1 - s • x.2)) (c.e.relVel p) := by
    intro x s h1 h2 h3
    have hs : c.singTime x = s := c.singTime_eq h3 h2
    have h0 : c.singPoly x = 0 := (c.singPoly_eq_zero_iff h3).2 (by rw [hs]; exact h1)
    refine ⟨h0, fun p => ?_⟩
    rw [c.fderiv_singPoly h3 h0, hs]
    simp
  obtain ⟨h0, hder⟩ := key x₀ ε hn ht hU
  have hU2 : 0 < ‖c.e.relVel x₀.2‖ ^ 2 := by positivity
  refine ⟨h0, fun h => ?_, ?_⟩
  · have h1 := hder (c.e.lift (c.rel (x₀.1 - ε • x₀.2)))
    rw [h, relVel_lift, real_inner_self_eq_norm_sq, hn] at h1
    have h2 : 0 < 2 * ‖c.e.relVel x₀.2‖ ^ 2 * (2 * M.radius) ^ 2 := by positivity
    exact h2.ne h1
  set y := c.rel (x₀.1 - ε • x₀.2) with hy
  set U := c.e.relVel x₀.2 with hUdef
  set a := c.e.relVel T with ha
  by_cases hya : inner ℝ y a = 0
  swap
  · intro h
    refine h.self_of_nhds ⟨h0, ?_⟩
    rw [hder T]
    exact mul_ne_zero (by positivity) hya
  -- rotate the relative position towards `a`, and correct the velocity
  have ha0 : 0 < ‖a‖ := norm_pos_iff.2 hT
  let Y : ℝ → EuclideanSpace ℝ (Fin ν) := fun θ =>
    Real.cos θ • y + (Real.sin θ * (2 * M.radius / ‖a‖)) • a
  let V : ℝ → Conf ι ν := fun θ =>
    x₀.2 - (inner ℝ (Y θ) U / (2 * M.radius) ^ 2) • c.e.lift (Y θ)
  let X : ℝ → Conf ι ν × Conf ι ν := fun θ =>
    (x₀.1 - ε • x₀.2 + c.e.lift (Y θ - y) + ε • V θ, V θ)
  have hY0 : Y 0 = y := by simp [Y]
  have hV0 : V 0 = x₀.2 := by
    simp only [V, hY0, ht, zero_div, zero_smul, sub_zero]
  have hX0 : X 0 = x₀ := by
    refine Prod.ext ?_ hV0
    simp only [X, hY0, hV0, sub_self, map_zero, add_zero, sub_add_cancel]
  have hYc : Continuous Y := by fun_prop
  have hlc : Continuous c.e.lift := (liftL c.e).continuous
  have hVc : Continuous V := by
    have h1 : Continuous fun θ => (inner ℝ (Y θ) U : ℝ) / (2 * M.radius) ^ 2 :=
      (hYc.inner continuous_const).div_const _
    exact continuous_const.sub (h1.smul (hlc.comp hYc))
  have hXc : Continuous X := by
    refine Continuous.prodMk ?_ hVc
    exact (continuous_const.add (hlc.comp (hYc.sub continuous_const))).add (hVc.const_smul ε)
  have hYn : ∀ θ, inner ℝ (Y θ) (Y θ) = (2 * M.radius) ^ 2 := by
    intro θ
    have h1 : inner ℝ y y = (2 * M.radius) ^ 2 := by rw [real_inner_self_eq_norm_sq, hn]
    have h2 : inner ℝ a a = ‖a‖ ^ 2 := real_inner_self_eq_norm_sq a
    have h3 : inner ℝ a y = 0 := by rw [real_inner_comm]; exact hya
    have h5 : 2 * M.radius / ‖a‖ * ‖a‖ = 2 * M.radius := div_mul_cancel₀ _ ha0.ne'
    simp only [Y, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h1,
      h2, h3, hya]
    have h4 := Real.sin_sq_add_cos_sq θ
    linear_combination (2 * M.radius) ^ 2 * h4 +
      Real.sin θ ^ 2 * (2 * M.radius / ‖a‖ * ‖a‖ + 2 * M.radius) * h5
  have hYa : ∀ θ, inner ℝ (Y θ) a = Real.sin θ * (2 * M.radius * ‖a‖) := by
    intro θ
    simp only [Y, inner_add_left, real_inner_smul_left, hya, real_inner_self_eq_norm_sq]
    field_simp
    ring
  have hVr : ∀ θ, c.e.relVel (V θ) = U - (inner ℝ (Y θ) U / (2 * M.radius) ^ 2) • Y θ := by
    intro θ
    simp only [V, map_sub, map_smul, relVel_lift, hUdef]
  have hXr : ∀ θ, c.rel ((X θ).1 - ε • (X θ).2) = Y θ := by
    intro θ
    have h1 : (X θ).1 - ε • (X θ).2 = x₀.1 - ε • x₀.2 + (1 : ℝ) • c.e.lift (Y θ - y) := by
      simp only [X, one_smul, add_sub_cancel_right]
    rw [h1, c.rel_add_smul, relVel_lift, one_smul, ← hy, add_sub_cancel]
  have hev : ∀ᶠ θ in 𝓝[>] (0 : ℝ), c.singPoly (X θ) = 0 ∧
      fderiv ℝ c.singPoly (X θ) (T, 0) ≠ 0 := by
    have h1 : ∀ᶠ θ in 𝓝 (0 : ℝ), c.e.relVel (V θ) ≠ 0 := by
      have h2 : Continuous fun θ => c.e.relVel (V θ) := (relL c.e).continuous.comp hVc
      refine h2.continuousAt.eventually_ne ?_
      rw [hV0]; exact hU
    filter_upwards [nhdsWithin_le_nhds h1, Ioo_mem_nhdsGT Real.pi_pos] with θ hθ hθ'
    have h3 : ‖Y θ‖ = 2 * M.radius := by
      have h4 := hYn θ
      rw [real_inner_self_eq_norm_sq] at h4
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h4
    obtain ⟨h5, h6⟩ := key (X θ) ε (by rw [hXr]; exact h3) (by
      rw [hXr]
      change inner ℝ (Y θ) (c.e.relVel (V θ)) = 0
      rw [hVr, inner_sub_right, real_inner_smul_right, hYn]
      field_simp
      ring) hθ
    refine ⟨h5, ?_⟩
    rw [h6, hXr, ← ha, hYa]
    have h7 := Real.sin_pos_of_pos_of_lt_pi hθ'.1 hθ'.2
    have h8 : 0 < ‖c.e.relVel (X θ).2‖ := norm_pos_iff.2 hθ
    positivity
  have hlim : Tendsto X (𝓝[>] (0 : ℝ)) (𝓝 x₀) := by
    have h1 := hXc.tendsto 0
    rw [hX0] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  exact hlim.frequently hev.frequently

/-- The pairings with two independent normals take arbitrary values. -/
theorem pbal_dual {e₁ e₂ : M.Symbol} {y₁ y₂ : EuclideanSpace ℝ (Fin ν)}
    (h : LinearIndependent ℝ ![e₁.lift y₁, e₂.lift y₂]) (a₁ a₂ : ℝ) :
    ∃ p : Conf ι ν, inner ℝ y₁ (e₁.relVel p) = a₁ ∧ inner ℝ y₂ (e₂.relVel p) = a₂ := by
  set u₁ := e₁.lift y₁ with hu₁
  set u₂ := e₂.lift y₂ with hu₂
  have hu : ∀ x y : ℝ, x • u₁ + y • u₂ = 0 → x = 0 ∧ y = 0 :=
    fun x y hxy => LinearIndependent.pair_iff.1 h x y hxy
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
  have hr₁ := (redMass_pos e₁).ne'
  have hr₂ := (redMass_pos e₂).ne'
  set b₁ := a₁ * e₁.redMass
  set b₂ := a₂ * e₂.redMass
  refine ⟨((b₁ * M.massInner u₂ u₂ - b₂ * M.massInner u₁ u₂) / G) • u₁ +
    ((b₂ * M.massInner u₁ u₁ - b₁ * M.massInner u₁ u₂) / G) • u₂, ?_, ?_⟩
  · refine mul_left_cancel₀ hr₁ ?_
    rw [real_inner_comm, ← mInner_lift, ← hu₁, mInner_add_left, mInner_smul_left, mInner_smul_left,
      mInner_comm u₂ u₁]
    field_simp
    rw [hGdef]; ring
  · refine mul_left_cancel₀ hr₂ ?_
    rw [real_inner_comm, ← mInner_lift, ← hu₂, mInner_add_left, mInner_smul_left, mInner_smul_left]
    field_simp
    rw [hGdef]; ring

/-- A curve of positions at which the distances of two contacts are constant, in a given tangent
direction. -/
theorem pbal_curve {c₁ c₂ : M.Contact} {q T : Conf ι ν}
    (h : LinearIndependent ℝ ![c₁.e.lift (c₁.rel q), c₂.e.lift (c₂.rel q)])
    (h₁ : inner ℝ (c₁.rel q) (c₁.e.relVel T) = 0) (h₂ : inner ℝ (c₂.rel q) (c₂.e.relVel T) = 0) :
    ∃ γ : ℝ → Conf ι ν, γ 0 = q ∧ HasDerivAt γ T 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ‖c₁.rel (γ t)‖ = ‖c₁.rel q‖ ∧ ‖c₂.rel (γ t)‖ = ‖c₂.rel q‖ := by
  let f : Conf ι ν → ℝ × ℝ := fun p => (‖c₁.rel p‖ ^ 2, ‖c₂.rel p‖ ^ 2)
  have hrel : ∀ c : M.Contact, HasStrictFDerivAt (fun p => ‖c.rel p‖ ^ 2)
      ((2 : ℝ) • (innerSL ℝ (c.rel q)).comp (relL c.e)) q := by
    intro c
    have h3 : HasStrictFDerivAt c.rel (relL c.e) q :=
      (relL c.e).hasStrictFDerivAt.sub_const (M.shiftVec c.n)
    refine ((hasStrictFDerivAt_norm_sq (c.rel q)).comp q h3).congr_fderiv ?_
    ext p
    simp
  let f' : Conf ι ν →L[ℝ] ℝ × ℝ := ((2 : ℝ) • (innerSL ℝ (c₁.rel q)).comp (relL c₁.e)).prod
    ((2 : ℝ) • (innerSL ℝ (c₂.rel q)).comp (relL c₂.e))
  have hf' : ∀ p, f' p = (2 * inner ℝ (c₁.rel q) (c₁.e.relVel p),
      2 * inner ℝ (c₂.rel q) (c₂.e.relVel p)) := fun p => rfl
  have hf : HasStrictFDerivAt f f' q := (hrel c₁).prodMk (hrel c₂)
  have hsurj : f'.range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun b => ?_
    obtain ⟨p, hp₁, hp₂⟩ := pbal_dual h (b.1 / 2) (b.2 / 2)
    refine ⟨p, ?_⟩
    change f' p = b
    rw [hf', hp₁, hp₂]
    exact Prod.ext (by simp only; ring) (by simp only; ring)
  have hTk : T ∈ f'.ker := by
    change f' T = 0
    rw [hf', h₁, h₂, mul_zero]; rfl
  let T' : f'.ker := ⟨T, hTk⟩
  set ψ := hf.implicitFunction f f' hsurj (f q) with hψ
  have hψ0 : ψ 0 = q := hf.implicitFunction_apply_image hsurj
  have hψd : HasFDerivAt ψ f'.ker.subtypeL 0 := (hf.to_implicitFunction hsurj).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => t • T') T' 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const T'
  refine ⟨fun t => ψ (t • T'), by simp only [zero_smul, hψ0], ?_, ?_⟩
  · have h3 : HasFDerivAt ψ f'.ker.subtypeL ((0 : ℝ) • T') := by rw [zero_smul]; exact hψd
    exact h3.comp_hasDerivAt (0 : ℝ) hline
  · have h3 := hf.map_implicitFunction_eq hsurj
    have h4 : Tendsto (fun t : ℝ => (f q, t • T')) (𝓝 0) (𝓝 (f q, 0)) := by
      have h5 : Continuous fun t : ℝ => (f q, t • T') := by fun_prop
      simpa using h5.tendsto 0
    filter_upwards [h4.eventually h3] with t ht
    have h6 : f (ψ (t • T')) = f q := ht
    exact ⟨(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (congrArg Prod.fst h6),
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (congrArg Prod.snd h6)⟩

/-- The states after a double contact have on each open part a conormal with a component along `T`,
when `T` is not neutral for one of the two contacts. -/
theorem pbal_double (c₁ c₂ : M.Contact) {T : Conf ι ν}
    (hT : c₁.e.relVel T ≠ 0 ∨ c₂.e.relVel T ≠ 0) {x₀ : Conf ι ν × Conf ι ν} {ε : ℝ}
    (hn₁ : ‖c₁.rel (x₀.1 - ε • x₀.2)‖ = 2 * M.radius)
    (hn₂ : ‖c₂.rel (x₀.1 - ε • x₀.2)‖ = 2 * M.radius)
    (hli : LinearIndependent ℝ
      ![c₁.e.lift (c₁.rel (x₀.1 - ε • x₀.2)), c₂.e.lift (c₂.rel (x₀.1 - ε • x₀.2))])
    (ho₁ : 0 < inner ℝ (c₁.rel (x₀.1 - ε • x₀.2)) (c₁.e.relVel x₀.2))
    (ho₂ : 0 < inner ℝ (c₂.rel (x₀.1 - ε • x₀.2)) (c₂.e.relVel x₀.2)) :
    AnalyticAt ℝ (fun x => c₁.singBack x - c₂.singBack x) x₀ ∧
      c₁.singBack x₀ - c₂.singBack x₀ = 0 ∧
      fderiv ℝ (fun x => c₁.singBack x - c₂.singBack x) x₀ ≠ 0 ∧
      ∃ᶠ x in 𝓝 x₀, c₁.singBack x - c₂.singBack x = 0 ∧
        fderiv ℝ (fun x => c₁.singBack x - c₂.singBack x) x (T, 0) ≠ 0 := by
  have hr := M.radius_pos
  -- the function and its derivative at a state after a double contact
  have key : ∀ (x : Conf ι ν × Conf ι ν) (s : ℝ), ‖c₁.rel (x.1 - s • x.2)‖ = 2 * M.radius →
      ‖c₂.rel (x.1 - s • x.2)‖ = 2 * M.radius →
      0 < inner ℝ (c₁.rel (x.1 - s • x.2)) (c₁.e.relVel x.2) →
      0 < inner ℝ (c₂.rel (x.1 - s • x.2)) (c₂.e.relVel x.2) →
      AnalyticAt ℝ (fun x => c₁.singBack x - c₂.singBack x) x ∧
      c₁.singBack x - c₂.singBack x = 0 ∧ ∀ p : Conf ι ν,
        fderiv ℝ (fun x => c₁.singBack x - c₂.singBack x) x (p, 0) =
          inner ℝ (c₁.rel (x.1 - s • x.2)) (c₁.e.relVel p) /
              inner ℝ (c₁.rel (x.1 - s • x.2)) (c₁.e.relVel x.2) -
            inner ℝ (c₂.rel (x.1 - s • x.2)) (c₂.e.relVel p) /
              inner ℝ (c₂.rel (x.1 - s • x.2)) (c₂.e.relVel x.2) := by
    intro x s h1 h2 h3 h4
    obtain ⟨ht₁, ha₁, hd₁, -⟩ := c₁.singBack_props h1 h3
    obtain ⟨ht₂, ha₂, hd₂, -⟩ := c₂.singBack_props h2 h4
    refine ⟨ha₁.sub ha₂, by rw [ht₁, ht₂, sub_self], fun p => ?_⟩
    have h5 := (ha₁.differentiableAt.hasFDerivAt.sub ha₂.differentiableAt.hasFDerivAt).fderiv
    have h6 := DFunLike.congr_fun h5 (p, 0)
    refine h6.trans ?_
    change fderiv ℝ c₁.singBack x (p, 0) - fderiv ℝ c₂.singBack x (p, 0) = _
    rw [hd₁, hd₂, sing_mInner_smul_lift, sing_mInner_smul_lift]
    have hr₁ := (redMass_pos c₁.e).ne'
    have hr₂ := (redMass_pos c₂.e).ne'
    simp only [smul_zero, sub_zero]
    congr 1 <;> field_simp
  obtain ⟨hA, h0, hder⟩ := key x₀ ε hn₁ hn₂ ho₁ ho₂
  refine ⟨hA, h0, fun h => ?_, fun hev => ?_⟩
  · obtain ⟨p, hp₁, hp₂⟩ := pbal_dual hli 1 0
    have h1 := hder p
    rw [h, hp₁, hp₂, zero_div, sub_zero] at h1
    exact (one_div_pos.2 ho₁).ne h1
  -- otherwise both normals are orthogonal to `T` at all double contacts nearby
  set q₀ := x₀.1 - ε • x₀.2 with hq₀
  have hflow : Tendsto (fun z : Conf ι ν × Conf ι ν => (z.1 + ε • z.2, z.2)) (𝓝 (q₀, x₀.2))
      (𝓝 x₀) := by
    have h1 : Continuous fun z : Conf ι ν × Conf ι ν => (z.1 + ε • z.2, z.2) := by fun_prop
    have h2 := h1.tendsto (q₀, x₀.2)
    simpa only [hq₀, sub_add_cancel] using h2
  have hev1 := (hflow.eventually hev).eventually_nhds
  have hlin : ∀ (c : M.Contact), Continuous fun z : Conf ι ν × Conf ι ν =>
      (inner ℝ (c.rel z.1) (c.e.relVel z.2) : ℝ) := fun c =>
    (c.continuous_rel.comp continuous_fst).inner ((relL c.e).continuous.comp continuous_snd)
  have hzero : ∀ᶠ z : Conf ι ν × Conf ι ν in 𝓝 (q₀, x₀.2), ‖c₁.rel z.1‖ = 2 * M.radius →
      ‖c₂.rel z.1‖ = 2 * M.radius →
      LinearIndependent ℝ ![c₁.e.lift (c₁.rel z.1), c₂.e.lift (c₂.rel z.1)] →
      inner ℝ (c₁.rel z.1) (c₁.e.relVel T) = 0 ∧ inner ℝ (c₂.rel z.1) (c₂.e.relVel T) = 0 := by
    have e1 : ∀ᶠ z : Conf ι ν × Conf ι ν in 𝓝 (q₀, x₀.2),
        0 < inner ℝ (c₁.rel z.1) (c₁.e.relVel z.2) :=
      (hlin c₁).continuousAt.eventually (lt_mem_nhds ho₁)
    have e2 : ∀ᶠ z : Conf ι ν × Conf ι ν in 𝓝 (q₀, x₀.2),
        0 < inner ℝ (c₂.rel z.1) (c₂.e.relVel z.2) :=
      (hlin c₂).continuousAt.eventually (lt_mem_nhds ho₂)
    filter_upwards [hev1, e1, e2] with z hz hz₁ hz₂ hm₁ hm₂ hl
    obtain ⟨u, hu₁, hu₂⟩ := pbal_dual hl 1 0
    -- the condition for all small changes of the velocity
    have h1 : Tendsto (fun δ : ℝ => (z.1, z.2 + δ • u)) (𝓝[≥] 0) (𝓝 z) := by
      have h2 : Continuous fun δ : ℝ => (z.1, z.2 + δ • u) := by fun_prop
      have h3 := h2.tendsto 0
      simp only [zero_smul, add_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have h2 : ∀ᶠ δ : ℝ in 𝓝[≥] 0, inner ℝ (c₁.rel z.1) (c₁.e.relVel T) /
        (inner ℝ (c₁.rel z.1) (c₁.e.relVel z.2) + δ) =
        inner ℝ (c₂.rel z.1) (c₂.e.relVel T) / inner ℝ (c₂.rel z.1) (c₂.e.relVel z.2) := by
      filter_upwards [h1.eventually hz, self_mem_nhdsWithin] with δ hδ hδ0
      have hg₁ : inner ℝ (c₁.rel z.1) (c₁.e.relVel (z.2 + δ • u)) =
          inner ℝ (c₁.rel z.1) (c₁.e.relVel z.2) + δ := by
        rw [map_add, map_smul, inner_add_right, real_inner_smul_right, hu₁, mul_one]
      have hg₂ : inner ℝ (c₂.rel z.1) (c₂.e.relVel (z.2 + δ • u)) =
          inner ℝ (c₂.rel z.1) (c₂.e.relVel z.2) := by
        rw [map_add, map_smul, inner_add_right, real_inner_smul_right, hu₂, mul_zero, add_zero]
      have hb : z.1 + ε • (z.2 + δ • u) - ε • (z.2 + δ • u) = z.1 := add_sub_cancel_right _ _
      have hδ0' : (0 : ℝ) ≤ δ := hδ0
      obtain ⟨-, k0, k1⟩ := key (z.1 + ε • (z.2 + δ • u), z.2 + δ • u) ε
        (by simp only [hb]; exact hm₁) (by simp only [hb]; exact hm₂)
        (by simp only [hb]; rw [hg₁]; linarith) (by simp only [hb]; rw [hg₂]; exact hz₂)
      have k2 := k1 T
      simp only [hb] at k2
      rw [hg₁, hg₂] at k2
      by_contra hcon
      exact hδ ⟨k0, by rw [k2]; exact sub_ne_zero.2 hcon⟩
    obtain ⟨δ, hδ, hδ0⟩ := ((h2.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)).and
      self_mem_nhdsWithin).exists
    have hδ0' : (0 : ℝ) < δ := hδ0
    have h3 := h2.self_of_nhdsWithin (mem_Ici.2 le_rfl)
    rw [add_zero] at h3
    have h4 := hδ.trans h3.symm
    have h5 : inner ℝ (c₁.rel z.1) (c₁.e.relVel T) = 0 := by
      rw [div_eq_div_iff (by linarith) hz₁.ne'] at h4
      have h6 : inner ℝ (c₁.rel z.1) (c₁.e.relVel T) * δ = 0 := by linear_combination -h4
      exact (mul_eq_zero.1 h6).resolve_right hδ0'.ne'
    refine ⟨h5, ?_⟩
    rw [h5, zero_div] at h3
    exact (div_eq_zero_iff.1 h3.symm).resolve_right hz₂.ne'
  -- move the position in the direction `T`
  obtain ⟨hz₁, hz₂⟩ := hzero.self_of_nhds hn₁ hn₂ hli
  obtain ⟨γ, hγ0, hγd, hγ⟩ := pbal_curve hli hz₁ hz₂
  have hγc : Tendsto (fun t => (γ t, x₀.2)) (𝓝 (0 : ℝ)) (𝓝 (q₀, x₀.2)) := by
    have h1 := hγd.continuousAt.tendsto
    rw [hγ0] at h1
    exact h1.prodMk_nhds tendsto_const_nhds
  have hlift : ∀ c : M.Contact, Continuous fun p : Conf ι ν => c.e.lift (c.rel p) := fun c =>
    (liftL c.e).continuous.comp c.continuous_rel
  have hlic : ∀ᶠ t in 𝓝 (0 : ℝ),
      LinearIndependent ℝ ![c₁.e.lift (c₁.rel (γ t)), c₂.e.lift (c₂.rel (γ t))] := by
    have h1 : ContinuousAt (fun p : Conf ι ν =>
        ![c₁.e.lift (c₁.rel p), c₂.e.lift (c₂.rel p)]) q₀ := by
      rw [continuousAt_pi]
      intro i
      fin_cases i
      · exact (hlift c₁).continuousAt
      · exact (hlift c₂).continuousAt
    have h2 := h1.eventually (isOpen_setOfPred_linearIndependent.mem_nhds hli)
    have h3 := hγd.continuousAt.tendsto
    rw [hγ0] at h3
    exact h3.eventually h2
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ), inner ℝ (c₁.rel (γ t)) (c₁.e.relVel T) = 0 ∧
      inner ℝ (c₂.rel (γ t)) (c₂.e.relVel T) = 0 := by
    filter_upwards [hγc.eventually hzero, hγ, hlic] with t h1 h2 h3
    exact h1 (h2.1.trans hn₁) (h2.2.trans hn₂) h3
  have hfin : ∀ c : M.Contact, (∀ᶠ t in 𝓝 (0 : ℝ), inner ℝ (c.rel (γ t)) (c.e.relVel T) = 0) →
      c.e.relVel T = 0 := by
    intro c hc
    have h1 : HasDerivAt (fun t => c.rel (γ t)) (c.e.relVel T) 0 :=
      ((relL c.e).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγd).sub_const (M.shiftVec c.n)
    have h2 : HasDerivAt (fun t => (inner ℝ (c.rel (γ t)) (c.e.relVel T) : ℝ))
        (inner ℝ (c.e.relVel T) (c.e.relVel T)) 0 := by
      simpa using h1.inner ℝ (hasDerivAt_const (0 : ℝ) (c.e.relVel T))
    have h3 : HasDerivAt (fun t => (inner ℝ (c.rel (γ t)) (c.e.relVel T) : ℝ)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hc
    exact inner_self_eq_zero.1 (h2.unique h3)
  rcases hT with h | h
  · exact h (hfin c₁ (hall.mono fun t ht => ht.1))
  · exact h (hfin c₂ (hall.mono fun t ht => ht.2))

/-- The states after a tangency with the contact `c` that lie in a null set, invariant under the
translations along `T`, are null in the dimension of a hypersurface, when `T` is not neutral for the
contact. -/
theorem pbal_null_tangency (c : M.Contact) {T : Conf ι ν} (hT : c.e.relVel T ≠ 0)
    {B : Set (Conf ι ν × Conf ι ν)}
    (hB : (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) B = 0)
    (hinv : ∀ x ∈ B, ∀ t : ℝ, (x.1 + t • T, x.2) ∈ B) :
    μH[(finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1]
      {x | (∃ ε : ℝ, Outs.OutsAt (.inl c) (x.1 - ε • x.2, x.2)) ∧ x ∈ B} = 0 := by
  have hinv' : ∀ x ∈ B, ∀ t : ℝ, x + t • ((T, 0) : Conf ι ν × Conf ι ν) ∈ B := by
    intro x hx t
    have h1 : x + t • ((T, 0) : Conf ι ν × Conf ι ν) = (x.1 + t • T, x.2) :=
      Prod.ext rfl (by simp)
    rw [h1]
    exact hinv x hx t
  refine measure_null_of_locally_null _ fun x₀ hx₀ => ?_
  obtain ⟨⟨ε, h1, h2, h3⟩, -⟩ := hx₀
  obtain ⟨h4, h5, h6⟩ := pbal_tangency c hT h1 h2 h3
  obtain ⟨O, hO, hO0⟩ := pbal_null_hypersurface _ hB hinv'
    (c.contDiff_singPoly (N := ω)).contDiffAt.analyticAt h4 h5 h6
  refine ⟨_, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hO),
    measure_mono_null ?_ hO0⟩
  rintro x ⟨⟨⟨s, k1, k2, k3⟩, hxB⟩, hxO⟩
  exact ⟨hxO, (pbal_tangency c hT k1 k2 k3).1, hxB⟩

/-- The same for the states after a double contact, when `T` is not neutral for one of the contacts. -/
theorem pbal_null_double (c₁ c₂ : M.Contact) {T : Conf ι ν}
    (hT : c₁.e.relVel T ≠ 0 ∨ c₂.e.relVel T ≠ 0) {B : Set (Conf ι ν × Conf ι ν)}
    (hB : (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) B = 0)
    (hinv : ∀ x ∈ B, ∀ t : ℝ, (x.1 + t • T, x.2) ∈ B) :
    μH[(finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1]
      {x | (∃ ε : ℝ, Outs.OutsAt (.inr (c₁, c₂)) (x.1 - ε • x.2, x.2)) ∧ x ∈ B} = 0 := by
  have hinv' : ∀ x ∈ B, ∀ t : ℝ, x + t • ((T, 0) : Conf ι ν × Conf ι ν) ∈ B := by
    intro x hx t
    have h1 : x + t • ((T, 0) : Conf ι ν × Conf ι ν) = (x.1 + t • T, x.2) :=
      Prod.ext rfl (by simp)
    rw [h1]
    exact hinv x hx t
  refine measure_null_of_locally_null _ fun x₀ hx₀ => ?_
  obtain ⟨⟨ε, h1, h2, h3, h4, h5⟩, -⟩ := hx₀
  obtain ⟨k1, k2, k3, k4⟩ := pbal_double c₁ c₂ hT h1 h2 h3 h4 h5
  obtain ⟨O, hO, hO0⟩ := pbal_null_hypersurface _ hB hinv' k1 k2 k3 k4
  refine ⟨_, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hO),
    measure_mono_null ?_ hO0⟩
  rintro x ⟨⟨⟨s, m1, m2, m3, m4, m5⟩, hxB⟩, hxO⟩
  exact ⟨hxO, (pbal_double c₁ c₂ hT m1 m2 m3 m4 m5).2.1, hxB⟩

end Conormals

/-! ### Common translations and the smaller system -/

section Smaller

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- A translation without influence on the relative positions does not change the sufficient windows. -/
theorem pbal_window_shift {C : Conf ι ν} (hC : ∀ e : M.Symbol, e.relVel C = 0)
    {x : Conf ι ν × Conf ι ν} (h : M.WindowLater x) : M.WindowLater (x.1 + C, x.2) := by
  obtain ⟨q, v, ⟨hreg, h0⟩, b, hb, hfree, s, l, hF, hneu⟩ := h
  have hsr : ∀ p : Conf ι ν, Rfam.SameRel M p (p + C) := fun p e => by
    rw [map_add, hC, add_zero]
  refine ⟨fun t => q t + C, v, ⟨?_, ?_⟩, b, hb, ?_, ?_⟩
  · rw [regularOn_iff] at hreg ⊢
    intro t ht
    obtain ⟨vm, ε, hε, hl, hr, hc⟩ := hreg t ht
    refine ⟨vm, ε, hε, fun u hu => ⟨(hl u hu).1, ?_⟩, fun u hu => ⟨(hr u hu).1, ?_⟩, ?_⟩
    · simp only [(hl u hu).2]; abel
    · simp only [(hr u hu).2]; abel
    · rcases hc with ⟨h1, h2⟩ | ⟨c, h1, h2, h3⟩
      · exact Or.inl ⟨h1, (hsr (q t)).ustrict h2⟩
      · refine Or.inr ⟨c, (hsr (q t)).only h1, ?_, ?_⟩
        · rw [← (hsr (q t)).rel c]; exact h2
        · rw [h3, Contact.out, Contact.out, ← (hsr (q t)).rel c]
  · rw [← h0]
  · intro e n ha
    have h1 := (Contact.uactive_iff ⟨e, n, ha.1⟩ (q b + C)).1 ha
    rw [← (hsr (q b)).rel] at h1
    exact hfree e n ((Contact.uactive_iff ⟨e, n, ha.1⟩ (q b)).2 h1)
  · obtain ⟨h1, h2⟩ := Rfam.follows_congr l (q b) (v b) (q b + C) (v b) s (hsr _) (fun _ => rfl) hF
    exact ⟨s, l, h1, by rw [← h2]; exact hneu⟩

variable {κ : Type*} [Fintype κ] [LinearOrder κ] {M' : Model κ ν} (E : Kind.SignedEmbedding M M')

theorem pbal_lift_map (c : M'.Contact) (q : Conf ι ν) :
    c.e.lift (c.rel (E.map q)) = E.map ((E.contact c).e.lift ((E.contact c).rel q)) := by
  rw [E.rel_map, ← E.map_lift]
  rfl

theorem pbal_relVel_ne (c : M'.Contact) {w : Conf ι ν} (h : (E.contact c).e.relVel w ≠ 0) :
    c.e.relVel (E.map w) ≠ 0 := by
  rw [E.relVel_map, ← norm_ne_zero_iff, Kind.norm_signDiag, norm_ne_zero_iff]
  exact h

/-- When the contacts of a simple singularity come from the smaller system, then its image is a simple
singularity of the smaller system. -/
theorem pbal_past_map (hE : Function.Injective E.map) {x : Conf ι ν × Conf ι ν} {σ : ℝ} (hσ : 0 < σ)
    (hfree : ∀ u ∈ Ico (0 : ℝ) σ, M.UStrict (x.1 - u • x.2))
    (hsing : M.SimpleSingular (x.1 - σ • x.2) x.2)
    (hc : ∀ c : M.Contact, ‖c.rel (x.1 - σ • x.2)‖ = 2 * M.radius → ∃ c', E.contact c' = c) :
    M'.PastSingular (E.map x.1, E.map x.2) := by
  have hlin : ∀ u : ℝ, E.map x.1 - u • E.map x.2 = E.map (x.1 - u • x.2) := fun u => by
    rw [map_sub, map_smul]
  refine ⟨σ, hσ, fun u hu => ?_, ?_⟩
  · simp only [hlin]; exact E.map_strict (hfree u hu)
  simp only [hlin]
  rcases hsing with ⟨c, h1, h2, h3⟩ | ⟨c₁, c₂, hne, h1, h2, h3, h4, h5, h6⟩
  · obtain ⟨c, rfl⟩ := hc c h1.1
    exact Or.inl ⟨c, E.map_only h1, by rw [E.inner_rel_map]; exact h2, pbal_relVel_ne E c h3⟩
  · obtain ⟨c₁, rfl⟩ := hc c₁ h1
    obtain ⟨c₂, rfl⟩ := hc c₂ h2
    refine Or.inr ⟨c₁, c₂, fun h => hne (congrArg _ h), ?_, ?_, fun c hc₁ hc₂ => ?_, ?_, ?_, ?_⟩
    · rw [E.norm_rel_map, E.radius]; exact h1
    · rw [E.norm_rel_map, E.radius]; exact h2
    · rw [E.norm_rel_map, E.radius]
      exact h3 _ (E.contact_injective.ne hc₁) (E.contact_injective.ne hc₂)
    · rw [pbal_lift_map, pbal_lift_map, LinearIndependent.pair_iff]
      intro a b hab
      refine LinearIndependent.pair_iff.1 h4 a b (hE ?_)
      rw [map_add, map_smul, map_smul, hab, map_zero]
    · rw [E.inner_rel_map]; exact h5
    · rw [E.inner_rel_map]; exact h6

end Smaller

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- Almost every state on the past singular flow-outs whose forward orbit is balanced on the axis `s` has
a sufficient window in the smaller system in which this axis is periodic. Where the conormal has
a component along the common translations on this axis, the state of the smaller system is
generic. Otherwise the singularity itself belongs to the smaller system. -/
theorem pastSingular_balanced_window_null (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) {s : Fin ν}
    (hbox : s ∈ M.box)
    (hs : (M.sub Finset.univ {s} (Finset.singleton_subset_iff.2 hbox)).Settled)
    (σ : Fin ν → ι → ℤˣ) :
    μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1]
      {x | M.PastSingular x ∧ x ∈ M.Within (M.balancedSymbols {s} σ) ∧
        ¬ (M.sub Finset.univ {s} (Finset.singleton_subset_iff.2 hbox)).WindowLater
          (signFlips {s} σ x.1, signFlips {s} σ x.2)} = 0 := by
  classical
  have hsS : ({s} : Finset (Fin ν)) ⊆ M.box := Finset.singleton_subset_iff.2 hbox
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hne' : Nonempty (Finset.univ : Finset ι) := ⟨⟨hne.some, Finset.mem_univ _⟩⟩
  let M' : Model (Finset.univ : Finset ι) ν := M.sub Finset.univ {s} hsS
  let E : Kind.SignedEmbedding M M' := Kind.embedSub (M := M) Finset.univ {s} hsS (fun k s' => if s' = s then σ s k else 1)
    (fun s' hs' k => by
      have h1 : s' ≠ s := fun h2 => hs' (by rw [h2]; exact hbox)
      simp [h1])
  have hEa : ∀ (p : Conf ι ν) (k : (Finset.univ : Finset ι)) (s' : Fin ν), E.map p k s' =
      (((if s' = s then σ s k else 1 : ℤˣ) : ℤ) : ℝ) * p k s' := fun _ _ _ => rfl
  have hmap : ∀ p : Conf ι ν, signFlips {s} σ p = E.map p := by
    intro p
    ext k s'
    rw [hEa]
    change (if s' ∈ ({s} : Finset (Fin ν)) then ((σ s' k : ℤ) : ℝ) * p k s' else p k s') = _
    by_cases h : s' = s
    · subst h; simp
    · simp [h]
  simp only [hmap]
  -- the change of signs is a linear isomorphism
  have hinj : Function.Injective E.map := by
    intro p p' h
    funext i
    ext s'
    have h1 : E.map p ⟨i, Finset.mem_univ i⟩ s' = E.map p' ⟨i, Finset.mem_univ i⟩ s' := by rw [h]
    rw [hEa, hEa] at h1
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 (Units.ne_zero _)) h1
  have hsurj : Function.Surjective E.map := by
    intro y
    refine ⟨fun i => WithLp.toLp 2 fun s' => (((if s' = s then σ s i else 1 : ℤˣ) : ℤ) : ℝ) *
      y ⟨i, Finset.mem_univ i⟩ s', ?_⟩
    ext k s'
    rw [hEa]
    change (((if s' = s then σ s k else 1 : ℤˣ) : ℤ) : ℝ) *
      ((((if s' = s then σ s k else 1 : ℤˣ) : ℤ) : ℝ) * y k s') = y k s'
    rw [← mul_assoc, unit_sq, one_mul]
  let Ψ : (Conf ι ν × Conf ι ν) ≃ₗ[ℝ]
      (Conf (Finset.univ : Finset ι) ν × Conf (Finset.univ : Finset ι) ν) :=
    LinearEquiv.ofBijective (E.map.prodMap E.map) ⟨hinj.prodMap hinj, hsurj.prodMap hsurj⟩
  have hΨ : ∀ x, Ψ x = (E.map x.1, E.map x.2) := fun x => rfl
  -- the vector that is mapped to the common translation on the axis `s`
  let T : Conf ι ν := fun i => WithLp.toLp 2 fun s' => if s' = s then ((σ s i : ℤ) : ℝ) else 0
  have hTa : ∀ i s', T i s' = if s' = s then ((σ s i : ℤ) : ℝ) else 0 := fun _ _ => rfl
  have hT : E.map T = Avoi.common M' (EuclideanSpace.single s (1 : ℝ)) := by
    ext k s'
    rw [hEa, hTa, Avoi.common_apply]
    by_cases h : s' = s
    · subst h
      have h1 : s' ∉ M'.box := fun h2 => (Finset.mem_sdiff.1 h2).2 (Finset.mem_singleton_self _)
      simp only [h1, ite_true, ite_false, unit_sq]
      simp
    · simp [h]
  have hTrel : ∀ (t : ℝ) (e : M'.Symbol), e.relVel (t • E.map T) = 0 := fun t e => by
    rw [map_smul, hT, Avoi.relVel_common, smul_zero]
  -- the contacts for which this vector is neutral are balanced
  have hbal : ∀ c : M.Contact, c.e.relVel T = 0 → ∃ c', E.contact c' = c := by
    intro c hc
    refine E.exists_contact c (k := ⟨c.e.i, Finset.mem_univ _⟩) (l := ⟨c.e.j, Finset.mem_univ _⟩)
      rfl rfl fun s' hs' => ?_
    change (if s' = s then σ s c.e.i else 1) * c.e.ε s' * (if s' = s then σ s c.e.j else 1) = 1
    split_ifs with h2
    · have h3 : c.e.relVel T s = 0 := by rw [hc]; rfl
      rw [relVel_apply, hTa, hTa, ite_eq_left rfl, ite_eq_left rfl] at h3
      have h4 : σ s c.e.i = c.e.ε s * σ s c.e.j := by
        refine Units.ext ?_
        push_cast
        exact_mod_cast sub_eq_zero.1 h3
      rw [h2, h4]
      rcases Int.units_eq_one_or (c.e.ε s) with h5 | h5 <;>
        rcases Int.units_eq_one_or (σ s c.e.j) with h6 | h6 <;> simp [h5, h6]
    · have h3 : s' ∉ M.box := fun h4 =>
        hs' (Finset.mem_sdiff.2 ⟨h4, fun h5 => h2 (Finset.mem_singleton.1 h5)⟩)
      rw [c.e.parity s' h3, one_mul, one_mul]
  -- the states without a window in the smaller system
  set B : Set (Conf ι ν × Conf ι ν) :=
    {x | ¬ (M'.UStrict (E.map x.1) → M'.WindowLater (E.map x.1, E.map x.2))} with hBdef
  have hB : (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) B = 0 :=
    ae_iff.1 (pbal_ae_linear Measure.addHaar Measure.addHaar (L := Ψ.toLinearMap) Ψ.surjective
      (P := fun y => M'.UStrict y.1 → M'.WindowLater y) hs.window)
  have hinv : ∀ x ∈ B, ∀ t : ℝ, (x.1 + t • T, x.2) ∈ B := by
    intro x hx t h
    refine hx fun hu => ?_
    have h1 : E.map (x.1 + t • T) = E.map x.1 + t • E.map T := by rw [map_add, map_smul]
    simp only [h1] at h
    have h2 : M'.UStrict (E.map x.1 + t • E.map T) :=
      Rfam.SameRel.ustrict (fun e => by rw [map_add, hTrel, add_zero]) hu
    have h3 := pbal_window_shift (C := (-t) • E.map T) (hTrel (-t)) (h h2)
    simp only at h3
    rwa [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero] at h3
  -- the singular states of the smaller system
  have hdim : (finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) =
      finrank ℝ (Conf (Finset.univ : Finset ι) ν × Conf (Finset.univ : Finset ι) ν) := by
    rw [Ψ.finrank_eq]
  have hd0 : (0 : ℝ) ≤ (finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1 := by
    have : Nonempty (Fin ν) := ⟨s⟩
    have h1 : 0 < finrank ℝ (Conf ι ν × Conf ι ν) := finrank_pos
    have h2 : (1 : ℝ) ≤ finrank ℝ (Conf ι ν × Conf ι ν) := by exact_mod_cast h1
    linarith
  have hsmall : μH[(finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1]
      (Ψ.toContinuousLinearEquiv ⁻¹' {y | M'.PastSingular y ∧ ¬ M'.WindowLater y}) = 0 := by
    refine pbal_null_equiv _ hd0 ?_
    rw [hdim]
    exact pastSingular_window_null hν (by simpa using hN) hs.ansatz
  have hcount : Countable M.Contact := Brid.countable_contact M
  have htang : μH[(finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1]
      (⋃ c ∈ {c : M.Contact | c.e.relVel T ≠ 0},
        {x | (∃ ε : ℝ, Outs.OutsAt (.inl c) (x.1 - ε • x.2, x.2)) ∧ x ∈ B}) = 0 :=
    (measure_biUnion_null_iff (to_countable _)).2 fun c hc => pbal_null_tangency c hc hB hinv
  have hdoub : μH[(finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1]
      (⋃ p ∈ {p : M.Contact × M.Contact | p.1.e.relVel T ≠ 0 ∨ p.2.e.relVel T ≠ 0},
        {x | (∃ ε : ℝ, Outs.OutsAt (.inr (p.1, p.2)) (x.1 - ε • x.2, x.2)) ∧ x ∈ B}) = 0 :=
    (measure_biUnion_null_iff (to_countable _)).2 fun p hp =>
      pbal_null_double p.1 p.2 hp hB hinv
  refine measure_mono_null ?_ (measure_union_null hsmall (measure_union_null htang hdoub))
  rintro x ⟨⟨τ, hτ, hfree, hsing⟩, hW, hnw⟩
  have hxB : x ∈ B := fun h => hnw (h (E.map_strict hW.1))
  have hpast : (∀ c : M.Contact, ‖c.rel (x.1 - τ • x.2)‖ = 2 * M.radius → c.e.relVel T = 0) →
      x ∈ Ψ.toContinuousLinearEquiv ⁻¹' {y | M'.PastSingular y ∧ ¬ M'.WindowLater y} :=
    fun h => ⟨pbal_past_map E hinj hτ hfree hsing fun c hc => hbal c (h c hc), hnw⟩
  have hsing' := hsing
  rcases hsing' with ⟨c, h1, h2, h3⟩ | ⟨c₁, c₂, -, h1, h2, h3, h4, h5, h6⟩
  · by_cases hc : c.e.relVel T = 0
    · refine Or.inl (hpast fun c' hc' => ?_)
      by_cases h : c' = c
      · rw [h]; exact hc
      · exact absurd hc' (h1.2 c' h).ne'
    · exact Or.inr (Or.inl (mem_iUnion₂.2 ⟨c, hc, ⟨τ, h1.1, h2, h3⟩, hxB⟩))
  · by_cases hc : c₁.e.relVel T = 0 ∧ c₂.e.relVel T = 0
    · refine Or.inl (hpast fun c' hc' => ?_)
      by_cases h : c' = c₁
      · rw [h]; exact hc.1
      by_cases h' : c' = c₂
      · rw [h']; exact hc.2
      · exact absurd hc' (h3 c' h h').ne'
    · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨(c₁, c₂), not_and_or.1 hc,
        ⟨τ, h1, h2, h4, h5, h6⟩, hxB⟩))

end Pbal

alias pastSingular_balanced_window_null := Pbal.pastSingular_balanced_window_null

end Model

end HardBallsBox
