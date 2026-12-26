-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Maps of constant rank

If the derivative of `f` has constant rank near a point, then `f` is there a function of the
composition `L ∘ f` with a linear projection `L` to the range of the derivative. This gives local
lifts of the image germ and curves in the fibres. Points of locally constant rank exist in every
open set, and the orthogonal projection to a kernel of locally constant dimension is smooth.
-/

set_option linter.unusedSectionVars false

public section

namespace HardBallsBox

open Set Filter Topology Module
open scoped BigOperators ContDiff

section ConstantRank

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- The rank of a continuous family of linear maps is lower semicontinuous. -/
theorem crank_eventually_le {Y : Type*} [TopologicalSpace Y] {G : Y → E →L[ℝ] F} {y₀ : Y}
    (hG : ContinuousAt G y₀) :
    ∀ᶠ y in 𝓝 y₀, finrank ℝ (LinearMap.range (G y₀).toLinearMap) ≤
      finrank ℝ (LinearMap.range (G y).toLinearMap) := by
  have key : ∀ (T : E →L[ℝ] F) (k : ℕ),
      ((k : Cardinal) ≤ (T : E →ₗ[ℝ] F).rank ↔ k ≤ finrank ℝ (LinearMap.range T.toLinearMap)) := by
    intro T k
    rw [LinearMap.rank, ← finrank_eq_rank, Nat.cast_le]
  have h1 := (isOpen_setOfPred_nat_le_rank (𝕜 := ℝ) (E := E) (F := F)
    (finrank ℝ (LinearMap.range (G y₀).toLinearMap))).mem_nhds ((key _ _).2 le_rfl)
  filter_upwards [hG h1] with y hy
  exact (key _ _).1 hy

/-- Near a point where the rank of the derivative is locally constant, a linear projection `L` to
the range of the derivative separates the values of `f`. -/
theorem crank_core {f : E → F} {x₀ : E} (hf : ContDiffAt ℝ 1 f x₀)
    (hr : ∀ᶠ y in 𝓝 x₀, finrank ℝ (LinearMap.range (fderiv ℝ f y).toLinearMap) =
      finrank ℝ (LinearMap.range (fderiv ℝ f x₀).toLinearMap)) :
    ∃ L : F →L[ℝ] LinearMap.range (fderiv ℝ f x₀).toLinearMap,
      (∀ w : LinearMap.range (fderiv ℝ f x₀).toLinearMap, L (w : F) = w) ∧
      ∃ U ∈ 𝓝 x₀, ∀ y ∈ U, ∀ y' ∈ U, L (f y) = L (f y') → f y = f y' := by
  set A := fderiv ℝ f x₀ with hA
  obtain ⟨L, hL⟩ := Submodule.ClosedComplemented.of_finiteDimensional (𝕜 := ℝ)
    (LinearMap.range A.toLinearMap)
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional (𝕜 := ℝ)
    (LinearMap.ker A.toLinearMap)
  refine ⟨L, hL, ?_⟩
  set Φ : E → LinearMap.range A.toLinearMap × LinearMap.ker A.toLinearMap :=
    fun y => (L (f y), P y) with hΦ
  set D : E → E →L[ℝ] LinearMap.range A.toLinearMap × LinearMap.ker A.toLinearMap :=
    fun y => (L ∘L fderiv ℝ f y).prod P with hD
  have hΦd : ∀ y, DifferentiableAt ℝ f y → HasFDerivAt Φ (D y) y := fun y hy =>
    (L.hasFDerivAt.comp y hy.hasFDerivAt).prodMk P.hasFDerivAt
  have hΦc : ContDiffAt ℝ 1 Φ x₀ := (L.contDiff.contDiffAt.comp x₀ hf).prodMk P.contDiff.contDiffAt
  have hfd : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  -- the derivative of `Φ` at `x₀` is invertible
  have hinj : Function.Injective (D x₀).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : L (A v) = 0 := congrArg Prod.fst hv
    have h2 : P v = 0 := congrArg Prod.snd hv
    have h3 : A v = 0 := by
      have := hL ⟨A v, ⟨v, rfl⟩⟩
      rw [h1] at this
      exact (congrArg Subtype.val this).symm
    have h4 := hP ⟨v, h3⟩
    rw [h2] at h4
    exact (congrArg Subtype.val h4).symm
  have hdim : finrank ℝ E =
      finrank ℝ (LinearMap.range A.toLinearMap × LinearMap.ker A.toLinearMap) := by
    rw [finrank_prod, LinearMap.finrank_range_add_finrank_ker]
  set e := (LinearMap.linearEquivOfInjective _ hinj hdim).toContinuousLinearEquiv with he
  have heD : (e : E →L[ℝ] LinearMap.range A.toLinearMap × LinearMap.ker A.toLinearMap) = D x₀ := by
    ext v <;> rfl
  have hΦ₀ : HasFDerivAt Φ
      (e : E →L[ℝ] LinearMap.range A.toLinearMap × LinearMap.ker A.toLinearMap) x₀ :=
    heD ▸ hΦd x₀ hfd.self_of_nhds
  -- near `x₀` the kernels of `L ∘ Df` and `Df` agree
  have hDc : ContinuousAt D x₀ := by
    have h1 : ContinuousAt (fderiv ℝ f) x₀ :=
      (hf.fderiv_right (m := 0) (by simp)).continuousAt
    have h2 : ContinuousAt (fun y => L ∘L fderiv ℝ f y) x₀ := continuousAt_const.clm_comp h1
    exact ((ContinuousLinearMap.prodₗᵢ ℝ (𝕜 := ℝ) (E := E) (F := LinearMap.range A.toLinearMap)
      (G := LinearMap.ker A.toLinearMap)).continuous.continuousAt.comp
        (h2.prodMk (continuousAt_const (y := P))))
  have hker : ∀ᶠ y in 𝓝 x₀, ∀ v, L (fderiv ℝ f y v) = 0 → fderiv ℝ f y v = 0 := by
    have h1 : ∀ᶠ y in 𝓝 x₀, D y ∈ Set.range
        ((↑) : (E ≃L[ℝ] LinearMap.range A.toLinearMap × LinearMap.ker A.toLinearMap) → _) :=
      hDc (heD ▸ e.nhds)
    filter_upwards [h1, hr] with y ⟨e', he'⟩ hy v hv
    set M : LinearMap.range (fderiv ℝ f y).toLinearMap →ₗ[ℝ] LinearMap.range A.toLinearMap :=
      L.toLinearMap ∘ₗ Submodule.subtype _ with hM
    have hs : Function.Surjective M := by
      intro w
      obtain ⟨u, hu⟩ := e'.surjective (w, 0)
      have h2 : D y u = (w, 0) := by rw [← he']; exact hu
      exact ⟨⟨fderiv ℝ f y u, ⟨u, rfl⟩⟩, congrArg Prod.fst h2⟩
    have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hy).2 hs
    have h3 : (⟨fderiv ℝ f y v, ⟨v, rfl⟩⟩ : LinearMap.range (fderiv ℝ f y).toLinearMap) = 0 :=
      hi (by rw [map_zero]; exact hv)
    exact congrArg Subtype.val h3
  -- the local inverse
  have hstr := hΦc.hasStrictFDerivAt hΦ₀ one_ne_zero
  set g := hΦc.localInverse hΦ₀ one_ne_zero with hg
  have hgc : ContDiffAt ℝ 1 g (Φ x₀) := hΦc.to_localInverse hΦ₀ one_ne_zero
  have hg₀ : g (Φ x₀) = x₀ := hΦc.localInverse_apply_image hΦ₀ one_ne_zero
  have hright : ∀ᶠ q in 𝓝 (Φ x₀), Φ (g q) = q := hstr.eventually_right_inverse
  have hleft : ∀ᶠ y in 𝓝 x₀, g (Φ y) = y := hstr.eventually_left_inverse
  have hgt : Tendsto g (𝓝 (Φ x₀)) (𝓝 x₀) := by
    have := hgc.continuousAt.tendsto
    rwa [hg₀] at this
  have hgd : ∀ᶠ q in 𝓝 (Φ x₀), DifferentiableAt ℝ g q :=
    (hgc.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hright.eventually_nhds.and hgd).and (hgt.eventually (hfd.and hker)))
  refine ⟨{y | g (Φ y) = y ∧ Φ y ∈ Metric.ball (Φ x₀) ε}, ?_, ?_⟩
  · exact hleft.and (hΦc.continuousAt.eventually (Metric.ball_mem_nhds _ hε))
  rintro y ⟨hy1, hy2⟩ y' ⟨hy1', hy2'⟩ hyy
  set c : ℝ → LinearMap.range A.toLinearMap × LinearMap.ker A.toLinearMap :=
    fun t => Φ y + t • (Φ y' - Φ y) with hc
  have hcd : ∀ t, HasDerivAt c (Φ y' - Φ y) t := fun t => by
    have h1 := ((hasDerivAt_id t).smul_const (Φ y' - Φ y)).const_add (Φ y)
    rw [one_smul] at h1
    exact h1
  have hcb : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ Metric.ball (Φ x₀) ε := fun t ht =>
    (convex_ball _ _).add_smul_sub_mem hy2 hy2' ht
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => f (g (c t))) 0 t := by
    intro t ht
    obtain ⟨⟨hr1, hg1⟩, hf1, hk1⟩ := hball _ (hcb t ht)
    have h1 : HasDerivAt (fun t => f (g (c t)))
        (fderiv ℝ f (g (c t)) (fderiv ℝ g (c t) (Φ y' - Φ y))) t :=
      hf1.hasFDerivAt.comp_hasDerivAt t (hg1.hasFDerivAt.comp_hasDerivAt t (hcd t))
    have h2 : HasFDerivAt (fun q => Φ (g q)) (D (g (c t)) ∘L fderiv ℝ g (c t)) (c t) :=
      (hΦd _ hf1).comp (c t) hg1.hasFDerivAt
    have h3 : D (g (c t)) ∘L fderiv ℝ g (c t) = ContinuousLinearMap.id ℝ _ :=
      h2.unique ((hasFDerivAt_id (c t)).congr_of_eventuallyEq hr1)
    have h4 : L (fderiv ℝ f (g (c t)) (fderiv ℝ g (c t) (Φ y' - Φ y))) = (Φ y' - Φ y).1 :=
      congrArg Prod.fst (DFunLike.congr_fun h3 (Φ y' - Φ y))
    have h5 : (Φ y' - Φ y).1 = 0 := by
      change L (f y') - L (f y) = 0
      rw [hyy, sub_self]
    rw [hk1 _ (h4.trans h5)] at h1
    exact h1
  have hfin := constant_of_has_deriv_right_zero
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hder t (Ico_subset_Icc_self ht)).hasDerivWithinAt) 1 (right_mem_Icc.2 zero_le_one)
  have hc1 : c 1 = Φ y' := by simp [hc]
  have hc0 : c 0 = Φ y := by simp [hc]
  rw [hc1, hc0, hy1, hy1'] at hfin
  exact hfin.symm

/-- If `f` has constant rank near `π x₀` and `f ∘ π` has the same rank at `x₀`, then the image germs
of `f` and `f ∘ π` agree: there is a smooth choice `σ` of points of `X` with
`f (π (σ (f y))) = f y`. The range of the derivative of `f` depends only on the value. -/
theorem exists_local_lift {n : WithTop ℕ∞} (hn : n ≠ 0) {π : X → E} {f : E → F} {x₀ : X}
    (hπ : ContDiffAt ℝ n π x₀) (hf : ContDiffAt ℝ n f (π x₀))
    (hr : ∀ᶠ y in 𝓝 (π x₀), finrank ℝ (LinearMap.range (fderiv ℝ f y).toLinearMap) =
      finrank ℝ (LinearMap.range (fderiv ℝ f (π x₀)).toLinearMap))
    (hr' : finrank ℝ (LinearMap.range (fderiv ℝ (f ∘ π) x₀).toLinearMap) =
      finrank ℝ (LinearMap.range (fderiv ℝ f (π x₀)).toLinearMap)) :
    ∃ σ : F → X, ContDiffAt ℝ n σ (f (π x₀)) ∧ σ (f (π x₀)) = x₀ ∧
      ∀ᶠ y in 𝓝 (π x₀), f (π (σ (f y))) = f y ∧
        LinearMap.range (fderiv ℝ f (π (σ (f y)))).toLinearMap =
          LinearMap.range (fderiv ℝ f y).toLinearMap := by
  have h1n : 1 ≤ n := ENat.one_le_iff_ne_zero_withTop.2 hn
  have hf1 := hf.of_le h1n
  have hπ1 := hπ.of_le h1n
  obtain ⟨L, hL, U, hU, hsep⟩ := crank_core hf1 hr
  have hcomp : ContDiffAt ℝ n (f ∘ π) x₀ := hf.comp x₀ hπ
  have hcompd : HasFDerivAt (f ∘ π) (fderiv ℝ (f ∘ π) x₀) x₀ :=
    (hcomp.differentiableAt hn).hasFDerivAt
  -- the derivative of `L ∘ f ∘ π` is surjective
  have hle : LinearMap.range (fderiv ℝ (f ∘ π) x₀).toLinearMap ≤
      LinearMap.range (fderiv ℝ f (π x₀)).toLinearMap := by
    rw [fderiv_comp x₀ (hf.differentiableAt hn) (hπ.differentiableAt hn)]
    exact LinearMap.range_comp_le_range _ _
  have hreq := Submodule.eq_of_le_of_finrank_eq hle hr'
  have hsurj : LinearMap.range (L ∘L fderiv ℝ (f ∘ π) x₀).toLinearMap = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro w
    obtain ⟨v, hv⟩ : (w : F) ∈ LinearMap.range (fderiv ℝ (f ∘ π) x₀).toLinearMap := by
      rw [hreq]
      exact w.2
    refine ⟨v, ?_⟩
    change L (fderiv ℝ (f ∘ π) x₀ v) = w
    rw [show fderiv ℝ (f ∘ π) x₀ v = (w : F) from hv, hL]
  obtain ⟨S₀, hS₀⟩ := LinearMap.exists_rightInverse_of_surjective _ hsurj
  set S : LinearMap.range (fderiv ℝ f (π x₀)).toLinearMap →L[ℝ] X :=
    LinearMap.toContinuousLinearMap S₀ with hS
  have hSr : ∀ w, L (fderiv ℝ (f ∘ π) x₀ (S w)) = w := fun w => LinearMap.congr_fun hS₀ w
  -- a smooth right inverse of `L ∘ f ∘ π`
  set w₀ := L (f (π x₀)) with hw₀
  set θ : LinearMap.range (fderiv ℝ f (π x₀)).toLinearMap → X := fun w => x₀ + S (w - w₀) with hθ
  have hθ₀ : θ w₀ = x₀ := by simp [hθ]
  have hθc : ContDiff ℝ n θ := contDiff_const.add (S.contDiff.comp (contDiff_id.sub contDiff_const))
  have hθd : HasFDerivAt θ S w₀ := by
    exact (S.hasFDerivAt.comp w₀ ((hasFDerivAt_id w₀).sub_const w₀)).const_add x₀
  set ψ : LinearMap.range (fderiv ℝ f (π x₀)).toLinearMap →
    LinearMap.range (fderiv ℝ f (π x₀)).toLinearMap := fun w => L ((f ∘ π) (θ w)) with hψ
  have hψ₀ : ψ w₀ = w₀ := by simp only [hψ, hθ₀]; rfl
  have hψc : ContDiffAt ℝ n ψ w₀ :=
    L.contDiff.contDiffAt.comp w₀
      (ContDiffAt.comp (g := f ∘ π) (f := θ) w₀ (by rw [hθ₀]; exact hcomp) hθc.contDiffAt)
  have hψd : HasFDerivAt ψ ((ContinuousLinearEquiv.refl ℝ
      (LinearMap.range (fderiv ℝ f (π x₀)).toLinearMap) :
        _ ≃L[ℝ] _) : _ →L[ℝ] _) w₀ := by
    have h1 : HasFDerivAt (fun w => (f ∘ π) (θ w)) (fderiv ℝ (f ∘ π) x₀ ∘L S) w₀ :=
      HasFDerivAt.comp (g := f ∘ π) (f := θ) w₀ (by rw [hθ₀]; exact hcompd) hθd
    have h2 := L.hasFDerivAt.comp w₀ h1
    convert! h2 using 1
    ext w
    exact congrArg Subtype.val (hSr w).symm
  set κ := hψc.localInverse hψd hn with hκ
  have hκc : ContDiffAt ℝ n κ w₀ := by
    have := hψc.to_localInverse hψd hn
    rwa [hψ₀] at this
  have hκ₀ : κ w₀ = w₀ := by
    have := hψc.localInverse_apply_image hψd hn
    rwa [hψ₀] at this
  have hκr : ∀ᶠ w in 𝓝 w₀, ψ (κ w) = w := by
    have := (hψc.hasStrictFDerivAt hψd hn).eventually_right_inverse
    rwa [hψ₀] at this
  set σ : F → X := fun z => θ (κ (L z)) with hσ
  have hσ₀ : σ (f (π x₀)) = x₀ := by
    change θ (κ w₀) = x₀
    rw [hκ₀, hθ₀]
  have hσc : ContDiffAt ℝ n σ (f (π x₀)) :=
    hθc.contDiffAt.comp _ (hκc.comp (f (π x₀)) L.contDiff.contDiffAt)
  refine ⟨σ, hσc, hσ₀, ?_⟩
  -- the composition `π ∘ σ ∘ f` near `π x₀`
  have hft : Tendsto f (𝓝 (π x₀)) (𝓝 (f (π x₀))) := hf.continuousAt
  have hσt : Tendsto σ (𝓝 (f (π x₀))) (𝓝 x₀) := by
    have := hσc.continuousAt.tendsto
    rwa [hσ₀] at this
  have hπt : Tendsto π (𝓝 x₀) (𝓝 (π x₀)) := hπ.continuousAt
  have hall : Tendsto (fun y => π (σ (f y))) (𝓝 (π x₀)) (𝓝 (π x₀)) := hπt.comp (hσt.comp hft)
  have hval : ∀ᶠ y in 𝓝 (π x₀), f (π (σ (f y))) = f y := by
    have h1 : ∀ᶠ y in 𝓝 (π x₀), ψ (κ (L (f y))) = L (f y) :=
      ((L.continuous.tendsto _).comp hft).eventually hκr
    filter_upwards [h1, hU, hall hU] with y hy1 hy2 hy3
    exact hsep _ hy3 _ hy2 hy1
  have hdf : ∀ᶠ y in 𝓝 (π x₀), DifferentiableAt ℝ f y :=
    (hf1.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  have hdπ : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ π x :=
    (hπ1.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  have hdσ : ∀ᶠ z in 𝓝 (f (π x₀)), DifferentiableAt ℝ σ z :=
    ((hσc.of_le h1n).eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  filter_upwards [hval.eventually_nhds, hdf, hall.eventually hdf, (hσt.comp hft).eventually hdπ,
    hft.eventually hdσ, hr, hall.eventually hr] with y hy h1 h2 h3 h4 h5 h6
  refine ⟨hy.self_of_nhds, ?_⟩
  have h7 : HasFDerivAt (fun y => f (π (σ (f y))))
      (fderiv ℝ f (π (σ (f y))) ∘L (fderiv ℝ π (σ (f y)) ∘L (fderiv ℝ σ (f y) ∘L fderiv ℝ f y))) y :=
    h2.hasFDerivAt.comp y (h3.hasFDerivAt.comp y (h4.hasFDerivAt.comp y h1.hasFDerivAt))
  have h8 := h7.unique (h1.hasFDerivAt.congr_of_eventuallyEq hy)
  symm
  refine Submodule.eq_of_le_of_finrank_eq ?_ (h5.trans h6.symm)
  rw [← h8]
  exact LinearMap.range_comp_le_range _ _

/-- The fibres of a map of constant rank contain curves in every direction of the kernel. -/
theorem exists_curve_in_fibre {n : WithTop ℕ∞} (hn : n ≠ 0) {f : E → F} {x₀ : E}
    (hf : ContDiffAt ℝ n f x₀)
    (hr : ∀ᶠ y in 𝓝 x₀, finrank ℝ (LinearMap.range (fderiv ℝ f y).toLinearMap) =
      finrank ℝ (LinearMap.range (fderiv ℝ f x₀).toLinearMap))
    {ξ : E} (hξ : fderiv ℝ f x₀ ξ = 0) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ HasDerivAt γ ξ 0 ∧ ∀ᶠ s in 𝓝 0, f (γ s) = f x₀ := by
  obtain ⟨L, hL, U, hU, hsep⟩ :=
    crank_core (hf.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)) hr
  have hs : HasStrictFDerivAt (fun y => L (f y)) (L ∘L fderiv ℝ f x₀) x₀ :=
    L.hasStrictFDerivAt.comp x₀ (hf.hasStrictFDerivAt_fderiv hn)
  have hsurj : (L ∘L fderiv ℝ f x₀).range = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro w
    obtain ⟨v, hv⟩ := w.2
    refine ⟨v, ?_⟩
    change L (fderiv ℝ f x₀ v) = w
    rw [show fderiv ℝ f x₀ v = (w : F) from hv, hL]
  have hξ' : ξ ∈ (L ∘L fderiv ℝ f x₀).ker := by
    change L (fderiv ℝ f x₀ ξ) = 0
    rw [hξ, map_zero]
  set g := hs.implicitFunction _ _ hsurj (L (f x₀)) with hg
  have hg₀ : g 0 = x₀ := hs.implicitFunction_apply_image hsurj
  have hgd : HasStrictFDerivAt g (L ∘L fderiv ℝ f x₀).ker.subtypeL 0 :=
    hs.to_implicitFunction hsurj
  set γ : ℝ → E := fun s => g (s • ⟨ξ, hξ'⟩) with hγ
  have hγ₀ : γ 0 = x₀ := by simp only [hγ, zero_smul, hg₀]
  have hline : HasDerivAt (fun s : ℝ => s • (⟨ξ, hξ'⟩ : (L ∘L fderiv ℝ f x₀).ker)) ⟨ξ, hξ'⟩ 0 := by
    have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (⟨ξ, hξ'⟩ : (L ∘L fderiv ℝ f x₀).ker)
    rw [one_smul] at h1
    exact h1
  have hγd : HasDerivAt γ ξ 0 :=
    HasFDerivAt.comp_hasDerivAt (l := g) (l' := (L ∘L fderiv ℝ f x₀).ker.subtypeL) (0 : ℝ)
      (by rw [zero_smul]; exact hgd.hasFDerivAt) hline
  refine ⟨γ, hγ₀, hγd, ?_⟩
  have hγt : Tendsto γ (𝓝 0) (𝓝 x₀) := by
    have := hγd.continuousAt.tendsto
    rwa [hγ₀] at this
  have hmap : ∀ᶠ s in 𝓝 (0 : ℝ), L (f (γ s)) = L (f x₀) := by
    have h1 := hs.map_implicitFunction_eq hsurj
    have h2 : Tendsto (fun s : ℝ => (L (f x₀), s • (⟨ξ, hξ'⟩ : (L ∘L fderiv ℝ f x₀).ker))) (𝓝 0)
        (𝓝 (L (f x₀), 0)) := by
      have := (continuousAt_const (y := L (f x₀))).prodMk hline.continuousAt
      rwa [ContinuousAt, zero_smul] at this
    exact h2.eventually h1
  filter_upwards [hmap, hγt hU] with s hs1 hs2
  exact hsep _ hs2 _ (mem_of_mem_nhds hU) hs1

/-- The set of points near which the rank of the derivative is constant is dense (in every open
subset of the domain). -/
theorem exists_constant_rank_point {f : E → F} {W : Set E} (hW : IsOpen W) (hne : W.Nonempty)
    (hf : ContDiffOn ℝ 1 f W) :
    ∃ x ∈ W, ∀ᶠ y in 𝓝 x, finrank ℝ (LinearMap.range (fderiv ℝ f y).toLinearMap) =
      finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap) := by
  set S := (fun x => finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap)) '' W with hS
  have hb : BddAbove S := by
    refine ⟨finrank ℝ F, ?_⟩
    rintro _ ⟨x, -, rfl⟩
    exact Submodule.finrank_le _
  obtain ⟨x, hx, hmax⟩ := Nat.sSup_mem (hne.image _) hb
  refine ⟨x, hx, ?_⟩
  have hc : ContinuousAt (fderiv ℝ f) x :=
    ((hf.contDiffAt (hW.mem_nhds hx)).fderiv_right (m := 0) (by simp)).continuousAt
  filter_upwards [crank_eventually_le hc, hW.mem_nhds hx] with y hy1 hy2
  refine le_antisymm ?_ hy1
  have h1 := le_csSup hb (mem_image_of_mem _ hy2)
  exact h1.trans hmax.ge

omit [FiniteDimensional ℝ X] in
/-- A smooth family of projections, not necessarily orthogonal, to the kernels of a smooth family of
linear maps, where the dimension of the kernel is locally constant. -/
theorem crank_exists_oblique {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {n : WithTop ℕ∞} {A : X → H →L[ℝ] F} {x₀ : X}
    (hA : ContDiffAt ℝ n A x₀)
    (hd : ∀ᶠ x in 𝓝 x₀, finrank ℝ (LinearMap.ker (A x).toLinearMap) =
      finrank ℝ (LinearMap.ker (A x₀).toLinearMap)) :
    ∃ T : X → H →L[ℝ] H, ContDiffAt ℝ n T x₀ ∧
      T x₀ = (LinearMap.ker (A x₀).toLinearMap).starProjection ∧
      ∀ᶠ x in 𝓝 x₀, (∀ v, A x (T x v) = 0) ∧ ∀ v, A x v = 0 → T x v = v := by
  set K := LinearMap.ker (A x₀).toLinearMap with hK
  set P := K.starProjection with hP
  have hAP : ∀ v, A x₀ (P v) = 0 := fun v => K.starProjection_apply_mem v
  -- a linear map `L` with `L ∘ A x₀ = 1 - P`
  obtain ⟨L, hL⟩ : ∃ L : F →L[ℝ] H, ∀ v, L (A x₀ v) = v - P v := by
    set B : Kᗮ →ₗ[ℝ] F := (A x₀).toLinearMap ∘ₗ Kᗮ.subtype with hB
    have hBi : LinearMap.ker B = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro v hv
      have h1 : (v : H) ∈ K := hv
      have h2 : inner ℝ (v : H) (v : H) = 0 := v.2 _ h1
      exact Subtype.ext (inner_self_eq_zero.1 h2)
    obtain ⟨G, hG⟩ := B.exists_leftInverse_of_injective hBi
    refine ⟨LinearMap.toContinuousLinearMap (Kᗮ.subtype ∘ₗ G), fun v => ?_⟩
    have h1 : A x₀ v = B ⟨v - P v, K.sub_starProjection_mem_orthogonal v⟩ := by
      change A x₀ v = A x₀ (v - P v)
      rw [map_sub, hAP, sub_zero]
    change ((G (A x₀ v) : Kᗮ) : H) = v - P v
    rw [h1]
    exact congrArg Subtype.val (LinearMap.congr_fun hG _)
  set S : X → H →L[ℝ] H := fun x => L ∘L A x + P with hS
  have hSc : ContDiffAt ℝ n S x₀ := (contDiffAt_const.clm_comp hA).add contDiffAt_const
  have hS₀ : S x₀ = 1 := by
    ext v
    change L (A x₀ v) + P v = v
    rw [hL, sub_add_cancel]
  have hSu : ∀ᶠ x in 𝓝 x₀, IsUnit (S x) := by
    refine hSc.continuousAt (Units.isOpen.mem_nhds ?_)
    change IsUnit (S x₀)
    rw [hS₀]
    exact isUnit_one
  have hSi : ContDiffAt ℝ n (fun x => Ring.inverse (S x)) x₀ := by
    refine ContDiffAt.comp x₀ (g := Ring.inverse) ?_ hSc
    rw [hS₀]
    exact contDiffAt_ringInverse ℝ (1 : (H →L[ℝ] H)ˣ)
  refine ⟨fun x => Ring.inverse (S x) ∘L P, hSi.clm_comp contDiffAt_const, ?_, ?_⟩
  · change Ring.inverse (S x₀) ∘L P = P
    rw [hS₀, Ring.inverse_one]
    rfl
  filter_upwards [hSu, hd] with x hx hdx
  have hfix : ∀ v, A x v = 0 → Ring.inverse (S x) (P v) = v := by
    intro v hv
    have h1 : S x v = P v := by
      change L (A x v) + P v = P v
      rw [hv, map_zero, zero_add]
    rw [← h1]
    exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ hx) v
  refine ⟨fun v => ?_, hfix⟩
  have hle : LinearMap.ker (A x).toLinearMap ≤
      LinearMap.range (Ring.inverse (S x) ∘L P).toLinearMap := fun v hv => ⟨v, hfix v hv⟩
  have hfr : finrank ℝ (LinearMap.range (Ring.inverse (S x) ∘L P).toLinearMap) ≤
      finrank ℝ (LinearMap.ker (A x).toLinearMap) := by
    rw [hdx]
    have h1 : LinearMap.range (Ring.inverse (S x) ∘L P).toLinearMap =
        K.map (Ring.inverse (S x)).toLinearMap := by
      rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp]
      congr 1
      exact K.range_starProjection
    rw [h1]
    exact Submodule.finrank_map_le _ _
  have heq := Submodule.eq_of_le_of_finrank_le hle hfr
  have h2 : (Ring.inverse (S x) ∘L P) v ∈ LinearMap.ker (A x).toLinearMap := heq ▸ ⟨v, rfl⟩
  exact h2

/-- If `T` is a projection to `K`, not necessarily orthogonal, then the orthogonal projection `P` to
`K` satisfies `P (T + T* - 1) = T`. -/
theorem crank_starProjection_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (K : Submodule ℝ H) {T : H →L[ℝ] H} (h1 : ∀ v, T v ∈ K)
    (h2 : ∀ v ∈ K, T v = v) : K.starProjection * (T + star T - 1) = T := by
  have hPT : K.starProjection * T = T := by
    ext v
    exact Submodule.starProjection_eq_self_iff.2 (h1 v)
  have hTP : T * K.starProjection = K.starProjection := by
    ext v
    exact h2 _ (K.starProjection_apply_mem v)
  have hPs : star K.starProjection = K.starProjection := isSelfAdjoint_starProjection K
  have hPT' : K.starProjection * star T = K.starProjection := by
    have := congrArg star hTP
    rwa [star_mul, hPs] at this
  rw [mul_sub, mul_add, hPT, hPT', mul_one, add_sub_cancel_right]

/-- The orthogonal projection to the kernel of a smooth family of linear maps is smooth where the
dimension of the kernel is locally constant. -/
theorem contDiffAt_ker_projection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {n : WithTop ℕ∞} {A : X → H →L[ℝ] F} {x₀ : X}
    (hA : ContDiffAt ℝ n A x₀)
    (hd : ∀ᶠ x in 𝓝 x₀, finrank ℝ (LinearMap.ker (A x).toLinearMap) =
      finrank ℝ (LinearMap.ker (A x₀).toLinearMap)) :
    ContDiffAt ℝ n (fun x => (LinearMap.ker (A x).toLinearMap).starProjection) x₀ := by
  obtain ⟨T, hTc, hT₀, hT⟩ := crank_exists_oblique hA hd
  set R : X → H →L[ℝ] H := fun x => T x + star (T x) - 1 with hR
  have hRc : ContDiffAt ℝ n R x₀ :=
    (hTc.add ((starL' ℝ : (H →L[ℝ] H) ≃L[ℝ] (H →L[ℝ] H)).contDiff.contDiffAt.comp x₀ hTc)).sub
      contDiffAt_const
  have hRu : IsUnit (R x₀) := by
    set P := (LinearMap.ker (A x₀).toLinearMap).starProjection with hP
    have h1 : R x₀ = P + P - 1 := by
      simp only [hR, hT₀]
      rw [(isSelfAdjoint_starProjection _).star_eq]
    have h2 : P * P = P := (LinearMap.ker (A x₀).toLinearMap).isIdempotentElem_starProjection
    have h3 : R x₀ * R x₀ = 1 := by
      rw [h1]
      have : (P + P - 1) * (P + P - 1) = 4 • (P * P) - 4 • P + 1 := by noncomm_ring
      rw [this, h2, sub_self, zero_add]
    exact ⟨⟨R x₀, R x₀, h3, h3⟩, rfl⟩
  have hRi : ContDiffAt ℝ n (fun x => Ring.inverse (R x)) x₀ := by
    refine ContDiffAt.comp x₀ (g := Ring.inverse) ?_ hRc
    obtain ⟨u, hu⟩ := hRu
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  have hRe : ∀ᶠ x in 𝓝 x₀, IsUnit (R x) := hRc.continuousAt (Units.isOpen.mem_nhds hRu)
  refine (hTc.clm_comp hRi).congr_of_eventuallyEq ?_
  filter_upwards [hT, hRe] with x ⟨hx1, hx2⟩ hx3
  have h1 := crank_starProjection_mul (LinearMap.ker (A x).toLinearMap) (T := T x) hx1 hx2
  set Q := (LinearMap.ker (A x).toLinearMap).starProjection with hQ
  change Q = T x * Ring.inverse (R x)
  calc Q = Q * (R x * Ring.inverse (R x)) := by rw [Ring.mul_inverse_cancel _ hx3, mul_one]
    _ = Q * R x * Ring.inverse (R x) := (mul_assoc _ _ _).symm
    _ = T x * Ring.inverse (R x) := by rw [show Q * R x = T x from h1]

end ConstantRank

end HardBallsBox
