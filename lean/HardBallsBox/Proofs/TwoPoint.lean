-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.TailBase
public import HardBallsBox.Proofs.DistBase
public import HardBallsBox.Proofs.PhysicalChart
public import HardBallsBox.Proofs.RateDisplacement
public import HardBallsBox.Proofs.Slopes
public import HardBallsBox.Proofs.Stable
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Two-point coordinates

The coordinates of a state that consist of its position and its displacement up to a fixed time are
smooth, and their Jacobian is the Jacobian of the final position as a function of the initial
velocity. A tangent vector that fixes the final position is focusing: its spatial part does not grow
up to the horizon. So along the lift of a segment that moves the initial position and fixes the final
position, no position in between moves faster than the initial one.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {ν : ℕ} {M : Model ι ν}

namespace Twop

open Rate Phys

/-! ### The state at a fixed time as a smooth function -/

/-- The state at a given time after the hits of the contacts of a list. -/
@[expose] noncomputable def endFun : List M.Contact → (Conf ι ν × Conf ι ν) × ℝ → Conf ι ν × Conf ι ν
  | [], y => (y.1.1 + y.2 • y.1.2, y.1.2)
  | c :: cs, y => endFun cs (c.hitState y.1, y.2 - c.hitTime y.1)

theorem endFun_eq (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ), Follows q V s l →
    endFun (l.map Prod.fst) ((q, V), totalTime s l) = endState q V s l := by
  induction l with
  | nil =>
    intro q V s _
    simp [endFun, endState, totalTime]
  | cons a l ih =>
    intro q V s hF
    obtain ⟨-, -, h1, h2, h3⟩ := hF
    rw [List.map_cons, endFun, endState, totalTime_cons]
    simp only
    rw [hitState_eq h1.1 h2, a.1.hitTime_eq h1.1 h2, add_sub_cancel_left]
    exact ih _ _ _ h3

theorem contDiffAt_endFun (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ), Follows q V s l →
    ∀ T : ℝ, ContDiffAt ℝ 2 (endFun (l.map Prod.fst)) ((q, V), T) := by
  induction l with
  | nil =>
    intro q V s _ T
    have : ContDiff ℝ 2 fun y : (Conf ι ν × Conf ι ν) × ℝ => (y.1.1 + y.2 • y.1.2, y.1.2) := by
      fun_prop
    exact this.contDiffAt
  | cons a l ih =>
    intro q V s hF T
    obtain ⟨-, -, h1, h2, h3⟩ := hF
    have ht := a.1.hitTime_eq h1.1 h2
    have h1' : ‖a.1.rel ((q, V).1 + a.1.hitTime (q, V) • (q, V).2)‖ = 2 * M.radius := by
      rw [ht]; exact h1.1
    have h2' : inner ℝ (a.1.rel ((q, V).1 + a.1.hitTime (q, V) • (q, V).2))
        (a.1.e.relVel (q, V).2) < 0 := by
      rw [ht]; exact h2
    have h4 : ContDiffAt ℝ 2 a.1.hitState (q, V) :=
      (contDiffAt_hitState a.1 h1' h2').of_le le_top
    have h5 : ContDiffAt ℝ 2 a.1.hitTime (q, V) := (contDiffAt_hitTime a.1 h1' h2').of_le le_top
    have h6 : ContDiffAt ℝ 2 (fun y : (Conf ι ν × Conf ι ν) × ℝ =>
        (a.1.hitState y.1, y.2 - a.1.hitTime y.1)) ((q, V), T) :=
      (ContDiffAt.comp ((q, V), T) (g := a.1.hitState) h4 contDiffAt_fst).prodMk
        (contDiffAt_snd.sub (ContDiffAt.comp ((q, V), T) (g := a.1.hitTime) h5 contDiffAt_fst))
    have h7 := ih _ _ _ h3 (T - s)
    have h8 : (fun y : (Conf ι ν × Conf ι ν) × ℝ => (a.1.hitState y.1, y.2 - a.1.hitTime y.1))
        ((q, V), T) = ((q + s • V, a.1.out (q + s • V) V), T - s) := by
      simp only
      rw [hitState_eq h1.1 h2, ht]
    rw [← h8] at h7
    exact ContDiffAt.comp ((q, V), T) h7 h6

/-! ### The coordinates along the word of a state -/

theorem twoPoint_eq {x : Conf ι ν × Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)}
    (hF : Follows x.1 x.2 s l) :
    twoPoint M (totalTime s l) x = (x.1, (endState x.1 x.2 s l).1 - x.1) := by
  have hex : ∃ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows x.1 x.2 s' l' ∧
    totalTime s' l' = totalTime s l := ⟨s, l, hF, rfl⟩
  unfold twoPoint
  rw [dif_pos hex]
  have key : ∀ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows x.1 x.2 s' l' ∧
      totalTime s' l' = totalTime s l → s' = s ∧ l' = l := fun s' l' h =>
    h.1.stab_unique _ _ _ _ _ _ hF h.2
  have hval : ∀ (s' : ℝ) (h : ∃ l' : List (M.Contact × ℝ), Follows x.1 x.2 s' l' ∧
      totalTime s' l' = totalTime s l), (x.1, (endState x.1 x.2 s' h.choose).1 - x.1) =
        (x.1, (endState x.1 x.2 s l).1 - x.1) := by
    intro s' h
    obtain ⟨h1, h2⟩ := key _ _ h.choose_spec
    rw [h2, h1]
  exact hval _ hex.choose_spec

theorem posJac_eq {x : Conf ι ν × Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)}
    (hF : Follows x.1 x.2 s l) :
    posJac M (totalTime s l) x = |LinearMap.det (posBlock (tangentMap x.1 x.2 s l))| := by
  have hex : ∃ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows x.1 x.2 s' l' ∧
    totalTime s' l' = totalTime s l := ⟨s, l, hF, rfl⟩
  unfold posJac
  rw [dif_pos hex]
  have key : ∀ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows x.1 x.2 s' l' ∧
      totalTime s' l' = totalTime s l → s' = s ∧ l' = l := fun s' l' h =>
    h.1.stab_unique _ _ _ _ _ _ hF h.2
  have hval : ∀ (s' : ℝ) (h : ∃ l' : List (M.Contact × ℝ), Follows x.1 x.2 s' l' ∧
      totalTime s' l' = totalTime s l),
      |LinearMap.det (posBlock (tangentMap x.1 x.2 s' h.choose))| =
        |LinearMap.det (posBlock (tangentMap x.1 x.2 s l))| := by
    intro s' h
    obtain ⟨h1, h2⟩ := key _ _ h.choose_spec
    rw [h2, h1]
  exact hval _ hex.choose_spec

/-- Near a state with a regular segment up to `t` the coordinates are given by one smooth function. -/
theorem eventually_twoPoint {x : Conf ι ν × Conf ι ν} (hx : M.UStrict x.1) {s : ℝ}
    {l : List (M.Contact × ℝ)} (hF : Follows x.1 x.2 s l) :
    ∀ᶠ y in 𝓝 x, y ∈ M.regularTo (totalTime s l) ∧
      twoPoint M (totalTime s l) y =
        (y.1, (endFun (l.map Prod.fst) (y, totalTime s l)).1 - y.1) := by
  obtain ⟨F, -, -, hev⟩ := follows_persist_strict hF hx
  filter_upwards [hev] with y ⟨hy, s', l', hl, hF', hT, _⟩
  refine ⟨⟨hy, s', l', hF', hT⟩, ?_⟩
  have h1 := twoPoint_eq hF'
  have h2 := endFun_eq l' _ _ _ hF'
  rw [hT] at h1 h2
  rw [h1, ← hl, ← h2]

theorem hasFDerivAt_twoPoint {x : Conf ι ν × Conf ι ν} (hx : M.UStrict x.1) {s : ℝ}
    {l : List (M.Contact × ℝ)} (hF : Follows x.1 x.2 s l) :
    ∃ L : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν),
      HasFDerivAt (twoPoint M (totalTime s l)) L x ∧
        ∀ ξ, L ξ = (ξ.1, (tangentMap x.1 x.2 s l ξ).1 - ξ.1) := by
  obtain ⟨F, hd, _, hev⟩ := follows_persist_strict hF hx
  refine ⟨(ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.fst ℝ _ _).comp
    (LinearMap.toContinuousLinearMap (tangentMap x.1 x.2 s l)) - ContinuousLinearMap.fst ℝ _ _), ?_,
    fun ξ => rfl⟩
  have h1 : HasFDerivAt (fun y : Conf ι ν × Conf ι ν => (y.1, (F y).1 - y.1)) _ x :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp x hd).sub hasFDerivAt_fst)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hev] with y ⟨_, s', l', _, hF', hT, hE⟩
  have h2 := twoPoint_eq hF'
  rw [hT, hE] at h2
  exact h2

/-- The determinant of a block triangular map. -/
theorem det_triangular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : (E × E) →ₗ[ℝ] (E × E)) (L : (E × E) →ₗ[ℝ] (E × E))
    (hL : ∀ ξ, L ξ = (ξ.1, (A ξ).1 - ξ.1)) :
    LinearMap.det L =
      LinearMap.det ((LinearMap.fst ℝ E E).comp (A.comp (LinearMap.inr ℝ E E))) := by
  classical
  set P := (LinearMap.fst ℝ E E).comp (A.comp (LinearMap.inr ℝ E E)) with hP
  set R := (LinearMap.fst ℝ E E).comp (A.comp (LinearMap.inl ℝ E E)) - LinearMap.id with hR
  let b := Module.finBasis ℝ E
  rw [← LinearMap.det_toMatrix (b.prod b), ← LinearMap.det_toMatrix b P]
  have h : LinearMap.toMatrix (b.prod b) (b.prod b) L =
      Matrix.fromBlocks 1 0 (LinearMap.toMatrix b b R) (LinearMap.toMatrix b b P) := by
    ext (i | i) (j | j)
    · simp only [LinearMap.toMatrix_apply, hL, Matrix.fromBlocks_apply₁₁, Module.Basis.prod_repr_inl,
        Module.Basis.prod_apply_inl_fst, Module.Basis.repr_self, Finsupp.single_apply,
        Matrix.one_apply, @eq_comm _ i j]
    · simp [LinearMap.toMatrix_apply, hL]
    · simp [LinearMap.toMatrix_apply, hL, hR]
      rw [Finsupp.single_apply, Matrix.one_apply]
    · simp [LinearMap.toMatrix_apply, hL, hP]
  rw [h, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

/-- The final position is a local diffeomorphism as a function of the initial velocity. -/
theorem posBlock_det_ne {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows q V s l) :
    LinearMap.det (posBlock (tangentMap q V s l)) ≠ 0 := by
  have hker : LinearMap.ker (posBlock (tangentMap q V s l)) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    have h1 : (tangentMap q V s l (0, w)).1 = 0 := hw
    have h2 := tangentMap_monotone l q V s hF (0, w)
    simp only [h1, mInner_zero_left, zero_add] at h2
    by_contra hw0
    have h3 := mul_pos hF.pos (mInner_self_pos (M := M) hw0)
    linarith
  have h1 := (LinearMap.isUnit_iff_ker_eq_bot _).2 hker
  exact ((LinearMap.isUnit_iff_isUnit_det _).1 h1).ne_zero

theorem twoPoint_props {t : ℝ} (ht : 0 < t) :
    IsOpen (M.regularTo t) ∧ ContDiffOn ℝ 2 (twoPoint M t) (M.regularTo t) ∧
      (∀ x ∈ M.regularTo t, 0 < posJac M t x ∧
        |(fderiv ℝ (twoPoint M t) x).det| = posJac M t x) ∧
      ∀ x ∈ M.regularTo t, ∀ q v, M.OrbitOf (Icc 0 t) q v x →
        twoPoint M t x = (x.1, q t - x.1) ∧ ∀ A, M.IsTangent q v t A →
          ∀ ξ, fderiv ℝ (twoPoint M t) x ξ = (ξ.1, (A ξ).1 - ξ.1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx, s, l, hF, rfl⟩
    exact (eventually_twoPoint hx hF).mono fun y hy => hy.1
  · rintro x ⟨hx, s, l, hF, rfl⟩
    refine ContDiffAt.contDiffWithinAt ?_
    have h1 : ContDiffAt ℝ 2 (fun y : Conf ι ν × Conf ι ν =>
        (y.1, (endFun (l.map Prod.fst) (y, totalTime s l)).1 - y.1)) x := by
      have h2 : ContDiffAt ℝ 2 (fun y : Conf ι ν × Conf ι ν =>
          endFun (l.map Prod.fst) (y, totalTime s l)) x :=
        ContDiffAt.comp x (g := endFun (l.map Prod.fst))
          (f := fun y : Conf ι ν × Conf ι ν => (y, totalTime s l))
          (contDiffAt_endFun l _ _ _ hF _) (contDiffAt_id.prodMk contDiffAt_const)
      exact contDiffAt_fst.prodMk (h2.fst.sub contDiffAt_fst)
    exact h1.congr_of_eventuallyEq ((eventually_twoPoint hx hF).mono fun y hy => hy.2)
  · rintro x ⟨hx, s, l, hF, rfl⟩
    obtain ⟨L, hL, hL'⟩ := hasFDerivAt_twoPoint hx hF
    rw [posJac_eq hF, hL.fderiv]
    refine ⟨abs_pos.2 (posBlock_det_ne hF), ?_⟩
    congr 1
    exact det_triangular (tangentMap x.1 x.2 s l) L.toLinearMap hL'
  · rintro x ⟨hx, s, l, hF, rfl⟩ q v ⟨hreg, h0⟩
    subst h0
    constructor
    · rw [twoPoint_eq hF, hF.stab_endState_eq hreg hx]
    · intro A hA ξ
      obtain ⟨L, hL, hL'⟩ := hasFDerivAt_twoPoint hx hF
      have hA' : M.IsTangent q v (totalTime s l) (tangentMap (q 0) (v 0) s l) := ⟨s, l, hF, rfl, rfl⟩
      rw [hL.fderiv, hL', hA.stab_unique hA']

/-! ### Lifts of segments -/

/-- A continuous lift of a segment under a local diffeomorphism is differentiable. -/
theorem lift_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Ψ : E → E} {Ω : Set E} (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 2 Ψ Ω)
    (hdet : ∀ x ∈ Ω, (fderiv ℝ Ψ x).det ≠ 0) {a x : E} {τ : ℝ} {c : ℝ → E}
    (hc : ContinuousOn c (Icc 0 τ)) (hl : ∀ s ∈ Icc 0 τ, c s ∈ Ω ∧ Ψ (c s) = Ψ x + s • a) {s : ℝ}
    (hs : s ∈ Icc 0 τ) :
    ∃ ξ, fderiv ℝ Ψ (c s) ξ = a ∧ HasDerivWithinAt c ξ (Icc 0 τ) s := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 : ContDiffAt ℝ 2 Ψ (c s) := hΨ.contDiffAt (hΩ.mem_nhds (hl s hs).1)
  let e := (fderiv ℝ Ψ (c s)).toContinuousLinearEquivOfDetNeZero (hdet _ (hl s hs).1)
  have he : (e : E →L[ℝ] E) = fderiv ℝ Ψ (c s) :=
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _
  have hf : HasStrictFDerivAt Ψ (e : E →L[ℝ] E) (c s) := by
    rw [he]
    exact h1.hasStrictFDerivAt' (h1.differentiableAt two_ne_zero).hasFDerivAt two_ne_zero
  refine ⟨e.symm a, ?_, ?_⟩
  · rw [← he]
    exact e.apply_symm_apply a
  · have h2 : HasDerivAt (fun r : ℝ => Ψ x + r • a) a s := by
      simpa using ((hasDerivAt_id s).smul_const a).const_add (Ψ x)
    have h3 : HasFDerivAt (hf.localInverse Ψ e (c s)) (e.symm : E →L[ℝ] E) (Ψ x + s • a) := by
      rw [← (hl s hs).2]
      exact hf.to_localInverse.hasFDerivAt
    have h4 : HasDerivAt (fun r : ℝ => hf.localInverse Ψ e (c s) (Ψ x + r • a))
        ((e.symm : E →L[ℝ] E) a) s := HasFDerivAt.comp_hasDerivAt s h3 h2
    refine h4.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ hs
    have h5 := (hc s hs).eventually hf.eventually_left_inverse
    filter_upwards [h5, self_mem_nhdsWithin] with r hr hr'
    rw [← (hl r hr').2]
    exact hr.symm

/-- A tangent vector that fixes the final position has a spatial part that does not grow before. -/
theorem focusing_before {q v : ℝ → Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)}
    (hF : Follows (q 0) (v 0) s l) {p u : Conf ι ν}
    (hfoc : (tangentMap (q 0) (v 0) s l (p, u)).1 = 0) {t : ℝ} (ht : t < totalTime s l)
    {A : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)} (hA : M.IsTangent q v t A) :
    M.massNorm (A (p, u)).1 ≤ M.massNorm p := by
  obtain ⟨s', l', hF', rfl, rfl⟩ := hA
  obtain ⟨r, k, hk, hcomp⟩ := exists_rest l' _ _ _ _ _ hF' hF ht
  rw [hcomp] at hfoc
  have h1 := tangentMap_monotone k _ _ _ hk (tangentMap (q 0) (v 0) s' l' (p, u))
  rw [hfoc, mInner_zero_left] at h1
  have h2 := mul_nonneg hk.pos.le
    (mInner_self_nonneg (M := M) (tangentMap (q 0) (v 0) s' l' (p, u)).2)
  exact Real.sqrt_le_sqrt (norm_fst_le l' _ _ _ hF' p u (by linarith))

/-- The displacement of the positions between two nearby points of a lift. -/
theorem lift_local {t : ℝ} (ht : 0 < t) {p : Conf ι ν} {x₀ : Conf ι ν × Conf ι ν}
    (hx₀ : x₀ ∈ M.regularTo t) {ξ : Conf ι ν × Conf ι ν}
    (hξ : fderiv ℝ (twoPoint M t) x₀ ξ = (p, -p)) {q v : ℝ → Conf ι ν}
    (hq : M.OrbitOf (Icc 0 t) q v x₀) {α : Type*} {𝓕 : Filter α} {h : α → ℝ}
    {x : α → Conf ι ν × Conf ι ν} (hh : ∀ᶠ a in 𝓕, 0 < h a) (hx : Tendsto x 𝓕 (𝓝 x₀)) {σ : ℝ}
    (hσ : |σ| = 1) (hxξ : Tendsto (fun a => (h a)⁻¹ • (x a - x₀)) 𝓕 (𝓝 (σ • ξ))) {c : ℝ}
    (hc : M.massNorm p < c) :
    ∀ᶠ a in 𝓕, ∀ q' v' : ℝ → Conf ι ν, M.OrbitOf (Icc 0 t) q' v' (x a) →
      ∀ u ∈ Icc 0 t, M.massNorm (q' u - q u) ≤ c * h a := by
  obtain ⟨hreg, h0⟩ := hq
  subst h0
  obtain ⟨hs0, s, l, hF, rfl⟩ := hx₀
  obtain ⟨L, hL, hL'⟩ := hasFDerivAt_twoPoint hs0 hF
  rw [hL.fderiv, hL', Prod.mk.injEq] at hξ
  obtain ⟨hξ1, hξ2⟩ := hξ
  have hfoc : (tangentMap (q 0) (v 0) s l (ξ.1, ξ.2)).1 = 0 := by
    have : (tangentMap (q 0) (v 0) s l ξ).1 = 0 := by
      rw [sub_eq_iff_eq_add] at hξ2
      rw [hξ2, hξ1, neg_add_cancel]
    exact this
  obtain ⟨T, hT, hregT, hsT⟩ := rate_extend ht.le hreg
  have hT0 : 0 < T := ht.trans hT
  have hnorm : ∀ y : Conf ι ν, M.massNorm (σ • y) = M.massNorm y := fun y => by
    rw [rate_massNorm_smul, hσ, one_mul]
  have hcore := rate_core (𝓕 := 𝓕) hT hregT hs0 hh hx hxξ hc
    (by rw [Prod.smul_fst, hnorm, hξ1]) (fun t' ht' A hA => by
      rw [map_smul, Prod.smul_fst, hnorm]
      have := focusing_before hF hfoc ht' hA
      rw [hξ1] at this
      rw [← hξ1] at this ⊢
      exact this)
  filter_upwards [hcore, hx.eventually (rate_exists hT0 hregT hs0 hsT)] with a ha ⟨q'', v'', h1, h2⟩
    q' v' hq' u hu
  have h3 := ha q'' v'' h1 h2 u hu
  have h4 : M.IsURegularTrajectoryOn (Icc 0 (totalTime s l)) q'' v'' := fun r hr =>
    h1 r ⟨hr.1, hr.2.trans hT.le⟩
  have h5 := stab_regular_unique ((regularOn_iff _ _ _).1 hq'.1) ((regularOn_iff _ _ _).1 h4)
    (congrArg Prod.fst (hq'.2.trans h2.symm)) (congrArg Prod.snd (hq'.2.trans h2.symm)) u hu
  rw [h5.1]
  exact h3

theorem lift_displacement {t : ℝ} (ht : 0 < t) {p : Conf ι ν} {x y : Conf ι ν × Conf ι ν} {τ : ℝ}
    (hτ : 0 ≤ τ) (h : LiftsTo (twoPoint M t) (M.regularTo t) (p, -p) x y τ)
    {q v q' v' : ℝ → Conf ι ν} (hx : M.OrbitOf (Icc 0 t) q v x)
    (hy : M.OrbitOf (Icc 0 t) q' v' y) :
    ∀ u ∈ Icc 0 t, M.massNorm (q' u - q u) ≤ τ * M.massNorm p := by
  obtain ⟨c, hc, hc0, hcτ, hl⟩ := h
  obtain ⟨hopen, hsmooth, hjac, -⟩ := twoPoint_props (M := M) ht
  have hdet : ∀ x ∈ M.regularTo t, (fderiv ℝ (twoPoint M t) x).det ≠ 0 := fun z hz h0 => by
    have := hjac z hz
    rw [h0, abs_zero] at this
    exact this.1.ne this.2
  -- an orbit for every point of the lift
  have horb : ∀ s : ℝ, ∃ w : (ℝ → Conf ι ν) × (ℝ → Conf ι ν), s ∈ Icc 0 τ →
      M.OrbitOf (Icc 0 t) w.1 w.2 (c s) := by
    intro s
    by_cases hs : s ∈ Icc 0 τ
    · obtain ⟨hz, s', l, hF, rfl⟩ := (hl s hs).1
      obtain ⟨q₁, v₁, h1, h2, h3, -⟩ := exists_trajectory_of_follows hz hF
      exact ⟨(q₁, v₁), fun _ => ⟨h1, Prod.ext h2 h3⟩⟩
    · exact ⟨(0, 0), fun h => absurd h hs⟩
  choose w hw using horb
  have huniq : ∀ {q₁ v₁ q₂ v₂ : ℝ → Conf ι ν} {z : Conf ι ν × Conf ι ν},
      M.OrbitOf (Icc 0 t) q₁ v₁ z → M.OrbitOf (Icc 0 t) q₂ v₂ z → ∀ u ∈ Icc 0 t, q₁ u = q₂ u :=
    fun h1 h2 u hu => (stab_regular_unique ((regularOn_iff _ _ _).1 h1.1)
      ((regularOn_iff _ _ _).1 h2.1) (congrArg Prod.fst (h1.2.trans h2.2.symm))
      (congrArg Prod.snd (h1.2.trans h2.2.symm)) u hu).1
  intro u hu
  have h0τ : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, hτ⟩
  have hττ : τ ∈ Icc 0 τ := ⟨hτ, le_rfl⟩
  have hw0 := hw 0 h0τ
  have hwτ := hw τ hττ
  rw [hc0] at hw0
  rw [hcτ] at hwτ
  -- the local estimates on both sides
  have hloc : ∀ s ∈ Icc 0 τ, ∀ C > M.massNorm p,
      (∀ᶠ r in 𝓝[Ioc s τ] s, M.massNorm ((w r).1 u - (w s).1 u) ≤ C * (r - s)) ∧
      ∀ᶠ r in 𝓝[Ico 0 s] s, M.massNorm ((w r).1 u - (w s).1 u) ≤ C * (s - r) := by
    intro s hs C hC
    obtain ⟨ξ, hξ, hder⟩ := lift_hasDerivWithinAt hopen hsmooth hdet hc hl hs
    have hslope := hasDerivWithinAt_iff_tendsto_slope.1 hder
    have hcs : Tendsto c (𝓝[Icc 0 τ] s) (𝓝 (c s)) := hc s hs
    constructor
    · have hsub : Ioc s τ ⊆ Icc 0 τ \ {s} := fun r hr =>
        ⟨⟨hs.1.trans hr.1.le, hr.2⟩, hr.1.ne'⟩
      have h1 := lift_local ht (hl s hs).1 hξ (hw s hs) (𝓕 := 𝓝[Ioc s τ] s)
        (h := fun r => r - s) (x := c)
        (by filter_upwards [self_mem_nhdsWithin] with r hr using sub_pos.2 hr.1)
        (hcs.mono_left (nhdsWithin_mono _ (hsub.trans sdiff_subset))) (σ := 1) (by simp)
        (by
          rw [one_smul]
          exact hslope.mono_left (nhdsWithin_mono _ hsub)) hC
      filter_upwards [h1, self_mem_nhdsWithin] with r hr hr'
      exact hr _ _ (hw r (hsub hr').1) u hu
    · have hsub : Ico 0 s ⊆ Icc 0 τ \ {s} := fun r hr =>
        ⟨⟨hr.1, hr.2.le.trans hs.2⟩, hr.2.ne⟩
      have h1 := lift_local ht (hl s hs).1 hξ (hw s hs) (𝓕 := 𝓝[Ico 0 s] s)
        (h := fun r => s - r) (x := c)
        (by filter_upwards [self_mem_nhdsWithin] with r hr using sub_pos.2 hr.2)
        (hcs.mono_left (nhdsWithin_mono _ (hsub.trans sdiff_subset))) (σ := -1) (by simp)
        (by
          have h2 := (hslope.mono_left (nhdsWithin_mono _ hsub)).neg
          rw [neg_one_smul]
          refine h2.congr fun r => ?_
          rw [slope_def_module, ← neg_smul, ← inv_neg, neg_sub]) hC
      filter_upwards [h1, self_mem_nhdsWithin] with r hr hr'
      exact hr _ _ (hw r (hsub hr').1) u hu
  -- the displacement as a function on the segment
  set f : ℝ → ℝ := fun s => M.massNorm ((w s).1 u - q u) with hf
  have hlip : ∀ r s, |f r - f s| ≤ M.massNorm ((w r).1 u - (w s).1 u) := by
    have h1 : ∀ r s, f r - f s ≤ M.massNorm ((w r).1 u - (w s).1 u) := fun r s => by
      have := rate_massNorm_add_le (M := M) ((w r).1 u - (w s).1 u) ((w s).1 u - q u)
      rw [sub_add_sub_cancel] at this
      simp only [hf]
      linarith
    intro r s
    rw [abs_le]
    refine ⟨?_, h1 r s⟩
    have h2 := h1 s r
    have h3 : M.massNorm ((w s).1 u - (w r).1 u) = M.massNorm ((w r).1 u - (w s).1 u) := by
      rw [← neg_sub, ← neg_one_smul ℝ, rate_massNorm_smul]
      simp
    rw [h3] at h2
    linarith
  have hfc : ContinuousOn f (Icc 0 τ) := by
    intro s hs
    obtain ⟨h1, h2⟩ := hloc s hs (M.massNorm p + 1) (by linarith)
    have hC : 0 < M.massNorm p + 1 := by linarith [rate_massNorm_nonneg (M := M) p]
    have h3 : ∀ᶠ r in 𝓝[Icc 0 τ] s, |f r - f s| ≤ (M.massNorm p + 1) * |r - s| := by
      have hsplit : Icc 0 τ ⊆ Ico 0 s ∪ ({s} ∪ Ioc s τ) := by
        intro r hr
        rcases lt_trichotomy r s with h | h | h
        · exact Or.inl ⟨hr.1, h⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨h, hr.2⟩)
      refine Filter.Eventually.filter_mono (nhdsWithin_mono _ hsplit) ?_
      rw [nhdsWithin_union, nhdsWithin_union, eventually_sup, eventually_sup]
      refine ⟨?_, ?_, ?_⟩
      · filter_upwards [h2, self_mem_nhdsWithin] with r hr hr'
        rw [abs_of_neg (sub_neg.2 hr'.2), neg_sub]
        exact (hlip r s).trans hr
      · rw [nhdsWithin_singleton]
        simp
      · filter_upwards [h1, self_mem_nhdsWithin] with r hr hr'
        rw [abs_of_pos (sub_pos.2 hr'.1)]
        exact (hlip r s).trans hr
    have h4 : Tendsto (fun r => (M.massNorm p + 1) * |r - s|) (𝓝[Icc 0 τ] s) (𝓝 0) := by
      have : Continuous fun r : ℝ => (M.massNorm p + 1) * |r - s| := by fun_prop
      have h5 := this.tendsto s
      simp only [sub_self, abs_zero, mul_zero] at h5
      exact h5.mono_left nhdsWithin_le_nhds
    rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun r => dist_nonneg) h3 h4
  have hmain : ∀ δ > (0 : ℝ), f τ ≤ (M.massNorm p + δ) * τ := by
    intro δ hδ
    refine image_le_of_liminf_slope_right_lt_deriv_boundary' (f' := fun _ => M.massNorm p) hfc
      (B := fun s => (M.massNorm p + δ) * s) (B' := fun _ => M.massNorm p + δ) ?_ ?_ (by fun_prop)
      ?_ (fun _ _ _ => by linarith) hττ
    · intro s hs r hr
      refine Eventually.frequently ?_
      obtain ⟨r', hr1, hr2⟩ := exists_between hr
      have h1 := (hloc s ⟨hs.1, hs.2.le⟩ r' hr1).1
      rw [nhdsWithin_Ioc_eq_nhdsGT hs.2] at h1
      filter_upwards [h1, self_mem_nhdsWithin] with z hz hz'
      have hzs : 0 < z - s := sub_pos.2 hz'
      rw [slope_def_field, div_lt_iff₀ hzs]
      calc f z - f s ≤ |f z - f s| := le_abs_self _
        _ ≤ r' * (z - s) := (hlip z s).trans hz
        _ < r * (z - s) := by gcongr
    · simp only [hf, mul_zero]
      rw [huniq hw0 hx u hu, sub_self, rate_massNorm_zero]
    · intro s _
      simpa using ((hasDerivAt_id s).const_mul (M.massNorm p + δ)).hasDerivWithinAt
  have hfinal : f τ ≤ τ * M.massNorm p := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have h1 := hmain (δ / (τ + 1)) (by positivity)
    have h2 : δ / (τ + 1) * τ ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    calc f τ ≤ (M.massNorm p + δ / (τ + 1)) * τ := h1
      _ = τ * M.massNorm p + δ / (τ + 1) * τ := by ring
      _ ≤ τ * M.massNorm p + δ := by linarith
  simp only [hf] at hfinal
  rwa [huniq hwτ hy u hu] at hfinal

/-! ### The rate along focusing vectors -/

theorem focusing_rate {φ : Conf ι ν × Conf ι ν → ℝ} {x₀ : Conf ι ν × Conf ι ν}
    (hx : M.UStrict x₀.1) (hφ : ContDiffAt ℝ 1 φ x₀) {z w : Conf ι ν}
    (hd : ∀ ξ, fderiv ℝ φ x₀ ξ = M.massInner z ξ.1 + M.massInner w ξ.2)
    (hQ : M.massInner z w < 0) :
    ∃ ρ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ t ≥ (1 : ℝ), ∀ x ∈ Metric.ball x₀ ρ, x ∈ M.regularTo t →
      ∀ ξ : Conf ι ν × Conf ι ν, fderiv ℝ (twoPoint M t) x ξ = (w, -w) →
        fderiv ℝ φ x ξ ≤ -r ∧ M.massNorm ξ.2 ≤ r⁻¹ := by
  obtain ⟨s₀, hs₀, -, hfree⟩ := rate_free_start (V₀ := x₀.2) hx
  obtain ⟨C, hC, hCn⟩ := stab_norm_sq_le (M := M)
  set δ : ℝ := min s₀ 1 with hδ
  have hδ0 : 0 < δ := by positivity
  set m : ℝ := M.massNorm w with hm
  have hm0 : 0 ≤ m := rate_massNorm_nonneg _
  -- the focusing vectors are bounded
  have hfoc : ∀ t ≥ (1 : ℝ), ∀ x : Conf ι ν × Conf ι ν, (∀ u ∈ Icc 0 s₀, M.UStrict (x.1 + u • x.2)) →
      x ∈ M.regularTo t → ∀ ξ : Conf ι ν × Conf ι ν, fderiv ℝ (twoPoint M t) x ξ = (w, -w) →
        ξ.1 = w ∧ M.massInner w ξ.2 ≤ 0 ∧ M.massNorm ξ.2 ≤ m / δ := by
    rintro t ht x hxf ⟨hx', s, l, hF, rfl⟩ ξ hξ
    obtain ⟨L, hL, hL'⟩ := hasFDerivAt_twoPoint hx' hF
    rw [hL.fderiv, hL', Prod.mk.injEq] at hξ
    obtain ⟨hξ1, hξ2⟩ := hξ
    have h0 : (tangentMap x.1 x.2 s l ξ).1 = 0 := by
      rw [sub_eq_iff_eq_add] at hξ2
      rw [hξ2, hξ1, neg_add_cancel]
    have hδs : δ ≤ s := by
      cases l with
      | nil =>
        rw [stab_totalTime_nil] at ht
        exact (min_le_right _ _).trans ht
      | cons a l =>
        refine (min_le_left _ _).trans ?_
        by_contra hcon
        push Not at hcon
        have h1 := hxf s ⟨hF.1.le, hcon.le⟩
        exact stab_not_strict hF.2.2.1 h1
    have h1 := tangentMap_monotone l x.1 x.2 s hF ξ
    rw [h0, mInner_zero_left, hξ1, ← rate_massNorm_sq ξ.2] at h1
    have hs : 0 < s := hF.pos
    have hn := rate_massNorm_nonneg (M := M) ξ.2
    have h2 : 0 ≤ s * M.massNorm ξ.2 ^ 2 := by positivity
    refine ⟨hξ1, by linarith, ?_⟩
    have h3 : -M.massInner w ξ.2 ≤ m * M.massNorm ξ.2 := by
      have h4 := rate_mInner_le (M := M) ((-1 : ℝ) • w) ξ.2
      rw [mInner_smul_left, rate_massNorm_smul] at h4
      simp only [abs_neg, abs_one, one_mul, neg_mul] at h4
      exact h4
    rcases hn.eq_or_lt with h | h
    · rw [← h]
      positivity
    · rw [le_div_iff₀ hδ0]
      have h5 : s * M.massNorm ξ.2 * M.massNorm ξ.2 ≤ m * M.massNorm ξ.2 := by nlinarith
      have h6 := le_of_mul_le_mul_right h5 h
      nlinarith
  -- a bound for the sup norm of these vectors
  set K : ℝ := √C * (m + m / δ) with hK
  have hK0 : 0 ≤ K := by positivity
  have hnorm : ∀ y : Conf ι ν, ‖y‖ ≤ √C * M.massNorm y := fun y => by
    have h1 := hCn y
    rw [← rate_massNorm_sq] at h1
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (norm_nonneg y), Real.sqrt_mul hC.le,
      Real.sqrt_sq (rate_massNorm_nonneg y)] at h2
  set g : ℝ := -M.massInner z w with hg
  have hg0 : 0 < g := by linarith
  have hcont : ContinuousAt (fderiv ℝ φ) x₀ := hφ.continuousAt_fderiv one_ne_zero
  have hclose : ∀ᶠ x in 𝓝 x₀, ‖fderiv ℝ φ x - fderiv ℝ φ x₀‖ ≤ g / (2 * (K + 1)) := by
    have h1 : 0 < g / (2 * (K + 1)) := by positivity
    filter_upwards [Metric.tendsto_nhds.1 hcont _ h1] with x hx'
    rw [← dist_eq_norm]
    exact hx'.le
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hclose.and hfree)
  refine ⟨ρ, hρ, min (g / 2) (δ / (m + 1)), by positivity, fun t ht x hxρ hxt ξ hξ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hfoc t ht x (hball x hxρ).2 hxt ξ hξ
  constructor
  · refine le_trans ?_ (neg_le_neg (min_le_left _ _))
    have h4 : ‖ξ‖ ≤ K := by
      rw [Prod.norm_def, max_le_iff]
      have hmδ : 0 ≤ m / δ := by positivity
      constructor
      · rw [h1]
        refine (hnorm w).trans ?_
        rw [hK]
        gcongr
        linarith
      · refine (hnorm ξ.2).trans ?_
        rw [hK]
        gcongr
        linarith
    have h5 : fderiv ℝ φ x ξ = fderiv ℝ φ x₀ ξ + (fderiv ℝ φ x - fderiv ℝ φ x₀) ξ := by
      have h6 : (fderiv ℝ φ x - fderiv ℝ φ x₀) ξ = fderiv ℝ φ x ξ - fderiv ℝ φ x₀ ξ := rfl
      rw [h6]
      ring
    have h6 : (fderiv ℝ φ x - fderiv ℝ φ x₀) ξ ≤ g / 2 := by
      calc (fderiv ℝ φ x - fderiv ℝ φ x₀) ξ ≤ ‖(fderiv ℝ φ x - fderiv ℝ φ x₀) ξ‖ := le_abs_self _
        _ ≤ ‖fderiv ℝ φ x - fderiv ℝ φ x₀‖ * ‖ξ‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ g / (2 * (K + 1)) * (K + 1) := by
            refine mul_le_mul (hball x hxρ).1 (by linarith) (norm_nonneg _) (by positivity)
        _ = g / 2 := by field_simp
    rw [h5, hd, h1]
    linarith
  · refine h3.trans ?_
    rw [← one_div, le_div_iff₀ (by positivity)]
    calc m / δ * min (g / 2) (δ / (m + 1)) ≤ m / δ * (δ / (m + 1)) := by
          gcongr
          exact min_le_right _ _
      _ = m / (m + 1) := by field_simp
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith

end Twop

alias twoPoint_props := Twop.twoPoint_props
alias lift_displacement := Twop.lift_displacement
alias focusing_rate := Twop.focusing_rate

end Model

end HardBallsBox
