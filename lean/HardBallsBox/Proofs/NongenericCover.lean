-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.FinalBase
public import HardBallsBox.Proofs.SingularSlim
public import HardBallsBox.Proofs.WallConormal
public import HardBallsBox.Proofs.LocalCodim
public import HardBallsBox.Proofs.Locus
public import HardBallsBox.Proofs.AnalyticZeroCover

/-!
# The states with two non-rich tails on which the rank of a word is not generic

The states that follow a given word and have a neutral space of larger dimension than the states
nearby are the zeros of an analytic function that vanishes on no open set. Its zero set lies in
countably many regular hypersurfaces, whose conormals `(z, w)` have both entries in `𝒵`. The closed
part of such a hypersurface that consists of states of this kind with poor tails in both directions
contains no relatively open piece. Otherwise the form `⟨z, w⟩` would not be negative at any end of a
word from such a piece, forward or backward, because every hypersurface with a negative form contains
states whose orbits use later on other symbols. The form does not increase along the flow, so it would
vanish at both ends of the word. Then `z = 0` and `w` is neutral for the word, and moving the velocity
in the direction `w` does not change the neutral dimension. So the direction `(0, w)` would be tangent
to the hypersurface, and `⟨w, w⟩ = 0`. The covers are carried along the flow from the time at which the
word starts to the time zero.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology Module
open scoped BigOperators ENNReal NNReal ContDiff

namespace Model

namespace Ngcv

open Sg19

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### States without common translations -/

/-- The word and its neutral dimension depend only on relative positions and velocities. -/
theorem ngcv_followsWord_congr {n : ℕ} {cs : Fin n → M.Contact} {q q' V V' : Conf ι ν}
    (hq : Rfam.SameRel M q q') (hV : Rfam.SameRel M V V') (h : FollowsWord cs (q, V)) :
    FollowsWord cs (q', V') ∧ neutralDim cs (q', V') = neutralDim cs (q, V) := by
  obtain ⟨h0, s, l, hF, hl⟩ := h
  obtain ⟨h1, h2⟩ := Rfam.follows_congr l q V q' V' s hq hV hF
  have h3 : FollowsWord cs (q', V') := ⟨hq.ustrict h0, s, l, h1, hl⟩
  refine ⟨h3, ?_⟩
  rw [Rfam.neutralDim_eq h3 h1 hl, Rfam.neutralDim_eq ⟨h0, s, l, hF, hl⟩ hF hl]
  simp only
  rw [h2, Rfam.neutral_congr _ V V' hV]

variable (M) in
/-- The states whose position and velocity both belong to `𝒵`. -/
abbrev NgcvRed : Type _ := M.velSpace × M.velSpace

variable (M) in
/-- The removal of the common translation as a continuous linear map. -/
@[expose] noncomputable def ngcvInt [Nonempty ι] : Conf ι ν →L[ℝ] M.velSpace :=
  (ContinuousLinearMap.snd ℝ (Conf ι ν) M.velSpace).comp
    ((LinearMap.toContinuousLinearMap (Avoi.restLin M)).comp
      (ContinuousLinearMap.inr ℝ (Conf ι ν) (Conf ι ν)))

theorem ngcvInt_apply [Nonempty ι] (V : Conf ι ν) :
    (ngcvInt M V : Conf ι ν) = M.internalFun V := rfl

theorem ngcvInt_of_mem [Nonempty ι] (V : M.velSpace) : ngcvInt M V.1 = V := by
  refine Subtype.ext ?_
  rw [ngcvInt_apply]
  funext i
  ext s
  rw [Bneu.bneu_internal_apply]
  by_cases hs : s ∈ M.box
  · rw [ite_eq_left hs, sub_zero]
  · rw [ite_eq_right hs, V.2 s hs, zero_div, sub_zero]

variable (M) in
/-- The state without the common translation and without the common drift. -/
@[expose] noncomputable def ngcvProj [Nonempty ι] : (Conf ι ν × Conf ι ν) →L[ℝ] NgcvRed M :=
  (ngcvInt M).prodMap (ngcvInt M)

variable (M) in
/-- The inclusion of these states. -/
@[expose] noncomputable def ngcvIncl : NgcvRed M →L[ℝ] (Conf ι ν × Conf ι ν) :=
  M.velSpace.subtypeL.prodMap M.velSpace.subtypeL

theorem ngcvProj_incl [Nonempty ι] (e : NgcvRed M) : ngcvProj M (ngcvIncl M e) = e :=
  Prod.ext (ngcvInt_of_mem e.1) (ngcvInt_of_mem e.2)

theorem ngcv_sameRel [Nonempty ι] (V : Conf ι ν) :
    Rfam.SameRel M V (ngcvInt M V : Conf ι ν) := fun e =>
  (Bneu.bneu_internal_sameRel M V e).symm

theorem ngcv_followsWord_proj [Nonempty ι] {n : ℕ} {cs : Fin n → M.Contact}
    {x : Conf ι ν × Conf ι ν} :
    FollowsWord cs (ngcvIncl M (ngcvProj M x)) ↔ FollowsWord cs x :=
  ⟨fun h => (ngcv_followsWord_congr (q := (ngcvInt M x.1 : Conf ι ν))
      (V := (ngcvInt M x.2 : Conf ι ν)) (q' := x.1) (V' := x.2)
      (fun e => (ngcv_sameRel x.1 e).symm) (fun e => (ngcv_sameRel x.2 e).symm) h).1,
    fun h => (ngcv_followsWord_congr (ngcv_sameRel x.1) (ngcv_sameRel x.2) h).1⟩

theorem ngcv_neutralDim_proj [Nonempty ι] {n : ℕ} {cs : Fin n → M.Contact}
    {x : Conf ι ν × Conf ι ν} (h : FollowsWord cs x) :
    neutralDim cs (ngcvIncl M (ngcvProj M x)) = neutralDim cs x :=
  (ngcv_followsWord_congr (q := x.1) (V := x.2) (ngcv_sameRel x.1) (ngcv_sameRel x.2) h).2

/-- Every linear form on the states without common translations is represented by two vectors of `𝒵`. -/
theorem ngcv_conormal [Nonempty ι] (L : NgcvRed M →L[ℝ] ℝ) : ∃ z ∈ M.velSpace, ∃ w ∈ M.velSpace,
    ∀ ξ : Conf ι ν × Conf ι ν, L (ngcvProj M ξ) = M.massInner z ξ.1 + M.massInner w ξ.2 := by
  have hsym : ∀ z p : Conf ι ν, M.massInner (M.internalFun z) p =
      M.massInner z (M.internalFun p) := by
    intro z p
    have h1 := slim_mInner_internal (Bneu.bneu_internal_mem M z) p
    have h2 := slim_mInner_internal (Bneu.bneu_internal_mem M p) z
    rw [← h1, mInner_comm z, ← h2, mInner_comm]
  obtain ⟨z, hz⟩ := wall_riesz (M := M)
    ((L.comp (ngcvProj M)).toLinearMap.comp (LinearMap.inl ℝ (Conf ι ν) (Conf ι ν)))
  obtain ⟨w, hw⟩ := wall_riesz (M := M)
    ((L.comp (ngcvProj M)).toLinearMap.comp (LinearMap.inr ℝ (Conf ι ν) (Conf ι ν)))
  have hz' : ∀ p : Conf ι ν, L (ngcvProj M (p, 0)) = M.massInner z p := hz
  have hw' : ∀ p : Conf ι ν, L (ngcvProj M (0, p)) = M.massInner w p := hw
  have hproj : ∀ ξ : Conf ι ν × Conf ι ν, ngcvProj M ξ =
      ngcvProj M (M.internalFun ξ.1, 0) + ngcvProj M (0, M.internalFun ξ.2) := by
    intro ξ
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    exact Prod.ext (ngcvInt_of_mem (ngcvInt M ξ.1)).symm (ngcvInt_of_mem (ngcvInt M ξ.2)).symm
  refine ⟨M.internalFun z, Bneu.bneu_internal_mem M z, M.internalFun w, Bneu.bneu_internal_mem M w,
    fun ξ => ?_⟩
  rw [hproj, map_add, hz', hw', hsym, hsym]

/-! ### The rank test of a word -/

/-- Near a state that follows a word, one analytic function on the states without common translations
tests whether the neutral dimension is larger than its smallest value, and it vanishes on no open
set. -/
theorem ngcv_test [Nonempty ι] {n : ℕ} (cs : Fin n → M.Contact) {e₀ : NgcvRed M}
    (h : FollowsWord cs (ngcvIncl M e₀)) :
    ∃ r > (0 : ℝ), ∃ (d : ℕ) (g : NgcvRed M → ℝ), AnalyticOnNhd ℝ g (Metric.ball e₀ r) ∧
      ∀ e ∈ Metric.ball e₀ r, FollowsWord cs (ngcvIncl M e) ∧ d ≤ neutralDim cs (ngcvIncl M e) ∧
        (g e = 0 ↔ d < neutralDim cs (ngcvIncl M e)) ∧ ∃ᶠ e' in 𝓝 e, g e' ≠ 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    ((isOpen_followsWord cs).preimage (ngcvIncl M).continuous) e₀ h
  set U : Set (NgcvRed M) := Metric.ball e₀ r with hU
  have hU' : ∀ e ∈ U, FollowsWord cs (ngcvIncl M e) := fun e he => hball he
  have he₀U : e₀ ∈ U := Metric.mem_ball_self hr
  obtain ⟨y₀, hy₀, hmin⟩ : ∃ y₀ ∈ U, ∀ y ∈ U,
      neutralDim cs (ngcvIncl M y₀) ≤ neutralDim cs (ngcvIncl M y) := by
    have hne : ((fun e => neutralDim cs (ngcvIncl M e)) '' U).Nonempty := ⟨_, e₀, he₀U, rfl⟩
    obtain ⟨y₀, hy₀, h1⟩ := Nat.sInf_mem hne
    refine ⟨y₀, hy₀, fun y hy => ?_⟩
    simp only at h1
    rw [h1]
    exact Nat.sInf_le ⟨y, hy, rfl⟩
  obtain ⟨A, hA, hker⟩ := exists_analytic_neutral (M := M) (fun i => (cs i).e) n
  have hdim : ∀ e ∈ U, finrank ℝ (LinearMap.ker (A (pmap cs (ngcvIncl M e))).toLinearMap) =
      neutralDim cs (ngcvIncl M e) := by
    intro e he
    rw [hker _ (pmap_props cs (hU' e he)).2.1]; rfl
  obtain ⟨g, hg, hg'⟩ := exists_analytic_rank_test (E := NgcvRed M) (U := U)
    (A := fun e => A (pmap cs (ngcvIncl M e))) (d := neutralDim cs (ngcvIncl M y₀)) (by
      intro e he
      obtain ⟨h1, h2, -⟩ := pmap_props cs (hU' e he)
      have h3 : AnalyticAt ℝ (fun e => pmap cs (ngcvIncl M e)) e :=
        AnalyticAt.comp (g := pmap cs) h1 ((ngcvIncl M).analyticAt e)
      exact AnalyticAt.comp (g := A) (f := fun e => pmap cs (ngcvIncl M e))
        (hA _ fun i hi => (h2 i hi).1) h3) (by
      intro e he
      rw [hdim e he]
      exact hmin e he)
  have hg0 : ∀ e ∈ U, (g e = 0 ↔ neutralDim cs (ngcvIncl M y₀) < neutralDim cs (ngcvIncl M e)) :=
    fun e he => by rw [hg' e he, hdim e he]
  refine ⟨r, hr, _, g, hg, fun e he => ⟨hU' e he, hmin e he, hg0 e he, fun hcon => ?_⟩⟩
  have h1 : g =ᶠ[𝓝 e] 0 := hcon.mono fun y hy => not_not.1 hy
  have h2 := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball e₀ r).isPreconnected he h1 hy₀
  exact lt_irrefl _ ((hg0 y₀ hy₀).1 h2)

/-! ### Hypersurfaces whose conormals have entries in `𝒵` -/

variable (M) in
/-- An analytic function on an open set of interior states whose derivatives are represented by two
vectors of `𝒵`. -/
structure NgcvHyp (W : Set (Conf ι ν × Conf ι ν)) (φ : Conf ι ν × Conf ι ν → ℝ) : Prop where
  isOpen : IsOpen W
  strict : ∀ x ∈ W, M.UStrict x.1
  analytic : AnalyticOnNhd ℝ φ W
  conormal : ∀ x ∈ W, ∃ z ∈ M.velSpace, ∃ w ∈ M.velSpace, ∀ ξ : Conf ι ν × Conf ι ν,
    fderiv ℝ φ x ξ = M.massInner z ξ.1 + M.massInner w ξ.2

variable (M) in
/-- The quadratic form of a linear form on the states. -/
@[expose] noncomputable def ngcvQ (L : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ) : ℝ :=
  ∑ i, ∑ s, (M.mass i)⁻¹ * (L (Pi.single i (EuclideanSpace.single s (1 : ℝ)), 0) *
    L (0, Pi.single i (EuclideanSpace.single s (1 : ℝ))))

theorem ngcv_mInner_single (z : Conf ι ν) (i : ι) (s : Fin ν) :
    M.massInner z (Pi.single i (EuclideanSpace.single s (1 : ℝ))) = M.mass i * z i s := by
  unfold massInner
  rw [Finset.sum_eq_single i]
  · have h := EuclideanSpace.inner_single_right s (1 : ℝ) (z i)
    rw [Pi.single_eq_same, h]
    simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem ngcvQ_eq {L : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ} {z w : Conf ι ν}
    (h : ∀ ξ : Conf ι ν × Conf ι ν, L ξ = M.massInner z ξ.1 + M.massInner w ξ.2) :
    ngcvQ M L = M.massInner z w := by
  unfold ngcvQ
  rw [massInner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [h, h]
  simp only [mInner_zero_right, add_zero, zero_add, ngcv_mInner_single]
  have := (M.mass_pos i).ne'
  simp only [RCLike.inner_apply, conj_trivial]
  field_simp

theorem continuous_ngcvQ : Continuous (ngcvQ M) := by
  unfold ngcvQ
  fun_prop

/-- Near a state with a negative form the function defines a hypersurface with negative forms. -/
theorem NgcvHyp.slimHyp {W : Set (Conf ι ν × Conf ι ν)} {φ : Conf ι ν × Conf ι ν → ℝ}
    (h : NgcvHyp M W φ) {x₁ : Conf ι ν × Conf ι ν} (hx : x₁ ∈ W)
    (hneg : ngcvQ M (fderiv ℝ φ x₁) < 0) : ∃ W' ⊆ W, x₁ ∈ W' ∧ SlimHyp M W' φ := by
  have hc : ContinuousOn (fun x => ngcvQ M (fderiv ℝ φ x)) W :=
    continuous_ngcvQ.comp_continuousOn h.analytic.fderiv.continuousOn
  refine ⟨W ∩ (fun x => ngcvQ M (fderiv ℝ φ x)) ⁻¹' Iio 0, inter_subset_left, ⟨hx, hneg⟩,
    hc.isOpen_inter_preimage h.isOpen isOpen_Iio, fun x hx => h.strict x hx.1,
    h.analytic.mono inter_subset_left, fun x hx _ => ?_⟩
  obtain ⟨z, hz, w, hw, hzw⟩ := h.conormal x hx.1
  have h1 : ngcvQ M (fderiv ℝ φ x) < 0 := hx.2
  rw [ngcvQ_eq hzw] at h1
  exact ⟨z, hz, w, hw, h1, hzw⟩

/-- A hypersurface that contains no state with other symbols after a given time has no negative
forms. -/
theorem ngcv_form_nonneg {P : Set M.Symbol} (hP : SlimEscapes M P) {a : ℝ}
    {W : Set (Conf ι ν × Conf ι ν)} {φ : Conf ι ν × Conf ι ν → ℝ} (h : NgcvHyp M W φ)
    {x₁ : Conf ι ν × Conf ι ν} (hx₁ : x₁ ∈ W) (h0 : φ x₁ = 0)
    (hno : ∀ x ∈ W, φ x = 0 → x ∉ SlimLate M P a) : 0 ≤ ngcvQ M (fderiv ℝ φ x₁) := by
  by_contra! hneg
  obtain ⟨W', hsub, hx', hS⟩ := h.slimHyp hx₁ hneg
  obtain ⟨x, hx, hx0, hl⟩ := hP W' φ hS ⟨x₁, hx', h0⟩ a
  exact hno x (hsub hx) hx0 hl

/-- Such a function is carried along the flow for a fixed time, near the state that is reached. -/
theorem NgcvHyp.transport [Nonempty ι] {W : Set (Conf ι ν × Conf ι ν)}
    {φ : Conf ι ν × Conf ι ν → ℝ} (h : NgcvHyp M W φ) {x₁ : Conf ι ν × Conf ι ν} (hx₁W : x₁ ∈ W)
    {s₁ : ℝ} {l₁ : List (M.Contact × ℝ)} (hF₁ : Follows x₁.1 x₁.2 s₁ l₁) :
    ∃ (W' : Set (Conf ι ν × Conf ι ν)) (φ' : Conf ι ν × Conf ι ν → ℝ), NgcvHyp M W' φ' ∧
      endState x₁.1 x₁.2 s₁ l₁ ∈ W' ∧
      (∀ y ∈ W', ∃ x ∈ W, φ x = φ' y ∧ SlimLeads M (totalTime s₁ l₁) x y) ∧
      ∀ ξ, fderiv ℝ φ' (endState x₁.1 x₁.2 s₁ l₁) (tangentMap x₁.1 x₁.2 s₁ l₁ ξ) =
        fderiv ℝ φ x₁ ξ := by
  have hx₁s := h.strict x₁ hx₁W
  set E : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν :=
    fun y => Twop.endFun (l₁.map Prod.fst) (y, totalTime s₁ l₁) with hEdef
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hEs : ContDiffAt ℝ ω E x₁ :=
    ContDiffAt.comp x₁ (g := Twop.endFun (l₁.map Prod.fst))
      (f := fun y : Conf ι ν × Conf ι ν => (y, totalTime s₁ l₁))
      (Wmea.analytic_endFun l₁ _ _ _ hF₁ _) (contDiffAt_id.prodMk contDiffAt_const)
  have hev := Wmea.eventually_end hx₁s hF₁
  -- the derivative is invertible
  obtain ⟨-, s₂, l₂, hF₂, hT₂, hE₁, hD₁⟩ := hev.self_of_nhds
  obtain ⟨rfl, rfl⟩ := hF₂.stab_unique _ _ _ _ _ _ hF₁ hT₂
  let e' : (Conf ι ν × Conf ι ν) ≃L[ℝ] (Conf ι ν × Conf ι ν) :=
    (LinearEquiv.ofInjectiveEndo _ (tangentMap_injective hF₁)).toContinuousLinearEquiv
  have he' : (e' : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν)) =
      LinearMap.toContinuousLinearMap (tangentMap x₁.1 x₁.2 s₂ l₂) :=
    ContinuousLinearMap.ext fun y => rfl
  have hGd : HasFDerivAt E (e' : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν)) x₁ := by
    rw [he']
    exact hD₁
  let e := hEs.toOpenPartialHomeomorph E hGd hω
  have hx₁e : x₁ ∈ e.source := hEs.mem_toOpenPartialHomeomorph_source hGd hω
  have hsymm : ContDiffAt ℝ ω e.symm (E x₁) := hEs.to_localInverse hGd hω
  rw [hE₁]
  change ∃ W' φ', NgcvHyp M W' φ' ∧ E x₁ ∈ W' ∧ _ ∧ ∀ ξ, fderiv ℝ φ' (E x₁) _ = _
  set x₀ := E x₁ with hx₀
  have hex₀ : e.symm x₀ = x₁ := e.left_inv hx₁e
  have hxt : x₀ ∈ e.target := e.map_source hx₁e
  -- a neighbourhood of the new state
  set Good : Set (Conf ι ν × Conf ι ν) := {y | M.UStrict y.1 ∧ ∃ (s' : ℝ)
    (l' : List (M.Contact × ℝ)), Follows y.1 y.2 s' l' ∧ totalTime s' l' = totalTime s₂ l₂ ∧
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
  have hlead : ∀ y ∈ W', SlimLeads M (totalTime s₂ l₂) (e.symm y) y := by
    intro y hy
    obtain ⟨hyt, -, ⟨-, s', l', hF', hT', hE', -⟩, -⟩ := hW'sub hy
    have h2 : E (e.symm y) = y := e.right_inv hyt
    exact ⟨s', l', hF', hT', hE'.trans h2⟩
  have han : ∀ y ∈ W', AnalyticAt ℝ (fun y => φ (e.symm y)) y := fun y hy =>
    AnalyticAt.comp (g := φ) (f := e.symm) (h.analytic _ (hW'sub hy).2.1) (hW'sub hy).2.2.2
  refine ⟨W', fun y => φ (e.symm y), ⟨hW', fun y hy => (hlead y hy).strict_end, han,
    fun y hy => ?_⟩, hx₀W', fun y hy => ⟨e.symm y, (hW'sub hy).2.1, rfl, hlead y hy⟩, fun ξ => ?_⟩
  · obtain ⟨hyt, hyW, ⟨-, s', l', hF', hT', -, hD'⟩, hys⟩ := hW'sub hy
    obtain ⟨z, hz, w, hw, hzd⟩ := h.conormal _ hyW
    obtain ⟨z', hz', w', hw', h1, -⟩ := slim_conormal l' _ _ _ hF' z hz w hw
    refine ⟨z', hz', w', hw', fun ξ => ?_⟩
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
  · have h1 : HasFDerivAt (fun x => φ (e.symm (E x))) _ x₁ :=
      HasFDerivAt.comp (g := fun y => φ (e.symm y)) x₁
        (han x₀ hx₀W').differentiableAt.hasFDerivAt hD₁
    have h2 : (fun x => φ (e.symm (E x))) =ᶠ[𝓝 x₁] φ := by
      filter_upwards [e.open_source.mem_nhds hx₁e] with x hx
      exact congrArg φ (e.left_inv hx)
    have h3 := h1.unique
      ((h.analytic _ hx₁W).differentiableAt.hasFDerivAt.congr_of_eventuallyEq h2)
    exact congrArg (fun L : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ => L ξ) h3

/-- A state with a hit of another symbol late after a segment has such a hit late. -/
theorem ngcv_late_of_leads {P : Set M.Symbol} {a T : ℝ} (hT : 0 ≤ T) {x y : Conf ι ν × Conf ι ν}
    (hx : M.UStrict x.1) (h : SlimLeads M T x y) (hy : y ∈ SlimLate M P a) :
    x ∈ SlimLate M P a := by
  obtain ⟨s, l, hF, rfl, rfl⟩ := h
  obtain ⟨-, T', hT', y', ⟨s', l', hF', rfl, rfl⟩, s'', l'', h2⟩ := hy
  obtain ⟨r, k, k1, k2, -, k4, -⟩ := Rfam.follows_append l _ _ _ s' l' hF hF'
  exact ⟨hx, totalTime s l + totalTime s' l', by linarith, _, ⟨r, k, k1, k2, k4⟩, s'', l'', h2⟩

variable (M) in
/-- Time reversal as a continuous linear map. -/
@[expose] noncomputable def ngcvRev : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν) :=
  (ContinuousLinearMap.fst ℝ _ _).prod (-(ContinuousLinearMap.snd ℝ _ _))

theorem ngcvRev_apply (x : Conf ι ν × Conf ι ν) : ngcvRev (ι := ι) (ν := ν) x = (x.1, -x.2) := rfl

theorem NgcvHyp.reverse {W : Set (Conf ι ν × Conf ι ν)} {φ : Conf ι ν × Conf ι ν → ℝ}
    (h : NgcvHyp M W φ) :
    NgcvHyp M ((ngcvRev (ι := ι) (ν := ν)) ⁻¹' W) (fun x => φ (ngcvRev (ι := ι) (ν := ν) x)) ∧
      ∀ x, ngcvRev (ι := ι) (ν := ν) x ∈ W →
        ngcvQ M (fderiv ℝ (fun x => φ (ngcvRev (ι := ι) (ν := ν) x)) x) =
          -ngcvQ M (fderiv ℝ φ (ngcvRev (ι := ι) (ν := ν) x)) := by
  have hd : ∀ x, ngcvRev (ι := ι) (ν := ν) x ∈ W → ∀ z w : Conf ι ν,
      (∀ ξ : Conf ι ν × Conf ι ν, fderiv ℝ φ (ngcvRev (ι := ι) (ν := ν) x) ξ =
        M.massInner z ξ.1 + M.massInner w ξ.2) →
      ∀ ξ : Conf ι ν × Conf ι ν, fderiv ℝ (fun x => φ (ngcvRev (ι := ι) (ν := ν) x)) x ξ =
        M.massInner z ξ.1 + M.massInner (-w) ξ.2 := by
    intro x hx z w hzw ξ
    have h1 : HasFDerivAt (fun x => φ (ngcvRev (ι := ι) (ν := ν) x)) _ x :=
      (h.analytic _ hx).differentiableAt.hasFDerivAt.comp x
        (ngcvRev (ι := ι) (ν := ν)).hasFDerivAt
    rw [h1.fderiv]
    change fderiv ℝ φ (ngcvRev (ι := ι) (ν := ν) x) (ngcvRev (ι := ι) (ν := ν) ξ) = _
    rw [hzw, ngcvRev_apply]
    simp only [stab_neg_right, stab_neg_left]
  refine ⟨⟨h.isOpen.preimage (ngcvRev (ι := ι) (ν := ν)).continuous, fun x hx =>
      h.strict (ngcvRev (ι := ι) (ν := ν) x) hx,
    fun x hx => AnalyticAt.comp (g := φ) (f := ngcvRev (ι := ι) (ν := ν)) (h.analytic _ hx)
      ((ngcvRev (ι := ι) (ν := ν)).analyticAt x), fun x hx => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨z, hz, w, hw, hzw⟩ := h.conormal _ hx
    exact ⟨z, hz, -w, M.velSpace.neg_mem hw, hd x hx z w hzw⟩
  · obtain ⟨z, hz, w, hw, hzw⟩ := h.conormal _ hx
    rw [ngcvQ_eq (hd x hx z w hzw), ngcvQ_eq hzw, stab_neg_right]

/-! ### No open piece of a rank locus has two poor tails -/

/-- A hypersurface of states on which the neutral dimension of a word is larger than nearby contains a
state from which a word leads late, forward or backward, to a hit with another symbol. -/
theorem ngcv_core [Nonempty ι] {P P' : Set M.Symbol} (hP : SlimEscapes M P)
    (hP' : SlimEscapes M P') {a a' : ℝ} {W : Set (Conf ι ν × Conf ι ν)}
    {φ g : Conf ι ν × Conf ι ν → ℝ} (h : NgcvHyp M W φ) {n : ℕ} {cs : Fin n → M.Contact} {d : ℕ}
    (hg : AnalyticOnNhd ℝ g W) (hW : ∀ x ∈ W, FollowsWord cs x)
    (hgd : ∀ x ∈ W, (g x = 0 ↔ d < neutralDim cs x)) {x₀ : Conf ι ν × Conf ι ν} (hx₀ : x₀ ∈ W)
    (h0 : φ x₀ = 0) (hd : fderiv ℝ φ x₀ ≠ 0) (hne : ∃ᶠ x in 𝓝 x₀, g x ≠ 0)
    (hz : ∀ x ∈ W, φ x = 0 → g x = 0 ∧ x ∉ SlimLate M P a ∧
      ((x.1, -x.2) : Conf ι ν × Conf ι ν) ∉ SlimLate M P' a') : False := by
  have hev : ∀ᶠ x in 𝓝 x₀, x ∈ W ∧ fderiv ℝ φ x ≠ 0 :=
    (show ∀ᶠ x in 𝓝 x₀, x ∈ W from h.isOpen.mem_nhds hx₀).and
      ((h.analytic.fderiv x₀ hx₀).continuousAt.eventually_ne hd)
  obtain ⟨x₁, ⟨h1, hex⟩, hx₁, hd₁⟩ := ((exists_exact_locus h.isOpen h.analytic hg hx₀ h0 hd
    (fun x hx hx0 => (hz x hx hx0).1) hne).and_eventually hev).exists
  obtain ⟨z, hzZ, w, hwZ, hzw⟩ := h.conormal x₁ hx₁
  obtain ⟨hs, s, l, hF, hl⟩ := id (hW x₁ hx₁)
  have hrr : ngcvRev (ι := ι) (ν := ν) (x₁.1, -x₁.2) = x₁ := by
    rw [ngcvRev_apply, neg_neg]
  -- the form is not positive, by time reversal
  have hb : M.massInner z w ≤ 0 := by
    obtain ⟨hr, hrQ⟩ := h.reverse
    have h2 := ngcv_form_nonneg hP' (a := a') hr (x₁ := (x₁.1, -x₁.2))
      (by rw [mem_preimage, hrr]; exact hx₁) (by simp only [hrr]; exact h1) (fun x hx hx0 hl' => by
        have h3 := (hz _ hx hx0).2.2
        rw [ngcvRev_apply] at h3
        simp only [neg_neg] at h3
        exact h3 hl')
    rw [hrQ _ (by rw [hrr]; exact hx₁), hrr, ngcvQ_eq hzw] at h2
    linarith
  -- the form at the end of the word is not negative
  obtain ⟨W', φ', h', hy, hback, htan⟩ := h.transport hx₁ hF
  obtain ⟨z', hz', w', hw', hzw'⟩ := h'.conormal _ hy
  have hf : 0 ≤ M.massInner z' w' := by
    rw [← ngcvQ_eq hzw']
    refine ngcv_form_nonneg hP (a := a) h' hy ?_ ?_
    · obtain ⟨x, hx, h2, h3⟩ := hback _ hy
      rw [← h2, h3.unique (h.strict x hx) (h.strict x₁ hx₁) ⟨s, l, hF, rfl, rfl⟩, h1]
    · intro y hy' hy0 hl'
      obtain ⟨x, hx, h2, h3⟩ := hback y hy'
      exact (hz x hx (h2.trans hy0)).2.1
        (ngcv_late_of_leads hF.totalTime_pos.le (h.strict x hx) h3 hl')
  have hpair : ∀ ξ : Conf ι ν × Conf ι ν, ξ.1 ∈ M.velSpace → ξ.2 ∈ M.velSpace →
      M.pair (z', w') (tangentMap x₁.1 x₁.2 s l ξ) = M.pair (z, w) ξ := fun ξ _ _ => by
    change M.massInner z' _ + M.massInner w' _ = M.massInner z _ + M.massInner w _
    rw [← hzw', ← hzw, htan]
  have hanti : M.massInner z' w' + s * M.massInner z z ≤ M.massInner z w :=
    quadQ_antitone hF (n := (z, w)) (n' := (z', w')) ⟨hzZ, hwZ⟩ ⟨hz', hw'⟩ hpair
  have h2 := mul_nonneg hF.pos.le (mInner_self_nonneg (M := M) z)
  have e1 : M.massInner z w = 0 := by linarith
  have e2 : M.massInner z' w' = 0 := by linarith
  obtain ⟨g1, g2⟩ := Quad.neutral_of_quadQ_eq_zero hF (n := (z, w)) (n' := (z', w')) ⟨hzZ, hwZ⟩
    ⟨hz', hw'⟩ hpair e1 e2
  simp only at g1 g2
  -- the line of states with the velocity changed in the direction of the conormal
  set ξ : Conf ι ν × Conf ι ν := (0, w) with hξ
  have hγ : HasDerivAt (fun ε : ℝ => x₁ + ε • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add x₁
  have hγ0 : x₁ + (0 : ℝ) • ξ = x₁ := by simp
  have hγt : Tendsto (fun ε : ℝ => x₁ + ε • ξ) (𝓝 0) (𝓝 x₁) := by
    have := hγ.continuousAt.tendsto
    rwa [hγ0] at this
  have hzero : (fun ε : ℝ => φ (x₁ + ε • ξ)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hγt.eventually (h.isOpen.mem_nhds hx₁), hγt.eventually hex,
      Quad.neutralDim_velocity_shift cs (q := x₁.1) (V := x₁.2) (hW x₁ hx₁) hF hl g2]
      with ε hε hε' hdim
    have e3 : x₁ + ε • ξ = (x₁.1, x₁.2 + ε • w) := by
      refine Prod.ext ?_ rfl
      change x₁.1 + ε • (0 : Conf ι ν) = x₁.1
      rw [smul_zero, add_zero]
    refine hε' ((hgd _ hε).2 ?_)
    have h3 := hW _ hε
    rw [e3] at h3 ⊢
    rw [hdim h3]
    exact (hgd x₁ hx₁).1 (hz x₁ hx₁ h1).1
  have hdiff : HasFDerivAt φ (fderiv ℝ φ x₁) (x₁ + (0 : ℝ) • ξ) := by
    rw [hγ0]
    exact (h.analytic x₁ hx₁).differentiableAt.hasFDerivAt
  have h3 := (hdiff.comp_hasDerivAt (0 : ℝ) hγ).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero)
  rw [hzw] at h3
  simp only [hξ, mInner_zero_right, zero_add] at h3
  have hw0 : w = 0 := mInner_self_eq_zero.1 h3
  refine hd₁ (ContinuousLinearMap.ext fun η => ?_)
  rw [hzw, g1, hw0]
  simp

/-! ### The closed pieces of the rank loci -/

/-- The state follows the word, and states arbitrarily near have a smaller neutral dimension. -/
@[expose] def NgcvNon {n : ℕ} (cs : Fin n → M.Contact) (x : Conf ι ν × Conf ι ν) : Prop :=
  FollowsWord cs x ∧ ∃ᶠ y in 𝓝 x, neutralDim cs y < neutralDim cs x

/-- The states of a rank locus from which no word leads after the time `a` to a hit with a symbol
outside `P`, and none backward to a hit with a symbol outside `P'`. -/
@[expose] def ngcvSet {n : ℕ} (cs : Fin n → M.Contact) (P P' : Set M.Symbol) (a : ℝ) :
    Set M.LState :=
  {y | NgcvNon cs (y.1, y.2.1) ∧ ((y.1, y.2.1) : Conf ι ν × Conf ι ν) ∉ SlimLate M P a ∧
    ((y.1, -y.2.1) : Conf ι ν × Conf ι ν) ∉ SlimLate M P' a}

variable (M) in
/-- The lifted state without the common translation. -/
@[expose] noncomputable def ngcvLift [Nonempty ι] : M.LState →L[ℝ] NgcvRed M :=
  (ngcvProj M).comp (Outs.outsIncl M)

theorem ngcvLift_apply [Nonempty ι] (y : M.LState) :
    ngcvLift M y = ngcvProj M (y.1, y.2.1) := rfl

/-- The part of the zero set of an analytic function without critical points that consists of states of
a rank locus with poor tails has a countable cover by closed null sets of codimension two. -/
theorem ngcv_piece (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) [Nonempty ι] {P P' : Set M.Symbol}
    (hP : SlimEscapes M P) (hP' : SlimEscapes M P') {n : ℕ} {cs : Fin n → M.Contact}
    {O : Set (NgcvRed M)} (hO : IsOpen O) {g h : NgcvRed M → ℝ} {d : ℕ}
    (hg : AnalyticOnNhd ℝ g O) (hO' : ∀ e ∈ O, FollowsWord cs (ngcvIncl M e) ∧
      (g e = 0 ↔ d < neutralDim cs (ngcvIncl M e)) ∧ ∃ᶠ e' in 𝓝 e, g e' ≠ 0)
    (hh : AnalyticOnNhd ℝ h O) (a : ℝ) :
    SlimCov M {y | ngcvLift M y ∈ O ∧ h (ngcvLift M y) = 0 ∧ fderiv ℝ h (ngcvLift M y) ≠ 0 ∧
      g (ngcvLift M y) = 0 ∧ ((y.1, y.2.1) : Conf ι ν × Conf ι ν) ∉ SlimLate M P a ∧
      ((y.1, -y.2.1) : Conf ι ν × Conf ι ν) ∉ SlimLate M P' a} := by
  refine slimCov_of_local fun y₁ hy₁ => ?_
  set pE := ngcvLift M with hpE
  set O₁ : Set (NgcvRed M) := O ∩ {e | fderiv ℝ h e ≠ 0} with hO₁
  have hO₁o : IsOpen O₁ :=
    hh.fderiv.continuousOn.isOpen_inter_preimage hO isOpen_compl_singleton
  set V : Set M.LState := pE ⁻¹' O₁ with hV
  have hVo : IsOpen V := hO₁o.preimage pE.continuous
  obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hVo.mem_nhds (show y₁ ∈ V from ⟨hy₁.1, hy₁.2.2.1⟩))
  set ψ : M.LState → ℝ := fun y => h (pE y) with hψ
  have hψa : AnalyticOnNhd ℝ ψ V := fun y hy =>
    AnalyticAt.comp (g := h) (f := pE) (hh _ hy.1) (pE.analyticAt y)
  have hpEs : ∀ ξ : NgcvRed M, pE (ξ.1.1, ξ.2) = ξ := fun ξ => ngcvProj_incl ξ
  have hψd : ∀ y ∈ V, fderiv ℝ ψ y ≠ 0 := by
    intro y hy h1
    refine hy.2 (ContinuousLinearMap.ext fun ξ => ?_)
    have h2 : fderiv ℝ ψ y = (fderiv ℝ h (pE y)).comp pE :=
      ((hh _ hy.1).differentiableAt.hasFDerivAt.comp y pE.hasFDerivAt).fderiv
    have h3 := congrArg (fun L : M.LState →L[ℝ] ℝ => L (ξ.1.1, ξ.2)) (h2.symm.trans h1)
    change fderiv ℝ h (pE y) (pE (ξ.1.1, ξ.2)) = 0 at h3
    rw [hpEs] at h3
    exact h3
  set A : Set M.LState := {y ∈ Metric.closedBall y₁ r | ψ y = 0 ∧ g (pE y) = 0 ∧
    ((y.1, y.2.1) : Conf ι ν × Conf ι ν) ∉ SlimLate M P a ∧
      ((y.1, -y.2.1) : Conf ι ν × Conf ι ν) ∉ SlimLate M P' a} with hA
  have hAV : A ⊆ V := fun y hy => hrV hy.1
  have hA0 : ∀ y ∈ A, ψ y = 0 := fun y hy => hy.2.1
  have hAc : IsClosed A := by
    have c1 : ContinuousOn ψ (Metric.closedBall y₁ r) := fun y hy =>
      (hψa y (hrV hy)).continuousAt.continuousWithinAt
    have c2 : ContinuousOn (fun y => g (pE y)) (Metric.closedBall y₁ r) := fun y hy =>
      (ContinuousAt.comp (g := g) (f := pE) (hg _ (hrV hy).1).continuousAt
        pE.continuous.continuousAt).continuousWithinAt
    have h1 := c1.preimage_isClosed_of_isClosed Metric.isClosed_closedBall
      (isClosed_singleton (x := (0 : ℝ)))
    have h2 := c2.preimage_isClosed_of_isClosed Metric.isClosed_closedBall
      (isClosed_singleton (x := (0 : ℝ)))
    have h3 : IsClosed {y : M.LState | ((y.1, y.2.1) : Conf ι ν × Conf ι ν) ∉ SlimLate M P a} :=
      (isOpen_slimLate P a).isClosed_compl.preimage (by fun_prop)
    have h4 : IsClosed {y : M.LState |
        ((y.1, -y.2.1) : Conf ι ν × Conf ι ν) ∉ SlimLate M P' a} :=
      (isOpen_slimLate P' a).isClosed_compl.preimage (by fun_prop)
    have h5 : A = ((Metric.closedBall y₁ r ∩ ψ ⁻¹' {0}) ∩
        (Metric.closedBall y₁ r ∩ (fun y => g (pE y)) ⁻¹' {0})) ∩
        ({y : M.LState | ((y.1, y.2.1) : Conf ι ν × Conf ι ν) ∉ SlimLate M P a} ∩
          {y : M.LState | ((y.1, -y.2.1) : Conf ι ν × Conf ι ν) ∉ SlimLate M P' a}) := by
      ext y
      constructor
      · rintro ⟨k1, k2, k3, k4, k5⟩
        exact ⟨⟨⟨k1, k2⟩, k1, k3⟩, k4, k5⟩
      · rintro ⟨⟨⟨k1, k2⟩, -, k3⟩, k4, k5⟩
        exact ⟨k1, k2, k3, k4, k5⟩
    rw [h5]
    exact (h1.inter h2).inter (h3.inter h4)
  refine ⟨Metric.closedBall y₁ r, Metric.closedBall_mem_nhds _ hr, (slimCov_one (A := A)
    (codimTwo_of_hypersurface hν hN hVo (fun y hy => (hψa y hy).contDiffAt.contDiffWithinAt)
      (fun y hy _ => hψd y hy) hAc hAV hA0 ?_) ?_).mono ?_⟩
  · -- the hypersurface contains near each of its points states that are not in the piece
    rintro Oo hOo ⟨y₂, ⟨hy₂O, hy₂V⟩, hy₂0⟩
    by_contra! hcon
    set R : (Conf ι ν × Conf ι ν) →L[ℝ] M.LState :=
      LinearMap.toContinuousLinearMap (Avoi.restLin M) with hR
    have hRp : ∀ x, pE (R x) = ngcvProj M x := fun x =>
      Prod.ext rfl (ngcvInt_of_mem (ngcvInt M x.2))
    set W : Set (Conf ι ν × Conf ι ν) := R ⁻¹' (Oo ∩ V) with hW
    have hWO : ∀ x ∈ W, ngcvProj M x ∈ O₁ := fun x hx => by
      rw [← hRp]; exact hx.2
    have hφa : AnalyticOnNhd ℝ (fun x => h (ngcvProj M x)) W := fun x hx =>
      AnalyticAt.comp (g := h) (f := ngcvProj M) (hh _ (hWO x hx).1) ((ngcvProj M).analyticAt x)
    have hφd : ∀ x ∈ W, fderiv ℝ (fun x => h (ngcvProj M x)) x =
        (fderiv ℝ h (ngcvProj M x)).comp (ngcvProj M) := fun x hx =>
      ((hh _ (hWO x hx).1).differentiableAt.hasFDerivAt.comp x (ngcvProj M).hasFDerivAt).fderiv
    have hWf : ∀ x ∈ W, FollowsWord cs x := fun x hx =>
      ngcv_followsWord_proj.1 (hO' _ (hWO x hx).1).1
    have hhyp : NgcvHyp M W fun x => h (ngcvProj M x) := by
      refine ⟨(hOo.inter hVo).preimage R.continuous, fun x hx => (hWf x hx).1, hφa, fun x hx => ?_⟩
      obtain ⟨z, hz, w, hw, hzw⟩ := ngcv_conormal (fderiv ℝ h (ngcvProj M x))
      exact ⟨z, hz, w, hw, fun ξ => by rw [hφd x hx]; exact hzw ξ⟩
    set x₂ : Conf ι ν × Conf ι ν := (y₂.1, y₂.2.1) with hx₂
    have hRx : R x₂ = y₂ := Prod.ext rfl (ngcvInt_of_mem y₂.2)
    have hx₂W : x₂ ∈ W := by
      rw [hW, mem_preimage, hRx]; exact ⟨hy₂O, hy₂V⟩
    refine ngcv_core hP hP' (a := a) (a' := a) (g := fun x => g (ngcvProj M x)) (cs := cs) (d := d)
      (x₀ := x₂) hhyp (fun x hx => AnalyticAt.comp (g := g) (f := ngcvProj M) (hg _ (hWO x hx).1)
        ((ngcvProj M).analyticAt x)) hWf (fun x hx => ?_) hx₂W ?_ ?_ ?_ fun x hx hx0 => ?_
    · rw [(hO' _ (hWO x hx).1).2.1, ngcv_neutralDim_proj (hWf x hx)]
    · exact hy₂0
    · intro h1
      refine (hWO x₂ hx₂W).2 (ContinuousLinearMap.ext fun ξ => ?_)
      have h3 := congrArg (fun L : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ => L (ngcvIncl M ξ))
        ((hφd x₂ hx₂W).symm.trans h1)
      change fderiv ℝ h (ngcvProj M x₂) (ngcvProj M (ngcvIncl M ξ)) = 0 at h3
      rw [ngcvProj_incl] at h3
      exact h3
    · have h1 := (hO' _ (hWO x₂ hx₂W).1).2.2
      have h2 : Tendsto (fun e => x₂ + ngcvIncl M (e - ngcvProj M x₂)) (𝓝 (ngcvProj M x₂))
          (𝓝 x₂) := by
        have h3 : Continuous fun e => x₂ + ngcvIncl M (e - ngcvProj M x₂) := by fun_prop
        have h4 := h3.tendsto (ngcvProj M x₂)
        simpa using h4
      refine h2.frequently (h1.mono fun e he => ?_)
      rwa [map_add, ngcvProj_incl, add_sub_cancel]
    · have h1 := hcon (R x) hx (by simp only [hψ]; rw [hRp]; exact hx0)
      obtain ⟨-, -, h2, h3, h4⟩ := h1
      rw [hRp] at h2
      refine ⟨h2, fun h5 => h3 ?_, fun h5 => h4 ?_⟩
      · exact slimLate_congr (q := x.1) (V := x.2) (ngcv_sameRel x.2) h5
      · refine slimLate_congr (q := x.1) (V := -x.2) (fun e => ?_) h5
        have h6 := ngcv_sameRel (M := M) x.2 e
        change e.relVel (-x.2) = e.relVel (-(ngcvInt M x.2 : Conf ι ν))
        rw [map_neg, map_neg, h6]
  · refine measure_null_of_locally_null _ fun y hy => ?_
    obtain ⟨O₂, hO₂, h1⟩ := Outs.outs_null_hypersurface (Measure.addHaar : Measure M.LState)
      (hψa y (hAV hy)).contDiffAt (hψd y (hAV hy))
    have h2 : A ∩ O₂ ⊆ O₂ ∩ {y | ψ y = 0} := fun y' hy' => ⟨hy'.2, hA0 y' hy'.1⟩
    exact ⟨_, inter_mem_nhdsWithin _ hO₂, measure_mono_null h2 h1⟩
  · rintro y ⟨⟨-, h1, -, h2, h3, h4⟩, hyr⟩
    exact ⟨hyr, h1, h2, h3, h4⟩

/-- The states of a rank locus with two poor tails have such a cover. -/
theorem ngcv_cover_word (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) {P P' : Set M.Symbol}
    (hP : SlimEscapes M P) (hP' : SlimEscapes M P') {n : ℕ} (cs : Fin n → M.Contact) (a : ℝ) :
    SlimCov M (ngcvSet cs P P' a) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  refine slimCov_of_local fun y₀ hy₀ => ?_
  obtain ⟨r, hr, d, g, hg, hball⟩ := ngcv_test cs (e₀ := ngcvLift M y₀)
    (ngcv_followsWord_proj.2 hy₀.1.1)
  obtain ⟨h, hh, hcov⟩ := analytic_zero_cover Metric.isOpen_ball hg
    fun e he => (hball e he).2.2.2
  refine ⟨ngcvLift M ⁻¹' Metric.ball (ngcvLift M y₀) r,
    (ngcvLift M).continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr),
    (slimCov_iUnion (κ := ℕ) fun i => ngcv_piece hν hN hP hP' Metric.isOpen_ball hg
      (fun e he => ⟨(hball e he).1, (hball e he).2.2⟩) (hh i) a).mono ?_⟩
  rintro y ⟨⟨⟨hw, hfr⟩, hl, hl'⟩, hyb⟩
  have hg0 : g (ngcvLift M y) = 0 := by
    refine (hball _ hyb).2.2.1.2 ?_
    rw [ngcvLift_apply, ngcv_neutralDim_proj hw]
    have h1 : ∀ᶠ x in 𝓝 ((y.1, y.2.1) : Conf ι ν × Conf ι ν),
        ngcvProj M x ∈ Metric.ball (ngcvLift M y₀) r :=
      (ngcvProj M).continuous.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hyb)
    obtain ⟨x, hx, hxb, hxw⟩ := (hfr.and_eventually
      (h1.and ((isOpen_followsWord cs).mem_nhds hw))).exists
    have h2 := (hball _ hxb).2.1
    rw [ngcv_neutralDim_proj hxw] at h2
    exact h2.trans_lt hx
  obtain ⟨i, hi, hi'⟩ := hcov _ hyb hg0
  exact mem_iUnion.2 ⟨i, hyb, hi, hi', hg0, hl, hl'⟩

/-! ### Transport of the covers along the flow -/

/-- The states that lead in the time `T` to a set with such a cover have such a cover. -/
theorem ngcv_cover_flow {A : Set M.LState} (hA : SlimCov M A) (T : ℝ) :
    SlimCov M {x | M.UStrict x.1 ∧ ∃ y ∈ A, SlimLeads M T (x.1, x.2.1) (y.1, y.2.1)} := by
  obtain ⟨C, hC, hAC⟩ := hA
  have : Countable M.Contact := Brid.countable_contact M
  let Z : List M.Contact × ℕ → Set M.LState := fun i => {x | M.UStrict x.1 ∧ ∃ y ∈ C i.2,
    ∃ (s : ℝ) (l : List (M.Contact × ℝ)), l.map Prod.fst = i.1 ∧ Follows x.1 x.2.1 s l ∧
      totalTime s l = T ∧ endState x.1 x.2.1 s l = (y.1, y.2.1)}
  refine (slimCov_iUnion (Z := Z) fun i => ?_).mono ?_
  swap
  · rintro x ⟨hx, y, hy, s, l, hF, hT, hE⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hAC hy)
    exact mem_iUnion.2 ⟨(l.map Prod.fst, k), hx, y, hk, s, l, rfl, hF, hT, hE⟩
  obtain ⟨cs, k⟩ := i
  obtain ⟨hCk, hCk0⟩ := hC k
  refine slimCov_of_local fun x₀ hx₀ => ?_
  obtain ⟨hx₀s, -, -, s₀, l₀, hl₀, hF₀, hT₀, -⟩ := hx₀
  obtain ⟨Φ, hΦ⟩ := Tran.exists_transportMap (M := M) cs T
  obtain ⟨-, a2, ⟨f₀, a3, -⟩, -⟩ := hΦ x₀ s₀ l₀ hx₀s hl₀ hF₀ hT₀
  let e := a2.toOpenPartialHomeomorph Φ a3 (by simp)
  have hx₀e : x₀ ∈ e.source := a2.mem_toOpenPartialHomeomorph_source a3 (by simp)
  have heΦ : ∀ x, e x = Φ x := fun x => rfl
  -- the states near `x₀` follow the same contacts
  have hj : Continuous fun y : M.LState => ((y.1, y.2.1) : Conf ι ν × Conf ι ν) := by fun_prop
  have hnear : ∀ᶠ y in 𝓝 x₀, y ∈ e.source ∧ M.UStrict y.1 ∧ ∃ (s : ℝ)
      (l : List (M.Contact × ℝ)), l.map Prod.fst = cs ∧ Follows y.1 y.2.1 s l ∧
        totalTime s l = T := by
    refine (show ∀ᶠ y in 𝓝 x₀, y ∈ e.source from e.open_source.mem_nhds hx₀e).and ?_
    filter_upwards [(hj.tendsto x₀).eventually (Tran.eventually_follows hF₀ hx₀s)] with y hy
    obtain ⟨g1, s, l, g2, g3, g4⟩ := hy
    exact ⟨g1, s, l, g2.trans hl₀, g3, g4.trans hT₀⟩
  obtain ⟨N, hNsub, hNo, hx₀N⟩ := mem_nhds_iff.1 hnear
  have hNe : N ⊆ e.source := fun y hy => (hNsub hy).1
  have hNc : ContinuousOn Φ N := e.continuousOn.mono hNe
  have hNd : ∀ y ∈ N, ∃ f : M.LState ≃L[ℝ] M.LState,
      HasFDerivAt Φ (f : M.LState →L[ℝ] M.LState) y := by
    intro y hy
    obtain ⟨-, g1, s, l, g2, g3, g4⟩ := hNsub hy
    obtain ⟨-, -, ⟨f, hf, -⟩, -⟩ := hΦ y s l g1 g2 g3 g4
    exact ⟨f, hf⟩
  obtain ⟨r, hr, hrN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hNo.mem_nhds hx₀N)
  obtain ⟨h1, h2⟩ := codimTwo_of_local (M := M) (U := N) (S := Φ ⁻¹' C k)
    (A := Metric.closedBall x₀ r ∩ Φ ⁻¹' C k) hNo
    (hNc.isOpen_inter_preimage hNo hCk.1.isOpen_compl) (by
      rintro x ⟨hxN, -⟩ O hO
      obtain ⟨O', hO'O, hO', hxO'⟩ := mem_nhds_iff.1 hO
      have himg : IsOpen (e '' (O' ∩ N)) :=
        e.isOpen_image_of_subset_source (hO'.inter hNo) (inter_subset_right.trans hNe)
      obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 himg (Φ x) ⟨x, ⟨hxO', hxN⟩, rfl⟩
      have hbt : Metric.ball (Φ x) ρ ⊆ e.target := hball.trans (by
        rintro _ ⟨y, hy, rfl⟩
        exact e.map_source (hNe hy.2))
      have hback : ∀ y ∈ Metric.ball (Φ x) ρ, e.symm y ∈ O' ∩ N := by
        intro y hy
        obtain ⟨y', hy', rfl⟩ := hball hy
        rw [e.left_inv (hNe hy'.2)]
        exact hy'
      refine ⟨e.symm '' Metric.ball (Φ x) ρ, ?_, ?_, ?_, ?_⟩
      · rintro _ ⟨y, hy, rfl⟩
        exact hO'O (hback y hy).1
      · exact e.symm.isOpen_image_of_subset_source Metric.isOpen_ball hbt
      · exact ⟨Φ x, Metric.mem_ball_self hρ, e.left_inv (hNe hxN)⟩
      · have h3 : e.symm '' Metric.ball (Φ x) ρ \ Φ ⁻¹' C k =
            e.symm '' (Metric.ball (Φ x) ρ \ C k) := by
          ext y
          constructor
          · rintro ⟨⟨y', hy', rfl⟩, h4⟩
            refine ⟨y', ⟨hy', fun h5 => h4 ?_⟩, rfl⟩
            have h6 : Φ (e.symm y') = y' := e.right_inv (hbt hy')
            rw [mem_preimage, h6]
            exact h5
          · rintro ⟨y', ⟨hy', h4⟩, rfl⟩
            refine ⟨⟨y', hy', rfl⟩, fun h5 => h4 ?_⟩
            have h6 : Φ (e.symm y') = y' := e.right_inv (hbt hy')
            rwa [mem_preimage, h6] at h5
        rw [h3]
        exact (hCk.2.2 _ Metric.isOpen_ball (convex_ball _ _).isPreconnected).image _
          (e.symm.continuousOn.mono (sdiff_subset.trans hbt))) (by
      have h3 : N ∩ Φ ⁻¹' C k ⊆ e.symm '' (e '' N ∩ C k) := by
        rintro x ⟨hxN, hxC⟩
        exact ⟨Φ x, ⟨⟨x, hxN, rfl⟩, hxC⟩, e.left_inv (hNe hxN)⟩
      refine measure_mono_null h3 (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
        (fun y hy => ?_) (measure_mono_null inter_subset_right hCk0))
      obtain ⟨⟨x, hx, rfl⟩, -⟩ := hy
      obtain ⟨f, hf⟩ := hNd x hx
      have h4 : HasFDerivAt e (f : M.LState →L[ℝ] M.LState) (e.symm (e x)) := by
        rw [e.left_inv (hNe hx)]
        exact hf
      exact (e.hasFDerivAt_symm (e.map_source (hNe hx)) h4).differentiableAt.differentiableWithinAt)
    ((hNc.mono hrN).preimage_isClosed_of_isClosed Metric.isClosed_closedBall hCk.1)
    fun x hx => ⟨hrN hx.1, hx.2⟩
  refine ⟨Metric.closedBall x₀ r, Metric.closedBall_mem_nhds _ hr, (slimCov_one h1 h2).mono ?_⟩
  rintro x ⟨⟨hx, y, hy, s, l, g1, g2, g3, g4⟩, hxr⟩
  refine ⟨hxr, ?_⟩
  have h3 := (hΦ x s l hx g1 g2 g3).1
  rw [g4] at h3
  have h4 : Φ x = y := Prod.ext (Prod.ext_iff.1 h3).1 (Subtype.ext (Prod.ext_iff.1 h3).2)
  rw [mem_preimage, h4]
  exact hy

/-! ### Trajectories: the time at which the rank is not generic -/

/-- A state of a rank locus stays in it during the first flight. -/
theorem ngcv_non_advance {n : ℕ} {cs : Fin n → M.Contact} {x : Conf ι ν × Conf ι ν}
    (h : NgcvNon cs x) : ∃ s > (0 : ℝ), ∀ δ ∈ Ioo 0 s, NgcvNon cs (x.1 + δ • x.2, x.2) := by
  obtain ⟨⟨hs, s, l, hF, hl⟩, hfr⟩ := h
  refine ⟨s, hF.pos, fun δ hδ => ?_⟩
  -- a state that flies freely for the time `δ` and then follows the word follows it from the start
  have key : ∀ y : Conf ι ν × Conf ι ν, M.UStrict y.1 →
      Follows y.1 y.2 δ ([] : List (M.Contact × ℝ)) → FollowsWord cs (y.1 + δ • y.2, y.2) →
      FollowsWord cs y ∧ neutralDim cs (y.1 + δ • y.2, y.2) = neutralDim cs y := by
    rintro y hy ⟨hδ0, hfree⟩ hw
    obtain ⟨-, s', l', hF', hl'⟩ := id hw
    have h1 := (Follows.prolong hδ0 hfree hF').1
    have h2 : FollowsWord cs y := ⟨hy, δ + s', l', h1, hl'⟩
    refine ⟨h2, ?_⟩
    rw [Rfam.neutralDim_eq hw hF' hl', Rfam.neutralDim_eq h2 h1 hl',
      Rfam.wordOf_prolong y.1 y.2 δ s' l']
  obtain ⟨g1, -, -⟩ := Rfam.follows_advance hδ.1 hδ.2 hF
  have hxw : FollowsWord cs (x.1 + δ • x.2, x.2) :=
    ⟨Rfam.follows_free hF δ hδ, s - δ, l, g1, hl⟩
  have hx0 : Follows x.1 x.2 δ ([] : List (M.Contact × ℝ)) :=
    ⟨hδ.1, fun u hu => Rfam.follows_free hF u ⟨hu.1, hu.2.trans_lt hδ.2⟩⟩
  refine ⟨hxw, ?_⟩
  have hc : Continuous fun y : Conf ι ν × Conf ι ν => (y.1 + δ • y.2, y.2) := by fun_prop
  have ht := hc.tendsto x
  have e1 : ∀ᶠ y : Conf ι ν × Conf ι ν in 𝓝 x, FollowsWord cs (y.1 + δ • y.2, y.2) :=
    ht.eventually ((isOpen_followsWord cs).mem_nhds hxw)
  have e2 : ∀ᶠ y : Conf ι ν × Conf ι ν in 𝓝 x, M.UStrict y.1 ∧
      Follows y.1 y.2 δ ([] : List (M.Contact × ℝ)) := by
    filter_upwards [Tran.eventually_follows hx0 hs] with y hy
    obtain ⟨k1, s', l', k2, k3, k4⟩ := hy
    obtain rfl : l' = [] := by simpa using k2
    rw [stab_totalTime_nil, stab_totalTime_nil] at k4
    exact ⟨k1, k4 ▸ k3⟩
  refine ht.frequently ((hfr.and_eventually (e1.and e2)).mono ?_)
  rintro y ⟨h1, h2, h3, h4⟩
  rw [(key y h3 h4 h2).2, (key x hs hx0 hxw).2]
  exact h1

theorem ngcv_exists_rat {t b : ℝ} (h : t < b) : ∃ T : ℚ, T ≠ 0 ∧ t < T ∧ (T : ℝ) < b := by
  obtain ⟨T, h1, h2⟩ := exists_rat_btwn h
  by_cases h0 : T = 0
  · subst h0
    rw [Rat.cast_zero] at h1 h2
    obtain ⟨T', h3, h4⟩ := exists_rat_btwn h1
    refine ⟨T', ?_, h3, h4.trans h2⟩
    rintro rfl
    simp at h4
  · exact ⟨T, h0, h1, h2⟩

/-- When the ranks along a regular trajectory are not generic, then they are not generic at a rational
time different from zero, forward or backward. -/
theorem ngcv_exists_time {q v : ℝ → Conf ι ν} (H : ∀ t, M.RegularAt q v t)
    (h : ¬ M.GenericOrbit q v) : ∃ T : ℚ, T ≠ 0 ∧ M.UStrict (q T) ∧
      ∃ i : Σ n : ℕ, Fin n → M.Contact, NgcvNon i.2 (q T, v T) ∨ NgcvNon i.2 (q T, -v T) := by
  have key : ∀ x : Conf ι ν × Conf ι ν, ¬ M.GenericRanks x →
      ∃ i : Σ n : ℕ, Fin n → M.Contact, NgcvNon i.2 x := by
    intro x hx
    simp only [GenericRanks, not_forall] at hx
    obtain ⟨n, cs, hw, hx⟩ := hx
    refine ⟨⟨n, cs⟩, hw, ?_⟩
    rw [not_eventually] at hx
    exact hx.mono fun y hy => not_le.1 hy
  simp only [GenericOrbit, not_forall] at h
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨vm, ε, hε, hl, hr, hc⟩ := H t
  have hvm : v t = vm := by
    rcases hc with ⟨h1, -⟩ | ⟨c, h1, -⟩
    · exact h1
    · exact absurd ht (stab_not_strict h1)
  rw [not_and_or] at h
  rcases h with h | h
  · obtain ⟨i, hi⟩ := key _ h
    obtain ⟨s, hs, hadv⟩ := ngcv_non_advance hi
    obtain ⟨T, hT0, hT1, hT2⟩ := ngcv_exists_rat (lt_add_of_pos_right t (lt_min hε hs))
    have h1 := hadv (T - t) ⟨by linarith, by linarith [min_le_right ε s]⟩
    obtain ⟨h2, h3⟩ := hr T ⟨hT1.le, by linarith [min_le_left ε s]⟩
    simp only at h1
    rw [← h3, ← h2] at h1
    exact ⟨T, hT0, h1.1.1, i, Or.inl h1⟩
  · obtain ⟨i, hi⟩ := key _ h
    obtain ⟨s, hs, hadv⟩ := ngcv_non_advance hi
    obtain ⟨T, hT0, hT1, hT2⟩ := ngcv_exists_rat (sub_lt_self t (lt_min hε hs))
    have h1 := hadv (t - T) ⟨by linarith, by linarith [min_le_right ε s]⟩
    obtain ⟨h2, h3⟩ := hl T ⟨by linarith [min_le_left ε s], hT2⟩
    have h4 : q t + (t - T) • (-v t) = q T := by
      rw [h3, ← hvm]; module
    simp only at h1
    rw [h4, hvm, ← h2] at h1
    exact ⟨T, hT0, h1.1.1, i, Or.inr h1⟩

/-! ### Tails -/

/-- A translation of the time keeps a trajectory regular. -/
theorem ngcv_regular_shift {q v : ℝ → Conf ι ν} (H : ∀ t, M.RegularAt q v t) (b : ℝ) (t : ℝ) :
    M.RegularAt (fun u => q (u + b)) (fun u => v (u + b)) t := by
  have h := Tran.regularAt_affine (x := 1) (a := b) (t := t) one_pos
    (by rw [one_mul]; exact H (t + b))
  simpa only [one_mul, one_smul] using h

theorem ngcv_symbols_sub {q₁ v₁ q₂ v₂ : ℝ → Conf ι ν} (H₁ : ∀ t, M.RegularAt q₁ v₁ t)
    (H₂ : ∀ t, M.RegularAt q₂ v₂ t) {I J : Set ℝ} (h : ∀ t ∈ I, ∃ u ∈ J, q₁ t = q₂ u) :
    M.symbolsOn I q₁ v₁ ⊆ M.symbolsOn J q₂ v₂ := by
  intro e he
  obtain ⟨t, ht, c, hc, hr⟩ := (mem_symbolsOn_iff ((regularOn_iff univ _ _).2 fun t _ => H₁ t)
    (subset_univ I) e).1 he
  obtain ⟨u, hu, hq⟩ := h t ht
  exact (mem_symbolsOn_iff ((regularOn_iff univ _ _).2 fun t _ => H₂ t) (subset_univ J) e).2
    ⟨u, hu, c, hc, by rw [← hq]; exact hr⟩

/-- A forward orbit that is not rich uses after some time only the symbols of a type of tails for
which every hypersurface contains states with other symbols. -/
theorem ngcv_tail (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hin : SemialgebraicGraphs)
    (hno : M.Thin {x | M.UStrict x.1 ∧ ¬ ∃ q v, M.OrbitOf (Ici 0) q v x})
    (hs : M.SmallerSettled) (hx : M.SmallerExcluded) {q v : ℝ → Conf ι ν}
    (H : ∀ t, M.RegularAt q v t) (hpoor : ¬ M.RichForward q v) :
    ∃ K : SlimTail ι ν, SlimEscapes M (slimSymbols M K) ∧
      ∃ b : ℝ, M.symbolsOn (Ioi b) q v ⊆ slimSymbols M K := by
  have hreg : M.IsURegularTrajectoryOn (Ioi 0) q v := (regularOn_iff _ _ _).2 fun t _ => H t
  have hcard : 2 ≤ (Finset.univ : Finset ι).card := by rwa [Finset.card_univ]
  obtain ⟨b, -, hcase⟩ := nonrich_cases hreg hpoor
  rcases hcase with ⟨V, hV, hV', h1⟩ | ⟨S, hS, σ, hne, h1, -⟩ | ⟨hN2, hbox, hm, ε₀, h1⟩
  · exact ⟨.inl V, slimEscapes_of_thin hno (thin_cluster hν hin hs hV hV'), b, h1⟩
  · exact ⟨.inr (.inl (S, σ)), slimEscapes_balanced hν hN hin hno hS hne
      (hs _ S hS hcard (Or.inr hne)) (hx _ S hS hcard (Or.inr hne)) σ, b, h1⟩
  · exact ⟨.inr (.inr ε₀), slimEscapes_of_thin hno (thin_antipodal hν hin hs hN2 hbox hm ε₀), b, h1⟩

/-- The state of a trajectory at a time `T > 0` at which the ranks are not generic belongs to one of
the sets. -/
theorem ngcv_member {q v q' w : ℝ → Conf ι ν} (H : ∀ t, M.RegularAt q v t)
    (H' : ∀ t, M.RegularAt q' w t) (hq : ∀ t, q' t = q (-t))
    (hw : ∀ t, M.UStrict (q (-t)) → w t = -v (-t)) {P P' : Set M.Symbol} {b b' : ℝ}
    (hP : M.symbolsOn (Ioi b) q v ⊆ P) (hP' : M.symbolsOn (Ioi b') q' w ⊆ P') {x : M.LState}
    (h0 : (q 0, v 0) = (x.1, x.2.1)) {T : ℝ} (hT : 0 < T) (hs : M.UStrict (q T)) {a : ℝ}
    (ha : 0 ≤ a) (hab : b ≤ a) (hab' : b' + T ≤ a) {n : ℕ} {cs : Fin n → M.Contact}
    (hc : NgcvNon cs (q T, v T) ∨ NgcvNon cs (q T, -v T)) :
    ∃ y ∈ ngcvSet cs P P' a ∪ rev ⁻¹' ngcvSet cs P' P a,
      SlimLeads M T (x.1, x.2.1) (y.1, y.2.1) := by
  obtain ⟨hq0, hv0⟩ := Prod.ext_iff.1 h0
  simp only at hq0 hv0
  obtain ⟨s, l, hF, hTT, hE, -⟩ := Rfam.exists_piece ((regularOn_iff univ q v).2 fun t _ => H t)
    hT hs
  rw [sub_zero] at hTT
  have hmem : v T ∈ M.velSpace := by
    have h1 := Rfam.endState_snd l (q 0) (v 0) s
    rw [hE] at h1
    simp only at h1
    rw [h1]
    exact Word.map_mem_velSpace _ (by rw [hv0]; exact x.2.2)
  -- the forward orbit
  have k1 : ((q T, v T) : Conf ι ν × Conf ι ν) ∉ SlimLate M P a := by
    refine slim_not_late ha (q := fun u => q (u + T)) (v := fun u => v (u + T))
      ⟨(regularOn_iff _ _ _).2 fun t _ => ngcv_regular_shift H T t, by simp only [zero_add]⟩ ?_
    exact (ngcv_symbols_sub (ngcv_regular_shift H T) H fun t ht =>
      ⟨t + T, mem_Ioi.2 (by linarith [mem_Ioi.1 ht]), rfl⟩).trans hP
  -- the backward orbit
  have k2 : ((q T, -v T) : Conf ι ν × Conf ι ν) ∉ SlimLate M P' a := by
    refine slim_not_late ha (q := fun u => q' (u + -T)) (v := fun u => w (u + -T))
      ⟨(regularOn_iff _ _ _).2 fun t _ => ngcv_regular_shift H' (-T) t, ?_⟩ ?_
    · simp only [zero_add]
      rw [hq, hw _ (by rw [neg_neg]; exact hs), neg_neg]
    · exact (ngcv_symbols_sub (ngcv_regular_shift H' (-T)) H' fun t ht =>
        ⟨t + -T, mem_Ioi.2 (by linarith [mem_Ioi.1 ht]), rfl⟩).trans hP'
  refine ⟨(q T, ⟨v T, hmem⟩), ?_, s, l, by rw [← hq0, ← hv0]; exact hF, hTT,
    by rw [← hq0, ← hv0]; exact hE⟩
  rcases hc with hc | hc
  · exact Or.inl ⟨hc, k1, k2⟩
  · refine Or.inr ⟨hc, k2, ?_⟩
    change ((q T, - -v T) : Conf ι ν × Conf ι ν) ∉ SlimLate M P a
    rwa [neg_neg]

/-- The reversal of a trajectory that is not rich in the past is not rich in the future. -/
theorem ngcv_rich_reverse {q v q' w : ℝ → Conf ι ν} (H : ∀ t, M.RegularAt q v t)
    (H' : ∀ t, M.RegularAt q' w t) (hq : ∀ t, q' t = q (-t)) (hr : M.RichForward q' w) :
    M.RichBackward q v := by
  intro b
  obtain ⟨c, hc, hrich⟩ := hr (-b)
  refine ⟨-c - 1, by linarith, Srch.srch_boxRich_mono ?_ hrich⟩
  refine ngcv_symbols_sub H' H fun t ht => ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, hq t⟩

/-! ### The cover -/

variable (M) in
/-- The states that lead in a rational time to a rank locus with two poor tails. -/
@[expose] def ngcvAll : Set M.LState :=
  {x | M.UStrict x.1 ∧ ∃ (T : ℚ) (i : Σ n : ℕ, Fin n → M.Contact) (K K' : SlimTail ι ν) (a : ℕ),
    SlimEscapes M (slimSymbols M K) ∧ SlimEscapes M (slimSymbols M K') ∧
      ∃ y ∈ ngcvSet i.2 (slimSymbols M K) (slimSymbols M K') (a : ℝ) ∪
          rev ⁻¹' ngcvSet i.2 (slimSymbols M K') (slimSymbols M K) (a : ℝ),
        SlimLeads M (T : ℝ) (x.1, x.2.1) (y.1, y.2.1)}

theorem ngcv_cover_all (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) : SlimCov M (ngcvAll M) := by
  classical
  have : Countable M.Contact := Brid.countable_contact M
  have hc₁ : Countable (Σ n : ℕ, Fin n → M.Contact) := inferInstance
  have hc₂ : Countable (SlimTail ι ν) := inferInstance
  let B : (Σ n : ℕ, Fin n → M.Contact) × SlimTail ι ν × SlimTail ι ν × ℕ → Set M.LState := fun i =>
    ngcvSet i.1.2 (slimSymbols M i.2.1) (slimSymbols M i.2.2.1) (i.2.2.2 : ℝ) ∪
      rev ⁻¹' ngcvSet i.1.2 (slimSymbols M i.2.2.1) (slimSymbols M i.2.1) (i.2.2.2 : ℝ)
  let Z : ℚ × (Σ n : ℕ, Fin n → M.Contact) × SlimTail ι ν × SlimTail ι ν × ℕ → Set M.LState :=
    fun i => if SlimEscapes M (slimSymbols M i.2.2.1) ∧ SlimEscapes M (slimSymbols M i.2.2.2.1) then
      {x | M.UStrict x.1 ∧ ∃ y ∈ B i.2, SlimLeads M (i.1 : ℝ) (x.1, x.2.1) (y.1, y.2.1)} else ∅
  refine (slimCov_iUnion (Z := Z) fun i => ?_).mono ?_
  · by_cases h : SlimEscapes M (slimSymbols M i.2.2.1) ∧ SlimEscapes M (slimSymbols M i.2.2.2.1)
    · simp only [Z, h, and_self, ite_true]
      refine ngcv_cover_flow ?_ _
      refine (slimCov_iUnion (κ := Bool) (Z := fun b => if b then
        ngcvSet i.2.1.2 (slimSymbols M i.2.2.1) (slimSymbols M i.2.2.2.1) (i.2.2.2.2 : ℝ) else
        rev ⁻¹' ngcvSet i.2.1.2 (slimSymbols M i.2.2.2.1) (slimSymbols M i.2.2.1)
          (i.2.2.2.2 : ℝ)) fun b => ?_).mono ?_
      · cases b
        · simpa using (ngcv_cover_word hν hN h.2 h.1 i.2.1.2 (i.2.2.2.2 : ℝ)).rev
        · simpa using ngcv_cover_word hν hN h.1 h.2 i.2.1.2 (i.2.2.2.2 : ℝ)
      · rintro y (hy | hy)
        · exact mem_iUnion.2 ⟨true, by simpa using hy⟩
        · exact mem_iUnion.2 ⟨false, by simpa using hy⟩
    · simp only [Z, h, ite_false]
      exact slimCov_empty
  · rintro x ⟨hx, T, i, K, K', a, hK, hK', y, hy, hL⟩
    refine mem_iUnion.2 ⟨(T, i, K, K', a), ?_⟩
    simp only [Z, hK, hK', and_self, ite_true]
    exact ⟨hx, y, hy, hL⟩

/-- The states with two non-rich tails on which the rank of some word is not generic are covered by
countably many closed null sets of topological codimension at least two. -/
theorem nongeneric_nonrich_cover (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate)
    {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀) (hin : SemialgebraicGraphs)
    (hs : M.SmallerSettled) (hx : M.SmallerExcluded) :
    M.SlimCovered {x ∈ M.interiorStates | ∃ q v, M.NonrichOrbit q v x ∧ ¬ M.GenericOrbit q v} := by
  have hno := thin_no_orbit hν hN hM hε₀ hcoll
  have hall := ngcv_cover_all (M := M) hν hN
  have hcov : SlimCov M (ngcvAll M ∪ rev ⁻¹' ngcvAll M) := by
    refine (slimCov_iUnion (κ := Bool) (Z := fun b => if b then ngcvAll M else rev ⁻¹' ngcvAll M)
      fun b => ?_).mono ?_
    · cases b
      · simpa using hall.rev
      · simpa using hall
    · rintro y (hy | hy)
      · exact mem_iUnion.2 ⟨true, by simpa using hy⟩
      · exact mem_iUnion.2 ⟨false, by simpa using hy⟩
  refine hcov.mono ?_
  rintro x ⟨hxi, q, v, ⟨hreg, h0, hf, hb, -, -⟩, hgen⟩
  have H : ∀ t, M.RegularAt q v t := fun t => (regularOn_iff _ _ _).1 hreg t (mem_univ t)
  obtain ⟨w, H', hw⟩ := Tran.exists_reversed H
  have hback : ∀ t, q t = (fun u => q (-u)) (-t) := fun t => by simp only [neg_neg]
  have hf' : ¬ M.RichForward (fun u => q (-u)) w := fun h1 =>
    hb (ngcv_rich_reverse H H' (fun _ => rfl) h1)
  obtain ⟨K, hK, b, hKb⟩ := ngcv_tail hν hN hin hno hs hx H hf
  obtain ⟨K', hK', b', hKb'⟩ := ngcv_tail hν hN hin hno hs hx H' hf'
  obtain ⟨T, hT0, hTs, i, hi⟩ := ngcv_exists_time H hgen
  obtain ⟨hq0, hv0⟩ := Prod.ext_iff.1 h0
  simp only at hq0 hv0
  rcases lt_or_gt_of_ne hT0 with hT | hT
  · -- a negative time: reverse the trajectory
    have hT' : (0 : ℝ) < ((-T : ℚ) : ℝ) := by exact_mod_cast neg_pos.2 hT
    obtain ⟨a, ha⟩ := exists_nat_ge (max b' (b + ((-T : ℚ) : ℝ)))
    have hTT : -((-T : ℚ) : ℝ) = (T : ℝ) := by push_cast; ring
    have hwT : w ((-T : ℚ) : ℝ) = -v T := by
      rw [hw _ (by rw [hTT]; exact hTs), hTT]
    have hs0 : M.UStrict (q (-0)) := by rw [neg_zero, hq0]; exact hxi.1
    refine Or.inr ⟨hxi.1, -T, i, K', K, a, hK', hK, ?_⟩
    refine ngcv_member (q := fun u => q (-u)) (v := w) (q' := q) (w := v) H' H hback
      (fun t ht => ?_) hKb' hKb (x := rev x) ?_ hT' (by simp only [hTT]; exact hTs)
      (Nat.cast_nonneg a) ((le_max_left _ _).trans ha) ((le_max_right _ _).trans ha) ?_
    · simp only [neg_neg] at ht
      rw [hw (-t) (by rw [neg_neg]; exact ht), neg_neg, neg_neg]
    · rw [hw 0 hs0, neg_zero, hq0, hv0]; rfl
    · simp only [hTT]
      rw [hwT, neg_neg]
      exact hi.symm
  · have hT' : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    obtain ⟨a, ha⟩ := exists_nat_ge (max b (b' + (T : ℝ)))
    exact Or.inl ⟨hxi.1, T, i, K, K', a, hK, hK', ngcv_member H H' (fun _ => rfl) hw hKb hKb' h0 hT'
      hTs (Nat.cast_nonneg a) ((le_max_left _ _).trans ha) ((le_max_right _ _).trans ha) hi⟩

end Ngcv

alias nongeneric_nonrich_cover := Ngcv.nongeneric_nonrich_cover

end Model

end HardBallsBox
