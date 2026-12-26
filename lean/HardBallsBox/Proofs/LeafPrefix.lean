-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.LeafBase
public import HardBallsBox.Proofs.TwoPoint
public import HardBallsBox.Proofs.UniformWindow
public import HardBallsBox.Proofs.SectionLift
public import HardBallsBox.Proofs.MeetingPoint
public import HardBallsBox.Proofs.SlopeBound

/-!
# Leaves are carried back along a word

The state at a fixed time is a local diffeomorphism `E` near a state that follows a word. A leaf at
the image is the graph of a function whose slope is minus a nonnegative operator, so its tangent
vectors have a nonpositive pairing, and the inverse of `E` does not contract their position parts.
Hence the preimage of the leaf is again a graph over a ball of comparable radius. Its slope is
bounded by the reciprocal of the first flight time, it is scalar on the vectors that arrive in the
flat space, and a compactness argument bounds it from below on their orthogonal complement.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology Metric
open scoped BigOperators ENNReal NNReal

/-- A smooth map on a ball whose derivatives do not contract by more than the factor `K` has a smooth
section over a ball whose radius is smaller by this factor. -/
theorem lfpx_exists_section {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : E → E} {y : E} {r K : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hP : ContDiffOn ℝ 2 P (ball y r))
    (hexp : ∀ q ∈ ball y r, ∀ h, ‖h‖ ≤ K * ‖fderiv ℝ P q h‖) :
    ∃ σ : E → E, ContDiffOn ℝ 2 σ (ball (P y) (r / K)) ∧ σ (P y) = y ∧
      ∀ u ∈ ball (P y) (r / K), σ u ∈ ball y r ∧ P (σ u) = u := by
  have hinj : ∀ q ∈ ball y r, ∀ h, fderiv ℝ P q h = 0 → h = 0 := by
    intro q hq h h0
    have h1 := hexp q hq h
    rw [h0, norm_zero, mul_zero] at h1
    exact norm_le_zero_iff.1 h1
  have hinv : ∀ q ∈ ball y r, (fderiv ℝ P q).IsInvertible := by
    intro q hq
    have hi : Function.Injective (fderiv ℝ P q : E →ₗ[ℝ] E) :=
      (injective_iff_map_eq_zero _).2 (hinj q hq)
    exact ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ P q : E →ₗ[ℝ] E) hi).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun w => rfl⟩
  have hrK : 0 < r / K := div_pos hr hK
  have hlift : ∀ u ∈ ball (P y) (r / K), ∃ c : ℝ → E, ContinuousOn c (Icc 0 1) ∧ c 0 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ ball y r ∧ P (c s) = id (P y + s • (u - P y)) := by
    intro u hu
    set p := u - P y with hp
    have hpr : K * ‖p‖ < r := by
      rw [mem_ball, dist_eq_norm, lt_div_iff₀ hK] at hu
      rw [mul_comm]; exact hu
    have ha : 0 ≤ K * ‖p‖ := by positivity
    have hsub : closedBall y (K * ‖p‖) ⊆ ball y r := closedBall_subset_ball hpr
    have key : ∀ q ∈ closedBall y (K * ‖p‖),
        ContDiffAt ℝ 1 (fun z => (fderiv ℝ P z).inverse p) q ∧
          fderiv ℝ P q ((fderiv ℝ P q).inverse p) = p := by
      intro q hq
      have h1 : ContDiffAt ℝ 1 (fderiv ℝ P) q :=
        (hP.contDiffAt (isOpen_ball.mem_nhds (hsub hq))).fderiv_right (by norm_num)
      exact meet_contDiffAt_inverse_apply (G := fderiv ℝ P) (b := fun _ => p) h1 contDiffAt_const
        (hinj q (hsub hq))
    have hcd : ContDiffOn ℝ 1 (fun z => (fderiv ℝ P z).inverse p) (closedBall y (K * ‖p‖)) :=
      fun q hq => (key q hq).1.contDiffWithinAt
    obtain ⟨C, hC⟩ : ∃ C, LipschitzOnWith C (fun z => (fderiv ℝ P z).inverse p)
        (closedBall y (K * ‖p‖)) :=
      (hcd.locallyLipschitzOn (convex_closedBall _ _)).exists_lipschitzOnWith_of_compact
        (isCompact_closedBall _ _)
    obtain ⟨c, hc0, hc⟩ := meet_exists_solution ha (q := y)
      (f := fun _ z => (fderiv ℝ P z).inverse p) (K := C)
      (hcd.continuousOn.comp continuousOn_snd fun z hz => hz.2) (fun t _ => hC)
      (fun t _ q hq => by
        have h1 := hexp q (hsub hq) ((fderiv ℝ P q).inverse p)
        rwa [(key q hq).2] at h1)
    refine ⟨c, fun t ht => (hc t ht).2.continuousWithinAt, hc0, ?_⟩
    have hder : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s => P (c s) - s • p) 0 (Icc 0 1) t := by
      intro t ht
      obtain ⟨hm, hd⟩ := hc t ht
      have hPd : HasFDerivAt P (fderiv ℝ P (c t)) (c t) :=
        ((hP.contDiffAt (isOpen_ball.mem_nhds (hsub hm))).differentiableAt
          (by norm_num)).hasFDerivAt
      have h := (hPd.comp_hasDerivWithinAt t hd).sub
        (((hasDerivAt_id t).smul_const p).hasDerivWithinAt (s := Icc 0 1))
      refine h.congr_deriv ?_
      rw [(key _ hm).2, one_smul, sub_self]
    have hconst := constant_of_has_deriv_right_zero (a := (0 : ℝ)) (b := 1)
      (fun t ht => (hder t ht).continuousWithinAt)
      (fun t ht => (hder t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
    intro s hs
    refine ⟨hsub (hc s hs).1, ?_⟩
    have h1 := hconst s hs
    simp only [hc0, zero_smul, sub_zero] at h1
    exact sub_eq_iff_eq_add.1 h1
  obtain ⟨σ, h1, h2, h3, -⟩ := exists_section_of_lifts (n := 2) (by norm_num) isOpen_ball hP hinv
    (ℓ := id) contDiff_id isOpen_ball (mem_ball_self hrK)
    ((convex_ball _ _).starConvex (mem_ball_self hrK)) (mem_ball_self hr) rfl hlift
  exact ⟨σ, h1, h2, h3⟩

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

open Rate

/-! ### The mass metric -/

theorem lfpx_mInner_neg_right (x y : Conf ι ν) : M.massInner x (-y) = -M.massInner x y := by
  rw [← neg_one_smul ℝ y, mInner_smul_right]; ring

theorem lfpx_mInner_neg_left (x y : Conf ι ν) : M.massInner (-x) y = -M.massInner x y := by
  rw [← neg_one_smul ℝ x, mInner_smul_left]; ring

variable (M) in
/-- The norm and the norm of the mass metric are comparable. -/
theorem lfpx_norm_comp : ∃ K > (0 : ℝ), (∀ h : Conf ι ν, ‖h‖ ≤ K * M.massNorm h) ∧
    ∀ h : Conf ι ν, M.massNorm h ≤ K * ‖h‖ := by
  refine ⟨‖M.massIso.symm.toContinuousLinearMap‖ + ‖M.massIso.toContinuousLinearMap‖ + 1,
    by positivity, fun h => ?_, fun h => ?_⟩
  · rw [rate_massNorm_eq]
    have h1 := M.massIso.symm.toContinuousLinearMap.le_opNorm (M.massIso h)
    have h2 : M.massIso.symm.toContinuousLinearMap (M.massIso h) = h :=
      M.massIso.symm_apply_apply h
    rw [h2] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    linarith [norm_nonneg M.massIso.toContinuousLinearMap]
  · rw [rate_massNorm_eq]
    refine (M.massIso.toContinuousLinearMap.le_opNorm h).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    linarith [norm_nonneg M.massIso.symm.toContinuousLinearMap]

theorem lfpx_massNorm_le {x y : Conf ι ν} (h : M.massInner x x ≤ M.massInner y y) :
    M.massNorm x ≤ M.massNorm y := Real.sqrt_le_sqrt h

theorem lfpx_continuous_mInner : Continuous fun z : Conf ι ν × Conf ι ν => M.massInner z.1 z.2 :=
  Wind.continuous_pairing

/-- A sequence whose squares in the mass metric tend to zero tends to zero. -/
theorem lfpx_tendsto_zero {u : ℕ → Conf ι ν}
    (h : Tendsto (fun n => M.massInner (u n) (u n)) atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) := by
  obtain ⟨K, -, hK, -⟩ := lfpx_norm_comp M
  have h1 : Tendsto (fun n => K * M.massNorm (u n)) atTop (𝓝 0) := by
    have h2 := (h.sqrt).const_mul K
    rw [Real.sqrt_zero, mul_zero] at h2
    exact h2
  exact squeeze_zero_norm (fun n => hK (u n)) h1

/-- An orthonormal basis of a subspace in the mass metric. -/
theorem lfpx_exists_basis (P : Submodule ℝ (Conf ι ν)) {d : ℕ} (hd : Module.finrank ℝ P = d) :
    ∃ e : Fin d → Conf ι ν, (∀ i, e i ∈ P) ∧
      ∀ i j, M.massInner (e i) (e j) = if i = j then 1 else 0 := by
  set Q := P.map M.massIso.toLinearEquiv.toLinearMap with hQ
  have hf : Module.finrank ℝ Q = d := (LinearEquiv.finrank_map_eq _ _).trans hd
  let b := (stdOrthonormalBasis ℝ Q).reindex (finCongr hf)
  have hb : ∀ i, ∃ e ∈ P, M.massIso e = (b i : PiLp 2 fun _ : ι => EuclideanSpace ℝ (Fin ν)) :=
    fun i => (b i).2
  choose e he he' using hb
  refine ⟨e, he, fun i j => ?_⟩
  rw [rate_mInner_eq, he', he']
  exact orthonormal_iff_ite.1 b.orthonormal i j

/-- A vector of a subspace that is orthogonal to an orthonormal family of full length vanishes. -/
theorem lfpx_eq_zero_of_orthogonal {P : Submodule ℝ (Conf ι ν)} {d : ℕ}
    (hd : Module.finrank ℝ P = d) {e : Fin d → Conf ι ν} (he : ∀ i, e i ∈ P)
    (hon : ∀ i j, M.massInner (e i) (e j) = if i = j then 1 else 0) {w : Conf ι ν} (hw : w ∈ P)
    (hort : ∀ i, M.massInner w (e i) = 0) : w = 0 := by
  have h1 : Orthonormal ℝ fun i => M.massIso (e i) :=
    orthonormal_iff_ite.2 fun i j => by rw [← rate_mInner_eq]; exact hon i j
  have h2 : LinearIndependent ℝ e :=
    LinearIndependent.of_comp M.massIso.toLinearEquiv.toLinearMap h1.linearIndependent
  have h3 : Submodule.span ℝ (range e) = P := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩
      exact he i
    · rw [finrank_span_eq_card h2, Fintype.card_fin, hd]
  have h4 : ∀ x ∈ Submodule.span ℝ (range e), M.massInner w x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hort i
    | zero => exact mInner_zero_right _
    | add x y _ _ hx hy => rw [mInner_add_right, hx, hy, add_zero]
    | smul a x _ hx => rw [mInner_smul_right, hx, mul_zero]
  rw [h3] at h4
  exact mInner_self_eq_zero.1 (h4 w hw)

/-! ### The derivative of the flow along a word -/

/-- A position variation that is never kicked: the velocity variation in the same direction arrives
as the same vector, and its position part is this vector times the total time. -/
theorem lfpx_shift (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ), Follows q V s l →
    ∀ p : Conf ι ν, (tangentMap q V s l (p, 0)).2 = 0 →
      tangentMap q V s l (0, p) =
        (totalTime s l • (tangentMap q V s l (p, 0)).1, (tangentMap q V s l (p, 0)).1) := by
  induction l with
  | nil =>
    intro q V s _ p _
    rw [tangentMap_nil, tangentMap_nil, freeMap_apply, freeMap_apply, smul_zero, add_zero, zero_add]
    simp [totalTime]
  | cons a l ih =>
    intro q V s hF p h
    obtain ⟨-, -, h1, h2, h3⟩ := hF
    have h0 : a.1.kick (q + s • V) V p = 0 := by
      rw [tangentMap_cons_zero] at h
      have h4 := tangentMap_monotone l _ _ _ h3
        (a.1.out (q + s • V) p, a.1.kick (q + s • V) V p)
      rw [h, mInner_zero_right] at h4
      have h5 := mul_nonneg h3.pos.le (mInner_self_nonneg (M := M) (a.1.kick (q + s • V) V p))
      simp only at h4
      exact kick_eq_zero a.1 _ _ _ (contactVar_eq_zero_of_kick a.1 _ _ _ h1.1 h2 (by linarith))
    rw [tangentMap_cons_zero, h0] at h ⊢
    have h4 := ih _ _ _ h3 _ h
    have h5 : a.1.out (q + s • V) (s • p) = s • a.1.out (q + s • V) p :=
      map_smul (a.1.e.refl _) s p
    rw [tangentMap_cons, zero_add, map_smul, h0, smul_zero, add_zero, h5, tangentMap_split, h4]
    have h6 : ((s • a.1.out (q + s • V) p, 0) : Conf ι ν × Conf ι ν) =
        s • (a.1.out (q + s • V) p, 0) := by
      rw [Prod.smul_mk, smul_zero]
    rw [h6, map_smul, totalTime_cons]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst]
      rw [add_smul]
    · simp only [Prod.snd_add, Prod.smul_snd]
      rw [h, smul_zero, zero_add]

variable (M) in
/-- The properties of the tangent map of a word of the duration `b` whose first flight has at least
the length `δ`. -/
structure LfpxGood (b δ : ℝ) (L : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν)) : Prop where
  /-- the symplectic form is preserved -/
  sym : ∀ ξ η, M.massInner (L ξ).1 (L η).2 - M.massInner (L ξ).2 (L η).1 =
    M.massInner ξ.1 η.2 - M.massInner ξ.2 η.1
  /-- the pairing grows -/
  mono : ∀ ξ, M.massInner ξ.1 ξ.2 + δ * M.massInner ξ.2 ξ.2 ≤ M.massInner (L ξ).1 (L ξ).2
  /-- vectors with a nonpositive pairing at the end have a position part that does not grow -/
  fst_le : ∀ ξ, M.massInner (L ξ).1 (L ξ).2 ≤ 0 →
    M.massInner (L ξ).1 (L ξ).1 ≤ M.massInner ξ.1 ξ.1
  /-- without a growth of the pairing there is no kick -/
  snd_zero : ∀ p, M.massInner (L (p, 0)).1 (L (p, 0)).2 ≤ 0 → (L (p, 0)).2 = 0
  /-- the image of a velocity variation that is never kicked -/
  shift : ∀ p, (L (p, 0)).2 = 0 → L (0, p) = (b • (L (p, 0)).1, (L (p, 0)).1)

theorem lfpx_good_of_follows {q V : Conf ι ν} {s δ : ℝ} {l : List (M.Contact × ℝ)}
    (hF : Follows q V s l) (hδ : δ ≤ s) :
    LfpxGood M (totalTime s l) δ (LinearMap.toContinuousLinearMap (tangentMap q V s l)) where
  sym := tangentMap_symplectic l q V s hF
  mono ξ := by
    refine le_trans ?_ (tangentMap_monotone l q V s hF ξ)
    have := mul_le_mul_of_nonneg_right hδ (mInner_self_nonneg (M := M) ξ.2)
    linarith
  fst_le ξ := norm_fst_le l q V s hF ξ.1 ξ.2
  snd_zero p := Wind.snd_eq_zero_of_pairing l q V s hF p
  shift p := lfpx_shift l q V s hF p

theorem LfpxGood.injective {b δ : ℝ} {L : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν)}
    (hL : LfpxGood M b δ L) : Function.Injective L := by
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  have h1 : ∀ η : Conf ι ν × Conf ι ν, M.massInner ξ.1 η.2 - M.massInner ξ.2 η.1 = 0 := by
    intro η
    rw [← hL.sym ξ η, hξ]; simp
  have h2 := h1 (0, ξ.1)
  have h3 := h1 (ξ.2, 0)
  simp only [mInner_zero_right, sub_zero, zero_sub, neg_eq_zero] at h2 h3
  exact Prod.ext (mInner_self_eq_zero.1 h2) (mInner_self_eq_zero.1 h3)

/-- The first flight has a uniform length near a state of the interior. -/
theorem lfpx_first_flight {x₀ : Conf ι ν × Conf ι ν} (hx : M.UStrict x₀.1) {s₀ : ℝ}
    {l₀ : List (M.Contact × ℝ)} (hF : Follows x₀.1 x₀.2 s₀ l₀) :
    ∃ δ > (0 : ℝ), ∀ᶠ z in 𝓝 x₀, ∀ (s : ℝ) (l : List (M.Contact × ℝ)), Follows z.1 z.2 s l →
      totalTime s l = totalTime s₀ l₀ → δ ≤ s := by
  have hs := hF.pos
  have hb := hF.totalTime_pos
  have hfree : ∀ u ∈ Icc 0 (s₀ / 2), ∀ c : M.Contact, c ∉ (∅ : Set M.Contact) →
      2 * M.radius < ‖c.rel (x₀.1 + u • x₀.2)‖ := by
    intro u hu c _
    rcases hu.1.eq_or_lt with rfl | hu0
    · simpa using hx c
    · cases l₀ with
      | nil => exact hF.2 u ⟨hu0, by linarith [hu.2]⟩ c
      | cons a l => exact hF.2.1 u ⟨hu0, by linarith [hu.2]⟩ c
  have h1 := eventually_flight (M := M) ∅ (half_pos hs) hfree
  have h2 : Tendsto (fun z : Conf ι ν × Conf ι ν => (z, s₀ / 2)) (𝓝 x₀)
      (𝓝 ((x₀.1, x₀.2), s₀ / 2)) :=
    (by fun_prop : Continuous fun z : Conf ι ν × Conf ι ν => (z, s₀ / 2)).tendsto x₀
  refine ⟨min (totalTime s₀ l₀) (s₀ / 2), lt_min hb (half_pos hs), ?_⟩
  filter_upwards [h2.eventually h1] with z hz s l hF' hT
  cases l with
  | nil =>
    have : s = totalTime s₀ l₀ := by rw [← hT]; simp [totalTime]
    rw [this]
    exact min_le_left _ _
  | cons a l =>
    by_contra hlt
    have h3 := hz s ⟨hF'.1.le, (not_le.1 hlt).le.trans (min_le_right _ _)⟩ a.1 (notMem_empty _)
    exact h3.ne' hF'.2.2.1.1

theorem lfpx_mem_prefixSpace {cs : List M.Contact} {b : ℝ}
    (N : Conf ι ν × Conf ι ν → Submodule ℝ (Conf ι ν)) {x : Conf ι ν × Conf ι ν} {s : ℝ}
    {l : List (M.Contact × ℝ)} (hF : Follows x.1 x.2 s l) (hl : l.map Prod.fst = cs)
    (hT : totalTime s l = b) (p : Conf ι ν) :
    p ∈ prefixSpace cs b N x ↔ (tangentMap x.1 x.2 s l (p, 0)).1 ∈ N (endState x.1 x.2 s l) ∧
      (tangentMap x.1 x.2 s l (p, 0)).2 = 0 := by
  have hex : ∃ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows x.1 x.2 s' l' ∧ l'.map Prod.fst = cs ∧
    totalTime s' l' = b := ⟨s, l, hF, hl, hT⟩
  have hval : ∀ (s' : ℝ) (h : ∃ l' : List (M.Contact × ℝ), Follows x.1 x.2 s' l' ∧
      l'.map Prod.fst = cs ∧ totalTime s' l' = b),
      ((N (endState x.1 x.2 s' h.choose)).prod ⊥).comap
        ((tangentMap x.1 x.2 s' h.choose).comp (LinearMap.inl ℝ (Conf ι ν) (Conf ι ν))) =
      ((N (endState x.1 x.2 s l)).prod ⊥).comap
        ((tangentMap x.1 x.2 s l).comp (LinearMap.inl ℝ (Conf ι ν) (Conf ι ν))) := by
    intro s' h
    obtain ⟨h1, h2⟩ := h.choose_spec.1.stab_unique _ _ _ _ _ _ hF
      (h.choose_spec.2.2.trans hT.symm)
    rw [h2, h1]
  unfold prefixSpace
  rw [dite_eq_left hex, hval _ hex.choose_spec]
  rfl

/-- The state at the time `b` as a smooth function of the state near `x₀`. -/
theorem lfpx_setup [Nonempty ι] {x₀ y₀ : Conf ι ν × Conf ι ν} (hx : M.UStrict x₀.1)
    {cs : List M.Contact} {b : ℝ} (hw : AlongWord cs b x₀ y₀) :
    ∃ (E : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν) (δ : ℝ), 0 < δ ∧ 0 < b ∧
      ContDiffAt ℝ 2 E x₀ ∧ E x₀ = y₀ ∧ ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ E x ∧
        LfpxGood M b δ (fderiv ℝ E x) ∧ (∀ y, AlongWord cs b x y ↔ y = E x) ∧
        ∀ (N : Conf ι ν × Conf ι ν → Submodule ℝ (Conf ι ν)) (p : Conf ι ν),
          p ∈ prefixSpace cs b N x ↔
            (fderiv ℝ E x (p, 0)).1 ∈ N (E x) ∧ (fderiv ℝ E x (p, 0)).2 = 0 := by
  obtain ⟨s₀, l₀, hF, rfl, rfl, hend⟩ := hw
  obtain ⟨δ, hδ, hfl⟩ := lfpx_first_flight hx hF
  obtain ⟨F, -, -, hev⟩ := follows_persist_strict hF hx
  refine ⟨fun x => Twop.endFun (l₀.map Prod.fst) (x, totalTime s₀ l₀), δ, hδ, hF.totalTime_pos,
    ?_, ?_, ?_⟩
  · exact ContDiffAt.comp x₀ (g := Twop.endFun (l₀.map Prod.fst))
      (f := fun y : Conf ι ν × Conf ι ν => (y, totalTime s₀ l₀))
      (Twop.contDiffAt_endFun l₀ _ _ _ hF _) (contDiffAt_id.prodMk contDiffAt_const)
  · exact (Twop.endFun_eq l₀ _ _ _ hF).trans hend
  · filter_upwards [hev, hfl] with x ⟨hxs, s, l, hl, hF', hT, _⟩ hxfl
    have hE : endState x.1 x.2 s l = Twop.endFun (l₀.map Prod.fst) (x, totalTime s₀ l₀) := by
      rw [← Twop.endFun_eq l _ _ _ hF', hl, hT]
    have hD : HasFDerivAt (fun x => Twop.endFun (l₀.map Prod.fst) (x, totalTime s₀ l₀))
        (LinearMap.toContinuousLinearMap (tangentMap x.1 x.2 s l)) x := by
      obtain ⟨F', hd', -, hev'⟩ := follows_persist_strict hF' hxs
      refine hd'.congr_of_eventuallyEq ?_
      filter_upwards [hev'] with y' ⟨_, s'', l'', hl', hF'', hT', hE'⟩
      rw [← hE', ← Twop.endFun_eq l'' _ _ _ hF'', hl', hT', hl, hT]
    refine ⟨hD.differentiableAt, ?_, fun y => ⟨?_, ?_⟩, fun N p => ?_⟩
    · rw [hD.fderiv, ← hT]
      exact lfpx_good_of_follows hF' (hxfl s l hF' hT)
    · rintro ⟨s', l', hF'', -, hT'', rfl⟩
      obtain ⟨h1, h2⟩ := hF''.stab_unique _ _ _ _ _ _ hF' (hT''.trans hT.symm)
      rw [h1, h2, hE]
    · rintro rfl
      exact ⟨s, l, hF', hl, hT, hE⟩
    · rw [lfpx_mem_prefixSpace N hF' hl hT, hD.fderiv, hE]
      rfl

/-! ### Slopes -/

/-- The slope of the preimage of a leaf at a point: it is symmetric, its form dominates the square of
the slope and the form of the slope of the leaf, and it is scalar on the vectors that arrive in the
flat space. -/
theorem lfpx_slope {b δ c C₀ α : ℝ} (hb : 0 < b) (hδ : 0 < δ) (hc : 0 < c) (hα : 0 < α)
    (hα1 : α ≤ 1) {L : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν)} (hL : LfpxGood M b δ L)
    {N : Submodule ℝ (Conf ι ν)} {A B H : Conf ι ν →ₗ[ℝ] Conf ι ν} (hA : M.SlopeLike N A α c C₀)
    (hrel : ∀ w, L (w, -B w) = (H w, -A (H w))) :
    (∀ u w, M.massInner (B u) w = M.massInner u (B w)) ∧
    (∀ w, δ * M.massInner (B w) (B w) + M.massInner (A (H w)) (H w) ≤ M.massInner (B w) w) ∧
    (∀ w, M.massInner (B w) w ≤ δ⁻¹ * M.massInner w w) ∧
    ∀ p, (L (p, 0)).1 ∈ N → (L (p, 0)).2 = 0 → B p = (α / (1 + α * b)) • p := by
  obtain ⟨hAs, hAN, hAo⟩ := hA
  have hpos : ∀ x, 0 ≤ M.massInner (A x) x := by
    intro x
    obtain ⟨m, -, h1, -⟩ := slbd_form_bounds (Λ := max 1 C₀) (le_max_left _ _) (le_max_right _ _)
      hα hα1 hAs hAN hAo x
    exact (mul_nonneg hc.le (mInner_self_nonneg _)).trans h1
  have hdom : ∀ w, δ * M.massInner (B w) (B w) + M.massInner (A (H w)) (H w) ≤
      M.massInner (B w) w := by
    intro w
    have h1 := hL.mono (w, -B w)
    rw [hrel] at h1
    simp only [lfpx_mInner_neg_right, lfpx_mInner_neg_left, neg_neg] at h1
    rw [mInner_comm (H w), mInner_comm w] at h1
    linarith
  refine ⟨fun u w => ?_, hdom, fun w => ?_, fun p hp hp0 => ?_⟩
  · have h1 := hL.sym (u, -B u) (w, -B w)
    rw [hrel, hrel] at h1
    simp only [lfpx_mInner_neg_right, lfpx_mInner_neg_left] at h1
    rw [hAs] at h1
    linarith
  · have h1 := hdom w
    have h2 := hpos (H w)
    have h3 := mInner_self_nonneg (M := M) (w - δ • B w)
    rw [mInner_sub_left, mInner_sub_right, mInner_sub_right, mInner_smul_left, mInner_smul_left,
      mInner_smul_right, mInner_smul_right, mInner_comm w (B w)] at h3
    have h4 : δ * (δ * M.massInner (B w) (B w)) ≤ δ * M.massInner (B w) w :=
      mul_le_mul_of_nonneg_left (by linarith) hδ.le
    rw [inv_mul_eq_div, le_div_iff₀ hδ]
    linarith
  · set β := α / (1 + α * b) with hβ
    have hden : 0 < 1 + α * b := by positivity
    have hβe : β * (1 + α * b) = α := div_mul_cancel₀ _ hden.ne'
    set m := (L (p, 0)).1 with hm
    have h0 : L (p, 0) = (m, 0) := Prod.ext rfl hp0
    have h1 : L (p, -(β • p)) = ((1 - β * b) • m, -A ((1 - β * b) • m)) := by
      have h2 : ((p, -(β • p)) : Conf ι ν × Conf ι ν) = (p, 0) - β • (0, p) := by
        rw [Prod.smul_mk, smul_zero, Prod.mk_sub_mk, sub_zero, zero_sub]
      rw [h2, map_sub, map_smul, hL.shift p hp0, h0, map_smul, hAN m hp, smul_smul, Prod.smul_mk,
        Prod.mk_sub_mk, zero_sub, smul_smul, sub_smul, one_smul]
      congr 3
      linear_combination hβe
    have h2 : L (0, B p - β • p) =
        ((1 - β * b) • m - H p, -A ((1 - β * b) • m - H p)) := by
      have h3 : ((0, B p - β • p) : Conf ι ν × Conf ι ν) = (p, -(β • p)) - (p, -B p) := by
        rw [Prod.mk_sub_mk, sub_self]
        congr 1
        abel
      rw [h3, map_sub, h1, hrel, Prod.mk_sub_mk, map_sub A]
      congr 1
      abel
    have h3 := hL.mono (0, B p - β • p)
    rw [h2] at h3
    simp only [mInner_zero_left, zero_add, lfpx_mInner_neg_right] at h3
    have h4 := hpos ((1 - β * b) • m - H p)
    rw [mInner_comm] at h4
    have h5 := mInner_self_nonneg (M := M) (B p - β • p)
    have h6 : M.massInner (B p - β • p) (B p - β • p) = 0 := by
      refine le_antisymm ?_ h5
      by_contra hne
      have := mul_pos hδ (not_le.1 hne)
      linarith
    exact sub_eq_zero.1 (mInner_self_eq_zero.1 h6)

/-- A slope operator is bounded. -/
theorem lfpx_op_bound {N : Submodule ℝ (Conf ι ν)} {A : Conf ι ν →ₗ[ℝ] Conf ι ν} {α c C₀ : ℝ}
    (hc : 0 < c) (hα : 0 < α) (hα1 : α ≤ 1) (hA : M.SlopeLike N A α c C₀) (w : Conf ι ν) :
    M.massNorm (A w) ≤ max 1 C₀ * M.massNorm w := by
  obtain ⟨hAs, hAN, hAo⟩ := hA
  set Λ := max 1 C₀ with hΛ
  have hΛ1 : 1 ≤ Λ := le_max_left _ _
  have hΛ0 : 0 < Λ := by linarith
  have key : ∀ x, 0 ≤ M.massInner (A x) x ∧ M.massInner (A x) x ≤ Λ * M.massInner x x := by
    intro x
    obtain ⟨m, -, h1, h2⟩ := slbd_form_bounds (Λ := Λ) hΛ1 (le_max_right _ _) hα hα1 hAs hAN hAo x
    exact ⟨(mul_nonneg hc.le (mInner_self_nonneg _)).trans h1, h2⟩
  have h1 := (key (Λ • w - A w)).1
  rw [map_sub, map_smul, mInner_sub_left, mInner_sub_right, mInner_sub_right, mInner_smul_left,
    mInner_smul_left, mInner_smul_right, mInner_smul_right, hAs (A w) w] at h1
  have h2 := (key (A w)).2
  have h3 := (key w).2
  have h4 : Λ * M.massInner (A w) (A w) ≤ Λ * (Λ * M.massInner (A w) w) := by linarith
  have h5 := le_of_mul_le_mul_left h4 hΛ0
  have h6 : Λ * M.massInner (A w) w ≤ Λ * (Λ * M.massInner w w) :=
    mul_le_mul_of_nonneg_left h3 hΛ0.le
  refine le_of_sq_le_sq ?_ (mul_nonneg hΛ0.le (rate_massNorm_nonneg _))
  rw [mul_pow, rate_massNorm_sq, rate_massNorm_sq]
  linarith

/-- The slopes of the preimages of leaves have a uniform lower bound on the orthogonal complement of the
vectors that arrive in the flat space, when these vectors form spaces of constant dimension. -/
theorem lfpx_lower {E : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν} {x₀ y₀ : Conf ι ν × Conf ι ν}
    {b δ c C₀ : ℝ} (hb : 0 < b) (hδ : 0 < δ) (hc : 0 < c) (hE : ContDiffAt ℝ 2 E x₀)
    (hE0 : E x₀ = y₀) (hgood : ∀ᶠ x in 𝓝 x₀, LfpxGood M b δ (fderiv ℝ E x))
    {N P : Conf ι ν × Conf ι ν → Submodule ℝ (Conf ι ν)}
    (hP : ∀ᶠ x in 𝓝 x₀, ∀ p, p ∈ P x ↔
      (fderiv ℝ E x (p, 0)).1 ∈ N (E x) ∧ (fderiv ℝ E x (p, 0)).2 = 0)
    (hcl : ∀ (y : ℕ → Conf ι ν × Conf ι ν) (w : ℕ → Conf ι ν) (w₀ : Conf ι ν),
      Tendsto y atTop (𝓝 y₀) → (∀ n, w n ∈ N (y n)) → Tendsto w atTop (𝓝 w₀) → w₀ ∈ N y₀)
    (hr : ∀ᶠ x in 𝓝 x₀, Module.finrank ℝ (P x) = Module.finrank ℝ (P x₀)) :
    ∃ c' > (0 : ℝ), ∀ᶠ x in 𝓝 x₀, ∀ (A B H : Conf ι ν →ₗ[ℝ] Conf ι ν) (α : ℝ), 0 < α → α ≤ 1 →
      M.SlopeLike (N (E x)) A α c C₀ → (∀ w, fderiv ℝ E x (w, -B w) = (H w, -A (H w))) →
      ∀ w, (∀ m ∈ P x, M.massInner w m = 0) → c' * M.massInner w w ≤ M.massInner (B w) w := by
  by_contra hcon
  push Not at hcon
  obtain ⟨d, hd⟩ : ∃ d, Module.finrank ℝ (P x₀) = d := ⟨_, rfl⟩
  rw [hd] at hr
  -- states near `x₀` with a unit vector on which the form of the slope is small
  have hstep : ∀ n : ℕ, ∃ (x : Conf ι ν × Conf ι ν) (e : Fin d → Conf ι ν) (w v m : Conf ι ν),
      dist x x₀ < 1 / ((n : ℝ) + 1) ∧ (∀ i, e i ∈ P x) ∧
      (∀ i j, M.massInner (e i) (e j) = if i = j then 1 else 0) ∧
      (∀ i, M.massInner w (e i) = 0) ∧ M.massInner w w = 1 ∧ m ∈ N (E x) ∧
      (∀ p ∈ P x, (fderiv ℝ E x (p, 0)).1 ∈ N (E x) ∧ (fderiv ℝ E x (p, 0)).2 = 0) ∧
      δ * M.massInner v v ≤ 1 / ((n : ℝ) + 1) ∧
      M.massInner (fderiv ℝ E x (w, -v)).1 (fderiv ℝ E x (w, -v)).2 ≤ 0 ∧
      c * M.massInner ((fderiv ℝ E x (w, -v)).1 - m) ((fderiv ℝ E x (w, -v)).1 - m) ≤
        1 / ((n : ℝ) + 1) := by
    intro n
    have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨x, ⟨A, B, H, α, hα, hα1, hA, hrel, w, hort, hlt⟩, hg, hPx, hrx, hdist⟩ :=
      ((hcon _ hn).and_eventually (hgood.and (hP.and (hr.and (ball_mem_nhds x₀ hn))))).exists
    obtain ⟨e, he, hon⟩ := lfpx_exists_basis (P x) hrx
    obtain ⟨-, hdom, -, -⟩ := lfpx_slope hb hδ hc hα hα1 hg hA hrel
    obtain ⟨hAs, hAN, hAo⟩ := hA
    have hform := slbd_form_bounds (Λ := max 1 C₀) (le_max_left _ _) (le_max_right _ _)
      hα hα1 hAs hAN hAo
    have hpos : ∀ z, 0 ≤ M.massInner (A z) z := by
      intro z
      obtain ⟨m, -, h1, -⟩ := hform z
      exact (mul_nonneg hc.le (mInner_self_nonneg _)).trans h1
    have hw0 : w ≠ 0 := by
      rintro rfl
      simp at hlt
    have hww : 0 < M.massInner w w := mInner_self_pos hw0
    set t := (√(M.massInner w w))⁻¹ with ht
    have htt : t * t * M.massInner w w = 1 := by
      rw [ht, ← mul_inv, Real.mul_self_sqrt hww.le, inv_mul_cancel₀ hww.ne']
    have ht0 : 0 < t * t := by
      have : 0 < t := inv_pos.2 (Real.sqrt_pos.2 hww)
      positivity
    have hBw : M.massInner (B (t • w)) (t • w) ≤ 1 / ((n : ℝ) + 1) := by
      rw [map_smul, mInner_smul_left, mInner_smul_right, ← mul_assoc]
      calc t * t * M.massInner (B w) w ≤ t * t * (1 / ((n : ℝ) + 1) * M.massInner w w) :=
            mul_le_mul_of_nonneg_left hlt.le ht0.le
        _ = 1 / ((n : ℝ) + 1) * (t * t * M.massInner w w) := by ring
        _ = 1 / ((n : ℝ) + 1) := by rw [htt, mul_one]
    obtain ⟨m, hm, h1, -⟩ := hform (H (t • w))
    have h2 := hdom (t • w)
    have h3 := hpos (H (t • w))
    have h4 := mul_nonneg hδ.le (mInner_self_nonneg (M := M) (B (t • w)))
    refine ⟨x, e, t • w, B (t • w), m, hdist, he, hon, fun i => ?_, ?_, hm,
      fun p hp => (hPx p).1 hp, by linarith, ?_, ?_⟩
    · rw [mInner_smul_left, hort _ (he i), mul_zero]
    · rw [mInner_smul_left, mInner_smul_right, ← mul_assoc, htt]
    · rw [hrel, lfpx_mInner_neg_right, mInner_comm]
      linarith
    · rw [hrel]
      linarith
  choose x e w v m h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 using hstep
  have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  -- the orthonormal families have a convergent subsequence
  set Z : Set ((Fin d → Conf ι ν) × Conf ι ν) :=
    (⋂ i, ⋂ j, {z | M.massInner (z.1 i) (z.1 j) = if i = j then 1 else 0}) ∩
      ((⋂ i, {z | M.massInner z.2 (z.1 i) = 0}) ∩ {z | M.massInner z.2 z.2 = 1}) with hZ
  have hZm : ∀ z, z ∈ Z ↔ (∀ i j, M.massInner (z.1 i) (z.1 j) = if i = j then 1 else 0) ∧
      (∀ i, M.massInner z.2 (z.1 i) = 0) ∧ M.massInner z.2 z.2 = 1 := by
    intro z
    simp only [hZ, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  have hZcl : IsClosed Z := by
    refine (isClosed_iInter fun i => isClosed_iInter fun j => ?_).inter
      ((isClosed_iInter fun i => ?_).inter ?_)
    · exact isClosed_eq (lfpx_continuous_mInner.comp
        (f := fun z : (Fin d → Conf ι ν) × Conf ι ν => (z.1 i, z.1 j)) (by fun_prop))
        continuous_const
    · exact isClosed_eq (lfpx_continuous_mInner.comp
        (f := fun z : (Fin d → Conf ι ν) × Conf ι ν => (z.2, z.1 i)) (by fun_prop))
        continuous_const
    · exact isClosed_eq (lfpx_continuous_mInner.comp
        (f := fun z : (Fin d → Conf ι ν) × Conf ι ν => (z.2, z.2)) (by fun_prop))
        continuous_const
  have hZc : IsCompact Z := by
    obtain ⟨K, hK, hK1, -⟩ := lfpx_norm_comp M
    have hunit : ∀ u : Conf ι ν, M.massInner u u = 1 → ‖u‖ ≤ K := by
      intro u hu
      have := hK1 u
      rwa [massNorm, hu, Real.sqrt_one, mul_one] at this
    refine (isCompact_closedBall (0 : (Fin d → Conf ι ν) × Conf ι ν) K).of_isClosed_subset hZcl ?_
    intro z hz
    obtain ⟨hz1, -, hz3⟩ := (hZm z).1 hz
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le ((pi_norm_le_iff_of_nonneg hK.le).2 fun i => hunit _ ?_) (hunit _ hz3)
    rw [hz1, ite_eq_left rfl]
  obtain ⟨⟨e', w'⟩, hlimZ, φ, hφ, hlim⟩ := hZc.tendsto_subseq (x := fun n => (e n, w n))
    fun n => (hZm _).2 ⟨h3 n, h4 n, h5 n⟩
  obtain ⟨hon', hort', hw1⟩ := (hZm _).1 hlimZ
  simp only at hon' hort' hw1
  have hφt := hφ.tendsto_atTop
  have hlime : ∀ i, Tendsto (fun n => e (φ n) i) atTop (𝓝 (e' i)) := fun i =>
    (tendsto_pi_nhds.1 ((continuous_fst.tendsto (e', w')).comp hlim)) i
  have hlimw : Tendsto (fun n => w (φ n)) atTop (𝓝 w') :=
    (continuous_snd.tendsto (e', w')).comp hlim
  have hεφ : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) := hε.comp hφt
  have hxlim : Tendsto (fun n => x (φ n)) atTop (𝓝 x₀) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (h1 (φ n)).le) hεφ
  have hElim : Tendsto (fun n => E (x (φ n))) atTop (𝓝 y₀) := by
    have := hE.continuousAt.tendsto.comp hxlim
    rwa [hE0] at this
  have hLlim : Tendsto (fun n => fderiv ℝ E (x (φ n))) atTop (𝓝 (fderiv ℝ E x₀)) :=
    ((hE.fderiv_right (m := 1) (by norm_num)).continuousAt.tendsto).comp hxlim
  have happ : ∀ (ξ : ℕ → Conf ι ν × Conf ι ν) (ξ₀ : Conf ι ν × Conf ι ν), Tendsto ξ atTop (𝓝 ξ₀) →
      Tendsto (fun n => fderiv ℝ E (x (φ n)) (ξ n)) atTop (𝓝 (fderiv ℝ E x₀ ξ₀)) :=
    fun ξ ξ₀ hξ => (isBoundedBilinearMap_apply.continuous.tendsto (fderiv ℝ E x₀, ξ₀)).comp
      (hLlim.prodMk_nhds hξ)
  have hPx₀ := hP.self_of_nhds
  rw [hE0] at hPx₀
  -- limits of vectors that arrive in the flat space arrive in the flat space
  have he' : ∀ i, e' i ∈ P x₀ := by
    intro i
    have h11 : Tendsto (fun n => fderiv ℝ E (x (φ n)) (e (φ n) i, 0)) atTop
        (𝓝 (fderiv ℝ E x₀ (e' i, 0))) :=
      happ _ _ ((hlime i).prodMk_nhds tendsto_const_nhds)
    refine (hPx₀ _).2 ⟨hcl _ _ _ hElim (fun n => (h7 (φ n) _ (h2 (φ n) i)).1)
      ((continuous_fst.tendsto _).comp h11), ?_⟩
    refine tendsto_nhds_unique ((continuous_snd.tendsto _).comp h11) ?_
    refine tendsto_const_nhds.congr fun n => ?_
    exact (h7 (φ n) _ (h2 (φ n) i)).2.symm
  -- the slopes of the unit vectors tend to zero
  have hvlim : Tendsto (fun n => v (φ n)) atTop (𝓝 0) := by
    refine lfpx_tendsto_zero (M := M) (squeeze_zero (fun n => mInner_self_nonneg _)
      (g := fun n => δ⁻¹ * (1 / ((φ n : ℝ) + 1))) (fun n => ?_) ?_)
    · rw [inv_mul_eq_div, le_div_iff₀ hδ, mul_comm]
      exact h8 (φ n)
    · simpa using hεφ.const_mul δ⁻¹
  have hDlim : Tendsto (fun n => fderiv ℝ E (x (φ n)) (w (φ n), -v (φ n))) atTop
      (𝓝 (fderiv ℝ E x₀ (w', 0))) := by
    refine happ _ _ (hlimw.prodMk_nhds ?_)
    simpa using hvlim.neg
  have hpair : M.massInner (fderiv ℝ E x₀ (w', 0)).1 (fderiv ℝ E x₀ (w', 0)).2 ≤ 0 :=
    le_of_tendsto' ((lfpx_continuous_mInner.tendsto _).comp hDlim) fun n => h9 (φ n)
  have hsnd := hgood.self_of_nhds.snd_zero w' hpair
  have hmlim : Tendsto (fun n => m (φ n)) atTop (𝓝 (fderiv ℝ E x₀ (w', 0)).1) := by
    have h11 : Tendsto (fun n => (fderiv ℝ E (x (φ n)) (w (φ n), -v (φ n))).1 - m (φ n)) atTop
        (𝓝 0) := by
      refine lfpx_tendsto_zero (M := M) (squeeze_zero (fun n => mInner_self_nonneg _)
        (g := fun n => c⁻¹ * (1 / ((φ n : ℝ) + 1))) (fun n => ?_) ?_)
      · rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
        exact h10 (φ n)
      · simpa using hεφ.const_mul c⁻¹
    simpa using ((continuous_fst.tendsto _).comp hDlim).sub h11
  have hw'P : w' ∈ P x₀ :=
    (hPx₀ _).2 ⟨hcl _ _ _ hElim (fun n => h6 (φ n)) hmlim, hsnd⟩
  have hw'0 := lfpx_eq_zero_of_orthogonal hd he' hon' hw'P hort'
  rw [hw'0, mInner_zero_left] at hw1
  exact zero_ne_one hw1

/-! ### The preimage of a leaf -/

/-- The local inverse of the state at the time `b`. -/
theorem lfpx_local_inverse {E : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν}
    {x₀ y₀ : Conf ι ν × Conf ι ν} (hE : ContDiffAt ℝ 2 E x₀) (hE0 : E x₀ = y₀)
    (hinj : Function.Injective (fderiv ℝ E x₀)) :
    ∃ G : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν, G y₀ = x₀ ∧ ContDiffAt ℝ 2 G y₀ ∧
      (∀ᶠ x in 𝓝 x₀, G (E x) = x) ∧ ∀ᶠ y in 𝓝 y₀, E (G y) = y := by
  subst hE0
  let e : (Conf ι ν × Conf ι ν) ≃L[ℝ] (Conf ι ν × Conf ι ν) := (LinearEquiv.ofInjectiveEndo
    (fderiv ℝ E x₀ : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν))
      hinj).toContinuousLinearEquiv
  have hd : HasFDerivAt E (e : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν)) x₀ :=
    (hE.differentiableAt two_ne_zero).hasFDerivAt
  have hs := hE.hasStrictFDerivAt hd two_ne_zero
  exact ⟨hE.localInverse hd two_ne_zero, hs.eventually_left_inverse.self_of_nhds,
    hE.to_localInverse hd two_ne_zero, hs.eventually_left_inverse, hs.eventually_right_inverse⟩

/-- The preimage of a graph whose slope is minus a nonnegative operator is a graph over a ball with a
comparable radius. -/
theorem lfpx_pull {E G : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν} {y : Conf ι ν × Conf ι ν}
    {b δ r K : ℝ} (hr : 0 < r) (hK : 0 < K) (hK1 : ∀ h : Conf ι ν, ‖h‖ ≤ K * M.massNorm h)
    (hK2 : ∀ h : Conf ι ν, M.massNorm h ≤ K * ‖h‖) {V : Conf ι ν → Conf ι ν}
    (hV : ContDiffOn ℝ 2 V (ball y.1 r)) (hV0 : V y.1 = y.2)
    (hG : ∀ q ∈ ball y.1 r, ContDiffAt ℝ 2 G (q, V q))
    (hEG : ∀ q ∈ ball y.1 r, E (G (q, V q)) = (q, V q))
    (hE : ∀ q ∈ ball y.1 r, DifferentiableAt ℝ E (G (q, V q)) ∧
      LfpxGood M b δ (fderiv ℝ E (G (q, V q))))
    (hneg : ∀ q ∈ ball y.1 r, ∀ h, M.massInner h (fderiv ℝ V q h) ≤ 0) :
    ∃ σ V' : Conf ι ν → Conf ι ν, ContDiffOn ℝ 2 V' (ball (G y).1 ((K * K)⁻¹ * r)) ∧
      V' (G y).1 = (G y).2 ∧ ∀ u ∈ ball (G y).1 ((K * K)⁻¹ * r), σ u ∈ ball y.1 r ∧
        G (σ u, V (σ u)) = (u, V' u) ∧ ∀ w, fderiv ℝ E (u, V' u) (w, fderiv ℝ V' u w) =
          (fderiv ℝ σ u w, fderiv ℝ V (σ u) (fderiv ℝ σ u w)) := by
  set g : Conf ι ν → Conf ι ν × Conf ι ν := fun q => G (q, V q) with hg
  have hKK : 0 < K * K := mul_pos hK hK
  have hVat : ∀ q ∈ ball y.1 r, ContDiffAt ℝ 2 V q := fun q hq =>
    hV.contDiffAt (isOpen_ball.mem_nhds hq)
  have hVd : ∀ q ∈ ball y.1 r, HasFDerivAt V (fderiv ℝ V q) q := fun q hq =>
    ((hVat q hq).differentiableAt two_ne_zero).hasFDerivAt
  have hgat : ∀ q ∈ ball y.1 r, ContDiffAt ℝ 2 g q := fun q hq =>
    ContDiffAt.comp q (g := G) (f := fun q => (q, V q)) (hG q hq)
      (contDiffAt_id.prodMk (hVat q hq))
  -- the derivative of the preimage of a point of the leaf
  have hrel : ∀ q ∈ ball y.1 r, ∀ h, fderiv ℝ E (g q) (fderiv ℝ g q h) = (h, fderiv ℝ V q h) := by
    intro q hq h
    have h1 : HasFDerivAt (fun q => E (g q)) ((fderiv ℝ E (g q)).comp (fderiv ℝ g q)) q :=
      HasFDerivAt.comp q (hE q hq).1.hasFDerivAt
        ((hgat q hq).differentiableAt two_ne_zero).hasFDerivAt
    have h2 : HasFDerivAt (fun q => E (g q))
        ((ContinuousLinearMap.id ℝ (Conf ι ν)).prod (fderiv ℝ V q)) q := by
      refine ((hasFDerivAt_id q).prodMk (hVd q hq)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hq] with q' hq'
      exact hEG q' hq'
    exact congrArg (fun L : Conf ι ν →L[ℝ] Conf ι ν × Conf ι ν => L h) (h1.unique h2)
  have hPon : ContDiffOn ℝ 2 (fun q => (g q).1) (ball y.1 r) := fun q hq =>
    (hgat q hq).fst.contDiffWithinAt
  have hPd : ∀ q ∈ ball y.1 r, ∀ h, fderiv ℝ (fun q => (g q).1) q h = (fderiv ℝ g q h).1 := by
    intro q hq h
    rw [(((hgat q hq).differentiableAt two_ne_zero).hasFDerivAt.fst).fderiv]
    rfl
  -- the position of the preimage does not contract
  have hexp : ∀ q ∈ ball y.1 r, ∀ h, ‖h‖ ≤ K * K * ‖fderiv ℝ (fun q => (g q).1) q h‖ := by
    intro q hq h
    have h1 := (hE q hq).2.fst_le (fderiv ℝ g q h)
    have h2 : fderiv ℝ E (G (q, V q)) (fderiv ℝ g q h) = (h, fderiv ℝ V q h) := hrel q hq h
    rw [h2] at h1
    have h3 := lfpx_massNorm_le (h1 (hneg q hq h))
    rw [hPd q hq h, mul_assoc]
    exact (hK1 h).trans (mul_le_mul_of_nonneg_left (h3.trans (hK2 _)) hK.le)
  obtain ⟨σ, hσ, hσ0, hσs⟩ := lfpx_exists_section hr hKK hPon hexp
  have hgy : g y.1 = G y := by rw [hg]; simp only; rw [hV0]
  simp only [hgy] at hσ hσ0 hσs
  have hrr : r / (K * K) = (K * K)⁻¹ * r := by rw [div_eq_mul_inv, mul_comm]
  rw [hrr] at hσ hσs
  have hσat : ∀ u ∈ ball (G y).1 ((K * K)⁻¹ * r), ContDiffAt ℝ 2 σ u := fun u hu =>
    hσ.contDiffAt (isOpen_ball.mem_nhds hu)
  have hV'at : ∀ u ∈ ball (G y).1 ((K * K)⁻¹ * r), ContDiffAt ℝ 2 (fun u => (g (σ u)).2) u :=
    fun u hu => (ContDiffAt.comp u (g := g) (f := σ) (hgat _ (hσs u hu).1) (hσat u hu)).snd
  have hpt : ∀ u ∈ ball (G y).1 ((K * K)⁻¹ * r), g (σ u) = (u, (g (σ u)).2) := fun u hu =>
    Prod.ext (hσs u hu).2 rfl
  refine ⟨σ, fun u => (g (σ u)).2, fun u hu => (hV'at u hu).contDiffWithinAt, ?_,
    fun u hu => ⟨(hσs u hu).1, hpt u hu, fun w => ?_⟩⟩
  · simp only
    rw [hσ0, hgy]
  · have hσd := ((hσat u hu).differentiableAt two_ne_zero).hasFDerivAt
    have h1 : HasFDerivAt (fun u => E (u, (g (σ u)).2)) ((fderiv ℝ E (u, (g (σ u)).2)).comp
        ((ContinuousLinearMap.id ℝ (Conf ι ν)).prod (fderiv ℝ (fun u => (g (σ u)).2) u))) u := by
      have h2 := (hE _ (hσs u hu).1).1.hasFDerivAt
      have h3 : G (σ u, V (σ u)) = (u, (g (σ u)).2) := hpt u hu
      rw [h3] at h2
      exact HasFDerivAt.comp u (g := E) (f := fun u => (u, (g (σ u)).2)) h2
        ((hasFDerivAt_id u).prodMk ((hV'at u hu).differentiableAt two_ne_zero).hasFDerivAt)
    have h2 : HasFDerivAt (fun u => E (u, (g (σ u)).2))
        ((fderiv ℝ σ u).prod ((fderiv ℝ V (σ u)).comp (fderiv ℝ σ u))) u := by
      refine (hσd.prodMk ((hVd _ (hσs u hu).1).comp u hσd)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hu] with u' hu'
      rw [← hpt u' hu']
      exact hEG _ (hσs u' hu').1
    exact congrArg (fun L : Conf ι ν →L[ℝ] Conf ι ν × Conf ι ν => L w) (h1.unique h2)

/-- A leaf through the state that is reached along a word gives a leaf through the initial state, with a
comparable radius and with uniform bounds for the slopes. -/
theorem leaf_prefix {S : Set (Conf ι ν × Conf ι ν)}
    {N : Conf ι ν × Conf ι ν → Submodule ℝ (Conf ι ν)} {x₀ y₀ : Conf ι ν × Conf ι ν} {c C₀ ρ : ℝ}
    (hc : 0 < c) (hρ : 0 < ρ) (hx : M.UStrict x₀.1) {cs : List M.Contact} {b : ℝ}
    (hw : AlongWord cs b x₀ y₀)
    (hcl : ∀ x ∈ Metric.ball y₀ ρ, ∀ (y : ℕ → Conf ι ν × Conf ι ν) (w : ℕ → Conf ι ν)
      (w₀ : Conf ι ν), Tendsto y atTop (𝓝 x) → (∀ n, w n ∈ N (y n)) → Tendsto w atTop (𝓝 w₀) →
        w₀ ∈ N x)
    (hr : ∀ᶠ x in 𝓝 x₀, Module.finrank ℝ (prefixSpace cs b N x) =
      Module.finrank ℝ (prefixSpace cs b N x₀)) :
    ∃ c' > (0 : ℝ), ∃ C' : ℝ, ∃ a > (0 : ℝ), ∃ r₀ > (0 : ℝ), ∀ᶠ x in 𝓝 x₀, ∀ r ∈ Ioo 0 r₀, ∀ y,
      AlongWord cs b x y → M.LeafAt S N c C₀ y r →
        M.LeafAt (prefixSet cs b S) (prefixSpace cs b N) c' C' x (a * r) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hzero : ∀ u w : Conf ι ν, M.massInner u w = 0 := fun u w => by simp [massInner]
    refine ⟨1, one_pos, 1, 1, one_pos, 1, one_pos, Eventually.of_forall fun x r hr y hy hleaf => ?_⟩
    obtain ⟨V, -, -, h⟩ := hleaf
    refine ⟨fun _ => x.2, contDiffOn_const, rfl, fun u _ => ⟨fun hmem => ?_, 0, 1, one_pos, le_rfl,
      fun w => Subsingleton.elim _ _, fun u w => ?_, fun u _ => Subsingleton.elim _ _,
      fun u _ => ?_⟩⟩
    · have h1 : (u, x.2) = x := Subsingleton.elim _ _
      rw [h1] at hmem
      have h2 : (y.1, V y.1) = y := Subsingleton.elim _ _
      have h3 := (h y.1 (mem_ball_self hr.1)).1
      rw [h2] at h3
      exact h3 (hmem y hy)
    · rw [hzero, hzero]
    · rw [hzero, hzero, mul_zero]
      exact ⟨le_rfl, le_rfl⟩
  obtain ⟨E, δ, hδ, hb, hE, hE0, hev⟩ := lfpx_setup hx hw
  obtain ⟨c', hc', hlow⟩ := lfpx_lower hb hδ hc hE hE0 (hev.mono fun x h => h.2.1)
    (hev.mono fun x h => h.2.2.2 N) (hcl y₀ (mem_ball_self hρ)) hr
  obtain ⟨K, hK, hK1, hK2⟩ := lfpx_norm_comp M
  obtain ⟨G, hG0, hG, hGE, hEG⟩ := lfpx_local_inverse hE hE0 hev.self_of_nhds.2.1.injective
  have hGt : Tendsto G (𝓝 y₀) (𝓝 x₀) := by
    have := hG.continuousAt.tendsto
    rwa [hG0] at this
  have hall := (hG.eventually (by decide)).and (hEG.and ((hGt.eventually hev).and
    (hGt.eventually hlow)))
  obtain ⟨ρ₂, hρ₂, hball⟩ := Metric.eventually_nhds_iff_ball.1 hall
  set R := K * (max 1 C₀ * K) with hR
  have hR0 : 0 < R := by
    have : 0 < max 1 C₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
    positivity
  refine ⟨c', hc', δ⁻¹, (K * K)⁻¹, by positivity, ρ₂ / (2 * (R + 1)), by positivity, ?_⟩
  have hEx : ∀ᶠ x in 𝓝 x₀, E x ∈ ball y₀ (ρ₂ / 2) :=
    hE.continuousAt.eventually (by rw [hE0]; exact ball_mem_nhds _ (half_pos hρ₂))
  filter_upwards [hev, hGE, hEx] with x hx1 hx2 hx3 r hrr y hy hleaf
  obtain rfl := (hx1.2.2.1 y).1 hy
  obtain ⟨V, hV, hV0, hVs⟩ := hleaf
  have hr0 : 0 < r := hrr.1
  -- the leaf stays in the small ball
  have hbd : ∀ q ∈ ball (E x).1 r, ‖fderiv ℝ V q‖ ≤ R := by
    intro q hq
    obtain ⟨-, A, α, hα, hα1, hA, hAs⟩ := hVs q hq
    refine ContinuousLinearMap.opNorm_le_bound _ hR0.le fun w => ?_
    rw [hA, norm_neg, hR, mul_assoc, mul_assoc]
    refine (hK1 _).trans (mul_le_mul_of_nonneg_left ?_ hK.le)
    exact (lfpx_op_bound hc hα hα1 hAs w).trans (mul_le_mul_of_nonneg_left (hK2 w)
      (zero_le_one.trans (le_max_left _ _)))
  have hmem : ∀ q ∈ ball (E x).1 r, (q, V q) ∈ ball y₀ ρ₂ := by
    intro q hq
    have h1 := (convex_ball (E x).1 r).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hV.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt two_ne_zero) hbd
      (mem_ball_self hr0) hq
    rw [mem_ball, dist_eq_norm] at hq
    have h2 : dist (q, V q) (E x) ≤ (R + 1) * r := by
      rw [dist_eq_norm, Prod.norm_def]
      refine max_le ?_ ?_
      · change ‖q - (E x).1‖ ≤ _
        nlinarith [mul_pos hR0 hr0]
      · change ‖V q - (E x).2‖ ≤ _
        rw [← hV0]
        have h3 := mul_le_mul_of_nonneg_left hq.le hR0.le
        nlinarith
    have h3 : (R + 1) * r < ρ₂ / 2 := by
      have h4 := hrr.2
      rw [lt_div_iff₀ (by positivity)] at h4
      linarith
    have h5 := dist_triangle (q, V q) (E x) y₀
    rw [mem_ball] at hx3 ⊢
    linarith
  obtain ⟨σ, V', hV', hV'0, hs⟩ := lfpx_pull (M := M) (E := E) (G := G) (b := b) (δ := δ) hr0 hK hK1
    hK2 hV hV0 (fun q hq => (hball _ (hmem q hq)).1) (fun q hq => (hball _ (hmem q hq)).2.1)
    (fun q hq => ⟨(hball _ (hmem q hq)).2.2.1.1, (hball _ (hmem q hq)).2.2.1.2.1⟩) (by
      intro q hq h
      obtain ⟨-, A, α, hα, hα1, hA, hAs, hAN, hAo⟩ := hVs q hq
      obtain ⟨m, -, h1, -⟩ := slbd_form_bounds (Λ := max 1 C₀) (le_max_left _ _) (le_max_right _ _)
        hα hα1 hAs hAN hAo h
      have h2 := (mul_nonneg hc.le (mInner_self_nonneg (M := M) (h - m))).trans h1
      rw [hA, lfpx_mInner_neg_right, mInner_comm]
      linarith)
  rw [hx2] at hV' hV'0 hs
  refine ⟨V', hV', hV'0, fun u hu => ?_⟩
  obtain ⟨hσu, hGu, hder⟩ := hs u hu
  obtain ⟨hnot, A, α, hα, hα1, hA, hAs⟩ := hVs _ hσu
  obtain ⟨-, hEu, ⟨-, hgood, halong, hspace⟩, hlowu⟩ := hball _ (hmem _ hσu)
  rw [hGu] at hEu hgood halong hspace hlowu
  rw [hEu] at halong hspace hlowu
  have hrel : ∀ w, fderiv ℝ E (u, V' u) (w, -(-(fderiv ℝ V' u : Conf ι ν →ₗ[ℝ] Conf ι ν)) w) =
      ((fderiv ℝ σ u : Conf ι ν →ₗ[ℝ] Conf ι ν) w,
        -A ((fderiv ℝ σ u : Conf ι ν →ₗ[ℝ] Conf ι ν) w)) := by
    intro w
    rw [LinearMap.neg_apply, neg_neg]
    exact (hder w).trans (by rw [hA]; rfl)
  obtain ⟨h1, -, h3, h4⟩ := lfpx_slope hb hδ hc hα hα1 hgood hAs hrel
  have hden : 0 < 1 + α * b := by positivity
  refine ⟨fun hS => hnot (hS _ ((halong _).2 rfl)), -(fderiv ℝ V' u : Conf ι ν →ₗ[ℝ] Conf ι ν),
    α / (1 + α * b), div_pos hα hden, ?_, fun w => ?_, h1, fun p hp => ?_, fun w hw => ⟨?_, h3 w⟩⟩
  · rw [div_le_one hden]
    nlinarith [mul_pos hα hb]
  · rw [LinearMap.neg_apply, neg_neg]
    rfl
  · obtain ⟨h5, h6⟩ := (hspace N p).1 hp
    exact h4 p h5 h6
  · exact hlowu A _ _ α hα hα1 hAs hrel w hw

end Model

end HardBallsBox
