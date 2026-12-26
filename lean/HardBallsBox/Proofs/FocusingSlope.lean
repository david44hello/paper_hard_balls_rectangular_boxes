-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.SlimDefs
public import HardBallsBox.Proofs.TwoPoint
public import HardBallsBox.Proofs.UniformWindow
public import HardBallsBox.Proofs.RankFamily
public import HardBallsBox.Proofs.AvoidingVolume
public import HardBallsBox.Proofs.AvoidingNull
public import HardBallsBox.Proofs.BalancedNeutral

/-!
# The slopes of the leaves with a fixed final position

The tangent vectors `(w, u)` that fix the final position form the graph `u = -A w` of a symmetric
operator. The velocity and the common translations are transported without kicks, so `A` is `1/T` on
their span. The pairing `⟨w, u⟩` does not decrease along the orbit and vanishes at the horizon, which
bounds `A` by the reciprocal of the first flight time. A sufficient window contracts the spatial part
of these vectors by a uniform factor, while the square of the spatial part decreases during the
window by at most `2 L ⟨w, A w⟩`. This gives the uniform positivity of `A` on the orthogonal
complement.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open Set Filter Topology
open scoped BigOperators

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### The velocity and the common translations are transported without kicks -/

theorem fslo_relVel_common (e : M.Symbol) {m : Conf ι ν} (hm : m ∈ M.commonSpace) :
    e.relVel m = 0 := by
  ext s
  rw [relVel_apply]
  by_cases hs : s ∈ M.box
  · simp [hm.1 s hs]
  · simp [e.parity s hs, hm.2 s hs e.i e.j]

theorem fslo_mem_flat {V p : Conf ι ν} :
    p ∈ M.flatSpace V ↔ ∃ a : ℝ, ∃ m ∈ M.commonSpace, p = a • V + m := by
  rw [flatSpace, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, m, hm, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact ⟨a, m, hm, rfl⟩
  · rintro ⟨a, m, hm, rfl⟩
    exact ⟨a • V, Submodule.mem_span_singleton.2 ⟨a, rfl⟩, m, hm, rfl⟩

theorem fslo_out_flat (c : M.Contact) (q : Conf ι ν) {V p : Conf ι ν} (hp : p ∈ M.flatSpace V) :
    c.out q p ∈ M.flatSpace (c.out q V) := by
  obtain ⟨a, m, hm, rfl⟩ := fslo_mem_flat.1 hp
  refine fslo_mem_flat.2 ⟨a, m, hm, ?_⟩
  have h1 : c.out q m = m := by
    rw [c.out_eq, fslo_relVel_common c.e hm, inner_zero_right, mul_zero, zero_smul, sub_zero]
  have h2 : c.out q (a • V + m) = a • c.out q V + c.out q m := by
    simp only [Contact.out, map_add, map_smul]
  rw [h2, h1]

theorem fslo_kick_flat (c : M.Contact) (q : Conf ι ν) {V p : Conf ι ν} (hp : p ∈ M.flatSpace V)
    (h : inner ℝ (c.rel q) (c.e.relVel V) ≠ 0) : c.kick q V p = 0 := by
  obtain ⟨a, m, hm, rfl⟩ := fslo_mem_flat.1 hp
  refine kick_eq_zero c q V _ ((contactVar_eq_zero_iff c q V _ h).2 ?_)
  rw [map_add, map_smul, fslo_relVel_common c.e hm, add_zero]
  exact Submodule.mem_span_singleton.2 ⟨a, rfl⟩

/-- On multiples of a vector in the span of the velocity and of the common translations the tangent
map of a segment is that of a free flight. -/
theorem fslo_tangentMap_flat (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → ∀ p ∈ M.flatSpace V, ∃ p' : Conf ι ν, ∀ α β : ℝ,
      tangentMap q V s l (α • p, β • p) = ((α + totalTime s l * β) • p', β • p') := by
  induction l with
  | nil =>
    intro q V s _ p _
    refine ⟨p, fun α β => ?_⟩
    rw [tangentMap_nil, freeMap_apply, stab_totalTime_nil, smul_smul, ← add_smul]
  | cons a l ih =>
    intro q V s hF p hp
    obtain ⟨_, _, _, h4, h5⟩ := hF
    obtain ⟨p', hp'⟩ := ih _ _ _ h5 _ (fslo_out_flat a.1 (q + s • V) hp)
    refine ⟨p', fun α β => ?_⟩
    have hout : ∀ γ : ℝ, a.1.out (q + s • V) (γ • p) = γ • a.1.out (q + s • V) p := fun γ =>
      map_smul (a.1.e.refl _) γ p
    rw [tangentMap_cons, smul_smul, ← add_smul, hout, hout, map_smul,
      fslo_kick_flat a.1 _ hp h4.ne, smul_zero, add_zero, hp', totalTime_cons]
    congr 2
    ring

/-! ### The tangent map does not see common translations -/

theorem fslo_tangent_congr (c : M.Contact) {q V q' V' : Conf ι ν} (hq : Rfam.SameRel M q q')
    (hV : Rfam.SameRel M V V') : c.tangent q V = c.tangent q' V' := by
  have h1 : c.hitVar q V = c.hitVar q' V' := by
    rw [Contact.hitVar, Contact.hitVar, hq.rel c, hV c.e]
  have h2 : c.contactVar q V = c.contactVar q' V' := by
    rw [Contact.contactVar, Contact.contactVar, h1, hV c.e]
  have h3 : c.kick q V = c.kick q' V' := by
    rw [Contact.kick, Contact.kick, h2, hq.rel c, hV c.e]
  rw [Contact.tangent, Contact.tangent, h3, hq.rel c]

theorem fslo_tangentMap_congr (l : List (M.Contact × ℝ)) : ∀ (q V q' V' : Conf ι ν) (s : ℝ),
    Rfam.SameRel M q q' → Rfam.SameRel M V V' → tangentMap q V s l = tangentMap q' V' s l := by
  induction l with
  | nil => intro q V q' V' s _ _; rfl
  | cons a l ih =>
    intro q V q' V' s hq hV
    have hf := hq.flight hV s
    rw [tangentMap, tangentMap, fslo_tangent_congr a.1 hf hV, ih _ _ _ _ _ hf (hf.out hV a.1)]

/-! ### The growth of the spatial part -/

/-- The square of the spatial part grows at least linearly, at the rate given by the pairing at the
start. -/
theorem fslo_growth (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → ∀ p w : Conf ι ν,
      M.massInner p p + 2 * totalTime s l * M.massInner p w ≤
        M.massInner (tangentMap q V s l (p, w)).1 (tangentMap q V s l (p, w)).1 := by
  have hexp : ∀ (s : ℝ) (p w : Conf ι ν), M.massInner (p + s • w) (p + s • w) =
      M.massInner p p + 2 * s * M.massInner p w + s ^ 2 * M.massInner w w := by
    intro s p w
    simp only [mInner_add_left, mInner_add_right, mInner_smul_left, mInner_smul_right]
    rw [mInner_comm w p]
    ring
  induction l with
  | nil =>
    intro q V s _ p w
    rw [tangentMap_nil, freeMap_apply, stab_totalTime_nil]
    simp only
    rw [hexp]
    have := mul_nonneg (sq_nonneg s) (mInner_self_nonneg (M := M) w)
    linarith
  | cons a l ih =>
    intro q V s hF p w
    obtain ⟨hs, _, h3, h4, h5⟩ := hF
    have hT := h5.totalTime_pos
    have h6 := ih _ _ _ h5 (a.1.out (q + s • V) (p + s • w))
      (a.1.out (q + s • V) w + a.1.kick (q + s • V) V (p + s • w))
    rw [← tangentMap_cons, mInner_add_right (a.1.out (q + s • V) (p + s • w)),
      mInner_out _ _ _ _ h3.1, mInner_out _ _ _ _ h3.1, hexp, mInner_add_left p,
      mInner_smul_left] at h6
    have h7 := mul_nonneg hT.le (kick_nonneg a.1 (q + s • V) V (p + s • w) h3.1 h4)
    have h8 := mInner_self_nonneg (M := M) w
    have h9 := mul_nonneg (sq_nonneg s) h8
    have h10 := mul_nonneg hT.le (mul_nonneg hs.le h8)
    rw [totalTime_cons]
    refine le_trans ?_ h6
    linarith

/-! ### The slope of the graph with a fixed final position -/

/-- The tangent vectors that fix the final position form the graph of a symmetric operator. -/
theorem fslo_exists_slope {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)}
    (hF : Follows q V s l) :
    ∃ A : Conf ι ν →ₗ[ℝ] Conf ι ν, (∀ w u, (tangentMap q V s l (w, u)).1 = 0 ↔ u = -A w) ∧
      ∀ u w, M.massInner (A u) w = M.massInner u (A w) := by
  set B : Conf ι ν →ₗ[ℝ] Conf ι ν :=
    (LinearMap.fst ℝ _ _).comp ((tangentMap q V s l).comp (LinearMap.inl ℝ _ _)) with hB
  set P : Conf ι ν →ₗ[ℝ] Conf ι ν :=
    (LinearMap.fst ℝ _ _).comp ((tangentMap q V s l).comp (LinearMap.inr ℝ _ _)) with hP
  have hsum : ∀ w u, (tangentMap q V s l (w, u)).1 = B w + P u := fun w u => by
    rw [tangentMap_split]; rfl
  have hinj : Function.Injective P := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h1 : (tangentMap q V s l (0, u)).1 = 0 := hu
    have h2 := tangentMap_monotone l q V s hF (0, u)
    simp only [h1, mInner_zero_left, zero_add] at h2
    by_contra hu0
    have h3 := mul_pos hF.pos (mInner_self_pos (M := M) hu0)
    linarith
  set e := LinearEquiv.ofInjectiveEndo P hinj with he
  have hPe : ∀ y, P (e.symm y) = y := fun y => e.apply_symm_apply y
  have hiff : ∀ w u, (tangentMap q V s l (w, u)).1 = 0 ↔ u = -(e.symm.toLinearMap.comp B) w := by
    intro w u
    rw [hsum]
    constructor
    · intro h
      refine hinj ?_
      rw [map_neg, LinearMap.comp_apply]
      change P u = -P (e.symm (B w))
      rw [hPe]
      exact eq_neg_of_add_eq_zero_right h
    · rintro rfl
      rw [map_neg, LinearMap.comp_apply]
      change B w + -P (e.symm (B w)) = 0
      rw [hPe, add_neg_cancel]
  refine ⟨e.symm.toLinearMap.comp B, hiff, fun u w => ?_⟩
  have h1 := tangentMap_symplectic l q V s hF (u, -(e.symm.toLinearMap.comp B) u)
    (w, -(e.symm.toLinearMap.comp B) w)
  rw [(hiff u _).2 rfl, (hiff w _).2 rfl, mInner_zero_left, mInner_zero_right] at h1
  simp only [← neg_one_smul ℝ ((e.symm.toLinearMap.comp B) _), mInner_smul_left,
    mInner_smul_right] at h1
  linarith

/-- The derivative of the two-point coordinates maps `(w, u)` to `(w, -w)` exactly when the final
position does not change. -/
theorem fslo_fderiv_iff [Nonempty ι] {x : Conf ι ν × Conf ι ν} (hx : M.UStrict x.1) {s : ℝ}
    {l : List (M.Contact × ℝ)} (hF : Follows x.1 x.2 s l) (w u : Conf ι ν) :
    fderiv ℝ (twoPoint M (totalTime s l)) x (w, u) = (w, -w) ↔
      (tangentMap x.1 x.2 s l (w, u)).1 = 0 := by
  obtain ⟨L, hL, hL'⟩ := Twop.hasFDerivAt_twoPoint hx hF
  rw [hL.fderiv, hL', Prod.mk.injEq]
  constructor
  · rintro ⟨-, h⟩
    rw [sub_eq_iff_eq_add] at h
    rw [h, neg_add_cancel]
  · intro h
    rw [h, zero_sub]
    exact ⟨rfl, rfl⟩

/-! ### The orthogonal complement -/

theorem fslo_common_mem [Nonempty ι] (b : EuclideanSpace ℝ (Fin ν)) :
    Avoi.common M b ∈ M.commonSpace := by
  refine ⟨fun t ht i => ?_, fun t ht i j => ?_⟩
  · rw [Avoi.common_apply, ite_eq_left ht]
  · rw [Avoi.common_apply, Avoi.common_apply]

/-- A vector orthogonal to the common translations has zero total momentum along the axes without
walls. -/
theorem fslo_mem_velSpace [Nonempty ι] {w : Conf ι ν} (h : ∀ m ∈ M.commonSpace, M.massInner w m = 0) :
    w ∈ M.velSpace := by
  intro s hs
  have h1 := h _ (fslo_common_mem (EuclideanSpace.single s (1 : ℝ)))
  have h2 : ∀ i, Avoi.common M (EuclideanSpace.single s (1 : ℝ)) i =
      EuclideanSpace.single s (1 : ℝ) := by
    intro i
    ext t
    rw [Avoi.common_apply]
    by_cases ht : t ∈ M.box
    · have hts : t ≠ s := fun h => hs (h ▸ ht)
      simp [ht, hts]
    · simp [ht]
  rw [← h1]
  unfold massInner
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h2, EuclideanSpace.inner_single_right]
  simp

/-- The velocity without the common drift lies in the span of the velocity and of the common
translations. -/
theorem fslo_internal_mem [Nonempty ι] (V : Conf ι ν) :
    (M.internal V : Conf ι ν) ∈ M.flatSpace V := by
  obtain ⟨m, hm⟩ := Avoi.internal_add_common (M := M) V
  refine fslo_mem_flat.2 ⟨1, -Avoi.common M m, M.commonSpace.neg_mem (fslo_common_mem m), ?_⟩
  rw [one_smul, ← sub_eq_add_neg]
  exact eq_sub_of_add_eq hm.symm

/-! ### The bounds -/

/-- The upper bound of the slope by the reciprocal of a lower bound of the first flight time. -/
theorem fslo_upper {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows q V s l)
    {δ : ℝ} (hδ : 0 < δ) (hs : δ ≤ s) {w y : Conf ι ν}
    (h : (tangentMap q V s l (w, -y)).1 = 0) :
    M.massInner y w ≤ δ⁻¹ * M.massInner w w := by
  have h1 := tangentMap_monotone l q V s hF (w, -y)
  rw [h, mInner_zero_left] at h1
  simp only [← neg_one_smul ℝ y, mInner_smul_left, mInner_smul_right] at h1
  have h2 := mul_le_mul_of_nonneg_right hs (mInner_self_nonneg (M := M) y)
  have h3 : δ * M.massInner y y ≤ M.massInner w y := by linarith
  have h4 := mInner_self_nonneg (M := M) (w - δ • y)
  simp only [mInner_sub_left, mInner_sub_right, mInner_smul_left, mInner_smul_right] at h4
  rw [mInner_comm y w] at h4 ⊢
  have h5 := mul_le_mul_of_nonneg_left h3 hδ.le
  rw [inv_mul_eq_div, le_div_iff₀ hδ]
  linarith

/-- The lower bound of the slope by a window in which the spatial part is contracted. -/
theorem fslo_lower {q V : Conf ι ν} {s s' : ℝ} {l l' : List (M.Contact × ℝ)}
    (hF : Follows q V s l) (hF' : Follows q V s' l') (hlt : totalTime s' l' < totalTime s l)
    {θ : ℝ} {w y : Conf ι ν} (h : (tangentMap q V s l (w, -y)).1 = 0)
    (hwin : M.massInner (tangentMap q V s' l' (w, -y)).1 (tangentMap q V s' l' (w, -y)).2 ≤ 0 →
      M.massNorm (tangentMap q V s' l' (w, -y)).1 ≤ θ * M.massNorm w) :
    (1 - θ ^ 2) / (2 * totalTime s' l') * M.massInner w w ≤ M.massInner y w := by
  have hL := hF'.totalTime_pos
  obtain ⟨r, k, hk, hcomp⟩ := exists_rest l' _ _ _ _ _ hF' hF hlt
  rw [hcomp] at h
  have h1 := tangentMap_monotone k _ _ _ hk (tangentMap q V s' l' (w, -y))
  rw [h, mInner_zero_left] at h1
  have h2 := mul_nonneg hk.pos.le
    (mInner_self_nonneg (M := M) (tangentMap q V s' l' (w, -y)).2)
  have h3 := hwin (by linarith)
  have h4 := pow_le_pow_left₀ (Rate.rate_massNorm_nonneg _) h3 2
  rw [mul_pow, Rate.rate_massNorm_sq, Rate.rate_massNorm_sq] at h4
  have h5 := fslo_growth l' _ _ _ hF' w (-y)
  rw [← neg_one_smul ℝ y, mInner_smul_right, mInner_comm w y] at h5
  rw [← neg_one_smul ℝ y] at h4
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- The slopes of the leaves of states with a fixed final position: near a state with a sufficient window
and for all large horizons they are symmetric, equal to `1/T` on the span of the velocity and the
common translations, and uniformly positive and bounded on the orthogonal complement. -/
theorem focusing_slope (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {x₀ : Conf ι ν × Conf ι ν}
    (hx : M.UStrict x₀.1) (hw : M.HasWindow x₀) :
    ∃ ρ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C₀ : ℝ, ∃ T₀ ≥ (1 : ℝ), ∀ T ≥ T₀, ∀ x ∈ Metric.ball x₀ ρ,
      x ∈ M.regularTo T → ∃ A : Conf ι ν →ₗ[ℝ] Conf ι ν,
        (∀ w u, fderiv ℝ (twoPoint M T) x (w, u) = (w, -w) ↔ u = -A w) ∧
        M.SlopeLike (M.flatSpace x.2) A T⁻¹ c C₀ := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hsp : 0 < M.speed x₀ := Avog.speed_pos_of_window hν hN hw
  have hint : M.restState x₀ ∈ M.interiorStates := by
    refine ⟨hx, fun h0 => hsp.ne' ?_⟩
    have h1 : M.speed x₀ = M.massNorm ((M.restState x₀).2 : Conf ι ν) := rfl
    rw [h1, h0, Submodule.coe_zero, Rate.rate_massNorm_zero]
  -- the window of the state without the common drift
  obtain ⟨s, l, hF, hneu⟩ := hw
  have hrel : ∀ V : Conf ι ν, Rfam.SameRel M V (M.internal V : Conf ι ν) := fun V e =>
    (Bneu.bneu_internal_sameRel M V e).symm
  obtain ⟨hF', hword⟩ := Rfam.follows_congr l x₀.1 x₀.2 x₀.1 (M.internal x₀.2 : Conf ι ν) s
    (fun _ => rfl) (hrel _) hF
  rw [hword, Rfam.neutral_congr _ _ _ (hrel _)] at hneu
  obtain ⟨κ, -, θ, hθ, hwin⟩ := eventually_windowBound (x₀ := M.restState x₀) hint hF' rfl hneu
  set L := totalTime s l with hL
  have hL0 : 0 < L := hF.totalTime_pos
  -- the nearby states
  obtain ⟨s₀, hs₀, -, hfree⟩ := Rate.rate_free_start (V₀ := x₀.2) hx
  have hcont : Continuous fun x : Conf ι ν × Conf ι ν => M.restState x :=
    continuous_fst.prodMk (((Bneu.bneu_internal_continuous M).comp continuous_snd).subtype_mk _)
  have hword : ∀ᶠ x in 𝓝 x₀, ∃ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows x.1 x.2 s' l' ∧
      totalTime s' l' = L := by
    obtain ⟨F, -, -, hev⟩ := follows_persist_strict hF hx
    filter_upwards [hev] with x ⟨_, s', l', _, h1, h2, _⟩
    exact ⟨s', l', h1, h2⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hword.and (hfree.and (hcont.continuousAt.eventually hwin)))
  have hθ2 : θ ^ 2 < 1 := pow_lt_one₀ hθ.1.le hθ.2 two_ne_zero
  have hδ : 0 < min s₀ 1 := lt_min hs₀ one_pos
  refine ⟨ρ, hρ, (1 - θ ^ 2) / (2 * L), div_pos (by linarith) (by linarith), (min s₀ 1)⁻¹, L + 1,
    by linarith, ?_⟩
  rintro T hT x hxρ ⟨hxs, s₁, l₁, hF₁, rfl⟩
  obtain ⟨⟨s', l', hG, hGL⟩, hfx, hwx⟩ := hball x hxρ
  obtain ⟨A, hA, hsymm⟩ := fslo_exists_slope hF₁
  have hT0 : 0 < totalTime s₁ l₁ := hF₁.totalTime_pos
  -- the slope on the span of the velocity and of the common translations
  have hflat : ∀ u ∈ M.flatSpace x.2, A u = (totalTime s₁ l₁)⁻¹ • u := by
    intro u hu
    obtain ⟨p', hp'⟩ := fslo_tangentMap_flat l₁ _ _ _ hF₁ u hu
    have h1 := hp' 1 (-(totalTime s₁ l₁)⁻¹)
    have h2 : (1 : ℝ) + totalTime s₁ l₁ * -(totalTime s₁ l₁)⁻¹ = 0 := by
      rw [mul_neg, mul_inv_cancel₀ hT0.ne', add_neg_cancel]
    rw [h2, one_smul, zero_smul] at h1
    have h3 := (hA _ _).1 (congrArg Prod.fst h1)
    rw [neg_smul] at h3
    exact (neg_injective h3).symm
  refine ⟨A, fun w u => (fslo_fderiv_iff hxs hF₁ w u).trans (hA w u), hsymm, hflat,
    fun w hw => ⟨?_, ?_⟩⟩
  · -- the window
    have hAw : ∀ m ∈ M.flatSpace x.2, M.massInner (A w) m = 0 := fun m hm => by
      rw [hsymm, hflat m hm, mInner_smul_right, hw m hm, mul_zero]
    have hcom : M.commonSpace ≤ M.flatSpace x.2 := le_sup_right
    have hAw' : ∀ m ∈ M.flatSpace x.2, M.massInner (-A w) m = 0 := fun m hm => by
      rw [← neg_one_smul ℝ (A w), mInner_smul_left, hAw m hm, mul_zero]
    obtain ⟨hG', -⟩ := Rfam.follows_congr l' x.1 x.2 x.1 (M.internal x.2 : Conf ι ν) s'
      (fun _ => rfl) (hrel _) hG
    obtain ⟨q, v, hreg, hq0, hv0, -⟩ := exists_trajectory_of_follows hxs hG'
    rw [hGL] at hreg
    obtain ⟨-, -, hbound⟩ := hwx q v ⟨hreg, hq0, hv0⟩
    have hsh : ∀ f : ℝ → Conf ι ν, shift f 0 = f := fun f => by
      funext u
      simp [shift]
    rw [hsh, hsh] at hbound
    have htan : M.IsTangent q v L (tangentMap x.1 x.2 s' l') := by
      refine ⟨s', l', by rw [hq0, hv0]; exact hG', hGL, ?_⟩
      rw [hq0, hv0]
      exact fslo_tangentMap_congr l' _ _ _ _ _ (fun _ => rfl) (hrel _)
    have h1 := (hbound _ htan w (fslo_mem_velSpace fun m hm => hw m (hcom hm)) (-A w)
      (fslo_mem_velSpace fun m hm => hAw' m (hcom hm))
      (by rw [hv0]; exact hw _ (fslo_internal_mem _))
      (by rw [hv0]; exact hAw' _ (fslo_internal_mem _))).2
    have h2 := fslo_lower hF₁ hG (by rw [hGL]; linarith) ((hA w _).2 rfl) h1
    rwa [hGL] at h2
  · -- the first free flight
    refine fslo_upper hF₁ hδ ?_ ((hA w _).2 rfl)
    cases l₁ with
    | nil =>
      rw [stab_totalTime_nil] at hT
      exact (min_le_right _ _).trans (by linarith)
    | cons a l₁ =>
      refine (min_le_left _ _).trans ?_
      by_contra hcon
      push Not at hcon
      exact stab_not_strict hF₁.2.2.1 (hfx s₁ ⟨hF₁.1.le, hcon.le⟩)

end Model

end HardBallsBox
