-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.Stable
public import HardBallsBox.Proofs.Slopes
public import HardBallsBox.Proofs.Conormal
public import HardBallsBox.Proofs.Trajectory
public import HardBallsBox.Proofs.Coercivity

/-!
# The contraction theorem of Section 5

At a late collision with a large relative speed the curvature kick is bounded from below. A stable
vector whose spatial part just before this collision is the unit vector of the normal space
orthogonal to the velocity has a pairing `⟨p, w⟩` that is at most the negative of the kick. Since
the pairing does not decrease along a stable vector, the initial spatial part is long, while the
spatial part after the collision has at most the length one.
-/

public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HardBallsBox

open Set Filter Topology
open scoped BigOperators

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}


/-! ### The component along the velocity -/

/-- A variation that keeps the energy keeps its component along the flow direction. -/
theorem pairing_velocity (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → ∀ p w : Conf ι ν, M.massInner w V = 0 →
    M.massInner (tangentMap q V s l (p, w)).1 (endState q V s l).2 = M.massInner p V ∧
      M.massInner (tangentMap q V s l (p, w)).2 (endState q V s l).2 = 0 := by
  induction l with
  | nil =>
    intro q V s _ p w h
    rw [tangentMap_nil, freeMap_apply]
    simp only [endState]
    refine ⟨?_, h⟩
    rw [mInner_add_left, mInner_smul_left, h, mul_zero, add_zero]
  | cons a l ih =>
    intro q V s hF p w h
    obtain ⟨_, _, h3, h4, h5⟩ := hF
    have hV : a.1.contactVar (q + s • V) V V = 0 :=
      (contactVar_eq_zero_iff a.1 _ V V h4.ne).2 (Submodule.mem_span_singleton_self _)
    have h6 : M.massInner (a.1.out (q + s • V) w + a.1.kick (q + s • V) V (p + s • w))
        (a.1.out (q + s • V) V) = 0 := by
      rw [mInner_add_left, mInner_out _ _ _ _ h3.1, h, zero_add, mInner_comm,
        mInner_out_kick _ _ _ _ _ h3.1 h4.ne, hV, inner_zero_left, mul_zero]
    obtain ⟨h7, h8⟩ := ih _ _ _ h5 (a.1.out (q + s • V) (p + s • w)) _ h6
    rw [tangentMap_cons]
    simp only [endState]
    refine ⟨h7.trans ?_, h8⟩
    rw [mInner_out _ _ _ _ h3.1, mInner_add_left, mInner_smul_left, h, mul_zero, add_zero]

/-! ### A unit vector orthogonal to the relative velocity -/

/-- In dimension at least two there is a unit vector `w` orthogonal to `U` such that `y` lies in the
plane of `U` and `w`. -/
theorem exists_unit_orthogonal (hν : 2 ≤ ν) (y U : EuclideanSpace ℝ (Fin ν)) :
    ∃ w : EuclideanSpace ℝ (Fin ν), ‖w‖ = 1 ∧ inner ℝ w U = 0 ∧
      y ∈ Submodule.span ℝ {U, w} := by
  set z := y - (inner ℝ y U / inner ℝ U U) • U with hz
  have hzU : inner ℝ z U = 0 := by
    rw [hz, inner_sub_left, real_inner_smul_left]
    by_cases hU : U = 0
    · simp [hU]
    · rw [div_mul_cancel₀ _ (inner_self_ne_zero.2 hU), sub_self]
  have hy : y = (inner ℝ y U / inner ℝ U U) • U + z := by rw [hz]; abel
  by_cases h0 : z = 0
  · have hne : (Submodule.span ℝ {U})ᗮ ≠ ⊥ := by
      intro h
      rw [Submodule.orthogonal_eq_bot_iff] at h
      have h1 := finrank_span_le_card (R := ℝ) ({U} : Set (EuclideanSpace ℝ (Fin ν)))
      rw [h, finrank_top, finrank_euclideanSpace_fin, Set.toFinset_singleton,
        Finset.card_singleton] at h1
      omega
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hx
    refine ⟨‖x‖⁻¹ • x, norm_smul_inv_norm hx0, by rw [real_inner_smul_left, hx, mul_zero], ?_⟩
    rw [Submodule.mem_span_pair]
    exact ⟨inner ℝ y U / inner ℝ U U, 0, by rw [zero_smul]; rw [h0] at hy; exact hy.symm⟩
  · refine ⟨‖z‖⁻¹ • z, norm_smul_inv_norm h0, by rw [real_inner_smul_left, hzU, mul_zero], ?_⟩
    rw [Submodule.mem_span_pair]
    exact ⟨inner ℝ y U / inner ℝ U U, ‖z‖, by
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]; exact hy.symm⟩

/-! ### The word through one collision -/

/-- A collision of a regular trajectory in terms of a contact, with free flights before and
after it. -/
theorem exists_hit {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Ici 0) q v)
    {t₁ : ℝ} (ht₁ : 0 < t₁) {e : M.Symbol} {V : Conf ι ν}
    (hl : ∃ ε > 0, ∀ u ∈ Ioo (t₁ - ε) t₁, v u = V) (hc : M.UCollision q v t₁ e V) :
    ∃ c : M.Contact, c.e = e ∧ ‖c.rel (q t₁)‖ = 2 * M.radius ∧
      inner ℝ (c.rel (q t₁)) (c.e.relVel V) < 0 ∧ ∃ δ > 0, ∃ δ' > 0, 0 < t₁ - δ ∧
        M.IsFree q (t₁ - δ) ∧ v (t₁ - δ) = V ∧ q (t₁ - δ) + δ • V = q t₁ ∧
        Follows (q (t₁ - δ)) V δ [(c, δ')] := by
  have hR := (regularOn_iff _ _ _).1 hreg
  obtain ⟨vm, ε, hε, h1, h2, h3⟩ := hR t₁ ht₁.le
  obtain ⟨ε', hε', hl⟩ := hl
  obtain ⟨n, hact, -, -⟩ := hc
  have hen := (hact e n).2 ⟨rfl, rfl⟩
  obtain rfl : vm = V := by
    obtain ⟨x, hx1, hx2⟩ := exists_between
      (max_lt (sub_lt_self t₁ hε) (sub_lt_self t₁ hε'))
    rw [← (h1 x ⟨(le_max_left _ _).trans_lt hx1, hx2⟩).1]
    exact hl x ⟨(le_max_right _ _).trans_lt hx1, hx2⟩
  rcases h3 with ⟨-, h3⟩ | ⟨c, h3, h4, h5⟩
  · exact absurd hen (((ustrict_iff _).1 h3).2 e n)
  have hce : c.e = e := ((((c.only_iff _).1 h3).2 e n).1 hen).1.symm
  have hbefore : ∀ x ∈ Ioo (t₁ - min ε t₁) t₁, M.UStrict (q x) := fun x hx => by
    have hx1 : t₁ - ε < x := by linarith [hx.1, min_le_left ε t₁]
    have hx2 : 0 < x := by linarith [hx.1, min_le_right ε t₁]
    refine (hR x hx2.le).strict hx1 fun w hw => ?_
    rw [(h1 w ⟨hw.1, hw.2.trans hx.2⟩).1, (h1 x ⟨hx1, hx.2⟩).1]
  have hafter : ∀ x ∈ Ioo t₁ (t₁ + ε), M.UStrict (q x) := fun x hx => by
    refine (hR x (ht₁.trans hx.1).le).strict hx.1 fun w hw => ?_
    rw [(h2 w ⟨hw.1.le, hw.2.trans hx.2⟩).1, (h2 x ⟨hx.1.le, hx.2⟩).1]
  have hm : 0 < min ε t₁ := lt_min hε ht₁
  set δ := min ε t₁ / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδm : δ < min ε t₁ := half_lt_self hm
  have hδε : δ < ε := hδm.trans_le (min_le_left _ _)
  have hδt : δ < t₁ := hδm.trans_le (min_le_right _ _)
  obtain ⟨h6, h7⟩ := h1 (t₁ - δ) ⟨by linarith, by linarith⟩
  have h8 : q (t₁ - δ) + δ • vm = q t₁ := by rw [h7]; module
  refine ⟨c, hce, h3.1, h4, δ, hδ0, ε / 2, half_pos hε, by linarith,
    ((ustrict_iff _).1 (hbefore _ ⟨by linarith, by linarith⟩)).2, h6, h8, hδ0, fun u hu => ?_, ?_,
    ?_, half_pos hε, fun u hu => ?_⟩
  · have h9 : q (t₁ - δ) + u • vm = q (t₁ - δ + u) := by
      rw [h7, (h1 (t₁ - δ + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩).2]; module
    rw [h9]
    exact hbefore _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · rw [h8]; exact h3
  · rw [h8]; exact h4
  · have h9 : q (t₁ - δ) + δ • vm + u • c.out (q (t₁ - δ) + δ • vm) vm = q (t₁ + u) := by
      rw [h8, ← h5, (h2 (t₁ + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩).2]; module
    rw [h9]
    exact hafter _ ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- The energy and the constraint of the momentum are conserved. -/
theorem conserved {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Ici 0) q v)
    (hZ : v 0 ∈ M.velSpace) (hE : M.kinetic (v 0) = 1 / 2) {t : ℝ} (ht : 0 ≤ t) :
    v t ∈ M.velSpace ∧ M.kinetic (v t) = 1 / 2 := by
  refine trajectory_induction (P := fun x => v x ∈ M.velSpace ∧ M.kinetic (v x) = 1 / 2)
    (t₀ := 0) (t₁ := t) (fun x hx => hreg x hx.1) ⟨hZ, hE⟩ ?_ t ⟨ht, le_rfl⟩
  rintro s x - - - - (h | ⟨e, h⟩) ⟨h1, h2⟩
  · rw [h]; exact ⟨h1, h2⟩
  · have h3 := (isKick_of_collision h).energy
    refine ⟨?_, by rw [← h2]; unfold kinetic; rw [h3]⟩
    obtain ⟨n, -, -, h4⟩ := h
    rw [h4]
    exact M.velSpace.sub_mem h1 (M.velSpace.smul_mem _ (normalSpace_le e (unormal_mem _ e n)))

/-! ### Expansion of one stable vector backwards in time -/

/-- A stable vector that is long at the time `0` and has at most the length one after the collision
at the time `t₁`. -/
theorem exists_long_stable_vector (hν : 2 ≤ ν) {q v : ℝ → Conf ι ν}
    (hreg : M.IsURegularTrajectoryOn (Ici 0) q v) (h0 : M.IsFree q 0) (hZ : v 0 ∈ M.velSpace)
    {t₁ : ℝ} (ht₁ : 0 < t₁) {e : M.Symbol} {V : Conf ι ν}
    (hl : ∃ ε > 0, ∀ u ∈ Ioo (t₁ - ε) t₁, v u = V) (hc : M.UCollision q v t₁ e V) :
    ∃ t A, M.IsTangent q v t A ∧ ∃ p u, M.StableVec q v p u ∧
      M.massInner p (v 0) = 0 ∧ M.massInner u (v 0) = 0 ∧
      1 + 2 * t₁ * (‖e.relVel V‖ / M.radius) ≤ M.massInner p p ∧
      M.massInner (A (p, u)).1 (A (p, u)).1 ≤ 1 := by
  obtain ⟨c, rfl, hn, hin, δ, hδ, δ', hδ', hpos, hfree, hv, hq, hF₁⟩ := exists_hit hreg ht₁ hl hc
  obtain ⟨B, hB, -, hsymm, -, -, hBv⟩ := exists_stableSlope hreg h0 hZ
  obtain ⟨-, -, -, hcomp⟩ := isTangent_props hreg h0
  obtain ⟨s, l, -, hF, hT, hE, -⟩ := exists_follows_of_regular hpos
    (fun x hx => hreg x hx.1) h0 hfree
  -- the derivative to the time after the collision
  have hA₀ : M.IsTangent q v (t₁ - δ) (tangentMap (q 0) (v 0) s l) := ⟨s, l, hF, hT, rfl⟩
  have hq0 : shift q (t₁ - δ) 0 = q (t₁ - δ) := by simp [shift]
  have hv0 : shift v (t₁ - δ) 0 = V := by simp [shift, hv]
  have hA₁ : M.IsTangent (shift q (t₁ - δ)) (shift v (t₁ - δ)) (δ + δ')
      (tangentMap (q (t₁ - δ)) V δ [(c, δ')]) :=
    ⟨δ, [(c, δ')], by rw [hq0, hv0]; exact hF₁, by simp [totalTime], by rw [hq0, hv0]⟩
  have hA := hcomp _ _ _ _ hA₀ hA₁
  set A₀ := tangentMap (q 0) (v 0) s l with hA₀'
  have hval : ∀ a b, tangentMap (q (t₁ - δ)) V δ [(c, δ')] (a, b) =
      (c.out (q t₁) (a + δ • b) + δ' • (c.out (q t₁) b + c.kick (q t₁) V (a + δ • b)),
        c.out (q t₁) b + c.kick (q t₁) V (a + δ • b)) := fun a b => by
    rw [tangentMap_cons]
    simp only [hq]
    rw [tangentMap_nil, freeMap_apply]
  -- the pairing just after the collision is not positive
  have hpair : ∀ p u, M.StableVec q v p u →
      M.massInner ((A₀ (p, u)).1 + δ • (A₀ (p, u)).2) (A₀ (p, u)).2 +
        M.massInner (c.out (q t₁) ((A₀ (p, u)).1 + δ • (A₀ (p, u)).2))
          (c.kick (q t₁) V ((A₀ (p, u)).1 + δ • (A₀ (p, u)).2)) +
        δ' * M.massInner
          (c.out (q t₁) (A₀ (p, u)).2 + c.kick (q t₁) V ((A₀ (p, u)).1 + δ • (A₀ (p, u)).2))
          (c.out (q t₁) (A₀ (p, u)).2 + c.kick (q t₁) V ((A₀ (p, u)).1 + δ • (A₀ (p, u)).2))
        ≤ 0 := fun p u h => by
    have h1 := (h.transport hreg h0 hA).2.1
    rw [LinearMap.comp_apply, ← Prod.mk.eta (p := A₀ (p, u)), hval] at h1
    simp only at h1
    rw [mInner_add_left, mInner_smul_left, mInner_add_right, mInner_out _ _ _ _ hn] at h1
    exact h1
  -- the position variation just before the collision, as a function of the initial one
  set Φ : Conf ι ν →ₗ[ℝ] Conf ι ν := (LinearMap.fst ℝ (Conf ι ν) (Conf ι ν) +
    δ • LinearMap.snd ℝ (Conf ι ν) (Conf ι ν)).comp (A₀.comp (LinearMap.id.prod (-B))) with hΦ
  have hΦa : ∀ p, Φ p = (A₀ (p, -B p)).1 + δ • (A₀ (p, -B p)).2 := fun _ => rfl
  have hΦm : ∀ p ∈ M.velSpace, Φ p ∈ M.velSpace := fun p hp => by
    obtain ⟨h1, h2⟩ := tangentMap_mem l (q 0) (v 0) s (p, -B p) hp
      (M.velSpace.neg_mem (hB p hp).1)
    exact M.velSpace.add_mem h1 (M.velSpace.smul_mem _ h2)
  have hinj : Function.Injective (Φ.restrict hΦm) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨p, hp⟩ h
    have h1 : (A₀ (p, -B p)).1 + δ • (A₀ (p, -B p)).2 = 0 := congrArg Subtype.val h
    have h2 := hpair p (-B p) (hB p hp).2
    have hk : c.kick (q t₁) V (0 : Conf ι ν) = 0 := map_zero _
    rw [h1, hk, mInner_zero_left, mInner_zero_right, add_zero, add_zero, zero_add,
      mInner_out _ _ _ _ hn] at h2
    have h3 : M.massInner (A₀ (p, -B p)).2 (A₀ (p, -B p)).2 = 0 := by
      have h4 := mInner_self_nonneg (M := M) (A₀ (p, -B p)).2
      nlinarith
    have h4 := mInner_self_eq_zero.1 h3
    rw [h4, smul_zero, add_zero] at h1
    have h5 : A₀ (p, -B p) = 0 := Prod.ext h1 h4
    have h6 : ((p, -B p) : Conf ι ν × Conf ι ν) = 0 :=
      tangentMap_injective hF (h5.trans (map_zero A₀).symm)
    exact Subtype.ext (congrArg Prod.fst h6)
  -- the vector with the large kick
  obtain ⟨w, hw, hwV, hspan⟩ := exists_unit_orthogonal hν (c.rel (q t₁)) (c.e.relVel V)
  obtain ⟨k1, k2, k3, -, -, k4, k5⟩ := curvature_kick c (q t₁) V hn hin 0
    (fun p => by simp) w hw hwV hspan
  set d := (√c.e.redMass)⁻¹ • c.e.lift w with hd
  have hdm : d ∈ M.velSpace := M.velSpace.smul_mem _ (normalSpace_le _ (lift_mem _ _))
  have hkick : ‖c.e.relVel V‖ / M.radius ≤
      M.massInner (c.out (q t₁) d) (c.kick (q t₁) V d) := by
    rw [k3, mul_one, Contact.tangent_apply] at k4
    have ho : c.out (q t₁) (0 : Conf ι ν) = 0 := map_zero (c.e.refl _)
    simp only [LinearMap.zero_apply, ho, zero_add] at k4
    exact k5.trans k4
  obtain ⟨⟨p, hp⟩, hpd⟩ := LinearMap.surjective_of_injective hinj ⟨d, hdm⟩
  have hpd' : (A₀ (p, -B p)).1 + δ • (A₀ (p, -B p)).2 = d := congrArg Subtype.val hpd
  have hst := (hB p hp).2
  have hu0 : M.massInner (-B p) (v 0) = 0 := by
    rw [← neg_one_smul ℝ (B p), mInner_smul_left, hsymm p hp _ hZ, hBv, mInner_zero_right, mul_zero]
  refine ⟨_, _, hA, p, -B p, hst, ?_, hu0, ?_, ?_⟩
  · -- the component along the velocity
    obtain ⟨h1, h2⟩ := pairing_velocity l _ _ _ hF p (-B p) hu0
    rw [hE] at h1 h2
    simp only [hv] at h1 h2
    rw [← h1]
    rw [← hpd', mInner_add_left, mInner_smul_left, h2, mul_zero, add_zero] at k1
    exact k1
  · -- the length at the time zero
    have h1 := (hst.transport hreg h0 hA₀).2.2.2
    have h2 := hpair p (-B p) hst
    have h3 := mul_nonneg hδ'.le (mInner_self_nonneg (M := M)
      (c.out (q t₁) (A₀ (p, -B p)).2 + c.kick (q t₁) V ((A₀ (p, -B p)).1 + δ • (A₀ (p, -B p)).2)))
    have h4 := mInner_self_nonneg (M := M) (A₀ (p, -B p)).2
    have h5 : M.massInner d (A₀ (p, -B p)).2 + ‖c.e.relVel V‖ / M.radius ≤ 0 := by
      rw [hpd'] at h2 h3
      linarith
    have h6 := k2
    rw [← hpd'] at h5 h6
    simp only [mInner_add_left, mInner_add_right, mInner_smul_left, mInner_smul_right] at h5 h6
    rw [mInner_comm (A₀ (p, -B p)).2 (A₀ (p, -B p)).1] at h6
    generalize M.massInner (A₀ (p, -B p)).1 (A₀ (p, -B p)).1 = x at h1 h6
    generalize M.massInner (A₀ (p, -B p)).1 (A₀ (p, -B p)).2 = y at h1 h5 h6
    generalize M.massInner (A₀ (p, -B p)).2 (A₀ (p, -B p)).2 = z at h4 h5 h6
    have h7 := mul_le_mul_of_nonneg_left h5 (mul_nonneg zero_le_two ht₁.le)
    have h8 : 0 ≤ δ * z * (2 * t₁ - δ) := mul_nonneg (mul_nonneg hδ.le h4) (by linarith)
    nlinarith
  · -- the length after the collision
    have h1 := (hst.transport hreg h0 hA).2.1
    rw [LinearMap.comp_apply, ← Prod.mk.eta (p := A₀ (p, -B p)), hval, hpd'] at h1 ⊢
    simp only at h1 ⊢
    have h2 : M.massInner (c.out (q t₁) d) (c.out (q t₁) d) = 1 := by
      rw [mInner_out _ _ _ _ hn]; exact k2
    generalize c.out (q t₁) (A₀ (p, -B p)).2 + c.kick (q t₁) V d = W at h1 ⊢
    have h3 := mInner_self_nonneg (M := M) W
    rw [mInner_add_left, mInner_smul_left] at h1
    simp only [mInner_add_left, mInner_add_right, mInner_smul_left, mInner_smul_right]
    rw [h2, mInner_comm W]
    have h4 := mul_nonneg (mul_nonneg hδ'.le hδ'.le) h3
    have h5 := mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two hδ'.le)
    nlinarith

/-- Theorem 5.5 without its geometric hypothesis: along every regular forward half-orbit with
box-rich collision blocks arbitrarily late, some stable vector is contracted by any prescribed
factor. The norm is that of the mass metric on both components. -/
theorem exists_contracted_stable_vector (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Ici 0) q v) (h0 : M.IsFree q 0)
    (hZ : v 0 ∈ M.velSpace) (hE : M.kinetic (v 0) = 1 / 2)
    (hrich : ∀ T : ℝ, ∃ a b, T ≤ a ∧ a ≤ b ∧ M.BoxRich (M.symbolsOn (Ioc a b) q v))
    {L : ℝ} (hL : 0 < L) :
    ∃ t > 0, M.IsFree q t ∧ ∃ A, M.IsTangent q v t A ∧ ∃ p u, M.StableVec q v p u ∧
      M.massInner p (v 0) = 0 ∧ M.massInner u (v 0) = 0 ∧ (p, u) ≠ 0 ∧
      √(M.massInner (A (p, u)).1 (A (p, u)).1 + M.massInner (A (p, u)).2 (A (p, u)).2) <
        L⁻¹ * √(M.massInner p p + M.massInner u u) := by
  -- the constant of the coercivity estimate
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min M.mass
  have hm₀ : IsLeast (range M.mass) (M.mass i₀) := ⟨⟨i₀, rfl⟩, by rintro _ ⟨i, rfl⟩; exact hi₀ i⟩
  have hr := M.radius_pos
  set G := (√(∑ i, M.mass i) * (3 * kConst (√((∑ i, M.mass i) / M.mass i₀))
    (Fintype.card ι + M.box.card - 1) + 1))⁻¹ with hG
  have hG0 : 0 < G := by
    have h1 := kConst_nonneg (Real.sqrt_nonneg ((∑ i, M.mass i) / M.mass i₀))
      (Fintype.card ι + M.box.card - 1)
    have h2 : 0 < √(∑ i, M.mass i) :=
      Real.sqrt_pos.2 (Finset.sum_pos (fun i _ => M.mass_pos i) Finset.univ_nonempty)
    exact inv_pos.2 (mul_pos h2 (by linarith))
  set κ := G / M.radius with hκ
  have hκ0 : 0 < κ := div_pos hG0 hr
  -- a late collision with a large relative speed
  have hT0 : 0 < L ^ 2 / κ := by positivity
  obtain ⟨a, b, hTa, hab, hconn, hbal, -⟩ := hrich (L ^ 2 / κ)
  have ha0 : 0 < a := hT0.trans_le hTa
  obtain ⟨hZa, hEa⟩ := conserved hreg hZ hE ha0.le
  obtain ⟨t₁, ht₁, e, V, hl, hc, hV⟩ := exists_fast_collision hν hN hm₀ hab q v
    (fun x hx => hreg x (ha0.le.trans hx.1)) hZa hEa hconn hbal
  have ht₁0 : 0 < t₁ := ha0.trans ht₁.1
  obtain ⟨t, A, hA, p, u, hst, hp0, hu0, hlong, hshort⟩ :=
    exists_long_stable_vector hν hreg h0 hZ ht₁0 hl hc
  have hlarge : 2 * L ^ 2 < M.massInner p p := by
    have h1 : κ ≤ ‖e.relVel V‖ / M.radius := div_le_div_of_nonneg_right hV hr.le
    have h2 : L ^ 2 < t₁ * κ := (div_lt_iff₀ hκ0).1 (hTa.trans_lt ht₁.1)
    have h3 := mul_le_mul_of_nonneg_left h1 ht₁0.le
    linarith
  -- a later time with a small velocity component
  obtain ⟨-, hpf, hregs, hcomp⟩ := isTangent_props hreg h0
  obtain ⟨ht, hfree⟩ := hpf t A hA
  have hreg' := hregs t ht hfree
  have h0' : M.IsFree (shift q t) 0 := by
    unfold IsFree shift; rw [add_zero]; exact hfree
  have hst' := (hst.transport hreg h0 hA).1
  obtain ⟨t', ht', A', hA', hsmall⟩ := hst'.exists_small_velocity hreg' h0' one_pos
  obtain ⟨-, h1, -, h2⟩ := hst'.transport hreg' h0' hA'
  have hA'' := hcomp _ _ _ _ hA hA'
  obtain ⟨ht'', hfree''⟩ := hpf _ _ hA''
  refine ⟨t + t', ht'', hfree'', A' ∘ₗ A, hA'', p, u, hst, hp0, hu0, ?_, ?_⟩
  · intro h
    have h3 : p = 0 := congrArg Prod.fst h
    rw [h3, mInner_zero_left] at hlarge
    have := sq_nonneg L
    linarith
  · have hsum : M.massInner ((A' ∘ₗ A) (p, u)).1 ((A' ∘ₗ A) (p, u)).1 +
        M.massInner ((A' ∘ₗ A) (p, u)).2 ((A' ∘ₗ A) (p, u)).2 ≤ 2 := by
      rw [LinearMap.comp_apply]
      rw [Prod.mk.eta] at h1 h2 hsmall
      have h3 : t' * M.massInner (A' (A (p, u))).1 (A' (A (p, u))).2 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans ht'.1) h1
      linarith
    have hu := mInner_self_nonneg (M := M) u
    rw [← Real.sqrt_sq (inv_pos.2 hL).le, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_lt_sqrt (add_nonneg (mInner_self_nonneg _) (mInner_self_nonneg _))
      (hsum.trans_lt ?_)
    rw [inv_pow, inv_mul_eq_div, lt_div_iff₀ (by positivity)]
    linarith

/-- Theorem 5.5. -/
theorem box_contraction (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (_hH : M.HypothesisH)
    {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Ici 0) q v) (h0 : M.IsFree q 0)
    (hZ : v 0 ∈ M.velSpace) (hE : M.kinetic (v 0) = 1 / 2)
    (hrich : ∀ T : ℝ, ∃ a b, T ≤ a ∧ a ≤ b ∧ M.BoxRich (M.symbolsOn (Ioc a b) q v))
    {L : ℝ} (hL : 0 < L) :
    ∃ t > 0, M.IsFree q t ∧ ∃ A, M.IsTangent q v t A ∧ ∃ p u, M.StableVec q v p u ∧
      M.massInner p (v 0) = 0 ∧ M.massInner u (v 0) = 0 ∧ (p, u) ≠ 0 ∧
      √(M.massInner (A (p, u)).1 (A (p, u)).1 + M.massInner (A (p, u)).2 (A (p, u)).2) <
        L⁻¹ * √(M.massInner p p + M.massInner u u) :=
  exists_contracted_stable_vector hν hN hreg h0 hZ hE hrich hL


end Model

end HardBallsBox
