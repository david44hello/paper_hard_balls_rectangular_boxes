-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.Persistence
public import HardBallsBox.Proofs.Mass

/-!
# Conormals, the quadratic form `Q`, singular flow-outs and the curvature kick

The kick of a collision is symmetric and nonnegative. Hence the tangent maps preserve the
symplectic form, the pairing of position and velocity variations does not decrease, and the
quadratic form `Q(z, w) = ⟨z, w⟩` of transported conormals does not increase.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open Set
open scoped BigOperators

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### One collision -/

theorem relVel_out (c : M.Contact) (q w : Conf ι ν) :
    c.e.relVel (c.out q w) = c.e.relVel w -
      (2 / (2 * M.radius) ^ 2 * inner ℝ (c.rel q) (c.e.relVel w)) • c.rel q := by
  rw [c.out_eq, map_sub, map_smul, relVel_lift]

theorem inner_rel_contactVar (c : M.Contact) (q V p : Conf ι ν)
    (h : inner ℝ (c.rel q) (c.e.relVel V) ≠ 0) :
    inner ℝ (c.rel q) (c.contactVar q V p) = 0 := by
  rw [Contact.contactVar_apply, inner_add_right, real_inner_smul_right, Contact.hitVar_apply]
  field_simp
  ring

/-- The reflection is an isometry of the mass metric. -/
theorem mInner_out (c : M.Contact) (q u w : Conf ι ν) (h : ‖c.rel q‖ = 2 * M.radius) :
    M.massInner (c.out q u) (c.out q w) = M.massInner u w := by
  have hr := M.radius_pos
  rw [c.out_eq, c.out_eq, mInner_sub_left, mInner_sub_right, mInner_sub_right, mInner_smul_left,
    mInner_smul_left, mInner_smul_right, mInner_smul_right, mInner_lift, mInner_lift,
    mInner_comm (c.e.lift _) w, mInner_lift, relVel_lift, real_inner_self_eq_norm_sq, h,
    real_inner_comm (c.rel q) (c.e.relVel u), real_inner_comm (c.rel q) (c.e.relVel w)]
  field_simp
  ring

theorem out_out (c : M.Contact) (q w : Conf ι ν) (h : ‖c.rel q‖ = 2 * M.radius) :
    c.out q (c.out q w) = w := by
  have hr := M.radius_pos
  have h1 := c.inner_rel_out q w h
  rw [c.out_eq q (c.out q w), h1, c.out_eq q w]
  module

theorem out_mem (c : M.Contact) (q : Conf ι ν) {w : Conf ι ν} (hw : w ∈ M.velSpace) :
    c.out q w ∈ M.velSpace := by
  rw [c.out_eq]
  exact M.velSpace.sub_mem hw (M.velSpace.smul_mem _ (normalSpace_le _ (lift_mem _ _)))

theorem kick_mem (c : M.Contact) (q V p : Conf ι ν) : c.kick q V p ∈ M.velSpace := by
  rw [Contact.kick_apply]
  have h : ∀ z, c.e.lift z ∈ M.velSpace := fun z => normalSpace_le _ (lift_mem _ _)
  exact M.velSpace.smul_mem _ (M.velSpace.add_mem (M.velSpace.smul_mem _ (h _))
    (M.velSpace.smul_mem _ (h _)))

/-- The pairing of a reflected vector with the kick. -/
theorem mInner_out_kick (c : M.Contact) (q V w p : Conf ι ν) (h : ‖c.rel q‖ = 2 * M.radius)
    (h' : inner ℝ (c.rel q) (c.e.relVel V) ≠ 0) :
    M.massInner (c.out q w) (c.kick q V p) =
      -(2 * c.e.redMass / (2 * M.radius) ^ 2 * inner ℝ (c.rel q) (c.e.relVel V)) *
        inner ℝ (c.contactVar q V w) (c.contactVar q V p) := by
  have hY := inner_rel_contactVar c q V p h'
  have hYw := inner_rel_contactVar c q V w h'
  have ha : inner ℝ (c.e.relVel (c.out q w)) (c.contactVar q V p) =
      inner ℝ (c.e.relVel w) (c.contactVar q V p) := by
    rw [relVel_out, inner_sub_left, real_inner_smul_left, hY]; ring
  have hb : inner ℝ (c.e.relVel (c.out q w)) (c.rel q) =
      -inner ℝ (c.rel q) (c.e.relVel w) := by
    rw [real_inner_comm, c.inner_rel_out q w h]
  have hw : c.e.relVel w = c.contactVar q V w - c.hitVar q V w • c.e.relVel V := by
    rw [Contact.contactVar_apply]; abel
  rw [Contact.kick_apply, mInner_smul_right, mInner_add_right, mInner_smul_right,
    mInner_smul_right, mInner_lift, mInner_lift, ha, hb, hw, inner_sub_right, inner_sub_left, hYw,
    real_inner_smul_right, real_inner_smul_left]
  ring

/-- The kick is symmetric, in the frame after the reflection. -/
theorem kick_symm (c : M.Contact) (q V w p : Conf ι ν) (h : ‖c.rel q‖ = 2 * M.radius)
    (h' : inner ℝ (c.rel q) (c.e.relVel V) ≠ 0) :
    M.massInner (c.out q w) (c.kick q V p) = M.massInner (c.out q p) (c.kick q V w) := by
  rw [mInner_out_kick c q V w p h h', mInner_out_kick c q V p w h h',
    real_inner_comm (c.contactVar q V p)]

/-- The kick is nonnegative at an incoming velocity. -/
theorem kick_nonneg (c : M.Contact) (q V p : Conf ι ν) (h : ‖c.rel q‖ = 2 * M.radius)
    (h' : inner ℝ (c.rel q) (c.e.relVel V) < 0) :
    0 ≤ M.massInner (c.out q p) (c.kick q V p) := by
  rw [mInner_out_kick c q V p p h h'.ne]
  have h1 := redMass_pos c.e
  have hr := M.radius_pos
  have h2 : 0 ≤ -(2 * c.e.redMass / (2 * M.radius) ^ 2 * inner ℝ (c.rel q) (c.e.relVel V)) := by
    have : 0 ≤ 2 * c.e.redMass / (2 * M.radius) ^ 2 := by positivity
    nlinarith
  exact mul_nonneg h2 real_inner_self_nonneg

/-! ### Lemma 4.2 (1): transport of conormals -/

variable (M) in
/-- The pairing of a conormal `(z, w)` with a tangent vector `(p, u)`. -/
@[expose] noncomputable def pair (n ξ : Conf ι ν × Conf ι ν) : ℝ :=
  M.massInner n.1 ξ.1 + M.massInner n.2 ξ.2

variable (M) in
/-- The quadratic form `Q(z, w) = ⟨z, w⟩` of a conormal. -/
@[expose] noncomputable def quadQ (n : Conf ι ν × Conf ι ν) : ℝ := M.massInner n.1 n.2

/-- The curvature operator `Θ` of a collision in the outgoing frame. -/
@[expose] noncomputable def Contact.theta (c : M.Contact) (q V : Conf ι ν) :
    Conf ι ν →ₗ[ℝ] Conf ι ν :=
  (c.kick q V).comp (c.e.refl ((2 * M.radius)⁻¹ • c.rel q))

theorem theta_apply (c : M.Contact) (q V w : Conf ι ν) :
    c.theta q V w = c.kick q V (c.out q w) := rfl

/-- **Lemma 4.2 (1)**, free flight: `(z, w)` goes to `(z, w - s z)`, and `Q` decreases by
`s ‖z‖²`. -/
theorem conormal_free (s : ℝ) (z w : Conf ι ν) :
    (∀ ξ, M.pair (z, w - s • z) (freeMap ι ν s ξ) = M.pair (z, w) ξ) ∧
      M.quadQ (z, w - s • z) = M.quadQ (z, w) - s * M.massInner z z := by
  constructor
  · rintro ⟨p, u⟩
    change M.massInner z (p + s • u) + M.massInner (w - s • z) u =
      M.massInner z p + M.massInner w u
    simp only [mInner_add_right, mInner_smul_right, mInner_sub_left, mInner_smul_left]
    ring
  · simp only [quadQ, mInner_sub_right, mInner_smul_right]

/-- **Lemma 4.2 (1)**, regular collision: `w⁺ = R w⁻` and `z⁺ = R z⁻ - Θ w⁺` with a symmetric
nonnegative `Θ`, and `Q` decreases by `⟨Θ w⁺, w⁺⟩`. -/
theorem conormal_collision (c : M.Contact) (q V z w : Conf ι ν) (h : ‖c.rel q‖ = 2 * M.radius)
    (h' : inner ℝ (c.rel q) (c.e.relVel V) < 0) :
    (∀ ξ, M.pair (c.out q z - c.theta q V (c.out q w), c.out q w) (c.tangent q V ξ) =
      M.pair (z, w) ξ) ∧
    M.quadQ (c.out q z - c.theta q V (c.out q w), c.out q w) =
      M.quadQ (z, w) - M.massInner (c.theta q V (c.out q w)) (c.out q w) ∧
    (∀ x y, M.massInner (c.theta q V x) y = M.massInner x (c.theta q V y)) ∧
    ∀ x, 0 ≤ M.massInner (c.theta q V x) x := by
  refine ⟨?_, ?_, fun x y => ?_, fun x => ?_⟩
  · rintro ⟨p, u⟩
    rw [Contact.tangent_apply, theta_apply, out_out c q w h]
    simp only [pair, mInner_sub_left, mInner_add_right]
    rw [mInner_out c q _ _ h, mInner_out c q _ _ h, mInner_comm (c.kick q V w),
      kick_symm c q V p w h h'.ne]
    ring
  · simp only [quadQ, mInner_sub_left]
    rw [mInner_out c q _ _ h]
  · rw [theta_apply, theta_apply]
    have h1 := kick_symm c q V (c.out q y) (c.out q x) h h'.ne
    rw [out_out c q _ h, out_out c q _ h] at h1
    rw [mInner_comm, h1]
  · rw [theta_apply, mInner_comm]
    have h1 := kick_nonneg c q V (c.out q x) h h'
    rwa [out_out c q _ h] at h1

/-! ### Segments -/

/-- The tangent map of a segment preserves `𝒵 × 𝒵`. -/
theorem tangentMap_mem (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ)
    (ξ : Conf ι ν × Conf ι ν), ξ.1 ∈ M.velSpace → ξ.2 ∈ M.velSpace →
    (tangentMap q V s l ξ).1 ∈ M.velSpace ∧ (tangentMap q V s l ξ).2 ∈ M.velSpace := by
  induction l with
  | nil =>
    rintro q V s ⟨p, w⟩ hp hw
    exact ⟨M.velSpace.add_mem hp (M.velSpace.smul_mem s hw), hw⟩
  | cons a l ih =>
    rintro q V s ⟨p, w⟩ hp hw
    have hp' : p + s • w ∈ M.velSpace := M.velSpace.add_mem hp (M.velSpace.smul_mem s hw)
    exact ih _ _ _ _ (out_mem a.1 _ hp') (M.velSpace.add_mem (out_mem a.1 _ hw) (kick_mem _ _ _ _))

/-- The tangent map of a segment preserves the symplectic form. -/
theorem tangentMap_symplectic (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → ∀ ξ η : Conf ι ν × Conf ι ν,
    M.massInner (tangentMap q V s l ξ).1 (tangentMap q V s l η).2 -
      M.massInner (tangentMap q V s l ξ).2 (tangentMap q V s l η).1 =
    M.massInner ξ.1 η.2 - M.massInner ξ.2 η.1 := by
  have hfree : ∀ (s : ℝ) (ξ η : Conf ι ν × Conf ι ν),
      M.massInner (freeMap ι ν s ξ).1 (freeMap ι ν s η).2 -
        M.massInner (freeMap ι ν s ξ).2 (freeMap ι ν s η).1 =
      M.massInner ξ.1 η.2 - M.massInner ξ.2 η.1 := by
    rintro s ⟨p, w⟩ ⟨p', w'⟩
    change M.massInner (p + s • w) w' - M.massInner w (p' + s • w') = _
    simp only [mInner_add_left, mInner_add_right, mInner_smul_left, mInner_smul_right]
    ring
  induction l with
  | nil => intro q V s _ ξ η; exact hfree s ξ η
  | cons a l ih =>
    intro q V s h ξ η
    obtain ⟨_, _, h3, h4, h5⟩ := h
    have h6 := ih _ _ _ h5 (a.1.tangent (q + s • V) V (freeMap ι ν s ξ))
      (a.1.tangent (q + s • V) V (freeMap ι ν s η))
    refine h6.trans (Eq.trans ?_ (hfree s ξ η))
    generalize freeMap ι ν s ξ = ξ'
    generalize freeMap ι ν s η = η'
    obtain ⟨p, w⟩ := ξ'
    obtain ⟨p', w'⟩ := η'
    rw [Contact.tangent_apply, Contact.tangent_apply]
    simp only [mInner_add_left, mInner_add_right]
    rw [mInner_out _ _ _ _ h3.1, mInner_out _ _ _ _ h3.1, mInner_comm (a.1.kick _ V p),
      kick_symm a.1 _ V p p' h3.1 h4.ne]
    ring

/-- The pairing of position and velocity variations grows at least by the first free flight. -/
theorem tangentMap_monotone (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → ∀ ξ : Conf ι ν × Conf ι ν,
    M.massInner ξ.1 ξ.2 + s * M.massInner ξ.2 ξ.2 ≤
      M.massInner (tangentMap q V s l ξ).1 (tangentMap q V s l ξ).2 := by
  have hfree : ∀ (s : ℝ) (ξ : Conf ι ν × Conf ι ν),
      M.massInner (freeMap ι ν s ξ).1 (freeMap ι ν s ξ).2 =
      M.massInner ξ.1 ξ.2 + s * M.massInner ξ.2 ξ.2 := by
    rintro s ⟨p, w⟩
    change M.massInner (p + s • w) w = _
    rw [mInner_add_left, mInner_smul_left]
  induction l with
  | nil => intro q V s _ ξ; exact (hfree s ξ).ge
  | cons a l ih =>
    intro q V s h ξ
    obtain ⟨_, _, h3, h4, h5⟩ := h
    have hpos : 0 < a.2 := by cases l <;> exact h5.1
    have h6 := ih _ _ _ h5 (a.1.tangent (q + s • V) V (freeMap ι ν s ξ))
    rw [← hfree s ξ]
    refine le_trans ?_ h6
    generalize freeMap ι ν s ξ = ξ'
    obtain ⟨p, w⟩ := ξ'
    rw [Contact.tangent_apply]
    simp only
    have h7 := mInner_self_nonneg (M := M) (a.1.out (q + s • V) w + a.1.kick (q + s • V) V p)
    have h8 := kick_nonneg a.1 (q + s • V) V p h3.1 h4
    rw [mInner_add_right, mInner_out _ _ _ _ h3.1]
    have := mul_nonneg hpos.le h7
    linarith

/-- **Lemma 4.2 (1)** along a whole regular segment: a conormal at the end that annihilates the
images of the vectors annihilated by a conormal at the start, with the same pairing, has a
quadratic form that is not larger. -/
theorem quadQ_antitone {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows q V s l)
    {n n' : Conf ι ν × Conf ι ν} (hn : n.1 ∈ M.velSpace ∧ n.2 ∈ M.velSpace)
    (hn' : n'.1 ∈ M.velSpace ∧ n'.2 ∈ M.velSpace)
    (h : ∀ ξ : Conf ι ν × Conf ι ν, ξ.1 ∈ M.velSpace → ξ.2 ∈ M.velSpace →
      M.pair n' (tangentMap q V s l ξ) = M.pair n ξ) :
    M.quadQ n' + s * M.massInner n.1 n.1 ≤ M.quadQ n := by
  -- the transported conormal is the rotated image of the rotated conormal
  obtain ⟨z, w⟩ := n
  obtain ⟨z', w'⟩ := n'
  set η := tangentMap q V s l (w, -z) with hη
  have hηm := tangentMap_mem l q V s (w, -z) hn.2 (M.velSpace.neg_mem hn.1)
  have hbij : ∀ x : Conf ι ν × Conf ι ν, x.1 ∈ M.velSpace → x.2 ∈ M.velSpace →
      ∃ ξ : Conf ι ν × Conf ι ν, ξ.1 ∈ M.velSpace ∧ ξ.2 ∈ M.velSpace ∧ tangentMap q V s l ξ = x := by
    have hinj : Function.Injective (tangentMap q V s l) := by
      rw [injective_iff_map_eq_zero]
      intro ξ hξ
      have h1 : ∀ η : Conf ι ν × Conf ι ν, M.massInner ξ.1 η.2 - M.massInner ξ.2 η.1 = 0 := by
        intro η
        rw [← tangentMap_symplectic l q V s hF ξ η, hξ]; simp
      have h2 := h1 (0, ξ.1)
      have h3 := h1 (ξ.2, 0)
      simp only [mInner_zero_right, sub_zero, zero_sub, neg_eq_zero] at h2 h3
      exact Prod.ext (mInner_self_eq_zero.1 h2) (mInner_self_eq_zero.1 h3)
    intro x hx1 hx2
    set W : Submodule ℝ (Conf ι ν × Conf ι ν) := M.velSpace.prod M.velSpace
    have hmaps : ∀ ξ ∈ W, tangentMap q V s l ξ ∈ W := fun ξ hξ =>
      tangentMap_mem l q V s ξ hξ.1 hξ.2
    have hsurj := LinearMap.surjective_of_injective (f := (tangentMap q V s l).restrict hmaps)
      (fun a b hab => Subtype.ext (hinj (congrArg Subtype.val hab)))
    obtain ⟨ξ, hξ⟩ := hsurj ⟨x, hx1, hx2⟩
    exact ⟨ξ, ξ.2.1, ξ.2.2, congrArg Subtype.val hξ⟩
  have hpair : ∀ x : Conf ι ν × Conf ι ν, x.1 ∈ M.velSpace → x.2 ∈ M.velSpace →
      M.massInner z' x.1 + M.massInner w' x.2 = M.massInner η.1 x.2 - M.massInner η.2 x.1 := by
    intro x hx1 hx2
    obtain ⟨ξ, h1, h2, rfl⟩ := hbij x hx1 hx2
    have h3 := h ξ h1 h2
    have h4 := tangentMap_symplectic l q V s hF (w, -z) ξ
    simp only [pair] at h3
    rw [h3, hη, h4, ← neg_one_smul ℝ z, mInner_smul_left]
    ring
  have hw' : w' = η.1 := by
    have h1 := hpair (0, w' - η.1) M.velSpace.zero_mem (M.velSpace.sub_mem hn'.2 hηm.1)
    simp only [mInner_zero_right, zero_add, sub_zero] at h1
    refine sub_eq_zero.1 (mInner_self_eq_zero (M := M).1 ?_)
    rw [mInner_sub_left, h1, sub_self]
  have hz' : z' = -η.2 := by
    have hm : z' + η.2 ∈ M.velSpace := M.velSpace.add_mem hn'.1 hηm.2
    have h1 := hpair (z' + η.2, 0) hm M.velSpace.zero_mem
    simp only [mInner_zero_right, add_zero, zero_sub] at h1
    refine eq_neg_of_add_eq_zero_left (mInner_self_eq_zero (M := M).1 ?_)
    rw [mInner_add_left, h1, neg_add_cancel]
  have h5 := tangentMap_monotone l q V s hF (w, -z)
  rw [← hη] at h5
  simp only [quadQ]
  rw [hw', hz', ← neg_one_smul ℝ η.2, mInner_smul_left, mInner_comm η.2, mInner_comm z w]
  simp only [← neg_one_smul ℝ z, mInner_smul_left, mInner_smul_right] at h5
  linarith

/-! ### Lemma 4.2 (2): transversality -/

/-- **Lemma 4.2 (2).** A conormal with `Q < 0` does not annihilate the graph of a symmetric
nonpositive slope, and one with `Q > 0` does not annihilate the graph of a symmetric nonnegative
slope. -/
theorem transverse_of_quadQ (B : Conf ι ν →ₗ[ℝ] Conf ι ν)
    (hBm : ∀ p ∈ M.velSpace, B p ∈ M.velSpace)
    (hB : ∀ p u, M.massInner (B p) u = M.massInner p (B u)) {z w : Conf ι ν}
    (hz : z ∈ M.velSpace) (hw : w ∈ M.velSpace)
    (h : (M.quadQ (z, w) < 0 ∧ ∀ p ∈ M.velSpace, M.massInner (B p) p ≤ 0) ∨
      (0 < M.quadQ (z, w) ∧ ∀ p ∈ M.velSpace, 0 ≤ M.massInner (B p) p)) :
    ∃ p ∈ M.velSpace, M.pair (z, w) (p, B p) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h1 : z + B w = 0 := by
    have hm : z + B w ∈ M.velSpace := M.velSpace.add_mem hz (hBm w hw)
    have h2 := hcon _ hm
    simp only [pair] at h2
    refine mInner_self_eq_zero (M := M).1 ?_
    rw [mInner_add_left, hB w (z + B w)]
    exact h2
  have h2 : M.quadQ (z, w) = -M.massInner (B w) w := by
    rw [quadQ, eq_neg_of_add_eq_zero_left h1, ← neg_one_smul ℝ (B w), mInner_smul_left]; ring
  rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have := h4 w hw; linarith
  · have := h4 w hw; linarith

/-! ### Proposition 4.3: signs of singular flow-outs -/

/-- **Proposition 4.3**, tangency. At the free time `s` after an outgoing tangency at `c`, the
tangent vectors of the flow-out are exactly the tangent vectors of the energy surface that are
annihilated by `(a, -s a)`, where `a` is the radius normal. -/
theorem singular_tangent_iff (c : M.Contact) (q V : Conf ι ν) (s : ℝ)
    (hV : V ∈ M.velSpace) (hR : c.e.relVel V ≠ 0)
    (htan : inner ℝ (c.rel q) (c.e.relVel V) = 0) (p u : Conf ι ν) (hp : p ∈ M.velSpace)
    (hu : u ∈ M.velSpace) :
    (∃ δq ∈ M.velSpace, ∃ δs : ℝ, p = δq + δs • V + s • u ∧
      inner ℝ (c.rel q) (c.e.relVel δq) = 0 ∧
      inner ℝ (c.e.relVel δq) (c.e.relVel V) + inner ℝ (c.rel q) (c.e.relVel u) = 0) ↔
    M.pair (c.e.lift (c.rel q), -(s • c.e.lift (c.rel q))) (p, u) = 0 := by
  have hμ := (redMass_pos c.e).ne'
  have hpair : M.pair (c.e.lift (c.rel q), -(s • c.e.lift (c.rel q))) (p, u) =
      c.e.redMass * inner ℝ (c.rel q) (c.e.relVel (p - s • u)) := by
    simp only [pair]
    rw [← neg_smul, mInner_smul_left, mInner_comm, mInner_lift, mInner_comm, mInner_lift, map_sub,
      map_smul, inner_sub_right, real_inner_smul_right, real_inner_comm (c.rel q),
      real_inner_comm (c.rel q)]
    ring
  rw [hpair]
  constructor
  · rintro ⟨δq, -, δs, rfl, h1, -⟩
    have : δq + δs • V + s • u - s • u = δq + δs • V := by abel
    rw [this, map_add, map_smul, inner_add_right, real_inner_smul_right, h1, htan]; ring
  · intro h
    have h1 := (mul_eq_zero.1 h).resolve_left hμ
    have h2 : inner ℝ (c.e.relVel V) (c.e.relVel V) ≠ 0 := inner_self_ne_zero.2 hR
    set δs := (inner ℝ (c.e.relVel (p - s • u)) (c.e.relVel V) +
      inner ℝ (c.rel q) (c.e.relVel u)) / inner ℝ (c.e.relVel V) (c.e.relVel V) with hδ
    refine ⟨p - s • u - δs • V, M.velSpace.sub_mem (M.velSpace.sub_mem hp
      (M.velSpace.smul_mem _ hu)) (M.velSpace.smul_mem _ hV), δs, by abel, ?_, ?_⟩
    · rw [map_sub, map_smul, inner_sub_right, real_inner_smul_right, h1, htan]; ring
    · rw [map_sub, map_smul, inner_sub_left, real_inner_smul_left, hδ, div_mul_cancel₀ _ h2]; ring

/-- **Proposition 4.3**, double collision. The same for a double contact with independent
normals, where `a` is the combination of the two contact normals orthogonal to the velocity. -/
theorem singular_double_iff (c₁ c₂ : M.Contact) (q V : Conf ι ν) (s : ℝ) (hV : V ∈ M.velSpace)
    (h1 : inner ℝ (c₁.rel q) (c₁.e.relVel V) ≠ 0) (p u : Conf ι ν) (hp : p ∈ M.velSpace)
    (hu : u ∈ M.velSpace) :
    let a := (c₂.e.redMass * inner ℝ (c₂.rel q) (c₂.e.relVel V)) • c₁.e.lift (c₁.rel q) -
      (c₁.e.redMass * inner ℝ (c₁.rel q) (c₁.e.relVel V)) • c₂.e.lift (c₂.rel q)
    M.massInner a V = 0 ∧
    ((∃ δq ∈ M.velSpace, ∃ δs : ℝ, p = δq + δs • V + s • u ∧
      inner ℝ (c₁.rel q) (c₁.e.relVel δq) = 0 ∧ inner ℝ (c₂.rel q) (c₂.e.relVel δq) = 0) ↔
    M.pair (a, -(s • a)) (p, u) = 0) := by
  intro a
  have hμ₁ := (redMass_pos c₁.e).ne'
  have hμ₂ := (redMass_pos c₂.e).ne'
  have ha : ∀ x, M.massInner a x = c₁.e.redMass * c₂.e.redMass *
      (inner ℝ (c₂.rel q) (c₂.e.relVel V) * inner ℝ (c₁.rel q) (c₁.e.relVel x) -
        inner ℝ (c₁.rel q) (c₁.e.relVel V) * inner ℝ (c₂.rel q) (c₂.e.relVel x)) := by
    intro x
    simp only [a, mInner_sub_left, mInner_smul_left]
    rw [mInner_comm, mInner_lift, mInner_comm, mInner_lift, real_inner_comm (c₁.rel q),
      real_inner_comm (c₂.rel q)]
    ring
  have hpair : M.pair (a, -(s • a)) (p, u) = M.massInner a (p - s • u) := by
    simp only [pair]
    rw [← neg_smul, mInner_smul_left, mInner_sub_right, mInner_smul_right]; ring
  refine ⟨by rw [ha]; ring, ?_⟩
  rw [hpair, ha]
  constructor
  · rintro ⟨δq, -, δs, rfl, h2, h3⟩
    have : δq + δs • V + s • u - s • u = δq + δs • V := by abel
    rw [this, map_add, map_add, map_smul, map_smul, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, h2, h3]
    ring
  · intro h
    have h2 := (mul_eq_zero.1 h).resolve_left (mul_ne_zero hμ₁ hμ₂)
    set δs := inner ℝ (c₁.rel q) (c₁.e.relVel (p - s • u)) /
      inner ℝ (c₁.rel q) (c₁.e.relVel V) with hδ
    refine ⟨p - s • u - δs • V, M.velSpace.sub_mem (M.velSpace.sub_mem hp
      (M.velSpace.smul_mem _ hu)) (M.velSpace.smul_mem _ hV), δs, by abel, ?_, ?_⟩
    · rw [map_sub, map_smul, inner_sub_right, real_inner_smul_right, hδ, div_mul_cancel₀ _ h1,
        sub_self]
    · rw [map_sub, map_smul, inner_sub_right, real_inner_smul_right, hδ]
      field_simp
      linear_combination -h2

/-- The value of `Q` on the unit conormals of singular flow-outs: `-s / (1 + s²)`. -/
theorem quadQ_singular (a : Conf ι ν) (ha : M.massInner a a = 1) (s : ℝ) :
    M.pair ((√(1 + s ^ 2))⁻¹ • a, -((s * (√(1 + s ^ 2))⁻¹) • a))
      ((√(1 + s ^ 2))⁻¹ • a, -((s * (√(1 + s ^ 2))⁻¹) • a)) = 1 ∧
    M.quadQ ((√(1 + s ^ 2))⁻¹ • a, -((s * (√(1 + s ^ 2))⁻¹) • a)) = -s / (1 + s ^ 2) := by
  have h1 : 0 < 1 + s ^ 2 := by positivity
  have h2 : (√(1 + s ^ 2))⁻¹ * (√(1 + s ^ 2))⁻¹ = (1 + s ^ 2)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt h1.le]
  constructor
  · simp only [pair, ← neg_smul, mInner_smul_left, mInner_smul_right, ha]
    have : (√(1 + s ^ 2))⁻¹ * ((√(1 + s ^ 2))⁻¹ * 1) +
        -(s * (√(1 + s ^ 2))⁻¹) * (-(s * (√(1 + s ^ 2))⁻¹) * 1) =
        (1 + s ^ 2) * ((√(1 + s ^ 2))⁻¹ * (√(1 + s ^ 2))⁻¹) := by ring
    rw [this, h2, mul_inv_cancel₀ h1.ne']
  · simp only [quadQ, ← neg_smul, mInner_smul_left, mInner_smul_right, ha]
    have : -(s * (√(1 + s ^ 2))⁻¹) * ((√(1 + s ^ 2))⁻¹ * 1) =
        -s * ((√(1 + s ^ 2))⁻¹ * (√(1 + s ^ 2))⁻¹) := by ring
    rw [this, h2, div_eq_mul_inv]

/-! ### Lemma 5.4: the curvature kick -/

/-- **Lemma 5.4.** Let `(δq⁻, δv⁻)` be a vector of the unstable graph of a slope `B ≥ 0` just before
a transverse collision, with `δq⁻` the unit vector of the normal space over a unit vector `w`
orthogonal to the relative velocity in its plane with the contact normal. Then just after the
collision `⟨δq⁺, δv⁺⟩ ≥ ‖u_rel‖ / (r cos φ₀) ‖δq⁺‖²`, where `φ₀` is the collision angle. -/
theorem curvature_kick (c : M.Contact) (q V : Conf ι ν) (h : ‖c.rel q‖ = 2 * M.radius)
    (h' : inner ℝ (c.rel q) (c.e.relVel V) < 0) (B : Conf ι ν →ₗ[ℝ] Conf ι ν)
    (hB : ∀ p, 0 ≤ M.massInner p (B p)) (w : EuclideanSpace ℝ (Fin ν)) (hw : ‖w‖ = 1)
    (hwV : inner ℝ w (c.e.relVel V) = 0)
    (hspan : c.rel q ∈ Submodule.span ℝ {c.e.relVel V, w}) :
    let δq := (√c.e.redMass)⁻¹ • c.e.lift w
    let cosφ := -inner ℝ (c.rel q) (c.e.relVel V) / (2 * M.radius * ‖c.e.relVel V‖)
    let ξ := c.tangent q V (δq, B δq)
    M.massInner δq V = 0 ∧ M.massInner δq δq = 1 ∧ M.massInner ξ.1 ξ.1 = 1 ∧ 0 < cosφ ∧ cosφ ≤ 1 ∧
      ‖c.e.relVel V‖ / (M.radius * cosφ) * M.massInner ξ.1 ξ.1 ≤ M.massInner ξ.1 ξ.2 ∧
      ‖c.e.relVel V‖ / M.radius ≤ ‖c.e.relVel V‖ / (M.radius * cosφ) := by
  intro δq cosφ ξ
  have hμ := redMass_pos c.e
  have hr := M.radius_pos
  have hU : c.e.relVel V ≠ 0 := by
    intro h0; rw [h0, inner_zero_right] at h'; exact lt_irrefl _ h'
  have hU' : 0 < ‖c.e.relVel V‖ := norm_pos_iff.2 hU
  have hcos : 0 < cosφ := by simp only [cosφ]; have := neg_pos.2 h'; positivity
  have hcos1 : cosφ ≤ 1 := by
    simp only [cosφ]
    rw [div_le_one (by positivity), ← h]
    have := abs_real_inner_le_norm (c.rel q) (c.e.relVel V)
    exact (neg_le_abs _).trans this
  have hsq : (√c.e.redMass)⁻¹ * (√c.e.redMass)⁻¹ = c.e.redMass⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hμ.le]
  have e1 : M.massInner δq δq = 1 := by
    have h0 : M.massInner (c.e.lift w) (c.e.lift w) = c.e.redMass := by
      rw [mInner_lift, relVel_lift, real_inner_self_eq_norm_sq, hw]; ring
    simp only [δq]
    rw [mInner_smul_left, mInner_smul_right, h0, ← mul_assoc, hsq, inv_mul_cancel₀ hμ.ne']
  have e2 : M.massInner δq V = 0 := by
    simp only [δq, mInner_smul_left]
    rw [mInner_comm, mInner_lift, real_inner_comm, hwV]; ring
  have e3 : M.massInner ξ.1 ξ.1 = 1 := by
    simp only [ξ, Contact.tangent_apply]; rw [mInner_out _ _ _ _ h, e1]
  -- the contact normal in the plane of the relative velocity and `w`
  obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.1 hspan
  have f1 : inner ℝ (c.rel q) (c.e.relVel V) = x * ‖c.e.relVel V‖ ^ 2 := by
    rw [← hxy, inner_add_left, real_inner_smul_left, real_inner_smul_left, hwV,
      real_inner_self_eq_norm_sq]; ring
  have f2 : inner ℝ (c.rel q) w = y := by
    rw [← hxy, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hw, real_inner_comm, hwV]; ring
  have f3 : x ^ 2 * ‖c.e.relVel V‖ ^ 2 + y ^ 2 = (2 * M.radius) ^ 2 := by
    have hwV' : inner ℝ (c.e.relVel V) w = 0 := by rw [real_inner_comm]; exact hwV
    rw [← h, ← hxy, norm_add_sq_real, norm_smul, norm_smul, hw, real_inner_smul_left,
      real_inner_smul_right, hwV', mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
    ring
  have hx : x ≠ 0 := by rintro rfl; rw [f1] at h'; simp at h'
  have g1 : c.e.relVel δq = (√c.e.redMass)⁻¹ • w := by simp only [δq, map_smul, relVel_lift]
  have g2 : inner ℝ (c.contactVar q V δq) (c.contactVar q V δq) =
      c.e.redMass⁻¹ * ((2 * M.radius) ^ 2 / (x ^ 2 * ‖c.e.relVel V‖ ^ 2)) := by
    rw [Contact.contactVar_apply, Contact.hitVar_apply, g1, real_inner_smul_right, f2, f1]
    rw [real_inner_self_eq_norm_sq, norm_add_sq_real, norm_smul, norm_smul, hw,
      real_inner_smul_left, real_inner_smul_right, hwV, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, mul_pow, sq_abs, ← f3]
    have hs2 : ((√c.e.redMass)⁻¹) ^ 2 = c.e.redMass⁻¹ := by rw [sq, hsq]
    have hn := hU'.ne'
    rw [show (-(x * ‖c.e.relVel V‖ ^ 2)⁻¹ * ((√c.e.redMass)⁻¹ * y)) ^ 2 =
      ((x * ‖c.e.relVel V‖ ^ 2)⁻¹) ^ 2 * (((√c.e.redMass)⁻¹) ^ 2 * y ^ 2) by ring, hs2]
    field_simp
    rw [Real.sq_sqrt hμ.le]
    ring
  have g3 : M.massInner ξ.1 ξ.2 = M.massInner δq (B δq) +
      ‖c.e.relVel V‖ / (M.radius * cosφ) := by
    simp only [ξ, Contact.tangent_apply]
    rw [mInner_add_right, mInner_out _ _ _ _ h, mInner_out_kick c q V δq δq h h'.ne, g2]
    congr 1
    simp only [cosφ]
    rw [f1]
    have hn := hU'.ne'
    field_simp
  refine ⟨e2, e1, e3, hcos, hcos1, ?_, ?_⟩
  · rw [e3, mul_one, g3]
    linarith [hB δq]
  · apply div_le_div_of_nonneg_left hU'.le (by positivity)
    nlinarith

end Model

end HardBallsBox
