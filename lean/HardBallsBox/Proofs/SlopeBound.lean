-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Top
public import HardBallsBox.Proofs.Mass

/-!
# The bound for sums of two slopes

Two symmetric operators `A`, `B` that are small multiples of the identity on subspaces `N₁`, `N₂` and
uniformly positive on the orthogonal complements. The solutions of `(A + B) w = B p` are split along
`N₁ ⊓ N₂`: on the intersection the equation is scalar, on its complement the form of `A + B` is
bounded below by the angle condition, and the right side is estimated by the inequality
`2 ⟨B p, w⟩ ≤ ⟨B p, p⟩ + ⟨B w, w⟩`.
-/

public section

namespace HardBallsBox

open Set
open scoped BigOperators

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- The square of a sum of two orthogonal vectors. -/
theorem slbd_pythagoras {x y : Conf ι ν} (h : M.massInner y x = 0) :
    M.massInner (x + y) (x + y) = M.massInner x x + M.massInner y y := by
  rw [mInner_add_left, mInner_add_right, mInner_add_right, mInner_comm x y, h]
  ring

/-- The form of a symmetric operator that is a multiple of the identity on `N` and pinched on the
orthogonal complement of `N`: it dominates the square of the distance to a point of `N`, and it is
bounded by a multiple of the square. -/
theorem slbd_form_bounds {c C₀ Λ a : ℝ} (hΛ : 1 ≤ Λ) (hC : C₀ ≤ Λ) (ha : 0 < a) (ha1 : a ≤ 1)
    {N : Submodule ℝ (Conf ι ν)} {A : Conf ι ν →ₗ[ℝ] Conf ι ν}
    (hA : ∀ u w, M.massInner (A u) w = M.massInner u (A w)) (hN : ∀ u ∈ N, A u = a • u)
    (hbd : ∀ u, (∀ m ∈ N, M.massInner u m = 0) →
      c * M.massInner u u ≤ M.massInner (A u) u ∧ M.massInner (A u) u ≤ C₀ * M.massInner u u)
    (x : Conf ι ν) :
    ∃ m ∈ N, c * M.massInner (x - m) (x - m) ≤ M.massInner (A x) x ∧
      M.massInner (A x) x ≤ Λ * M.massInner x x := by
  obtain ⟨m, hm, hort⟩ := M.exists_decomp N x
  refine ⟨m, hm, ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, x = m + y := ⟨x - m, by abel⟩
  rw [add_sub_cancel_left] at hort ⊢
  obtain ⟨h1, h2⟩ := hbd y hort
  have hym := hort m hm
  have hform : M.massInner (A (m + y)) (m + y) =
      a * M.massInner m m + M.massInner (A y) y := by
    rw [map_add, mInner_add_left, mInner_add_right, mInner_add_right, hA y m, hN m hm,
      mInner_smul_left, mInner_smul_left, mInner_smul_right, mInner_comm m y, hym]
    ring
  have hmm := mInner_self_nonneg (M := M) m
  have hyy := mInner_self_nonneg (M := M) y
  rw [hform, slbd_pythagoras hym]
  constructor
  · nlinarith [mul_nonneg ha.le hmm]
  · nlinarith [mul_le_mul_of_nonneg_right (ha1.trans hΛ) hmm, mul_le_mul_of_nonneg_right hC hyy]

/-- The inequality `2 ⟨B p, w⟩ ≤ ⟨B p, p⟩ + ⟨B w, w⟩` for a symmetric nonnegative operator. -/
theorem slbd_young {B : Conf ι ν →ₗ[ℝ] Conf ι ν}
    (hB : ∀ u w, M.massInner (B u) w = M.massInner u (B w))
    (hpos : ∀ u, 0 ≤ M.massInner (B u) u) (p w : Conf ι ν) :
    2 * M.massInner (B p) w ≤ M.massInner (B p) p + M.massInner (B w) w := by
  have h := hpos (p - w)
  rw [map_sub, mInner_sub_left, mInner_sub_right, mInner_sub_right, hB w p,
    mInner_comm w (B p)] at h
  linarith

/-- The bound for the squares of the mass norms. -/
theorem slbd_sq_bound {c C₀ κ Λ : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hΛ : 1 ≤ Λ) (hC : C₀ ≤ Λ)
    {N₁ N₂ : Submodule ℝ (Conf ι ν)} {A B : Conf ι ν →ₗ[ℝ] Conf ι ν} {α β : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hA : ∀ u w, M.massInner (A u) w = M.massInner u (A w))
    (hB : ∀ u w, M.massInner (B u) w = M.massInner u (B w))
    (hN₁ : ∀ u ∈ N₁, A u = α • u) (hN₂ : ∀ u ∈ N₂, B u = β • u)
    (hbA : ∀ u, (∀ m ∈ N₁, M.massInner u m = 0) →
      c * M.massInner u u ≤ M.massInner (A u) u ∧ M.massInner (A u) u ≤ C₀ * M.massInner u u)
    (hbB : ∀ u, (∀ m ∈ N₂, M.massInner u m = 0) →
      c * M.massInner u u ≤ M.massInner (B u) u ∧ M.massInner (B u) u ≤ C₀ * M.massInner u u)
    (hang : ∀ u, (∀ m ∈ N₁ ⊓ N₂, M.massInner u m = 0) → ∀ m₁ ∈ N₁, ∀ m₂ ∈ N₂,
      κ * M.massInner u u ≤ M.massInner (u - m₁) (u - m₁) + M.massInner (u - m₂) (u - m₂))
    {p w : Conf ι ν} (h : A w + B w = B p) :
    M.massInner w w ≤ (1 + Λ / (c * κ)) * M.massInner p p := by
  have hposB : ∀ u, 0 ≤ M.massInner (B u) u := fun u => by
    obtain ⟨m, -, h1, -⟩ := slbd_form_bounds hΛ hC hβ hβ1 hB hN₂ hbB u
    exact (mul_nonneg hc.le (mInner_self_nonneg _)).trans h1
  obtain ⟨d, hd, hx⟩ := M.exists_decomp (N₁ ⊓ N₂) w
  obtain ⟨x, rfl⟩ : ∃ x, w = d + x := ⟨w - d, by abel⟩
  rw [add_sub_cancel_left] at hx
  obtain ⟨b, hb, hy⟩ := M.exists_decomp (N₁ ⊓ N₂) p
  obtain ⟨y, rfl⟩ : ∃ y, p = b + y := ⟨p - b, by abel⟩
  rw [add_sub_cancel_left] at hy
  have hAd := hN₁ d hd.1
  have hBd := hN₂ d hd.2
  have hBb := hN₂ b hb.2
  have hxd := hx d hd
  have hxb := hx b hb
  have hyd := hy d hd
  -- the component in the intersection
  have hD : (α + β) * M.massInner d d = β * M.massInner b d := by
    have h1 := congrArg (fun z => M.massInner z d) h
    simp only [mInner_add_left] at h1
    rw [hA, hB, hB, hAd, hBd] at h1
    simp only [mInner_add_left, mInner_smul_right, hxd, hyd] at h1
    linarith
  have hD' : M.massInner d d ≤ M.massInner b b := by
    have h1 := mInner_self_nonneg (M := M) (b - d)
    rw [mInner_sub_left, mInner_sub_right, mInner_sub_right, mInner_comm d b] at h1
    have h2 := mInner_self_nonneg (M := M) d
    have h3 : β * M.massInner d d ≤ β * M.massInner b d := by nlinarith [mul_nonneg hα.le h2]
    have h4 := le_of_mul_le_mul_left h3 hβ
    linarith
  -- the component in the complement
  have hE : M.massInner (A x) x + M.massInner (B x) x = M.massInner (B y) x := by
    have h1 := congrArg (fun z => M.massInner z x) h
    simp only [map_add, hAd, hBd, hBb, mInner_add_left, mInner_smul_left] at h1
    rw [mInner_comm d x, mInner_comm b x, hxd, hxb] at h1
    linarith
  obtain ⟨m₁, hm₁, hA1, -⟩ := slbd_form_bounds hΛ hC hα hα1 hA hN₁ hbA x
  obtain ⟨m₂, hm₂, hB1, -⟩ := slbd_form_bounds hΛ hC hβ hβ1 hB hN₂ hbB x
  obtain ⟨-, -, -, hBy⟩ := slbd_form_bounds hΛ hC hβ hβ1 hB hN₂ hbB y
  have hA0 : 0 ≤ M.massInner (A x) x := (mul_nonneg hc.le (mInner_self_nonneg _)).trans hA1
  have hY := slbd_young hB hposB y x
  have hang' := mul_le_mul_of_nonneg_left (hang x hx m₁ hm₁ m₂ hm₂) hc.le
  have hE' : c * κ * M.massInner x x ≤ Λ * M.massInner y y := by linarith
  have hcκ : 0 < c * κ := mul_pos hc hκ
  have hE'' : M.massInner x x ≤ Λ / (c * κ) * M.massInner y y := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hcκ]
    linarith
  have hq : 0 ≤ Λ / (c * κ) := div_nonneg (zero_le_one.trans hΛ) hcκ.le
  rw [slbd_pythagoras hxd, slbd_pythagoras (hy b hb)]
  nlinarith [mul_nonneg hq (mInner_self_nonneg (M := M) b), mInner_self_nonneg (M := M) y]

/-- Two symmetric operators that are small multiples of the identity on the subspaces `N₁`, `N₂` and
uniformly positive on their orthogonal complements: the solutions of `(A + B) w = B p` are
bounded by a multiple of `p`, uniformly, when the two subspaces meet at an angle. -/
theorem slope_sum_bound {c C₀ κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    ∃ K > (0 : ℝ), ∀ (N₁ N₂ : Submodule ℝ (Conf ι ν)) (A B : Conf ι ν →ₗ[ℝ] Conf ι ν) (α β : ℝ),
      0 < α → α ≤ 1 → 0 < β → β ≤ 1 →
      (∀ u w, M.massInner (A u) w = M.massInner u (A w)) →
      (∀ u w, M.massInner (B u) w = M.massInner u (B w)) →
      (∀ u ∈ N₁, A u = α • u) → (∀ u ∈ N₂, B u = β • u) →
      (∀ u, (∀ m ∈ N₁, M.massInner u m = 0) →
        c * M.massInner u u ≤ M.massInner (A u) u ∧ M.massInner (A u) u ≤ C₀ * M.massInner u u) →
      (∀ u, (∀ m ∈ N₂, M.massInner u m = 0) →
        c * M.massInner u u ≤ M.massInner (B u) u ∧ M.massInner (B u) u ≤ C₀ * M.massInner u u) →
      (∀ u, (∀ m ∈ N₁ ⊓ N₂, M.massInner u m = 0) → ∀ m₁ ∈ N₁, ∀ m₂ ∈ N₂,
        κ * M.massInner u u ≤ M.massInner (u - m₁) (u - m₁) + M.massInner (u - m₂) (u - m₂)) →
      (∀ w, A w + B w = 0 → w = 0) ∧
        ∀ p w, A w + B w = B p → M.massNorm w ≤ K * M.massNorm p := by
  have hq : 0 < 1 + max C₀ 1 / (c * κ) :=
    add_pos_of_pos_of_nonneg one_pos
      (div_nonneg (zero_le_one.trans (le_max_right _ _)) (mul_pos hc hκ).le)
  refine ⟨√(1 + max C₀ 1 / (c * κ)), Real.sqrt_pos.2 hq, ?_⟩
  intro N₁ N₂ A B α β hα hα1 hβ hβ1 hA hB hN₁ hN₂ hbA hbB hang
  have key : ∀ p w, A w + B w = B p →
      M.massInner w w ≤ (1 + max C₀ 1 / (c * κ)) * M.massInner p p := fun p w h =>
    slbd_sq_bound hc hκ (le_max_right _ _) (le_max_left _ _) hα hα1 hβ hβ1 hA hB hN₁ hN₂ hbA hbB
      hang h
  refine ⟨fun w hw => ?_, fun p w h => ?_⟩
  · have h1 := key 0 w (by rw [hw, map_zero])
    rw [mInner_zero_left, mul_zero] at h1
    exact mInner_self_eq_zero.1 (le_antisymm h1 (mInner_self_nonneg w))
  · unfold massNorm
    rw [← Real.sqrt_mul hq.le]
    exact Real.sqrt_le_sqrt (key p w h)

end Model

end HardBallsBox
