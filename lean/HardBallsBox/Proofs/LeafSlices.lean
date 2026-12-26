-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.MeetingPointEq
public import HardBallsBox.Proofs.LeafBase
public import HardBallsBox.Proofs.Mass
public import HardBallsBox.Proofs.RateDisplacement
public import HardBallsBox.Proofs.Companions
public import HardBallsBox.Proofs.SlopeBound
public import HardBallsBox.Proofs.SmallChange

/-!
# Trivial slices from two families of leaves

The set `S` consists of the states of `S₁` whose reversed state lies in `S₂`. Let `A` and `A'` be
disjoint open sets that cover the complement of `S` in a product box `Q × B`. A state `y` and its
translate `y'` by `ε p` in the direction of the positions belong to the same of the two sets, when the
segment between them avoids `S`, and also when there are leaves of the size `K ε` through `y` and
through the reversed state of `y'`: the two leaves meet, and a curve in their union joins `y` and `y'`
outside `S`. The remaining states have the volume `o(ε)`, because they are near the set `S₂`, which
is null on the hypersurfaces that carry the exceptional states of the first family, and conversely.
Hence `A` hardly changes under small translations, and its slices are trivial.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology Metric
open scoped BigOperators ENNReal NNReal

/-! ### Exhaustion of a product box -/

/-- An open set is the union of an increasing sequence of open sets with a positive distance from the
complement, and these are convex when the given set is convex. -/
theorem slld_exhaust {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {Q : Set X}
    (hQ : IsOpen Q) :
    ∃ Q' : ℕ → Set X, (∀ n, IsOpen (Q' n)) ∧ (Convex ℝ Q → ∀ n, Convex ℝ (Q' n)) ∧ Monotone Q' ∧
      (∀ n, ∀ q ∈ Q' n, ball q (1 / ((n : ℝ) + 1)) ⊆ Q) ∧ ∀ q ∈ Q, ∃ n, q ∈ Q' n := by
  refine ⟨fun n => {q | ∃ r > 1 / ((n : ℝ) + 1), ball q r ⊆ Q}, fun n => ?_, fun hc n => ?_,
    fun n k hnk q hq => ?_, fun n q hq => ?_, fun q hq => ?_⟩
  · rw [Metric.isOpen_iff]
    rintro q ⟨r, hr, hrQ⟩
    refine ⟨(r - 1 / ((n : ℝ) + 1)) / 2, by linarith, fun q' hq' => ?_⟩
    refine ⟨(r + 1 / ((n : ℝ) + 1)) / 2, by linarith, (ball_subset_ball' ?_).trans hrQ⟩
    rw [mem_ball] at hq'
    linarith
  · rintro q ⟨r, hr, hrQ⟩ q' ⟨r', hr', hrQ'⟩ a b ha hb hab
    refine ⟨min r r', lt_min hr hr', fun x hx => ?_⟩
    rw [mem_ball_iff_norm] at hx
    have h1 : q + (x - (a • q + b • q')) ∈ Q := hrQ (by
      rw [mem_ball_iff_norm, add_sub_cancel_left]
      exact hx.trans_le (min_le_left _ _))
    have h2 : q' + (x - (a • q + b • q')) ∈ Q := hrQ' (by
      rw [mem_ball_iff_norm, add_sub_cancel_left]
      exact hx.trans_le (min_le_right _ _))
    have h3 := hc h1 h2 ha hb hab
    have h4 : a • (q + (x - (a • q + b • q'))) + b • (q' + (x - (a • q + b • q'))) = x := by
      have h5 : a • (q + (x - (a • q + b • q'))) + b • (q' + (x - (a • q + b • q'))) =
          (a • q + b • q') + (a + b) • (x - (a • q + b • q')) := by module
      rw [h5, hab, one_smul]
      abel
    rwa [h4] at h3
  · obtain ⟨r, hr, hrQ⟩ := hq
    refine ⟨r, lt_of_le_of_lt ?_ hr, hrQ⟩
    have : (n : ℝ) ≤ k := by exact_mod_cast hnk
    gcongr
  · obtain ⟨r, hr, hrQ⟩ := hq
    exact (ball_subset_ball hr.le).trans hrQ
  · obtain ⟨r, hr, hrQ⟩ := Metric.isOpen_iff.1 hQ q hq
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    exact ⟨n, r, hn, hrQ⟩

/-- When the slices over all members of an exhaustion are trivial, then the slices over the union are
trivial. -/
theorem slld_slices_of_exhaust {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {κ : Measure Y} {Q : Set X} {B : Set Y} {Q' : ℕ → Set X} {B' : ℕ → Set Y}
    (hQ' : Monotone Q') (hB' : Monotone B') (hQ : ∀ q ∈ Q, ∃ n, q ∈ Q' n)
    (hB : ∀ v ∈ B, ∃ n, v ∈ B' n) {A A' : Set (X × Y)}
    (h : ∀ n, ∀ᵐ v ∂κ, v ∈ B' n → (∀ᵐ q ∂μ, q ∈ Q' n → (q, v) ∈ A) ∨
      ∀ᵐ q ∂μ, q ∈ Q' n → (q, v) ∈ A') :
    ∀ᵐ v ∂κ, v ∈ B → (∀ᵐ q ∂μ, q ∈ Q → (q, v) ∈ A) ∨ ∀ᵐ q ∂μ, q ∈ Q → (q, v) ∈ A' := by
  have key : ∀ (v : Y) (D : Set (X × Y)),
      (∃ᶠ n in atTop, ∀ᵐ q ∂μ, q ∈ Q' n → (q, v) ∈ D) → ∀ᵐ q ∂μ, q ∈ Q → (q, v) ∈ D := by
    intro v D hD
    have h1 : ∀ᵐ q ∂μ, ∀ n, (∀ᵐ q ∂μ, q ∈ Q' n → (q, v) ∈ D) → q ∈ Q' n → (q, v) ∈ D := by
      rw [ae_all_iff]
      intro n
      by_cases hn : ∀ᵐ q ∂μ, q ∈ Q' n → (q, v) ∈ D
      · exact hn.mono fun q hq _ => hq
      · exact Eventually.of_forall fun q hq => absurd hq hn
    filter_upwards [h1] with q hq hqQ
    obtain ⟨n, hn⟩ := hQ q hqQ
    obtain ⟨k, hk, hkD⟩ := (frequently_atTop.1 hD) n
    exact hq k hkD (hQ' hk hn)
  filter_upwards [ae_all_iff.2 h] with v hv hvB
  by_cases hA : ∃ᶠ n in atTop, ∀ᵐ q ∂μ, q ∈ Q' n → (q, v) ∈ A
  · exact Or.inl (key v A hA)
  · refine Or.inr (key v A' ?_)
    obtain ⟨n₀, hn₀⟩ := hB v hvB
    refine Eventually.frequently ?_
    filter_upwards [not_frequently.1 hA, eventually_ge_atTop n₀] with n hn hn₀'
    exact (hv n (hB' hn₀' hn₀)).resolve_left hn

/-- Two points of a preconnected set in the union of two disjoint open sets belong to the same of
them. -/
theorem slld_same_side {Z : Type*} [TopologicalSpace Z] {A A' G : Set Z} (hA : IsOpen A)
    (hA' : IsOpen A') (hd : Disjoint A A') (hG : IsPreconnected G) (hsub : G ⊆ A ∪ A') {y y' : Z}
    (hy : y ∈ G) (hy' : y' ∈ G) : y ∈ A ↔ y' ∈ A :=
  ⟨fun h => hG.subset_left_of_subset_union hA hA' hd hsub ⟨y, hy, h⟩ hy',
    fun h => hG.subset_left_of_subset_union hA hA' hd hsub ⟨y', hy', h⟩ hy⟩

namespace Model

namespace Slld

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### Slopes -/

/-- The norm and the mass norm are equivalent. -/
theorem slld_norms (M : Model ι ν) : ∃ a > (0 : ℝ), (∀ x : Conf ι ν, ‖x‖ ≤ a * M.massNorm x) ∧
    ∀ x : Conf ι ν, M.massNorm x ≤ a * ‖x‖ := by
  obtain ⟨a, ha, h⟩ := Coma.coma_norm_le M
  obtain ⟨b, hb, h'⟩ := M.massIso.toContinuousLinearMap.bound
  refine ⟨max a b, lt_max_of_lt_left ha, fun x => (h x).trans ?_, fun x => ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Rate.rate_massNorm_nonneg x)
  · rw [Rate.rate_massNorm_eq]
    exact (h' x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x))

/-- The form of a slope operator is positive definite, and the operator has a bound in the mass norm. -/
theorem slld_form {N : Submodule ℝ (Conf ι ν)} {A : Conf ι ν →ₗ[ℝ] Conf ι ν} {α c C₀ : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hc : 0 < c) (h : M.SlopeLike N A α c C₀) :
    (∀ w, 0 ≤ M.massInner (A w) w) ∧ (∀ w, M.massInner (A w) w = 0 → w = 0) ∧
      ∀ w, M.massNorm (A w) ≤ max C₀ 1 * M.massNorm w := by
  obtain ⟨hsym, hN, hbd⟩ := h
  have hb := fun w => slbd_form_bounds (M := M) (c := c) (le_max_right C₀ 1) (le_max_left C₀ 1)
    hα hα1 hsym hN hbd w
  have hpos : ∀ w, 0 ≤ M.massInner (A w) w := fun w => by
    obtain ⟨m, -, h1, -⟩ := hb w
    exact (mul_nonneg hc.le (mInner_self_nonneg _)).trans h1
  refine ⟨hpos, fun w hw => ?_, fun w => ?_⟩
  · obtain ⟨m, hm, h1, -⟩ := hb w
    rw [hw] at h1
    have h2 : M.massInner (w - m) (w - m) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h1 hc) (mInner_self_nonneg _)
    have h3 : w = m := sub_eq_zero.1 (mInner_self_eq_zero.1 h2)
    rw [h3, hN m hm, mInner_smul_left] at hw
    rw [h3]
    exact mInner_self_eq_zero.1 ((mul_eq_zero.1 hw).resolve_left hα.ne')
  · set Λ := max C₀ 1 with hΛ
    have hΛ0 : 0 < Λ := zero_lt_one.trans_le (le_max_right _ _)
    obtain ⟨-, -, -, h1⟩ := hb w
    obtain ⟨-, -, -, h2⟩ := hb (Λ⁻¹ • A w)
    have h3 := slbd_young hsym hpos w (Λ⁻¹ • A w)
    rw [mInner_smul_right] at h3
    rw [mInner_smul_right (M := M) _ (Λ⁻¹ • A w), mInner_smul_left (M := M) _ (A w)] at h2
    have h4 : Λ * (Λ⁻¹ * (Λ⁻¹ * M.massInner (A w) (A w))) = Λ⁻¹ * M.massInner (A w) (A w) := by
      field_simp
    rw [h4] at h2
    have h5 : Λ⁻¹ * M.massInner (A w) (A w) ≤ Λ * M.massInner w w := by linarith
    have h6 : M.massInner (A w) (A w) ≤ Λ ^ 2 * M.massInner w w := by
      have h7 := mul_le_mul_of_nonneg_left h5 hΛ0.le
      rw [mul_inv_cancel_left₀ hΛ0.ne'] at h7
      linarith [h7]
    unfold massNorm
    calc √(M.massInner (A w) (A w)) ≤ √(Λ ^ 2 * M.massInner w w) := Real.sqrt_le_sqrt h6
      _ = Λ * √(M.massInner w w) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hΛ0.le]

/-- Weaker constants for the slopes. -/
theorem slld_slope_mono {N : Submodule ℝ (Conf ι ν)} {A : Conf ι ν →ₗ[ℝ] Conf ι ν}
    {α c C₀ c' C₀' : ℝ} (hc : c' ≤ c) (hC : C₀ ≤ C₀') (h : M.SlopeLike N A α c C₀) :
    M.SlopeLike N A α c' C₀' := by
  refine ⟨h.1, h.2.1, fun u hu => ?_⟩
  obtain ⟨h1, h2⟩ := h.2.2 u hu
  exact ⟨(mul_le_mul_of_nonneg_right hc (mInner_self_nonneg u)).trans h1,
    h2.trans (mul_le_mul_of_nonneg_right hC (mInner_self_nonneg u))⟩

/-- Weaker constants for a leaf. -/
theorem slld_leaf_mono {S : Set (Conf ι ν × Conf ι ν)}
    {N : Conf ι ν × Conf ι ν → Submodule ℝ (Conf ι ν)} {y : Conf ι ν × Conf ι ν}
    {r c C₀ c' C₀' : ℝ} (hc : c' ≤ c) (hC : C₀ ≤ C₀') (h : M.LeafAt S N c C₀ y r) :
    M.LeafAt S N c' C₀' y r := by
  obtain ⟨V, hV, h0, h⟩ := h
  refine ⟨V, hV, h0, fun u hu => ⟨(h u hu).1, ?_⟩⟩
  obtain ⟨A, α, h1, h2, h3, h4⟩ := (h u hu).2
  exact ⟨A, α, h1, h2, h3, slld_slope_mono hc hC h4⟩

/-- A function whose derivative is minus a slope operator is Lipschitz on balls, with a constant that
depends only on the bound for the slopes. -/
theorem slld_lipschitz {a : ℝ} (ha : 0 < a) (h1 : ∀ x : Conf ι ν, ‖x‖ ≤ a * M.massNorm x)
    (h2 : ∀ x : Conf ι ν, M.massNorm x ≤ a * ‖x‖) {c C₀ : ℝ} (hc : 0 < c)
    {N : Conf ι ν → Submodule ℝ (Conf ι ν)} {V : Conf ι ν → Conf ι ν} {q : Conf ι ν} {r : ℝ}
    (hV : ContDiffOn ℝ 2 V (ball q r))
    (hs : ∀ u ∈ ball q r, ∃ (A : Conf ι ν →ₗ[ℝ] Conf ι ν) (α : ℝ), 0 < α ∧ α ≤ 1 ∧
      (∀ w, fderiv ℝ V u w = -A w) ∧ M.SlopeLike (N u) A α c C₀)
    {u u' : Conf ι ν} (hu : u ∈ ball q r) (hu' : u' ∈ ball q r) :
    ‖V u' - V u‖ ≤ a * (max C₀ 1 * a) * ‖u' - u‖ := by
  have hΛ0 : 0 < max C₀ 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine (convex_ball q r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun x hx => (hV.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num))
    (fun x hx => ?_) hu hu'
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  obtain ⟨A, α, hα, hα1, hA, hsl⟩ := hs x hx
  rw [hA, norm_neg]
  calc ‖A w‖ ≤ a * M.massNorm (A w) := h1 _
    _ ≤ a * (max C₀ 1 * M.massNorm w) := by
      gcongr
      exact (slld_form hα hα1 hc hsl).2.2 w
    _ ≤ a * (max C₀ 1 * (a * ‖w‖)) := by
      gcongr
      exact h2 w
    _ = a * (max C₀ 1 * a) * ‖w‖ := by ring

/-! ### The leaves of a state and of its translate meet -/

/-- A leaf through the state `y` and a leaf through the reversed state of the translate of `y` by `p` meet,
so the state and its translate are joined by a connected set that avoids the common closed set. -/
theorem slld_connect (M : Model ι ν) {c C₀ κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    ∃ C > (0 : ℝ), ∀ (S₁ S₂ : Set (Conf ι ν × Conf ι ν)) (F : Conf ι ν → Submodule ℝ (Conf ι ν))
      (N₂ : Conf ι ν × Conf ι ν → Submodule ℝ (Conf ι ν)) (O : Set (Conf ι ν × Conf ι ν))
      (y : Conf ι ν × Conf ι ν) (p : Conf ι ν) (r R : ℝ),
      (∀ x ∈ O, ∀ u, (∀ m ∈ F x.2 ⊓ N₂ (x.1, -x.2), M.massInner u m = 0) →
        ∀ m₁ ∈ F x.2, ∀ m₂ ∈ N₂ (x.1, -x.2), κ * M.massInner u u ≤
          M.massInner (u - m₁) (u - m₁) + M.massInner (u - m₂) (u - m₂)) →
      ball y.1 R ×ˢ ball y.2 R ⊆ O → C * ‖p‖ < r → C * ‖p‖ < R →
      M.LeafAt S₁ (fun x => F x.2) c C₀ y r → M.LeafAt S₂ N₂ c C₀ (y.1 + p, -y.2) r →
      ∃ G ⊆ O, IsPreconnected G ∧ y ∈ G ∧ (y.1 + p, y.2) ∈ G ∧
        ∀ x ∈ G, ¬ (x ∈ S₁ ∧ (x.1, -x.2) ∈ S₂) := by
  obtain ⟨a, ha, h1, h2⟩ := slld_norms M
  obtain ⟨K, hK, hslope⟩ := slope_sum_bound (M := M) (C₀ := C₀) hc hκ
  set C₁ : ℝ := a * (K * a) with hC₁
  set L : ℝ := a * (max C₀ 1 * a) with hL
  have hΛ0 : 0 < max C₀ 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hC₁0 : 0 < C₁ := by positivity
  have hL0 : 0 < L := by positivity
  refine ⟨(C₁ + 1) * (L + 1), by positivity, ?_⟩
  rintro S₁ S₂ F N₂ O y p r R hO hRO hr hR ⟨V, hV, hVy, hVs⟩ ⟨V₂, hV₂, hV₂y, hV₂s⟩
  dsimp only at hV hVs hV₂ hV₂y hV₂s
  have hp := norm_nonneg p
  have e1 : (C₁ + 1) * ‖p‖ ≤ (C₁ + 1) * (L + 1) * ‖p‖ := by
    have : 0 ≤ (C₁ + 1) * L * ‖p‖ := by positivity
    linarith
  have e2 : L * ((C₁ + 1) * ‖p‖) ≤ (C₁ + 1) * (L + 1) * ‖p‖ := by
    have : 0 ≤ (C₁ + 1) * ‖p‖ := by positivity
    linarith
  -- positions near the two base points
  have hD : ∀ u ∈ closedBall y.1 ((C₁ + 1) * ‖p‖), u ∈ ball y.1 r := fun u hu =>
    closedBall_subset_ball (e1.trans_lt hr) hu
  have hD' : ∀ u ∈ closedBall (y.1 + p) ((C₁ + 1) * ‖p‖), u ∈ ball (y.1 + p) r := fun u hu =>
    closedBall_subset_ball (e1.trans_lt hr) hu
  have hs1 : ∀ u ∈ closedBall y.1 (C₁ * ‖p‖), ∀ s ∈ Icc (0 : ℝ) 1,
      u + s • p ∈ closedBall (y.1 + p) ((C₁ + 1) * ‖p‖) ∧
        u + s • p ∈ closedBall y.1 ((C₁ + 1) * ‖p‖) := by
    intro u hu s hs
    rw [mem_closedBall_iff_norm] at hu
    constructor
    · rw [mem_closedBall_iff_norm]
      calc ‖u + s • p - (y.1 + p)‖ = ‖(u - y.1) - (1 - s) • p‖ := by congr 1; module
        _ ≤ ‖u - y.1‖ + ‖(1 - s) • p‖ := norm_sub_le _ _
        _ ≤ C₁ * ‖p‖ + 1 * ‖p‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]
          gcongr
          linarith [hs.1]
        _ = (C₁ + 1) * ‖p‖ := by ring
    · rw [mem_closedBall_iff_norm]
      calc ‖u + s • p - y.1‖ = ‖(u - y.1) + s • p‖ := by congr 1; module
        _ ≤ ‖u - y.1‖ + ‖s • p‖ := norm_add_le _ _
        _ ≤ C₁ * ‖p‖ + 1 * ‖p‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
          gcongr
          exact hs.2
        _ = (C₁ + 1) * ‖p‖ := by ring
  have hsub : closedBall y.1 (C₁ * ‖p‖) ⊆ closedBall y.1 ((C₁ + 1) * ‖p‖) :=
    closedBall_subset_closedBall (by linarith)
  -- the values on the two leaves stay near the velocity of `y`
  have hVl : ∀ u ∈ closedBall y.1 ((C₁ + 1) * ‖p‖), V u ∈ ball y.2 R := by
    intro u hu
    have h3 := slld_lipschitz (N := fun u => F (V u)) ha h1 h2 hc hV (fun u hu => (hVs u hu).2)
      (hD y.1 (mem_closedBall_self (by positivity))) (hD u hu)
    rw [mem_closedBall_iff_norm] at hu
    rw [mem_ball_iff_norm, ← hVy]
    exact ((h3.trans (mul_le_mul_of_nonneg_left hu hL0.le)).trans e2).trans_lt hR
  have hWl : ∀ u ∈ closedBall (y.1 + p) ((C₁ + 1) * ‖p‖), -V₂ u ∈ ball y.2 R := by
    intro u hu
    have h3 := slld_lipschitz (N := fun u => N₂ (u, V₂ u)) ha h1 h2 hc hV₂
      (fun u hu => (hV₂s u hu).2) (hD' (y.1 + p) (mem_closedBall_self (by positivity))) (hD' u hu)
    rw [mem_closedBall_iff_norm] at hu
    rw [mem_ball_iff_norm, ← norm_neg]
    have h4 : -(-V₂ u - y.2) = V₂ u - V₂ (y.1 + p) := by rw [hV₂y]; abel
    rw [h4]
    exact ((h3.trans (mul_le_mul_of_nonneg_left hu hL0.le)).trans e2).trans_lt hR
  have hW' : ∀ u w, fderiv ℝ (fun z => -V₂ z) u w = -fderiv ℝ V₂ u w := by
    intro u w
    rw [fderiv_fun_neg]
    rfl
  -- the meeting point
  obtain ⟨u, hu, huV⟩ := exists_meeting_point_of_eq (C := C₁) hC₁0 (q := y.1) (p := p) (V := V)
    (W := fun z => -V₂ z) (D := ball y.1 r) (D' := ball (y.1 + p) r) isOpen_ball isOpen_ball hV
    hV₂.neg (fun u hu => hD u (hsub hu)) (fun u hu s hs => hD' _ (hs1 u hu s hs).1)
    (by rw [hVy, hV₂y, neg_neg])
    (by
      intro u hu s hs w hw
      obtain ⟨A, α, hα, hα1, hA, hAs⟩ := (hVs u (hD u (hsub hu))).2
      obtain ⟨A₂, β, hβ, hβ1, hA₂, hA₂s⟩ := (hV₂s _ (hD' _ (hs1 u hu s hs).1)).2
      rw [hW', hA, hA₂, neg_neg] at hw
      have h3 := (slld_form hα hα1 hc hAs)
      have h4 := (slld_form hβ hβ1 hc hA₂s).1 w
      have h5 := h3.1 w
      refine h3.2.1 w (le_antisymm ?_ h5)
      have h6 : M.massInner (A₂ w) w = -M.massInner (A w) w := by
        rw [hw, stab_neg_left]
      linarith)
    (by
      intro u hu s hs hval w hw
      obtain ⟨A, α, hα, hα1, hA, hAs⟩ := (hVs u (hD u (hsub hu))).2
      obtain ⟨A₂, β, hβ, hβ1, hA₂, hA₂s⟩ := (hV₂s _ (hD' _ (hs1 u hu s hs).1)).2
      have hval' : V₂ (u + s • p) = -V u := by rw [hval, neg_neg]
      rw [hval'] at hA₂s
      rw [hW', hW', hA, hA₂, hA₂, neg_neg, neg_neg, sub_neg_eq_add, add_comm] at hw
      have hmem : (u + s • p, V u) ∈ O :=
        hRO ⟨closedBall_subset_ball (e1.trans_lt hR) (hs1 u hu s hs).2, hVl u (hsub hu)⟩
      have h3 := (hslope (F (V u)) (N₂ (u + s • p, -V u)) A A₂ α β hα hα1 hβ hβ1 hAs.1 hA₂s.1
        hAs.2.1 hA₂s.2.1 hAs.2.2 hA₂s.2.2 (hO _ hmem)).2 p w hw
      calc ‖w‖ ≤ a * M.massNorm w := h1 w
        _ ≤ a * (K * M.massNorm p) := by gcongr
        _ ≤ a * (K * (a * ‖p‖)) := by
          gcongr
          exact h2 p
        _ = C₁ * ‖p‖ := by rw [hC₁]; ring)
  have hu1 : u ∈ closedBall (y.1 + p) ((C₁ + 1) * ‖p‖) := by
    have := (hs1 u hu 0 (by simp)).1
    rwa [zero_smul, add_zero] at this
  have hyp : y.1 + p ∈ closedBall y.1 ((C₁ + 1) * ‖p‖) := by
    have := (hs1 y.1 (mem_closedBall_self (by positivity)) 1 (by simp)).2
    rwa [one_smul] at this
  have hseg1 : segment ℝ y.1 u ⊆ closedBall y.1 ((C₁ + 1) * ‖p‖) :=
    (convex_closedBall _ _).segment_subset (mem_closedBall_self (by positivity)) (hsub hu)
  have hseg2 : segment ℝ u (y.1 + p) ⊆ closedBall y.1 ((C₁ + 1) * ‖p‖) :=
    (convex_closedBall _ _).segment_subset (hsub hu) hyp
  have hseg3 : segment ℝ u (y.1 + p) ⊆ closedBall (y.1 + p) ((C₁ + 1) * ‖p‖) :=
    (convex_closedBall _ _).segment_subset hu1 (mem_closedBall_self (by positivity))
  refine ⟨(fun z => (z, V z)) '' segment ℝ y.1 u ∪ (fun z => (z, -V₂ z)) '' segment ℝ u (y.1 + p),
    ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact hRO ⟨closedBall_subset_ball (e1.trans_lt hR) (hseg1 hz), hVl z (hseg1 hz)⟩
    · exact hRO ⟨closedBall_subset_ball (e1.trans_lt hR) (hseg2 hz), hWl z (hseg3 hz)⟩
  · refine IsPreconnected.union (u, V u) ⟨u, right_mem_segment ℝ _ _, rfl⟩
      ⟨u, left_mem_segment ℝ _ _, by rw [huV]⟩ ?_ ?_
    · refine (convex_segment y.1 u).isPreconnected.image _ (continuousOn_id.prodMk ?_)
      exact hV.continuousOn.mono fun z hz => hD z (hseg1 hz)
    · refine (convex_segment u (y.1 + p)).isPreconnected.image _ (continuousOn_id.prodMk ?_)
      exact (hV₂.continuousOn.mono fun z hz => hD' z (hseg3 hz)).neg
  · exact Or.inl ⟨y.1, left_mem_segment ℝ _ _, by simp only [hVy]⟩
  · exact Or.inr ⟨y.1 + p, right_mem_segment ℝ _ _, by simp only [hV₂y, neg_neg]⟩
  · rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) ⟨hx1, hx2⟩
    · exact (hVs z (hD z (hseg1 hz))).1 hx1
    · refine (hV₂s z (hD' z (hseg3 hz))).1 ?_
      simpa using hx2

/-! ### The exceptional states -/

/-- The reversal of the velocities as an isometry. -/
theorem slld_flip_isometry : Isometry fun x : Conf ι ν × Conf ι ν => (x.1, -x.2) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [Prod.dist_eq, Prod.dist_eq, dist_neg_neg]

/-- The reversal of the velocities carries a hypersurface with a positive form to one with a negative
form. -/
theorem slld_neg_of_pos {K : Set (Conf ι ν × Conf ι ν)} (hK : M.IsPosHypersurface K) :
    M.IsNegHypersurface {x | (x.1, -x.2) ∈ K} := by
  obtain ⟨W, φ, hW, hWs, hφ, hd, rfl⟩ := hK
  set J : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν) :=
    (ContinuousLinearMap.fst ℝ _ _).prod (-ContinuousLinearMap.snd ℝ _ _) with hJ
  have hJa : ∀ x : Conf ι ν × Conf ι ν, J x = (x.1, -x.2) := fun x => rfl
  refine ⟨J ⁻¹' W, φ ∘ J, hW.preimage J.continuous, fun x hx => hWs (J x) hx, ?_, ?_, ?_⟩
  · exact hφ.comp (J.analyticOnNhd _) fun x hx => hx
  · intro x hx h0
    obtain ⟨z, w, hzw, h⟩ := hd (J x) hx h0
    refine ⟨z, -w, ?_, fun ξ => ?_⟩
    · rw [stab_neg_right]
      linarith
    · rw [fderiv_comp x (hφ (J x) hx).differentiableAt J.differentiableAt,
        ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, h, hJa, stab_neg_left,
        stab_neg_right]
  · rfl

/-- The states without a leaf of the size `K ε` that are near the other closed set have the volume
`o(ε)`. -/
theorem slld_bad_near {S₁ S₂ : Set (Conf ι ν × Conf ι ν)}
    {N₁ N₂ : Conf ι ν × Conf ι ν → Submodule ℝ (Conf ι ν)} {x₀ x₁ : Conf ι ν × Conf ι ν}
    {ρ₁ c₁ C₁ ρ₂ c₂ C₂ : ℝ} (h₁ : M.LeafData S₁ N₁ x₀ ρ₁ c₁ C₁)
    (h₂ : M.LeafData S₂ N₂ x₁ ρ₂ c₂ C₂) (hx : x₁ = (x₀.1, -x₀.2)) :
    ∃ ρ₀ > (0 : ℝ), ∀ ρ ∈ Ioc 0 ρ₀, ∀ K > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ᶠ ε : ℝ in 𝓝[>] 0, (Measure.addHaar : Measure (Conf ι ν × Conf ι ν))
        {y | y ∈ ball x₀ ρ ∧ (∃ z ∈ closedBall x₀ ρ, (z.1, -z.2) ∈ S₂ ∧ dist y z ≤ η) ∧
          ¬ M.LeafAt S₁ N₁ c₁ C₁ y (K * ε)} ≤ ENNReal.ofReal (δ * ε) := by
  subst hx
  obtain ⟨H, hH, ρ₀, hρ₀, hsmall⟩ := h₁.leaves
  have hρ₂ := h₂.pos
  refine ⟨min ρ₀ (ρ₂ / 2), lt_min hρ₀ (by linarith), fun ρ hρ K hK δ hδ => ?_⟩
  have hρρ₂ : ρ < ρ₂ := by linarith [hρ.2.trans (min_le_right _ _)]
  set T : Set (Conf ι ν × Conf ι ν) := {z | z ∈ closedBall x₀ ρ ∧ (z.1, -z.2) ∈ S₂} with hT
  have hflip : ∀ z ∈ closedBall x₀ ρ, (z.1, -z.2) ∈ ball (x₀.1, -x₀.2) ρ₂ := fun z hz => by
    rw [mem_ball, slld_flip_isometry.dist_eq z x₀]
    exact (mem_closedBall.1 hz).trans_lt hρρ₂
  have hTc : IsClosed T := by
    have h3 : T = closedBall x₀ ρ ∩
        ((fun x : Conf ι ν × Conf ι ν => (x.1, -x.2)) ⁻¹' (ball (x₀.1, -x₀.2) ρ₂ \ S₂))ᶜ := by
      ext z
      constructor
      · rintro ⟨hz, hz'⟩
        exact ⟨hz, fun hcon => hcon.2 hz'⟩
      · rintro ⟨hz, hz'⟩
        refine ⟨hz, ?_⟩
        by_contra hcon
        exact hz' ⟨hflip z hz, hcon⟩
    rw [h3]
    exact isClosed_closedBall.inter
      (h₂.isOpen_diff.preimage slld_flip_isometry.continuous).isClosed_compl
  obtain ⟨j, hj⟩ := (hsmall ρ ⟨hρ.1, hρ.2.trans (min_le_left _ _)⟩ K hK).2
    (fun j : ℕ => cthickening (1 / ((j : ℝ) + 1)) T) (fun j => isClosed_cthickening)
    (fun j k hjk => cthickening_mono (by
      have : (j : ℝ) ≤ k := by exact_mod_cast hjk
      gcongr) T)
    (by
      intro i
      have h3 := h₂.thin _ (slld_neg_of_pos (hH i))
      refine measure_mono_null (t := (fun x : Conf ι ν × Conf ι ν => (x.1, -x.2)) ⁻¹'
        {x ∈ {x | (x.1, -x.2) ∈ H i} ∩ ball (x₀.1, -x₀.2) ρ₂ | x ∈ S₂}) ?_ (by
          rw [slld_flip_isometry.hausdorffMeasure_preimage
            (Or.inr fun x => ⟨(x.1, -x.2), by simp⟩)]
          exact measure_mono_null inter_subset_left h3)
      rintro y ⟨⟨hyH, -⟩, hyT⟩
      have hyT' : y ∈ closure T := by
        rw [closure_eq_iInter_cthickening' T (range fun j : ℕ => 1 / ((j : ℝ) + 1)) fun ε hε => by
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
          exact ⟨_, ⟨n, rfl⟩, by positivity, hn.le⟩]
        simp only [mem_iInter]
        rintro _ ⟨j, rfl⟩
        exact hyT j
      rw [hTc.closure_eq] at hyT'
      refine ⟨⟨?_, hflip y hyT'.1⟩, hyT'.2⟩
      change (y.1, - -y.2) ∈ H i
      rw [neg_neg]
      exact hyH) δ hδ
  refine ⟨1 / ((j : ℝ) + 1), by positivity, hj.mono fun ε hε => (measure_mono ?_).trans hε⟩
  rintro y ⟨hy, ⟨z, hz, hzS, hyz⟩, hyl⟩
  exact ⟨⟨hy, mem_cthickening_of_dist_le y z _ T ⟨hz, hzS⟩ hyz⟩, hyl⟩

/-- The closed set is null near the given state, because the states with a leaf do not belong to it. -/
theorem slld_null {S : Set (Conf ι ν × Conf ι ν)}
    {N : Conf ι ν × Conf ι ν → Submodule ℝ (Conf ι ν)} {x₀ : Conf ι ν × Conf ι ν} {ρ₁ c C₀ : ℝ}
    (h : M.LeafData S N x₀ ρ₁ c C₀) :
    ∃ ρ₀ > (0 : ℝ), (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) (ball x₀ ρ₀ ∩ S) = 0 := by
  obtain ⟨H, hH, ρ₀, hρ₀, hsmall⟩ := h.leaves
  refine ⟨ρ₀, hρ₀, ?_⟩
  obtain ⟨K₀, hK₀⟩ := (hsmall ρ₀ ⟨hρ₀, le_rfl⟩ 1 one_pos).1
  have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (K₀ * ε)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal (K₀ * ε)) (𝓝 0) (𝓝 (ENNReal.ofReal (K₀ * 0))) :=
      (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)).tendsto 0
    rw [mul_zero, ENNReal.ofReal_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine le_antisymm (ge_of_tendsto hlim ?_) bot_le
  filter_upwards [hK₀, self_mem_nhdsWithin] with ε hε hε0
  refine (measure_mono ?_).trans hε
  rintro y ⟨hy, hyS⟩
  refine ⟨hy, ?_⟩
  rintro ⟨V, -, hVy, hV⟩
  refine (hV y.1 (mem_ball_self (by rw [one_mul]; exact hε0))).1 ?_
  rw [hVy]
  exact hyS

/-! ### The theorem -/

/-- The leaves in the future and in the past of the states near `x₀` meet, so the open parts of the
complement of the common closed set have trivial slices in the directions of the positions. The
flat spaces of the future depend only on the velocity. -/
theorem slices_of_leafData {S₁ S₂ : Set (Conf ι ν × Conf ι ν)} {F : Conf ι ν → Submodule ℝ (Conf ι ν)}
    {N₂ : Conf ι ν × Conf ι ν → Submodule ℝ (Conf ι ν)} {x₀ : Conf ι ν × Conf ι ν}
    {ρ₁ c₁ C₁ ρ₂ c₂ C₂ κ : ℝ} (h₁ : M.LeafData S₁ (fun x => F x.2) x₀ ρ₁ c₁ C₁)
    (h₂ : M.LeafData S₂ N₂ (x₀.1, -x₀.2) ρ₂ c₂ C₂) (hκ : 0 < κ)
    (hangle : ∀ᶠ x in 𝓝 x₀, ∀ u, (∀ m ∈ F x.2 ⊓ N₂ (x.1, -x.2), M.massInner u m = 0) →
      ∀ m₁ ∈ F x.2, ∀ m₂ ∈ N₂ (x.1, -x.2), κ * M.massInner u u ≤
        M.massInner (u - m₁) (u - m₁) + M.massInner (u - m₂) (u - m₂)) :
    ∃ ρ > (0 : ℝ), SlicesTrivial {x | x ∈ S₁ ∧ (x.1, -x.2) ∈ S₂} x₀ ρ := by
  have hc : 0 < min c₁ c₂ := lt_min h₁.slope_pos h₂.slope_pos
  obtain ⟨r₁, hr₁, hb₁⟩ := slld_bad_near h₁ h₂ rfl
  obtain ⟨r₂, hr₂, hb₂⟩ := slld_bad_near h₂ h₁ (by simp)
  obtain ⟨r₃, hr₃, hnull⟩ := slld_null h₁
  obtain ⟨r₄, hr₄, hang⟩ := Metric.eventually_nhds_iff_ball.1 hangle
  obtain ⟨C, hC, hconn⟩ := slld_connect M (C₀ := max C₁ C₂) hc hκ
  obtain ⟨ρ, hρ, hρ1, hρ2, hρ3, hρ4⟩ : ∃ ρ > (0 : ℝ), ρ ≤ r₁ ∧ ρ ≤ r₂ ∧ ρ ≤ r₃ ∧ ρ ≤ r₄ :=
    ⟨min (min r₁ r₂) (min r₃ r₄), lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨ρ, hρ, ?_⟩
  intro Q B hQ hQc hB hQB A A' hA hA' hAA' hcov
  obtain ⟨Q', hQ'o, hQ'c, hQ'm, hQ'b, hQ'e⟩ := slld_exhaust hQ
  obtain ⟨B', hB'o, -, hB'm, hB'b, hB'e⟩ := slld_exhaust hB
  replace hQ'c := hQ'c hQc
  have : ProperSpace (Conf ι ν) := FiniteDimensional.proper_real _
  have : SecondCountableTopology (Conf ι ν) := secondCountable_of_proper
  set μ : Measure (Conf ι ν) := Measure.addHaar with hμ
  have : (μ.prod μ).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure μ μ
  obtain ⟨b, hb⟩ : ∃ b : ℝ≥0, μ.prod μ =
      b • (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  have hbE : ∀ E : Set (Conf ι ν × Conf ι ν), (μ.prod μ) E =
      b * (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) E := fun E => by
    rw [hb]
    rfl
  have hsubQ : ∀ n, Q' n ⊆ Q := fun n q hq => hQ'b n q hq (mem_ball_self (by positivity))
  have hsubB : ∀ n, B' n ⊆ B := fun n q hq => hB'b n q hq (mem_ball_self (by positivity))
  -- the set `S₁` is null in almost every slice
  have hnull' : ∀ᵐ v ∂μ, ∀ᵐ q ∂μ, (q, v) ∈ ball x₀ ρ → (q, v) ∉ S₁ := by
    have h3 : ∀ᵐ x ∂(μ.prod μ), x ∈ ball x₀ ρ → x ∉ S₁ := by
      rw [ae_iff, hbE]
      refine mul_eq_zero_of_right _ (measure_mono_null (fun x hx => ?_) hnull)
      simp only [mem_ofPred_eq, Classical.not_imp, not_not] at hx
      exact ⟨ball_subset_ball hρ3 hx.1, hx.2⟩
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae h3)
  refine slld_slices_of_exhaust hQ'm hB'm hQ'e hB'e fun n => ?_
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have key := slices_trivial_of_small_change μ μ (hQ'o n) (hQ'c n) (hB'o n) hA.measurableSet ?_
  · filter_upwards [key, hnull'] with v hv hvS hvB
    refine (hv hvB).imp id fun h => ?_
    filter_upwards [h, hvS] with q hq hqS hqQ
    have hmem : (q, v) ∈ Q ×ˢ B := ⟨hsubQ n hqQ, hsubB n hvB⟩
    exact (hcov ⟨hmem, fun hcon => hqS (hQB hmem) hcon.1⟩).resolve_left (hq hqQ)
  intro p δ hδ
  have hb0 : (0 : ℝ) ≤ b := b.2
  have hK : 0 < C * ‖p‖ + 1 := by positivity
  have hδ' : 0 < δ / (2 * (b + 1)) := by positivity
  obtain ⟨η₁, hη₁, hev₁⟩ := hb₁ ρ ⟨hρ, hρ1⟩ (C * ‖p‖ + 1) hK _ hδ'
  obtain ⟨η₂, hη₂, hev₂⟩ := hb₂ ρ ⟨hρ, hρ2⟩ (C * ‖p‖ + 1) hK _ hδ'
  have hlim : ∀ a : ℝ, ∀ η > (0 : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * a < η := fun a η hη => by
    have h3 : Tendsto (fun ε : ℝ => ε * a) (𝓝 0) (𝓝 (0 * a)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at h3
    exact (h3.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hη)
  filter_upwards [hev₁, hev₂, self_mem_nhdsWithin, hlim (C * ‖p‖) _ hn, hlim ‖p‖ _ hη₁,
    hlim ‖p‖ _ hη₂] with ε hE₁ hE₂ hε hεn hεη₁ hεη₂
  replace hε : 0 < ε := hε
  have hεp : ‖ε • p‖ = ε * ‖p‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
  set E₁ := {y | y ∈ ball x₀ ρ ∧ (∃ z ∈ closedBall x₀ ρ, (z.1, -z.2) ∈ S₂ ∧ dist y z ≤ η₁) ∧
    ¬ M.LeafAt S₁ (fun x => F x.2) c₁ C₁ y ((C * ‖p‖ + 1) * ε)}
  set E₂ := {y | y ∈ ball (x₀.1, -x₀.2) ρ ∧
    (∃ z ∈ closedBall (x₀.1, -x₀.2) ρ, (z.1, -z.2) ∈ S₁ ∧ dist y z ≤ η₂) ∧
    ¬ M.LeafAt S₂ N₂ c₂ C₂ y ((C * ‖p‖ + 1) * ε)}
  have hτ : MeasurePreserving (fun y : Conf ι ν × Conf ι ν => (y.1 + ε • p, -y.2)) (μ.prod μ)
      (μ.prod μ) :=
    (measurePreserving_add_right μ (ε • p)).prod (Measure.measurePreserving_neg μ)
  calc (μ.prod μ) {y | y.1 ∈ Q' n ∧ y.1 + ε • p ∈ Q' n ∧ y.2 ∈ B' n ∧
        ¬ (y ∈ A ↔ (y.1 + ε • p, y.2) ∈ A)}
      ≤ (μ.prod μ) (E₁ ∪ (fun y : Conf ι ν × Conf ι ν => (y.1 + ε • p, -y.2)) ⁻¹' E₂) :=
        measure_mono ?_
    _ ≤ (μ.prod μ) E₁ + (μ.prod μ) E₂ :=
        (measure_union_le _ _).trans (add_le_add le_rfl (hτ.measure_preimage_le E₂))
    _ ≤ b * ENNReal.ofReal (δ / (2 * (b + 1)) * ε) + b * ENNReal.ofReal (δ / (2 * (b + 1)) * ε) := by
        rw [hbE, hbE]
        gcongr
    _ = ENNReal.ofReal (b * (δ / (2 * (b + 1)) * ε) + b * (δ / (2 * (b + 1)) * ε)) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hb0,
          ENNReal.ofReal_coe_nnreal]
    _ ≤ ENNReal.ofReal (δ * ε) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 : b * (δ / (2 * (b + 1)) * ε) + b * (δ / (2 * (b + 1)) * ε) =
            δ * ε * (b / (b + 1)) := by
          field_simp
          ring
        rw [h3]
        refine mul_le_of_le_one_right (by positivity) ?_
        rw [div_le_one (by positivity)]
        linarith
  rintro y ⟨hyQ, hy'Q, hyB, hne⟩
  by_contra hcon
  rw [mem_union, not_or] at hcon
  apply hne
  have hbox : ∀ z ∈ Q' n, (z, y.2) ∈ ball x₀ ρ := fun z hz => hQB ⟨hsubQ n hz, hsubB n hyB⟩
  have hsame : ∀ G ⊆ Q ×ˢ B, IsPreconnected G → y ∈ G → (y.1 + ε • p, y.2) ∈ G →
      (∀ x ∈ G, ¬ (x ∈ S₁ ∧ (x.1, -x.2) ∈ S₂)) → (y ∈ A ↔ (y.1 + ε • p, y.2) ∈ A) :=
    fun G hGs hG hy hy' hGS =>
      slld_same_side hA hA' hAA' hG (fun x hx => hcov ⟨hGs hx, hGS x hx⟩) hy hy'
  by_cases hseg : ∃ z ∈ segment ℝ y.1 (y.1 + ε • p), (z, y.2) ∈ S₁ ∧ (z, -y.2) ∈ S₂
  · obtain ⟨z, hz, hz1, hz2⟩ := hseg
    have hzQ : z ∈ Q' n := (hQ'c n).segment_subset hyQ hy'Q hz
    have hpos : 0 ≤ ε * ‖p‖ := by positivity
    have hd1 : dist z y.1 ≤ ε * ‖p‖ :=
      (convex_closedBall y.1 (ε * ‖p‖)).segment_subset (mem_closedBall_self hpos)
        (by rw [mem_closedBall_iff_norm, add_sub_cancel_left, hεp]) hz
    have hd2 : dist z (y.1 + ε • p) ≤ ε * ‖p‖ :=
      (convex_closedBall (y.1 + ε • p) (ε * ‖p‖)).segment_subset
        (by rw [mem_closedBall_iff_norm', add_sub_cancel_left, hεp]) (mem_closedBall_self hpos) hz
    have hleaf1 : M.LeafAt S₁ (fun x => F x.2) c₁ C₁ y ((C * ‖p‖ + 1) * ε) := by
      by_contra h
      refine hcon.1 ⟨hbox y.1 hyQ, ⟨(z, y.2), ball_subset_closedBall (hbox z hzQ), hz2, ?_⟩, h⟩
      rw [Prod.dist_eq, dist_self, dist_comm]
      exact max_le (hd1.trans hεη₁.le) hη₁.le
    have hflip : ∀ z ∈ Q' n, (z, -y.2) ∈ ball (x₀.1, -x₀.2) ρ := fun z hz => by
      rw [mem_ball, slld_flip_isometry.dist_eq (z, y.2) x₀]
      exact hbox z hz
    have hleaf2 : M.LeafAt S₂ N₂ c₂ C₂ (y.1 + ε • p, -y.2) ((C * ‖p‖ + 1) * ε) := by
      by_contra h
      refine hcon.2 ⟨hflip _ hy'Q, ⟨(z, -y.2), ball_subset_closedBall (hflip z hzQ), ?_, ?_⟩, h⟩
      · simpa using hz1
      · rw [Prod.dist_eq, dist_self, dist_comm]
        exact max_le (hd2.trans hεη₂.le) hη₂.le
    obtain ⟨G, hG1, hG2, hG3, hG4, hG5⟩ := hconn S₁ S₂ F N₂ (Q ×ˢ B) y (ε • p)
      ((C * ‖p‖ + 1) * ε) (1 / ((n : ℝ) + 1))
      (fun x hx => hang x (ball_subset_ball hρ4 (hQB hx)))
      (prod_mono (hQ'b n _ hyQ) (hB'b n _ hyB)) (by rw [hεp]; linarith)
      (by rw [hεp]; linarith) (slld_leaf_mono (min_le_left _ _) (le_max_left _ _) hleaf1)
      (slld_leaf_mono (min_le_right _ _) (le_max_right _ _) hleaf2)
    exact hsame G hG1 hG2 hG3 hG4 hG5
  · refine hsame ((fun z => (z, y.2)) '' segment ℝ y.1 (y.1 + ε • p)) ?_
      ((convex_segment _ _).isPreconnected.image _ (by fun_prop))
      ⟨y.1, left_mem_segment ℝ _ _, rfl⟩ ⟨_, right_mem_segment ℝ _ _, rfl⟩ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨hsubQ n ((hQ'c n).segment_subset hyQ hy'Q hz), hsubB n hyB⟩
    · rintro _ ⟨z, hz, rfl⟩ hz'
      exact hseg ⟨z, hz, hz'⟩

end Slld

alias slices_of_leafData := Slld.slices_of_leafData

end Model

end HardBallsBox
