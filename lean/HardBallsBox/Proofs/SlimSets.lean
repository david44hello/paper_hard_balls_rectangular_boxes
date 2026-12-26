-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Top

/-!
# Slim sets

Two criteria for a closed set `A` to have topological codimension at least two: `A` is a null set for
the Hausdorff measure of dimension `n - 1`, or `A` is a part of a hypersurface that contains no
relatively open piece of it.

Both follow from a local statement (`isPreconnected_diff_of_local`): if every point of `G` has
arbitrarily small open neighbourhoods `B` for which `B \ A` is connected, then `G \ A` is connected
for connected `G`. For a null set the neighbourhoods are balls: two points `x ≠ y` of `B \ A` can be
moved a little so that the line through them misses `A`, because the projection of `A` along `y - x` is
a null set of an `(n - 1)`-dimensional space. For a hypersurface `{φ = 0}` the neighbourhoods are
cylinders in a direction in which `φ` increases: the sets `{0 ≤ φ} \ A` and `{φ ≤ 0} \ A` in the
cylinder are connected, and a point of the hypersurface outside `A` belongs to both.
-/

public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal Pointwise

namespace Model

namespace Slim

/-! ### From local to global -/

/-- A closed set with dense complement that does not disconnect small neighbourhoods does not
disconnect connected open sets. -/
theorem isPreconnected_diff_of_local {X : Type*} [TopologicalSpace X] {A G : Set X}
    (hd : Dense Aᶜ) (hG : IsPreconnected G)
    (hloc : ∀ p ∈ G, ∃ B, IsOpen B ∧ p ∈ B ∧ B ⊆ G ∧ IsPreconnected (B \ A)) :
    IsPreconnected (G \ A) := by
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv huv hdis
  by_contra hcon
  push Not at hcon
  obtain ⟨hnu, hnv⟩ := hcon
  obtain ⟨x, hx, hxu⟩ := not_subset.1 hnu
  obtain ⟨y, hy, hyv⟩ := not_subset.1 hnv
  have hside : ∀ p ∈ G, ∃ B, IsOpen B ∧ p ∈ B ∧ B ⊆ G ∧ (B \ A ⊆ u ∨ B \ A ⊆ v) := by
    intro p hp
    obtain ⟨B, hB, hpB, hBG, hBA⟩ := hloc p hp
    refine ⟨B, hB, hpB, hBG, isPreconnected_iff_subset_of_disjoint.1 hBA u v hu hv
      ((sdiff_subset_sdiff_left hBG).trans huv) ?_⟩
    exact subset_empty_iff.1 (hdis ▸ inter_subset_inter_left _ (sdiff_subset_sdiff_left hBG))
  let side : Set X → Set X := fun w => ⋃₀ {B | IsOpen B ∧ B ⊆ G ∧ B \ A ⊆ w}
  have hop : ∀ w, IsOpen (side w) := fun w => isOpen_sUnion fun B hB => hB.1
  obtain ⟨p, hpG, hpu, hpv⟩ := hG (side u) (side v) (hop u) (hop v)
    (by
      intro p hp
      obtain ⟨B, hB, hpB, hBG, h | h⟩ := hside p hp
      · exact Or.inl ⟨B, ⟨hB, hBG, h⟩, hpB⟩
      · exact Or.inr ⟨B, ⟨hB, hBG, h⟩, hpB⟩)
    (by
      obtain ⟨B, hB, hpB, hBG, h | h⟩ := hside y hy.1
      · exact ⟨y, hy.1, B, ⟨hB, hBG, h⟩, hpB⟩
      · exact absurd (h ⟨hpB, hy.2⟩) hyv)
    (by
      obtain ⟨B, hB, hpB, hBG, h | h⟩ := hside x hx.1
      · exact absurd (h ⟨hpB, hx.2⟩) hxu
      · exact ⟨x, hx.1, B, ⟨hB, hBG, h⟩, hpB⟩)
  obtain ⟨B, ⟨hB, hBG, hBu⟩, hpB⟩ := hpu
  obtain ⟨B', ⟨hB', -, hBv⟩, hpB'⟩ := hpv
  obtain ⟨z, ⟨hzB, hzB'⟩, hzA⟩ := hd.inter_open_nonempty _ (hB.inter hB') ⟨p, hpB, hpB'⟩
  have : z ∈ G \ A ∩ (u ∩ v) := ⟨⟨hBG hzB, hzA⟩, hBu ⟨hzB, hzA⟩, hBv ⟨hzB', hzA⟩⟩
  rw [hdis] at this
  exact this

/-! ### Null sets -/

section Null

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Almost no line of a given direction meets a null set of dimension `n - 1`: the starting points of
the lines that miss it are dense. -/
theorem dense_line_avoids {A : Set E} (h0 : μH[(Module.finrank ℝ E : ℝ) - 1] A = 0) {d : E}
    (hd : d ≠ 0) : Dense {z : E | ∀ t : ℝ, z + t • d ∉ A} := by
  have hfr : Module.finrank ℝ (E ⧸ (ℝ ∙ d)) + 1 = Module.finrank ℝ E := by
    rw [← finrank_span_singleton (K := ℝ) hd]
    exact Submodule.finrank_quotient_add_finrank _
  let e : (E ⧸ (ℝ ∙ d)) ≃ₗ[ℝ] (Fin (Module.finrank ℝ (E ⧸ (ℝ ∙ d))) → ℝ) :=
    (Module.finBasis ℝ (E ⧸ (ℝ ∙ d))).equivFun
  let P : E →ₗ[ℝ] (Fin (Module.finrank ℝ (E ⧸ (ℝ ∙ d))) → ℝ) := e.toLinearMap ∘ₗ (ℝ ∙ d).mkQ
  have hPd : P d = 0 := by
    have : (ℝ ∙ d).mkQ d = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_span_singleton_self d
    simp only [P, LinearMap.comp_apply, this, map_zero]
  have hPs : Function.Surjective P := e.surjective.comp (Submodule.mkQ_surjective _)
  have hdim : (Module.finrank ℝ E : ℝ) - 1 =
      (Fintype.card (Fin (Module.finrank ℝ (E ⧸ (ℝ ∙ d)))) : ℝ) := by
    rw [Fintype.card_fin, ← hfr]; push_cast; ring
  have hnull : volume (P '' A) = 0 := by
    rw [← hausdorffMeasure_pi_real, ← hdim]
    have hle := (LinearMap.toContinuousLinearMap P).lipschitzWith.hausdorffMeasure_image_le
      (d := (Module.finrank ℝ E : ℝ) - 1) (by rw [hdim]; positivity) A
    rw [h0, mul_zero] at hle
    exact le_antisymm hle bot_le
  have hdense : Dense {w | w ∉ P '' A} := Measure.dense_of_ae (measure_eq_zero_iff_ae_notMem.1 hnull)
  refine (hdense.preimage (P.isOpenMap_of_finiteDimensional hPs)).mono ?_
  intro z hz t ht
  exact hz ⟨_, ht, by rw [map_add, map_smul, hPd, smul_zero, add_zero]⟩

/-- A closed null set of dimension `n - 1` does not disconnect open convex sets. -/
theorem isPreconnected_convex_diff_of_null {A : Set E} (hA : IsClosed A)
    (h0 : μH[(Module.finrank ℝ E : ℝ) - 1] A = 0) {B : Set E} (hB : IsOpen B) (hBc : Convex ℝ B) :
    IsPreconnected (B \ A) := by
  refine isPreconnected_of_forall_pair ?_
  intro x hx y hy
  rcases eq_or_ne x y with rfl | hxy
  · exact ⟨{x}, singleton_subset_iff.2 hx, rfl, rfl, isPreconnected_singleton⟩
  have hop : IsOpen (B \ A) := hB.sdiff hA
  obtain ⟨r, hr, hrx⟩ := Metric.isOpen_iff.1 hop x hx
  obtain ⟨s, hs, hsy⟩ := Metric.isOpen_iff.1 hop y hy
  obtain ⟨z, hz, hzA⟩ := (dense_line_avoids h0 (sub_ne_zero.2 hxy.symm)).inter_open_nonempty
    (Metric.ball x (min r s)) Metric.isOpen_ball ⟨x, Metric.mem_ball_self (lt_min hr hs)⟩
  have hzx : z ∈ Metric.ball x r := Metric.ball_subset_ball (min_le_left _ _) hz
  have hzy : z + (y - x) ∈ Metric.ball y s := by
    have := Metric.ball_subset_ball (min_le_right r s) hz
    rw [Metric.mem_ball, dist_eq_norm] at this ⊢
    rwa [show z + (y - x) - y = z - x by abel]
  have hseg : segment ℝ z (z + (y - x)) ⊆ B \ A := by
    intro w hw
    refine ⟨hBc.segment_subset (hrx hzx).1 (hsy hzy).1 hw, ?_⟩
    rw [segment_eq_image'] at hw
    obtain ⟨t, -, rfl⟩ := hw
    simpa using hzA t
  refine ⟨Metric.ball x r ∪ segment ℝ z (z + (y - x)) ∪ Metric.ball y s,
    union_subset (union_subset hrx hseg) hsy, Or.inl (Or.inl (Metric.mem_ball_self hr)),
    Or.inr (Metric.mem_ball_self hs), ?_⟩
  exact ((convex_ball x r).isPreconnected.union z hzx (left_mem_segment ℝ _ _)
    (convex_segment _ _).isPreconnected).union (z + (y - x)) (Or.inr (right_mem_segment ℝ _ _)) hzy
    (convex_ball y s).isPreconnected

/-- A null set of dimension `n - 1` has dense complement. -/
theorem dense_compl_of_null [Nontrivial E] {A : Set E}
    (h0 : μH[(Module.finrank ℝ E : ℝ) - 1] A = 0) : Dense Aᶜ := by
  obtain ⟨d, hd⟩ := exists_ne (0 : E)
  refine (dense_line_avoids h0 hd).mono ?_
  intro z hz hzA
  exact hz 0 (by simpa using hzA)

/-- A closed null set of dimension `n - 1` does not disconnect connected open sets. -/
theorem isPreconnected_diff_of_null [Nontrivial E] {A : Set E} (hA : IsClosed A)
    (h0 : μH[(Module.finrank ℝ E : ℝ) - 1] A = 0) {G : Set E} (hG : IsOpen G)
    (hGc : IsPreconnected G) : IsPreconnected (G \ A) := by
  refine isPreconnected_diff_of_local (dense_compl_of_null h0) hGc ?_
  intro p hp
  obtain ⟨r, hr, hrG⟩ := Metric.isOpen_iff.1 hG p hp
  exact ⟨Metric.ball p r, Metric.isOpen_ball, Metric.mem_ball_self hr, hrG,
    isPreconnected_convex_diff_of_null hA h0 Metric.isOpen_ball (convex_ball p r)⟩

end Null

/-! ### Hypersurfaces -/

section Hypersurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One side of a hypersurface in a convex set `B`: if `φ` increases along `ξ`, vanishes on `A`, and
every line of direction `ξ` through `B` meets a convex part `T` of `B` on which `φ` is positive, then
the points of `B` outside `A` with `0 ≤ φ` form a connected set. -/
theorem isPreconnected_side {A B T : Set E} {φ : E → ℝ} {ξ : E} (hBc : Convex ℝ B)
    (hmono : ∀ x ∈ B, ∀ t : ℝ, 0 < t → x + t • ξ ∈ B → φ x < φ (x + t • ξ))
    (hA0 : ∀ x ∈ A, φ x = 0) (hT : Convex ℝ T) (hTB : T ⊆ B) (hTφ : ∀ x ∈ T, 0 < φ x)
    (hline : ∀ x ∈ B, ∃ s : ℝ, x + s • ξ ∈ T) :
    IsPreconnected {x ∈ B | x ∉ A ∧ 0 ≤ φ x} := by
  have hTS : T ⊆ {x ∈ B | x ∉ A ∧ 0 ≤ φ x} := fun x hx =>
    ⟨hTB hx, fun hxA => (hTφ x hx).ne' (hA0 x hxA), (hTφ x hx).le⟩
  refine isPreconnected_of_forall_pair ?_
  have hseg : ∀ y ∈ {x ∈ B | x ∉ A ∧ 0 ≤ φ x}, ∃ s : ℝ, y + s • ξ ∈ T ∧
      segment ℝ y (y + s • ξ) ⊆ {x ∈ B | x ∉ A ∧ 0 ≤ φ x} := by
    rintro y ⟨hyB, hyA, hyφ⟩
    obtain ⟨s, hs⟩ := hline y hyB
    refine ⟨s, hs, ?_⟩
    intro w hw
    have hwB : w ∈ B := hBc.segment_subset hyB (hTB hs) hw
    rw [segment_eq_image'] at hw
    obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hw
    have hw' : y + θ • (y + s • ξ - y) = y + (θ * s) • ξ := by
      rw [add_sub_cancel_left, smul_smul]
    simp only [hw'] at hwB ⊢
    have hpos : θ * s = 0 ∨ 0 < φ (y + (θ * s) • ξ) := by
      rcases lt_trichotomy (θ * s) 0 with h | h | h
      · right
        have hs0 : s < 0 := by
          by_contra hs0
          exact absurd (mul_nonneg hθ0 (not_lt.1 hs0)) (not_le.2 h)
        rcases eq_or_lt_of_le hθ1 with rfl | hθ
        · rw [one_mul]; exact hTφ _ hs
        · have e1 : y + s • ξ + (θ * s - s) • ξ = y + (θ * s) • ξ := by
            rw [add_assoc, ← add_smul]; congr 2; ring
          have := hmono (y + s • ξ) (hTB hs) (θ * s - s) (by nlinarith) (by rw [e1]; exact hwB)
          rw [e1] at this
          exact (hTφ _ hs).trans this
      · exact Or.inl h
      · exact Or.inr (hyφ.trans_lt (hmono y hyB _ h hwB))
    rcases hpos with h | h
    · rw [h, zero_smul, add_zero]
      exact ⟨hyB, hyA, hyφ⟩
    · exact ⟨hwB, fun hwA => h.ne' (hA0 _ hwA), h.le⟩
  intro x hx y hy
  obtain ⟨s, hs, hsS⟩ := hseg x hx
  obtain ⟨t, ht, htS⟩ := hseg y hy
  refine ⟨segment ℝ x (x + s • ξ) ∪ T ∪ segment ℝ y (y + t • ξ),
    union_subset (union_subset hsS hTS) htS, Or.inl (Or.inl (left_mem_segment ℝ _ _)),
    Or.inr (left_mem_segment ℝ _ _), ?_⟩
  exact ((convex_segment _ _).isPreconnected.union (x + s • ξ) (right_mem_segment ℝ _ _) hs
    hT.isPreconnected).union (y + t • ξ) (Or.inr ht) (right_mem_segment ℝ _ _)
    (convex_segment _ _).isPreconnected

/-- A function whose derivative in the direction `ξ` is positive on a convex set increases along
`ξ`. -/
theorem lt_of_fderiv_pos {B : Set E} {φ : E → ℝ} {ξ : E} (hBc : Convex ℝ B)
    (hdiff : ∀ x ∈ B, DifferentiableAt ℝ φ x) (hpos : ∀ x ∈ B, 0 < fderiv ℝ φ x ξ) {x : E}
    (hx : x ∈ B) {t : ℝ} (ht : 0 < t) (hxt : x + t • ξ ∈ B) : φ x < φ (x + t • ξ) := by
  obtain ⟨z, hz, hzeq⟩ := domain_mvt (f := φ) (f' := fderiv ℝ φ)
    (fun y hy => (hdiff y hy).hasFDerivAt.hasFDerivWithinAt) hBc hx hxt
  have hzB : z ∈ B := hBc.segment_subset hx hxt hz
  rw [add_sub_cancel_left, map_smul, smul_eq_mul] at hzeq
  have := mul_pos ht (hpos z hzB)
  linarith

/-- Near a point `p` of a regular hypersurface there are arbitrarily small open neighbourhoods `B` such
that `B \ A` is connected for every part `A` of the hypersurface that does not contain all of its
points in `B`. -/
theorem exists_nhd_diff_isPreconnected {W A G : Set E} {φ : E → ℝ} (hW : IsOpen W)
    (hφ : ContDiffOn ℝ 1 φ W) (hd : ∀ x ∈ W, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hA0 : ∀ x ∈ A, φ x = 0)
    (hint : ∀ O, IsOpen O → (∃ x ∈ O ∩ W, φ x = 0) → ∃ x ∈ O ∩ W, φ x = 0 ∧ x ∉ A)
    (hG : IsOpen G) {p : E} (hpG : p ∈ G) (hpW : p ∈ W) (hp : φ p = 0) :
    ∃ B, IsOpen B ∧ p ∈ B ∧ B ⊆ G ∧ IsPreconnected (B \ A) := by
  -- a direction in which the function increases
  obtain ⟨ξ, hξ⟩ : ∃ ξ, 0 < fderiv ℝ φ p ξ := by
    obtain ⟨ξ, hξ⟩ : ∃ ξ, fderiv ℝ φ p ξ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hd p hpW hp (ContinuousLinearMap.ext hcon)
    rcases lt_or_gt_of_ne hξ with h | h
    · exact ⟨-ξ, by rw [map_neg]; linarith⟩
    · exact ⟨ξ, h⟩
  -- a ball on which it increases
  have hev : ∀ᶠ x in 𝓝 p, x ∈ G ∩ W ∧ 0 < fderiv ℝ φ x ξ := by
    have hc : ContinuousAt (fun x => fderiv ℝ φ x ξ) p :=
      ((hφ.continuousOn_fderiv_of_isOpen hW le_rfl).continuousAt (hW.mem_nhds hpW)).clm_apply
        continuousAt_const
    have h1 : ∀ᶠ x in 𝓝 p, x ∈ G ∩ W := (hG.inter hW).mem_nhds ⟨hpG, hpW⟩
    exact h1.and (hc.eventually (lt_mem_nhds hξ))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hdiff : ∀ x ∈ Metric.ball p r, DifferentiableAt ℝ φ x := fun x hx =>
    (hφ.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds (hball x hx).1.2)
  have hmono : ∀ x ∈ Metric.ball p r, ∀ t : ℝ, 0 < t → x + t • ξ ∈ Metric.ball p r →
      φ x < φ (x + t • ξ) := fun x hx t ht hxt =>
    lt_of_fderiv_pos (convex_ball p r) hdiff (fun y hy => (hball y hy).2) hx ht hxt
  -- the height of the cylinder
  obtain ⟨h, hh, hhr⟩ : ∃ h : ℝ, 0 < h ∧ h * ‖ξ‖ < r / 2 := by
    refine ⟨r / (2 * (‖ξ‖ + 1)), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [norm_nonneg ξ]
  have hnear : ∀ t : ℝ, |t| ≤ h → ‖t • ξ‖ < r / 2 := fun t ht => by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right ht (norm_nonneg ξ)).trans_lt hhr
  have hin : ∀ t : ℝ, |t| ≤ h → p + t • ξ ∈ Metric.ball p r := fun t ht => by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    linarith [hnear t ht]
  have hh2 : |h / 2| ≤ h := by rw [abs_of_pos (by positivity)]; linarith
  have hh2' : |-(h / 2)| ≤ h := by rw [abs_neg]; exact hh2
  have htop : 0 < φ (p + (h / 2) • ξ) := by
    rw [← hp]
    exact hmono p (Metric.mem_ball_self hr) _ (by positivity) (hin _ hh2)
  have hbot : φ (p + (-(h / 2)) • ξ) < 0 := by
    have e1 : p + (-(h / 2)) • ξ + (h / 2) • ξ = p := by rw [add_assoc, ← add_smul]; simp
    have := hmono _ (hin _ hh2') (h / 2) (by positivity)
      (by rw [e1]; exact Metric.mem_ball_self hr)
    rwa [e1, hp] at this
  -- the width of the cylinder
  have hshift : ∀ t : ℝ, |t| ≤ h → ContinuousAt (fun k => φ (k + t • ξ)) p := fun t ht =>
    ContinuousAt.comp (g := φ) (f := fun k => k + t • ξ) (hdiff _ (hin t ht)).continuousAt
      (by fun_prop)
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff_ball.1
    (((hshift _ hh2).eventually (lt_mem_nhds htop)).and
      (((hshift _ hh2').eventually (gt_mem_nhds hbot)).and
        (Metric.ball_mem_nhds p (half_pos hr))))
  let S : Set E := (fun t : ℝ => t • ξ) '' Ioo (-h) h
  let B : Set E := Metric.ball p δ + S
  have hSc : Convex ℝ S := (convex_Ioo (-h) h).is_linear_image (IsLinearMap.isLinearMap_smul' ξ)
  have hBc : Convex ℝ B := (convex_ball p δ).add hSc
  have hBo : IsOpen B := Metric.isOpen_ball.add_right
  have hBr : B ⊆ Metric.ball p r := by
    rintro _ ⟨k, hk, _, ⟨t, ht, rfl⟩, rfl⟩
    have h1 := (hδball k hk).2.2
    have h2 := hnear t (abs_le.2 ⟨ht.1.le, ht.2.le⟩)
    rw [dist_eq_norm] at h1
    change k + t • ξ ∈ Metric.ball p r
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖k + t • ξ - p‖ = ‖(k - p) + t • ξ‖ := by congr 1; abel
      _ ≤ ‖k - p‖ + ‖t • ξ‖ := norm_add_le _ _
      _ < r := by linarith
  have hpB : p ∈ B :=
    ⟨p, Metric.mem_ball_self hδ, 0, ⟨0, ⟨by linarith, hh⟩, zero_smul ℝ ξ⟩, add_zero p⟩
  have hslice : ∀ t ∈ Ioo (-h) h, Convex ℝ ((fun k => k + t • ξ) '' Metric.ball p δ) ∧
      (fun k => k + t • ξ) '' Metric.ball p δ ⊆ B := fun t ht =>
    ⟨by
      rw [← add_singleton]
      exact (convex_ball p δ).add (convex_singleton _), by
      rintro _ ⟨k, hk, rfl⟩
      exact ⟨k, hk, _, ⟨t, ht, rfl⟩, rfl⟩⟩
  have hI : h / 2 ∈ Ioo (-h) h := ⟨by linarith, by linarith⟩
  have hI' : -(h / 2) ∈ Ioo (-h) h := ⟨by linarith, by linarith⟩
  have hup : IsPreconnected {x ∈ B | x ∉ A ∧ 0 ≤ φ x} := by
    refine isPreconnected_side (ξ := ξ) hBc (fun x hx t ht hxt => hmono x (hBr hx) t ht (hBr hxt))
      hA0 (hslice _ hI).1 (hslice _ hI).2 ?_ ?_
    · rintro _ ⟨k, hk, rfl⟩
      exact (hδball k hk).1
    · rintro _ ⟨k, hk, _, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨h / 2 - t, k, hk, ?_⟩
      simp only [add_assoc, ← add_smul, add_sub_cancel]
  have hdown : IsPreconnected {x ∈ B | x ∉ A ∧ 0 ≤ -φ x} := by
    refine isPreconnected_side (φ := fun x => -φ x) (ξ := -ξ) hBc ?_
      (fun x hx => by rw [hA0 x hx, neg_zero]) (hslice _ hI').1 (hslice _ hI').2 ?_ ?_
    · intro x hx t ht hxt
      have e1 : x + t • -ξ + t • ξ = x := by rw [smul_neg, neg_add_cancel_right]
      have := hmono _ (hBr hxt) t ht (by rw [e1]; exact hBr hx)
      rw [e1] at this
      exact neg_lt_neg this
    · rintro _ ⟨k, hk, rfl⟩
      exact neg_pos.2 (hδball k hk).2.1
    · rintro _ ⟨k, hk, _, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨h / 2 + t, k, hk, ?_⟩
      simp only [add_assoc, smul_neg, ← neg_smul, ← add_smul]
      congr 2; ring
  obtain ⟨z, ⟨hzB, -⟩, hz0, hzA⟩ := hint B hBo ⟨p, ⟨hpB, hpW⟩, hp⟩
  refine ⟨B, hBo, hpB, fun x hx => (hball x (hBr hx)).1.1, ?_⟩
  have hunion : B \ A = {x ∈ B | x ∉ A ∧ 0 ≤ φ x} ∪ {x ∈ B | x ∉ A ∧ 0 ≤ -φ x} := by
    ext x
    constructor
    · rintro ⟨hxB, hxA⟩
      rcases le_total 0 (φ x) with h | h
      · exact Or.inl ⟨hxB, hxA, h⟩
      · exact Or.inr ⟨hxB, hxA, neg_nonneg.2 h⟩
    · rintro (h | h)
      · exact ⟨h.1, h.2.1⟩
      · exact ⟨h.1, h.2.1⟩
  rw [hunion]
  exact hup.union z ⟨hzB, hzA, hz0.ge⟩ ⟨hzB, hzA, by rw [hz0, neg_zero]⟩ hdown

/-- A part of a regular hypersurface that contains no relatively open piece of it has empty
interior. -/
theorem interior_eq_empty_of_hypersurface {W A : Set E} {φ : E → ℝ} (hAW : A ⊆ W)
    (hA0 : ∀ x ∈ A, φ x = 0)
    (hint : ∀ O, IsOpen O → (∃ x ∈ O ∩ W, φ x = 0) → ∃ x ∈ O ∩ W, φ x = 0 ∧ x ∉ A) :
    interior A = ∅ := by
  rw [← not_nonempty_iff_eq_empty]
  rintro ⟨x, hx⟩
  have hxA := interior_subset hx
  obtain ⟨y, ⟨hy, -⟩, -, hyA⟩ := hint _ isOpen_interior ⟨x, ⟨hx, hAW hxA⟩, hA0 x hxA⟩
  exact hyA (interior_subset hy)

/-- A closed part of a regular hypersurface that contains no relatively open piece of it does not
disconnect connected open sets. -/
theorem isPreconnected_diff_of_hypersurface {W A : Set E} {φ : E → ℝ} (hW : IsOpen W)
    (hφ : ContDiffOn ℝ 1 φ W) (hd : ∀ x ∈ W, φ x = 0 → fderiv ℝ φ x ≠ 0) (hA : IsClosed A)
    (hAW : A ⊆ W) (hA0 : ∀ x ∈ A, φ x = 0)
    (hint : ∀ O, IsOpen O → (∃ x ∈ O ∩ W, φ x = 0) → ∃ x ∈ O ∩ W, φ x = 0 ∧ x ∉ A) {G : Set E}
    (hG : IsOpen G) (hGc : IsPreconnected G) : IsPreconnected (G \ A) := by
  refine isPreconnected_diff_of_local
    (interior_eq_empty_iff_dense_compl.1 (interior_eq_empty_of_hypersurface hAW hA0 hint)) hGc ?_
  intro p hp
  by_cases hpA : p ∈ A
  · exact exists_nhd_diff_isPreconnected hW hφ hd hA0 hint hG hp (hAW hpA) (hA0 p hpA)
  · obtain ⟨r, hr, hrG⟩ := Metric.isOpen_iff.1 (hG.sdiff hA) p ⟨hp, hpA⟩
    refine ⟨Metric.ball p r, Metric.isOpen_ball, Metric.mem_ball_self hr,
      hrG.trans sdiff_subset, ?_⟩
    have : Metric.ball p r \ A = Metric.ball p r :=
      sdiff_eq_left.2 (disjoint_left.2 fun x hx => (hrG hx).2)
    rw [this]
    exact (convex_ball p r).isPreconnected

end Hypersurface

/-! ### The space of lifted states -/

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- The space of lifted states is not trivial. -/
theorem nontrivial_lState (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) : Nontrivial M.LState := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty (Fin ν) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Conf ι ν) := inferInstance
  infer_instance

/-- A closed set that is null in the dimension of the hypersurfaces has topological codimension at least
two. -/
theorem codimTwo_of_null (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) {A : Set M.LState}
    (hA : IsClosed A) (h0 : μH[(Module.finrank ℝ M.LState : ℝ) - 1] A = 0) : M.CodimTwo A := by
  have : Nontrivial M.LState := nontrivial_lState hν hN
  exact ⟨hA, interior_eq_empty_iff_dense_compl.2 (dense_compl_of_null h0),
    fun G hG hGc => isPreconnected_diff_of_null hA h0 hG hGc⟩

/-- A closed part of a hypersurface that contains no relatively open piece of it has topological
codimension at least two. -/
theorem codimTwo_of_hypersurface (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) {W A : Set M.LState}
    {φ : M.LState → ℝ} (hW : IsOpen W) (hφ : ContDiffOn ℝ 1 φ W)
    (hd : ∀ x ∈ W, φ x = 0 → fderiv ℝ φ x ≠ 0) (hA : IsClosed A) (hAW : A ⊆ W)
    (hA0 : ∀ x ∈ A, φ x = 0)
    (hint : ∀ O, IsOpen O → (∃ x ∈ O ∩ W, φ x = 0) → ∃ x ∈ O ∩ W, φ x = 0 ∧ x ∉ A) :
    M.CodimTwo A :=
  ⟨hA, interior_eq_empty_of_hypersurface hAW hA0 hint,
    fun G hG hGc => isPreconnected_diff_of_hypersurface hW hφ hd hA hAW hA0 hint hG hGc⟩

end Slim

alias codimTwo_of_null := Slim.codimTwo_of_null
alias codimTwo_of_hypersurface := Slim.codimTwo_of_hypersurface

end Model

end HardBallsBox
