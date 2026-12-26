-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Top
public import HardBallsBox.Proofs.Stable

/-!
# Two fields of subspaces with constant ranks meet at a positive angle

If the angle were not bounded from below, unit vectors orthogonal to the intersections would converge
to a vector of the limit intersection. Together with the intersections they would span spaces of one
dimension more, all of whose limits lie in the limit intersection. This is impossible.
-/

public section

namespace HardBallsBox

open Set Filter Topology Metric
open scoped BigOperators

/-- A space of larger dimension meets each complement of a space of smaller dimension. -/
theorem angl_meets {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {D E C : Submodule ℝ X} (h : Module.finrank ℝ D < Module.finrank ℝ E) (hC : IsCompl D C) :
    ∃ w ∈ E, w ∈ C ∧ ‖w‖ = 1 := by
  have h1 : ¬ Disjoint E C := by
    intro hd
    have h2 := Submodule.finrank_add_finrank_le_of_disjoint hd
    have h3 := Submodule.finrank_add_eq_of_isCompl hC
    omega
  rw [Submodule.disjoint_def] at h1
  push Not at h1
  obtain ⟨w, hwE, hwC, hw⟩ := h1
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  exact ⟨‖w‖⁻¹ • w, E.smul_mem _ hwE, C.smul_mem _ hwC, by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]⟩

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- Vectors whose mass length tends to zero tend to zero. -/
theorem angl_tendsto_zero {f : ℕ → Conf ι ν}
    (h : ∀ n, M.massInner (f n) (f n) ≤ 1 / ((n : ℝ) + 1)) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨K, hK, hKb⟩ := stab_norm_sq_le M
  have h1 : Tendsto (fun n : ℕ => K * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K
  have h2 : Tendsto (fun n => ‖f n‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun n => by positivity)
      (fun n => (hKb _).trans (mul_le_mul_of_nonneg_left (h n) hK.le)) h1
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h3

/-- Two fields of subspaces that depend in a closed way on the state and whose dimensions, and the
dimension of whose intersection, are constant near `x₀` meet at an angle that is bounded from
below. -/
theorem angle_of_rank {N₁ N₂ : Conf ι ν × Conf ι ν → Submodule ℝ (Conf ι ν)}
    {x₀ : Conf ι ν × Conf ι ν}
    (h₁ : ∀ (y : ℕ → Conf ι ν × Conf ι ν) (w : ℕ → Conf ι ν) (w₀ : Conf ι ν),
      Tendsto y atTop (𝓝 x₀) → (∀ n, w n ∈ N₁ (y n)) → Tendsto w atTop (𝓝 w₀) → w₀ ∈ N₁ x₀)
    (h₂ : ∀ (y : ℕ → Conf ι ν × Conf ι ν) (w : ℕ → Conf ι ν) (w₀ : Conf ι ν),
      Tendsto y atTop (𝓝 x₀) → (∀ n, w n ∈ N₂ (y n)) → Tendsto w atTop (𝓝 w₀) → w₀ ∈ N₂ x₀)
    (hr : ∀ᶠ x in 𝓝 x₀, Module.finrank ℝ ↥(N₁ x ⊓ N₂ x) = Module.finrank ℝ ↥(N₁ x₀ ⊓ N₂ x₀)) :
    ∃ κ > (0 : ℝ), ∀ᶠ x in 𝓝 x₀, ∀ u, (∀ m ∈ N₁ x ⊓ N₂ x, M.massInner u m = 0) →
      ∀ m₁ ∈ N₁ x, ∀ m₂ ∈ N₂ x, κ * M.massInner u u ≤
        M.massInner (u - m₁) (u - m₁) + M.massInner (u - m₂) (u - m₂) := by
  by_contra hcon
  have key : ∀ n : ℕ, ∃ (x : Conf ι ν × Conf ι ν) (u m₁ m₂ : Conf ι ν),
      dist x x₀ < 1 / ((n : ℝ) + 1) ∧
      Module.finrank ℝ ↥(N₁ x ⊓ N₂ x) = Module.finrank ℝ ↥(N₁ x₀ ⊓ N₂ x₀) ∧
      (∀ m ∈ N₁ x ⊓ N₂ x, M.massInner u m = 0) ∧ m₁ ∈ N₁ x ∧ m₂ ∈ N₂ x ∧ M.massInner u u = 1 ∧
      M.massInner (u - m₁) (u - m₁) + M.massInner (u - m₂) (u - m₂) ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    have hκ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    by_contra hn
    refine hcon ⟨1 / ((n : ℝ) + 1), hκ, ?_⟩
    filter_upwards [hr, ball_mem_nhds x₀ hκ] with x hx hxb u hu m₁ hm₁ m₂ hm₂
    by_contra hlt
    rw [not_le] at hlt
    have hpos : 0 < M.massInner u u := by
      have h1 := mInner_self_nonneg (M := M) (u - m₁)
      have h2 := mInner_self_nonneg (M := M) (u - m₂)
      by_contra h0
      rw [not_lt] at h0
      have h3 := mul_nonpos_of_nonneg_of_nonpos hκ.le h0
      linarith
    set c : ℝ := (√(M.massInner u u))⁻¹ with hc
    have hcc : c * (c * M.massInner u u) = 1 := by
      have h4 : √(M.massInner u u) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
      have h5 := Real.mul_self_sqrt hpos.le
      rw [hc]
      field_simp
      nlinarith
    refine hn ⟨x, c • u, c • m₁, c • m₂, hxb, hx, fun m hm => ?_, (N₁ x).smul_mem c hm₁,
      (N₂ x).smul_mem c hm₂, ?_, ?_⟩
    · rw [mInner_smul_left, hu m hm, mul_zero]
    · rw [mInner_smul_left, mInner_smul_right, hcc]
    · rw [← smul_sub, ← smul_sub, mInner_smul_left, mInner_smul_right, mInner_smul_left,
        mInner_smul_right]
      have h6 : 0 ≤ c * c := mul_self_nonneg c
      calc c * (c * M.massInner (u - m₁) (u - m₁)) + c * (c * M.massInner (u - m₂) (u - m₂))
          = c * c * (M.massInner (u - m₁) (u - m₁) + M.massInner (u - m₂) (u - m₂)) := by ring
        _ ≤ c * c * (1 / ((n : ℝ) + 1) * M.massInner u u) :=
            mul_le_mul_of_nonneg_left hlt.le h6
        _ = 1 / ((n : ℝ) + 1) * (c * (c * M.massInner u u)) := by ring
        _ = 1 / ((n : ℝ) + 1) := by rw [hcc, mul_one]
  choose x u m₁ m₂ hdist hfin horth hm₁ hm₂ hone hsmall using key
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (N₁ x₀ ⊓ N₂ x₀)
  -- unit vectors of the complement in the enlarged intersections
  have hw : ∀ n, ∃ w : Conf ι ν, ‖w‖ = 1 ∧ w ∈ C ∧
      w - M.massInner w (u n) • u n ∈ N₁ (x n) ⊓ N₂ (x n) := by
    intro n
    have hlt : N₁ (x n) ⊓ N₂ (x n) < (N₁ (x n) ⊓ N₂ (x n)) ⊔ Submodule.span ℝ {u n} := by
      rw [left_lt_sup, Submodule.span_singleton_le_iff_mem]
      intro hmem
      have := horth n _ hmem
      rw [hone n] at this
      exact one_ne_zero this
    have hdim := Submodule.finrank_lt_finrank_of_lt hlt
    rw [hfin n] at hdim
    obtain ⟨w, hwE, hwC, hw1⟩ := angl_meets hdim hC
    refine ⟨w, hw1, hwC, ?_⟩
    obtain ⟨d, hd, e, he, rfl⟩ := Submodule.mem_sup.1 hwE
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 he
    have h1 : M.massInner (d + c • u n) (u n) = c := by
      rw [mInner_add_left, mInner_smul_left, hone n, mInner_comm, horth n d hd]
      ring
    rw [h1, add_sub_cancel_right]
    exact hd
  choose w hw1 hwC hwN using hw
  obtain ⟨K, hK, hKb⟩ := stab_norm_sq_le M
  have hub : ∀ n, u n ∈ closedBall (0 : Conf ι ν) (K + 1) := by
    intro n
    have h1 := hKb (u n)
    rw [hone n, mul_one] at h1
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg (u n)]
  have hwb : ∀ n, w n ∈ sphere (0 : Conf ι ν) 1 := fun n => by
    rw [mem_sphere_zero_iff_norm]; exact hw1 n
  obtain ⟨⟨u', w'⟩, hmem, φ, hφ, hlim⟩ := ((isCompact_closedBall (0 : Conf ι ν) (K + 1)).prod
    (isCompact_sphere (0 : Conf ι ν) 1)).tendsto_subseq (x := fun n => (u n, w n))
      fun n => ⟨hub n, hwb n⟩
  have hu' : Tendsto (fun n => u (φ n)) atTop (𝓝 u') := (continuous_fst.tendsto _).comp hlim
  have hw' : Tendsto (fun n => w (φ n)) atTop (𝓝 w') := (continuous_snd.tendsto _).comp hlim
  have hx' : Tendsto (fun n => x (φ n)) atTop (𝓝 x₀) := by
    have h1 : Tendsto x atTop (𝓝 x₀) := tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun n => dist_nonneg) (fun n => (hdist n).le)
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    exact h1.comp hφ.tendsto_atTop
  have hz₁ : Tendsto (fun n => u n - m₁ n) atTop (𝓝 0) := angl_tendsto_zero (M := M) fun n => by
    have := hsmall n
    have := mInner_self_nonneg (M := M) (u n - m₂ n)
    linarith
  have hz₂ : Tendsto (fun n => u n - m₂ n) atTop (𝓝 0) := angl_tendsto_zero (M := M) fun n => by
    have := hsmall n
    have := mInner_self_nonneg (M := M) (u n - m₁ n)
    linarith
  have hl₁ : Tendsto (fun n => m₁ (φ n)) atTop (𝓝 u') := by
    have := hu'.sub (hz₁.comp hφ.tendsto_atTop)
    simpa [Function.comp_def] using this
  have hl₂ : Tendsto (fun n => m₂ (φ n)) atTop (𝓝 u') := by
    have := hu'.sub (hz₂.comp hφ.tendsto_atTop)
    simpa [Function.comp_def] using this
  have huD : u' ∈ N₁ x₀ ⊓ N₂ x₀ :=
    ⟨h₁ _ _ _ hx' (fun n => hm₁ (φ n)) hl₁, h₂ _ _ _ hx' (fun n => hm₂ (φ n)) hl₂⟩
  have hdl : Tendsto (fun n => w (φ n) - M.massInner (w (φ n)) (u (φ n)) • u (φ n)) atTop
      (𝓝 (w' - M.massInner w' u' • u')) := hw'.sub ((stab_tendsto_mInner hw' hu').smul hu')
  have hdD : w' - M.massInner w' u' • u' ∈ N₁ x₀ ⊓ N₂ x₀ :=
    ⟨h₁ _ _ _ hx' (fun n => (hwN (φ n)).1) hdl, h₂ _ _ _ hx' (fun n => (hwN (φ n)).2) hdl⟩
  have hwD : w' ∈ N₁ x₀ ⊓ N₂ x₀ := by
    have := Submodule.add_mem _ hdD (Submodule.smul_mem _ (M.massInner w' u') huD)
    rwa [sub_add_cancel] at this
  have hwC' : w' ∈ C := C.closed_of_finiteDimensional.mem_of_tendsto hw'
    (.of_forall fun n => hwC (φ n))
  have h0 : w' = 0 := Submodule.disjoint_def.1 hC.disjoint w' hwD hwC'
  have h1 : ‖w'‖ = 1 := by
    have := hmem.2
    rwa [mem_sphere_zero_iff_norm] at this
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

end Model

end HardBallsBox
