-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Top

/-!
# The zero set of an analytic function

The zero set of an analytic function that vanishes on no open set is covered by the regular zero sets
of its iterated partial derivatives: when all of them vanish at a point, the Taylor series is zero.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

section Derivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The iterated partial derivative along a list of vectors of a family. -/
noncomputable def anzcD {κ : Type*} (b : κ → E) (g : E → ℝ) : List κ → E → ℝ
  | [] => g
  | i :: α => fun x => fderiv ℝ (anzcD b g α) x (b i)

theorem anzcD_analytic {κ : Type*} (b : κ → E) {g : E → ℝ} {O : Set E} (hg : AnalyticOnNhd ℝ g O)
    (α : List κ) : AnalyticOnNhd ℝ (anzcD b g α) O := by
  induction α with
  | nil => simpa [anzcD] using hg
  | cons i α ih =>
    simp only [anzcD]
    intro x hx
    exact ((ContinuousLinearMap.apply ℝ ℝ (b i)).analyticAt _).comp (ih.fderiv x hx)

theorem anzc_iterated {κ : Type*} (b : κ → E) {g : E → ℝ} {O : Set E} (hO : IsOpen O)
    (hg : AnalyticOnNhd ℝ g O) (n : ℕ) : ∀ i : Fin n → κ, ∀ y ∈ O,
      iteratedFDeriv ℝ n g y (fun k => b (i k)) = anzcD b g (List.ofFn i) y := by
  induction n with
  | zero =>
    intro i y _
    simp [anzcD]
  | succ n ih =>
    intro i y hy
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n g) y :=
      (hg.iteratedFDeriv n y hy).differentiableAt
    rw [hd.iteratedFDeriv_succ_apply_left', List.ofFn_succ]
    simp only [anzcD]
    have he : (fun z => iteratedFDeriv ℝ n g z (Fin.tail fun k => b (i k)))
        =ᶠ[𝓝 y] anzcD b g (List.ofFn fun k => i k.succ) := by
      filter_upwards [hO.mem_nhds hy] with z hz
      exact ih (fun k => i k.succ) z hz
    rw [he.fderiv_eq]

/-- When all iterated partial derivatives vanish at a point, the function is zero near the point. -/
theorem anzc_eventually_zero {κ : Type*} [Finite κ] (b : Module.Basis κ ℝ E) {g : E → ℝ} {O : Set E}
    (hO : IsOpen O) (hg : AnalyticOnNhd ℝ g O) {x : E} (hx : x ∈ O)
    (h : ∀ α, anzcD b g α x = 0) : ∀ᶠ y in 𝓝 x, g y = 0 := by
  have hz : ∀ n, iteratedFDeriv ℝ n g x = 0 := by
    intro n
    have h1 : (iteratedFDeriv ℝ n g x).toMultilinearMap = 0 := by
      refine Module.Basis.ext_multilinear (fun _ => b) fun v => ?_
      have h2 := anzc_iterated b hO hg n v x hx
      rw [h] at h2
      simpa using h2
    exact ContinuousMultilinearMap.toMultilinearMap_injective h1
  obtain ⟨p, r, hp⟩ := hg x hx
  have hball : Metric.eball x r ∈ 𝓝 x := Metric.eball_mem_nhds x hp.r_pos
  filter_upwards [hball] with y hy
  have h3 : y - x ∈ Metric.eball (0 : E) r := by
    simpa [edist_eq_enorm_sub] using hy
  have h4 := hp.hasSum_iteratedFDeriv h3
  simp only [hz, ContinuousMultilinearMap.zero_apply, smul_zero, add_sub_cancel] at h4
  exact h4.unique hasSum_zero

end Derivatives

/-- The zero set of an analytic function that vanishes on no open set lies in the regular zero sets of
countably many analytic functions. -/
theorem analytic_zero_cover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {O : Set E} (hO : IsOpen O) {g : E → ℝ} (hg : AnalyticOnNhd ℝ g O)
    (hne : ∀ x ∈ O, ∃ᶠ y in 𝓝 x, g y ≠ 0) :
    ∃ h : ℕ → E → ℝ, (∀ i, AnalyticOnNhd ℝ (h i) O) ∧
      ∀ x ∈ O, g x = 0 → ∃ i, h i x = 0 ∧ fderiv ℝ (h i) x ≠ 0 := by
  let b := Module.finBasis ℝ E
  obtain ⟨e, he⟩ := exists_surjective_nat (List (Fin (Module.finrank ℝ E)))
  refine ⟨fun i => anzcD b g (e i), fun i => anzcD_analytic b hg _, fun x hx h0 => ?_⟩
  by_contra hcon
  push Not at hcon
  have hall : ∀ α, anzcD b g α x = 0 := by
    intro α
    induction α with
    | nil => simpa [anzcD] using h0
    | cons i α ih =>
      obtain ⟨k, rfl⟩ := he α
      simp only [anzcD]
      rw [hcon k ih]
      rfl
  exact hne x hx ((anzc_eventually_zero b hO hg hx hall).mono fun y hy => not_not.2 hy)

end HardBallsBox
