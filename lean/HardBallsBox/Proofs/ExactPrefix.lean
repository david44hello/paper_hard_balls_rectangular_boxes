-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.VirtualSpace
public import HardBallsBox.Proofs.VirtualKernel
public import HardBallsBox.Proofs.PhysicalChart
public import HardBallsBox.Proofs.SingularChart
public import HardBallsBox.Proofs.Locus

/-!
# The first exceptional prefix

If the neutral dimension of a word exceeds its minimum on a connected chart all along a smooth
analytic hypersurface, then the shortest prefix with this property, near a suitable point, has the
hypersurface as its exact exceptional set, while all shorter prefixes have constant neutral
dimensions there.
-/

public section

namespace HardBallsBox

open Set Filter Topology Module
open scoped BigOperators

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An analytic function on a connected open set that does not vanish everywhere does not vanish
identically near any point. -/
theorem exactPrefix_frequently_ne {U : Set E} (hUc : IsPreconnected U) {g : E → ℝ}
    (hg : AnalyticOnNhd ℝ g U) {y : E} (hy : y ∈ U) (hgy : g y ≠ 0) {x : E} (hx : x ∈ U) :
    ∃ᶠ z in 𝓝 x, g z ≠ 0 := by
  intro h
  have h1 : g =ᶠ[𝓝 x] 0 := h.mono fun z hz => not_not.1 hz
  exact hgy (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hx h1 hy)

/-- Let `D 0, …, D n` be dimension functions on a connected open set with analytic tests for the
excess over a lower bound, `D 0` being constant. If `D n` exceeds its minimum on a smooth analytic
hypersurface, then for some `m < n` and near some point of the hypersurface `D 0, …, D m` are
constant and the hypersurface is the set where `D (m + 1)` exceeds a constant. -/
theorem exactPrefix_core [FiniteDimensional ℝ E] {U W : Set E} (hUc : IsPreconnected U)
    (hW : IsOpen W) (hWU : W ⊆ U) {φ : E → ℝ} (hφ : AnalyticOnNhd ℝ φ W)
    (hdφ : ∀ x ∈ W, φ x = 0 → fderiv ℝ φ x ≠ 0) {x₀ : E} (hx₀ : x₀ ∈ W) (h0 : φ x₀ = 0)
    {n : ℕ} (D : ℕ → E → ℕ) (hD0 : ∀ x y, D 0 x = D 0 y)
    (hD : ∀ k ≤ n, ∀ d, (∀ x ∈ U, d ≤ D k x) →
      ∃ g : E → ℝ, AnalyticOnNhd ℝ g U ∧ ∀ x ∈ U, g x = 0 ↔ d < D k x)
    {y : E} (hy : y ∈ U) (hex : ∀ x ∈ W, φ x = 0 → D n y < D n x) :
    ∃ m < n, ∃ x₁ ∈ W, φ x₁ = 0 ∧ (∀ᶠ x in 𝓝 x₁, ∀ k ≤ m, D k x = D k x₁) ∧
      ∃ d : ℕ, ∀ᶠ x in 𝓝 x₁, (φ x = 0 ↔ d < D (m + 1) x) := by
  classical
  -- the minima on the chart
  have hmin : ∀ k, ∃ p ∈ U, ∀ x ∈ U, D k p ≤ D k x := fun k => by
    obtain ⟨p, hp, hp'⟩ := (measure (D k)).wf.has_min U ⟨y, hy⟩
    exact ⟨p, hp, fun x hx => not_lt.1 (hp' x hx)⟩
  choose p hpU hp using hmin
  have hgex : ∀ k, ∃ g : E → ℝ, k ≤ n →
      AnalyticOnNhd ℝ g U ∧ ∀ x ∈ U, g x = 0 ↔ D k (p k) < D k x := fun k => by
    by_cases hk : k ≤ n
    · obtain ⟨g, hg⟩ := hD k hk _ (hp k)
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose g hg using hgex
  -- the first prefix that is exceptional along an open part of the hypersurface
  have hP : ∃ k, ∃ W' : Set E, IsOpen W' ∧ W' ⊆ W ∧ (∃ x ∈ W', φ x = 0) ∧
      ∀ x ∈ W', φ x = 0 → D k (p k) < D k x :=
    ⟨n, W, hW, Subset.rfl, ⟨x₀, hx₀, h0⟩, fun x hx hx0 => (hp n y hy).trans_lt (hex x hx hx0)⟩
  obtain ⟨W', hW', hW'W, ⟨x', hx', hφx'⟩, hexc⟩ := Nat.find_spec hP
  have hfn : Nat.find hP ≤ n := Nat.find_min' hP
    ⟨W, hW, Subset.rfl, ⟨x₀, hx₀, h0⟩, fun x hx hx0 => (hp n y hy).trans_lt (hex x hx hx0)⟩
  have hfm : ∀ i < Nat.find hP, ∀ V : Set E, IsOpen V → V ⊆ W → (∃ x ∈ V, φ x = 0) →
      ∃ x ∈ V, φ x = 0 ∧ D i x ≤ D i (p i) := by
    intro i hi V hV hVW hne
    by_contra! hcon
    exact Nat.find_min hP hi ⟨V, hV, hVW, hne, hcon⟩
  generalize Nat.find hP = k at hexc hfn hfm
  obtain _ | m := k
  · exact absurd (hexc x' hx' hφx') (by rw [hD0 x' (p 0)]; exact lt_irrefl _)
  -- the shorter prefixes are generic on a smaller open part
  have hshrink : ∀ j ≤ m + 1, ∃ V : Set E, IsOpen V ∧ V ⊆ W' ∧ (∃ x ∈ V, φ x = 0) ∧
      ∀ i < j, ∀ x ∈ V, D i x = D i (p i) := by
    intro j
    induction j with
    | zero =>
      exact fun _ => ⟨W', hW', Subset.rfl, ⟨x', hx', hφx'⟩, fun i hi => absurd hi (by omega)⟩
    | succ j ih =>
      intro hj
      obtain ⟨V, hV, hVW', hne, hVD⟩ := ih (by omega)
      obtain ⟨x, hxV, hφx, hDx⟩ := hfm j (by omega) V hV (hVW'.trans hW'W) hne
      have hVU : V ⊆ U := (hVW'.trans hW'W).trans hWU
      obtain ⟨hga, hgz⟩ := hg j (by omega)
      have hcont : ContinuousOn (g j) V := (hga.mono hVU).continuousOn
      refine ⟨V ∩ g j ⁻¹' {0}ᶜ, hcont.isOpen_inter_preimage hV isOpen_compl_singleton,
        inter_subset_left.trans hVW', ⟨x, ⟨hxV, fun h => ?_⟩, hφx⟩, fun i hi z hz => ?_⟩
      · exact absurd ((hgz x (hVU hxV)).1 h) (not_lt.2 hDx)
      · obtain hi | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
        · exact hVD i hi z hz.1
        · exact le_antisymm (not_lt.1 fun h => hz.2 ((hgz z (hVU hz.1)).2 h)) (hp i z (hVU hz.1))
  obtain ⟨V, hV, hVW', ⟨x₂, hx₂, hφx₂⟩, hVD⟩ := hshrink (m + 1) le_rfl
  have hVW : V ⊆ W := hVW'.trans hW'W
  have hVU : V ⊆ U := hVW.trans hWU
  -- the exceptional set of the first exceptional prefix
  obtain ⟨hga, hgz⟩ := hg (m + 1) hfn
  have hne : ∃ᶠ x in 𝓝 x₂, g (m + 1) x ≠ 0 :=
    exactPrefix_frequently_ne hUc hga (hpU (m + 1))
      (fun h => lt_irrefl _ ((hgz _ (hpU (m + 1))).1 h)) (hVU hx₂)
  obtain ⟨x₁, ⟨hφx₁, hex₁⟩, hx₁⟩ := ((exists_exact_locus hV (hφ.mono hVW) (hga.mono hVU) hx₂ hφx₂
    (hdφ x₂ (hVW hx₂) hφx₂)
    (fun x hx hx0 => (hgz x (hVU hx)).2 (hexc x (hVW' hx) hx0)) hne).and_eventually
      (hV.mem_nhds hx₂)).exists
  refine ⟨m, hfn, x₁, hVW hx₁, hφx₁, ?_, D (m + 1) (p (m + 1)), ?_⟩
  · filter_upwards [hV.mem_nhds hx₁] with x hx k hk
    rw [hVD k (by omega) x hx, hVD k (by omega) x₁ hx₁]
  · filter_upwards [hV.mem_nhds hx₁, hex₁] with x hx hx'
    exact ⟨hexc x (hVW' hx), fun h => hx' ((hgz x (hVU hx)).2 h)⟩

end General

namespace Model

namespace Exact

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν} {n : ℕ}
  (cs : Fin n → M.Contact)

/-- No condition is imposed by the empty prefix. -/
theorem exactPrefix_vneutral_zero (es : Fin n → M.Symbol) (z : VPoint ι ν n) :
    vneutral es z 0 = M.velSpace := by
  simp [vneutral]

/-- On a chart of states that follow the contacts, one analytic function tests whether the neutral
dimension of a prefix exceeds a given lower bound. -/
theorem exactPrefix_test {U : Set (Conf ι ν × Conf ι ν)} (hf : ∀ x ∈ U, FollowsWord cs x) {k : ℕ}
    (hk : k ≤ n) {d : ℕ}
    (hd : ∀ x ∈ U, d ≤ finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x) k)) :
    ∃ g : Conf ι ν × Conf ι ν → ℝ, AnalyticOnNhd ℝ g U ∧
      ∀ x ∈ U, g x = 0 ↔ d < finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x) k) := by
  obtain ⟨A, hA, hker⟩ := exists_analytic_neutral (fun i => (cs i).e) k
  have hgood : ∀ x ∈ U, VGood (fun i => (cs i).e) (pmap cs x) k := fun x hx i hi =>
    (pmap_props cs (hf x hx)).2.1 i (hi.trans_le hk)
  have hAn : AnalyticOnNhd ℝ (fun x => A (pmap cs x)) U := fun x hx =>
    AnalyticAt.comp (f := pmap cs) (hA _ fun i hi => (hgood x hx i hi).1)
      (pmap_props cs (hf x hx)).1
  obtain ⟨g, hg, hgz⟩ := exists_analytic_rank_test hAn (d := d)
    fun x hx => by rw [hker _ (hgood x hx)]; exact hd x hx
  exact ⟨g, hg, fun x hx => by rw [hgz x hx, hker _ (hgood x hx)]⟩

/-- Lemma 6.6: the first exceptional prefix. If the neutral dimension of the whole word exceeds its
minimum on the chart all along the smooth hypersurface `φ = 0`, then near some point of the
hypersurface the prefixes of length at most `m` have constant neutral dimensions, and the
hypersurface is exactly the exceptional set of the prefix of length `m + 1`. -/
theorem exists_exact_prefix {U W : Set (Conf ι ν × Conf ι ν)} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hf : ∀ x ∈ U, FollowsWord cs x) (hW : IsOpen W) (hWU : W ⊆ U)
    {φ : Conf ι ν × Conf ι ν → ℝ} (hφ : AnalyticOnNhd ℝ φ W)
    (hdφ : ∀ x ∈ W, φ x = 0 → fderiv ℝ φ x ≠ 0) {x₀ : Conf ι ν × Conf ι ν} (hx₀ : x₀ ∈ W)
    (h0 : φ x₀ = 0) {y : Conf ι ν × Conf ι ν} (hy : y ∈ U)
    (hex : ∀ x ∈ W, φ x = 0 → finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs y) n) <
      finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x) n)) :
    ∃ m < n, ∃ x₁ ∈ W, φ x₁ = 0 ∧
      (∀ᶠ x in 𝓝 x₁, ∀ k ≤ m, finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x) k) =
        finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x₁) k)) ∧
      ∃ d : ℕ, ∀ᶠ x in 𝓝 x₁,
        (φ x = 0 ↔ d < finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x) (m + 1))) :=
  exactPrefix_core hUc hW hWU hφ hdφ hx₀ h0
    (fun k x => finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x) k))
    (fun x z => by rw [exactPrefix_vneutral_zero, exactPrefix_vneutral_zero])
    (fun _ hk _ hd => exactPrefix_test cs hf hk hd) hy hex

end Exact

alias exists_exact_prefix := Exact.exists_exact_prefix

end Model

end HardBallsBox
