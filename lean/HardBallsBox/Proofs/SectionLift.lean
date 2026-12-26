-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Sections of a local diffeomorphism from radial lifts

A smooth map with invertible derivative is a local homeomorphism, so lifts of curves are unique. When
all radial segments of a star-shaped family have lifts from one starting point, the lifts depend
continuously on the parameter, and their end points form a smooth section.
-/

set_option linter.unusedSectionVars false

public section

namespace HardBallsBox

open Set Filter Topology

local notation "I" => unitInterval

section Leaves

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- A smooth map with invertible derivative on an open set restricts to a local homeomorphism. -/
theorem secl_isLocalHomeomorph {n : ℕ} (hn : 1 ≤ n) {Ψ : E → F} {Ω : Set E} (hΩ : IsOpen Ω)
    (hΨ : ContDiffOn ℝ n Ψ Ω) (hinv : ∀ x ∈ Ω, (fderiv ℝ Ψ x).IsInvertible) :
    IsLocalHomeomorph (fun x : Ω => Ψ x) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  have hon : IsLocalHomeomorphOn Ψ Ω := by
    refine IsLocalHomeomorphOn.mk _ _ fun x hx => ?_
    obtain ⟨A, hA⟩ := hinv x hx
    have hc : ContDiffAt ℝ n Ψ x := hΨ.contDiffAt (hΩ.mem_nhds hx)
    have hd : HasFDerivAt Ψ (A : E →L[ℝ] F) x := by
      rw [hA]
      exact (hc.differentiableAt hn0).hasFDerivAt
    exact ⟨hc.toOpenPartialHomeomorph Ψ hd hn0, hc.mem_toOpenPartialHomeomorph_source hd hn0,
      fun _ _ => rfl⟩
  rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
  exact hon.comp (hΩ.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn)
    fun x _ => x.2

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- Two lifts of one curve under a local homeomorphism that start at the same point agree. -/
theorem secl_lift_unique {Ψ : E → F} {Ω : Set E}
    (hloc : IsLocalHomeomorph (fun x : Ω => Ψ x)) {γ : ℝ → F} {c d : ℝ → E}
    (hc : ContinuousOn c (Icc 0 1)) (hd : ContinuousOn d (Icc 0 1)) (h0 : c 0 = d 0)
    (hcl : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ Ω ∧ Ψ (c s) = γ s)
    (hdl : ∀ s ∈ Icc (0 : ℝ) 1, d s ∈ Ω ∧ Ψ (d s) = γ s) :
    ∀ s ∈ Icc (0 : ℝ) 1, c s = d s := by
  have key := (T2Space.isSeparatedMap (fun x : Ω => Ψ x)).eq_of_comp_eq hloc.isLocallyInjective
    (g₁ := fun t : I => (⟨c t, (hcl t t.2).1⟩ : Ω)) (g₂ := fun t : I => (⟨d t, (hdl t t.2).1⟩ : Ω))
    (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 hc) _)
    (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 hd) _)
    (by
      funext t
      exact (hcl t t.2).2.trans (hdl t t.2).2.symm) 0 (Subtype.ext (by simpa using h0))
  intro s hs
  exact congrArg Subtype.val (congrFun key ⟨s, hs⟩)

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ X] in
/-- A continuous section of a local diffeomorphism over a smooth map is smooth. -/
theorem secl_contDiffAt_section {n : ℕ} (hn : 1 ≤ n) {Ψ : E → F} {σ : X → E} {ℓ : X → F} {u : X}
    (hΨ : ContDiffAt ℝ n Ψ (σ u)) (hinv : (fderiv ℝ Ψ (σ u)).IsInvertible)
    (hℓ : ContDiffAt ℝ n ℓ u) (hσ : ContinuousAt σ u) (h : ∀ᶠ v in 𝓝 u, Ψ (σ v) = ℓ v) :
    ContDiffAt ℝ n σ u := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  obtain ⟨A, hA⟩ := hinv
  have hd : HasFDerivAt Ψ (A : E →L[ℝ] F) (σ u) := by
    rw [hA]
    exact (hΨ.differentiableAt hn0).hasFDerivAt
  have hu : Ψ (σ u) = ℓ u := h.self_of_nhds
  have h1 : ContDiffAt ℝ n (hΨ.localInverse hd hn0) (ℓ u) := hu ▸ hΨ.to_localInverse hd hn0
  have h2 : ∀ᶠ x in 𝓝 (σ u), hΨ.localInverse hd hn0 (Ψ x) = x :=
    (hΨ.hasStrictFDerivAt hd hn0).eventually_left_inverse
  refine (h1.comp u hℓ).congr_of_eventuallyEq ?_
  filter_upwards [hσ.eventually h2, h] with v hv hv'
  rw [Function.comp_apply, ← hv', hv]

/-- When all radial segments of a star-shaped family `ℓ` have lifts under a local diffeomorphism, then the
end points of the lifts form a smooth section, and the section runs along the lifts. -/
theorem exists_section_of_lifts {n : ℕ} (hn : 1 ≤ n) {Ψ : E → F} {Ω : Set E} (hΩ : IsOpen Ω)
    (hΨ : ContDiffOn ℝ n Ψ Ω) (hinv : ∀ x ∈ Ω, (fderiv ℝ Ψ x).IsInvertible) {ℓ : X → F}
    (hℓ : ContDiff ℝ n ℓ) {D : Set X} (hD : IsOpen D) {u₀ : X} (hu : u₀ ∈ D)
    (hstar : StarConvex ℝ u₀ D) {x₀ : E} (hx : x₀ ∈ Ω) (h0 : Ψ x₀ = ℓ u₀)
    (hlift : ∀ u ∈ D, ∃ c : ℝ → E, ContinuousOn c (Icc 0 1) ∧ c 0 = x₀ ∧
      ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ Ω ∧ Ψ (c s) = ℓ (u₀ + s • (u - u₀))) :
    ∃ σ : X → E, ContDiffOn ℝ n σ D ∧ σ u₀ = x₀ ∧ (∀ u ∈ D, σ u ∈ Ω ∧ Ψ (σ u) = ℓ u) ∧
      ∀ u ∈ D, ∀ c : ℝ → E, ContinuousOn c (Icc 0 1) → c 0 = x₀ →
        (∀ s ∈ Icc (0 : ℝ) 1, c s ∈ Ω ∧ Ψ (c s) = ℓ (u₀ + s • (u - u₀))) →
        ∀ s ∈ Icc (0 : ℝ) 1, σ (u₀ + s • (u - u₀)) = c s := by
  classical
  have hloc := secl_isLocalHomeomorph hn hΩ hΨ hinv
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  choose! c hcc hc0 hcl using hlift
  -- the section runs along the lifts
  have hrun : ∀ u ∈ D, ∀ d : ℝ → E, ContinuousOn d (Icc 0 1) → d 0 = x₀ →
      (∀ s ∈ Icc (0 : ℝ) 1, d s ∈ Ω ∧ Ψ (d s) = ℓ (u₀ + s • (u - u₀))) →
      ∀ s ∈ Icc (0 : ℝ) 1, c (u₀ + s • (u - u₀)) 1 = d s := by
    intro u huD d hdc hd0 hdl s hs
    have hsD : u₀ + s • (u - u₀) ∈ D := hstar.add_smul_sub_mem huD hs.1 hs.2
    have hmul : ∀ t ∈ Icc (0 : ℝ) 1, t * s ∈ Icc (0 : ℝ) 1 := fun t ht =>
      unitInterval.mul_mem ht hs
    have := secl_lift_unique hloc (γ := fun t => ℓ (u₀ + t • (u₀ + s • (u - u₀) - u₀)))
      (c := c (u₀ + s • (u - u₀))) (d := fun t => d (t * s)) (hcc _ hsD)
      (hdc.comp (by fun_prop) hmul) (by simp [hc0 _ hsD, hd0]) (hcl _ hsD)
      (fun t ht => ⟨(hdl _ (hmul t ht)).1, by
        rw [(hdl _ (hmul t ht)).2, add_sub_cancel_left, smul_smul]⟩) 1 h1
    simpa using this
  -- the lifts are jointly continuous
  have hG : Continuous (fun p : I × D => (⟨c p.2 p.1, (hcl p.2 p.2.2 p.1 p.1.2).1⟩ : Ω)) := by
    refine hloc.continuous_lift (T2Space.isSeparatedMap _)
      ⟨fun p : I × D => ℓ (u₀ + (p.1 : ℝ) • ((p.2 : X) - u₀)), hℓ.continuous.comp (by fun_prop)⟩
      ?_ ?_ ?_
    · funext p
      exact (hcl p.2 p.2.2 p.1 p.1.2).2
    · have : (fun a : D => (⟨c a (0 : I), (hcl a a.2 _ (0 : I).2).1⟩ : Ω)) = fun _ => ⟨x₀, hx⟩ := by
        funext a
        exact Subtype.ext (by simpa using hc0 a a.2)
      change Continuous (fun a : D => (⟨c a (0 : I), (hcl a a.2 _ (0 : I).2).1⟩ : Ω))
      rw [this]
      exact continuous_const
    · intro a
      exact Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 (hcc a a.2)) _
  have hσc : ContinuousOn (fun u => c u 1) D := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtypeVal.comp (hG.comp (Continuous.prodMk_right (1 : I)))
  have hσl : ∀ u ∈ D, c u 1 ∈ Ω ∧ Ψ (c u 1) = ℓ u := by
    intro u huD
    simpa using hcl u huD 1 h1
  refine ⟨fun u => c u 1, ?_, ?_, hσl, hrun⟩
  · intro u huD
    refine (secl_contDiffAt_section (σ := fun u => c u 1) (u := u) hn (hΨ.contDiffAt (hΩ.mem_nhds (hσl u huD).1))
      (hinv _ (hσl u huD).1) hℓ.contDiffAt (hσc.continuousAt (hD.mem_nhds huD)) ?_).contDiffWithinAt
    filter_upwards [hD.mem_nhds huD] with v hv
    exact (hσl v hv).2
  · have := hrun u₀ hu (fun _ => x₀) continuousOn_const rfl (fun s _ => ⟨hx, by simpa using h0⟩) 1 h1
    simpa using this

end Leaves

end HardBallsBox
