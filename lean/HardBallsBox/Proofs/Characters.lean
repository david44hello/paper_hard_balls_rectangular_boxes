-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Unfolded

/-!
# Reversal on the full translation group

The projection of a flow-invariant function to a character of the translation group vanishes unless
the character is trivial on the drift.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators

section CharProj

variable {X G : Type*} [MeasurableSpace X] [AddCommGroup G] [TopologicalSpace G]
  [MeasurableSpace G]

/-- The projection of `f` to the character `χ` along the action `τ`. -/
noncomputable def charProj (haar : Measure G) (τ : G → X → X) (χ : AddChar G Circle) (f : X → ℂ)
    (x : X) : ℂ :=
  ∫ a, (starRingEnd ℂ) (χ a : ℂ) * f (τ a x) ∂haar

/-- The projection of a measurable function is measurable. -/
theorem measurable_charProj [BorelSpace G] (haar : Measure G) [SFinite haar] {τ : G → X → X}
    (hτ : Measurable fun p : G × X => τ p.1 p.2) {χ : AddChar G Circle} (hχ : Continuous χ)
    {f : X → ℂ} (hf : Measurable f) : Measurable (charProj haar τ χ f) := by
  have hχm : Measurable fun a : G => (starRingEnd ℂ) (χ a : ℂ) :=
    (Complex.continuous_conj.comp (continuous_induced_dom.comp hχ)).measurable
  have hm : Measurable fun p : X × G => (starRingEnd ℂ) (χ p.2 : ℂ) * f (τ p.2 p.1) :=
    (hχm.comp measurable_snd).mul (hf.comp (hτ.comp measurable_swap))
  exact (hm.stronglyMeasurable.integral_prod_right (ν := haar)).measurable

omit [MeasurableSpace X] in
/-- The projection transforms by the character, at every point. -/
theorem charProj_translate [IsTopologicalAddGroup G] [BorelSpace G] (haar : Measure G)
    [haar.IsAddHaarMeasure] {τ : G → X → X} (hτa : ∀ a b x, τ (a + b) x = τ a (τ b x))
    (χ : AddChar G Circle) (f : X → ℂ) (b : G) (x : X) :
    charProj haar τ χ f (τ b x) = (χ b : ℂ) * charProj haar τ χ f x := by
  have hb : (χ b : ℂ) * (starRingEnd ℂ) (χ b : ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  unfold charProj
  rw [← integral_add_right_eq_self (fun a => (starRingEnd ℂ) (χ a : ℂ) * f (τ a x)) b,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  simp only [hτa, AddChar.map_add_eq_mul, Circle.coe_mul, map_mul]
  linear_combination (-(starRingEnd ℂ) (χ a : ℂ) * f (τ a (τ b x))) * hb

variable {μ : Measure X} [SFinite μ]

omit [TopologicalSpace G] in
/-- Functions that agree almost everywhere have projections that agree almost everywhere. -/
theorem charProj_congr_ae (haar : Measure G) [SFinite haar] {τ : G → X → X}
    (hτ : Measurable fun p : G × X => τ p.1 p.2) (hτμ : ∀ a, MeasurePreserving (τ a) μ μ)
    (χ : AddChar G Circle) {f g : X → ℂ} (hfg : f =ᵐ[μ] g) :
    charProj haar τ χ f =ᵐ[μ] charProj haar τ χ g := by
  have hq : QuasiMeasurePreserving (fun p : X × G => τ p.2 p.1) (μ.prod haar) μ :=
    (QuasiMeasurePreserving.prod_of_right hτ.aemeasurable
      (Eventually.of_forall fun a => (hτμ a).quasiMeasurePreserving)).comp
      Measure.measurePreserving_swap.quasiMeasurePreserving
  filter_upwards [Measure.ae_ae_of_ae_prod (hq.ae hfg)] with x hx
  refine integral_congr_ae ?_
  filter_upwards [hx] with a ha
  exact congrArg (fun z => (starRingEnd ℂ) (χ a : ℂ) * z) ha

omit [TopologicalSpace G] in
/-- The projection of an invariant measurable function is invariant. -/
theorem charProj_comp_ae (haar : Measure G) [SFinite haar] {τ : G → X → X}
    (hτ : Measurable fun p : G × X => τ p.1 p.2) (hτμ : ∀ a, MeasurePreserving (τ a) μ μ)
    (χ : AddChar G Circle) {f : X → ℂ} (hf : Measurable f) {T : X → X} (hT : Measurable T)
    (hTτ : ∀ a, ∀ᵐ x ∂μ, T (τ a x) = τ a (T x)) (hfT : ∀ᵐ x ∂μ, f (T x) = f x) :
    ∀ᵐ x ∂μ, charProj haar τ χ f (T x) = charProj haar τ χ f x := by
  have hms : MeasurableSet {p : G × X | f (τ p.1 (T p.2)) = f (τ p.1 p.2)} :=
    measurableSet_eq_fun
      (hf.comp (hτ.comp (measurable_fst.prodMk (hT.comp measurable_snd)))) (hf.comp hτ)
  have h1 : ∀ᵐ a ∂haar, ∀ᵐ x ∂μ, f (τ a (T x)) = f (τ a x) := by
    refine Eventually.of_forall fun a => ?_
    filter_upwards [hTτ a, (hτμ a).quasiMeasurePreserving.ae hfT] with x h2 h3
    rw [← h2, h3]
  have h4 := (Measure.ae_ae_comm (p := fun a x => f (τ a (T x)) = f (τ a x)) hms).1 h1
  filter_upwards [h4] with x hx
  refine integral_congr_ae ?_
  filter_upwards [hx] with a ha
  exact congrArg (fun z => (starRingEnd ℂ) (χ a : ℂ) * z) ha

end CharProj

/-- Reversal on the full translation group. A compact abelian group acts by `τ` on a probability
space, commuting with a flow `S`. An involution `R` that commutes with the translations reverses
the flow up to the drift `β(2 t)`. If the flow is weakly mixing on the quotient, which is stated for
translation-invariant functions of modulus one, then the projection of an invariant function to a
character `χ` vanishes unless `χ` is trivial on the drift. -/
theorem character_trivial_on_drift {X G : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (haar : Measure G) [haar.IsAddHaarMeasure] [IsProbabilityMeasure haar]
    (τ : G → X → X) (S : ℝ → X → X) (R : X → X) (β : ℝ →+ G) (hβ : Continuous β)
    (hτ : Measurable fun p : G × X => τ p.1 p.2) (hτ0 : ∀ x, τ 0 x = x)
    (hτa : ∀ a b x, τ (a + b) x = τ a (τ b x)) (hτμ : ∀ a, MeasurePreserving (τ a) μ μ)
    (hSμ : ∀ t, MeasurePreserving (S t) μ μ) (hS0 : ∀ᵐ x ∂μ, S 0 x = x)
    (hSa : ∀ s t, ∀ᵐ x ∂μ, S (s + t) x = S s (S t x))
    (hSτ : ∀ t a, ∀ᵐ x ∂μ, S t (τ a x) = τ a (S t x))
    (hRμ : MeasurePreserving R μ μ) (hRR : ∀ᵐ x ∂μ, R (R x) = x)
    (hRτ : ∀ a, ∀ᵐ x ∂μ, R (τ a x) = τ a (R x))
    (hRS : ∀ t, ∀ᵐ x ∂μ, R (S t x) = τ (β (2 * t)) (S (-t) (R x)))
    (herg : ∀ h : X → ℂ, Measurable h → (∀ a, ∀ᵐ x ∂μ, h (τ a x) = h x) →
      (∀ t, ∀ᵐ x ∂μ, h (S t x) = h x) → ∃ c : ℂ, ∀ᵐ x ∂μ, h x = c)
    (hmix : ∀ h : X → ℂ, Measurable h → (∀ᵐ x ∂μ, ‖h x‖ = 1) →
      (∀ a, ∀ᵐ x ∂μ, h (τ a x) = h x) → ∀ c : ℝ → ℂ,
      (∀ t, ∀ᵐ x ∂μ, h (S t x) = c t * h x) → ∀ t, c t = 1)
    (f : X → ℂ) (hf : MemLp f 2 μ) (hfS : ∀ t, ∀ᵐ x ∂μ, f (S t x) = f x) (χ : AddChar G Circle)
    (hχ : Continuous χ) (hne : ¬ ∀ᵐ x ∂μ, ∫ a, (starRingEnd ℂ) (χ a : ℂ) * f (τ a x) ∂haar = 0) :
    ∀ t, χ (β t) = 1 := by
  -- a measurable representative of `f`, and its projection `F`
  obtain ⟨g, hgm, hfg⟩ : ∃ g : X → ℂ, Measurable g ∧ f =ᵐ[μ] g :=
    ⟨hf.aestronglyMeasurable.mk f, hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
      hf.aestronglyMeasurable.ae_eq_mk⟩
  have hgS : ∀ t, ∀ᵐ x ∂μ, g (S t x) = g x := fun t => by
    filter_upwards [hfS t, hfg, (hSμ t).quasiMeasurePreserving.ae hfg] with x h1 h2 h3
    rw [← h3, h1, h2]
  obtain ⟨F, hF⟩ : ∃ F, F = charProj haar τ χ g := ⟨_, rfl⟩
  have hFm : Measurable F := hF ▸ measurable_charProj haar hτ hχ hgm
  have hFτ : ∀ b x, F (τ b x) = (χ b : ℂ) * F x := fun b x => by
    rw [hF]; exact charProj_translate haar hτa χ g b x
  have hFS : ∀ t, ∀ᵐ x ∂μ, F (S t x) = F x := fun t => by
    rw [hF]; exact charProj_comp_ae haar hτ hτμ χ hgm (hSμ t).measurable (hSτ t) (hgS t)
  have hFne : ¬ ∀ᵐ x ∂μ, F x = 0 := fun h0 => hne <| by
    filter_upwards [h0, charProj_congr_ae haar hτ hτμ χ hfg] with x h1 h2
    rw [hF] at h1
    exact h2.trans h1
  -- the modulus of `F` is a positive constant
  obtain ⟨c, hc⟩ := herg (fun x => (‖F x‖ : ℂ)) (Complex.measurable_ofReal.comp hFm.norm)
    (fun a => Eventually.of_forall fun x => by simp [hFτ])
    (fun t => by filter_upwards [hFS t] with x hx; rw [hx])
  have hc0 : c ≠ 0 := by
    rintro rfl
    refine hFne ?_
    filter_upwards [hc] with x hx
    simpa using hx
  have hF0 : ∀ᵐ x ∂μ, F x ≠ 0 := by
    filter_upwards [hc] with x hx h0
    exact hc0 (by rw [← hx, h0]; simp)
  -- the quotient `F ∘ R / F`
  have key : ∀ t : ℝ, (χ (β (2 * t)) : ℂ) = 1 := by
    refine hmix (fun x => F (R x) / F x) ((hFm.comp hRμ.measurable).div hFm) ?_ ?_
      (fun t => (χ (β (2 * t)) : ℂ)) ?_
    · filter_upwards [hc, hRμ.quasiMeasurePreserving.ae hc, hF0] with x h1 h2 h3
      have h4 : ‖F (R x)‖ = ‖F x‖ := Complex.ofReal_injective (h2.trans h1.symm)
      rw [norm_div, h4, div_self (norm_ne_zero_iff.2 h3)]
    · intro a
      filter_upwards [hRτ a] with x hx
      rw [hx, hFτ, hFτ, mul_div_mul_left _ _ (Circle.coe_ne_zero _)]
    · intro t
      filter_upwards [hRS t, hFS t, hRμ.quasiMeasurePreserving.ae (hFS (-t))] with x h1 h2 h3
      rw [h1, hFτ, h3, h2, mul_div_assoc]
  intro t
  have h := key (t / 2)
  rw [mul_div_cancel₀ t two_ne_zero] at h
  exact Circle.ext (h.trans Circle.coe_one.symm)

end HardBallsBox
