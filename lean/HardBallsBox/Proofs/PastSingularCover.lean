-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.ReductionBase
public import HardBallsBox.Proofs.SingularChart
public import HardBallsBox.Proofs.OutgoingSufficient
public import HardBallsBox.Proofs.PhaseNull

/-!
# Thin sets are null on the past singular flow-outs

The states with a tangency with a given contact in their past, and those with a double contact of two
given contacts, are zeros of explicit analytic functions, whose conormals `(α, -σ α)` have a
negative quadratic form.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal ContDiff

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

namespace Cove

/-- The conormal of a flow-out has a negative quadratic form. -/
theorem cove_negForm {L : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ} {α : Conf ι ν} {σ : ℝ} (hσ : 0 < σ)
    (hα : α ≠ 0) (h : ∀ ξ, L ξ = M.massInner α (ξ.1 - σ • ξ.2)) : M.NegForm L := by
  refine ⟨α, (-σ) • α, ?_, fun ξ => ?_⟩
  · rw [mInner_smul_right]
    have := mInner_self_pos (M := M) hα
    nlinarith
  · rw [h, mInner_sub_right, mInner_smul_right, mInner_smul_left]
    ring

/-- The open set of the chart for a tangency. -/
def coveTan (c : M.Contact) : Set (Conf ι ν × Conf ι ν) :=
  interior {x | M.UStrict x.1 ∧ c.e.relVel x.2 ≠ 0 ∧ 0 < c.singTime x}

/-- The open set of the chart for a double contact. -/
def coveDbl (c₁ c₂ : M.Contact) : Set (Conf ι ν × Conf ι ν) :=
  interior {x | M.UStrict x.1 ∧ 0 < c₁.singBack x ∧
    (‖c₁.rel (x.1 - c₁.singBack x • x.2)‖ = 2 * M.radius ∧
      0 < inner ℝ (c₁.rel (x.1 - c₁.singBack x • x.2)) (c₁.e.relVel x.2)) ∧
    (‖c₂.rel (x.1 - c₂.singBack x • x.2)‖ = 2 * M.radius ∧
      0 < inner ℝ (c₂.rel (x.1 - c₂.singBack x • x.2)) (c₂.e.relVel x.2)) ∧
    LinearIndependent ℝ ![c₁.e.lift (c₁.rel (x.1 - c₁.singBack x • x.2)),
      c₂.e.lift (c₂.rel (x.1 - c₂.singBack x • x.2))]}

theorem cove_tan_neg (c : M.Contact) {x : Conf ι ν × Conf ι ν} (hx : x ∈ coveTan c)
    (h0 : c.singPoly x = 0) : M.NegForm (fderiv ℝ c.singPoly x) := by
  obtain ⟨-, hU, hpos⟩ := interior_subset hx
  have hr := M.radius_pos
  have hn := (c.singPoly_eq_zero_iff hU).1 h0
  refine cove_negForm (α := (2 * ‖c.e.relVel x.2‖ ^ 2 / c.e.redMass) •
    c.e.lift (c.rel (x.1 - c.singTime x • x.2))) hpos ?_ fun ξ => ?_
  · intro h1
    have h2 := (smul_eq_zero.1 h1).resolve_left (by have := redMass_pos c.e; positivity)
    have h3 := relVel_lift c.e (c.rel (x.1 - c.singTime x • x.2))
    rw [h2, map_zero] at h3
    rw [← h3, norm_zero] at hn
    linarith
  · rw [c.fderiv_singPoly hU h0, sing_mInner_smul_lift]
    have := (redMass_pos c.e).ne'
    field_simp

theorem cove_dbl_analytic (c₁ c₂ : M.Contact) :
    AnalyticOnNhd ℝ (fun x => c₁.singBack x - c₂.singBack x) (coveDbl c₁ c₂) := by
  intro x hx
  obtain ⟨-, -, ⟨m₁, o₁⟩, ⟨m₂, o₂⟩, -⟩ := interior_subset hx
  exact (c₁.singBack_props m₁ o₁).2.1.sub (c₂.singBack_props m₂ o₂).2.1

theorem cove_dbl_neg (c₁ c₂ : M.Contact) {x : Conf ι ν × Conf ι ν} (hx : x ∈ coveDbl c₁ c₂)
    (h0 : c₁.singBack x - c₂.singBack x = 0) :
    M.NegForm (fderiv ℝ (fun x => c₁.singBack x - c₂.singBack x) x) := by
  obtain ⟨-, hpos, ⟨m₁, o₁⟩, ⟨m₂, o₂⟩, hli⟩ := interior_subset hx
  have h12 : c₂.singBack x = c₁.singBack x := (sub_eq_zero.1 h0).symm
  obtain ⟨-, a₁, d₁, -⟩ := c₁.singBack_props m₁ o₁
  obtain ⟨-, a₂, d₂, -⟩ := c₂.singBack_props m₂ o₂
  rw [h12] at hli d₂ o₂ m₂
  set s := c₁.singBack x with hs
  have hr₁ := redMass_pos c₁.e
  refine cove_negForm (α :=
    (c₁.e.redMass * inner ℝ (c₁.rel (x.1 - s • x.2)) (c₁.e.relVel x.2))⁻¹ •
        c₁.e.lift (c₁.rel (x.1 - s • x.2)) -
      (c₂.e.redMass * inner ℝ (c₂.rel (x.1 - s • x.2)) (c₂.e.relVel x.2))⁻¹ •
        c₂.e.lift (c₂.rel (x.1 - s • x.2))) hpos ?_ fun ξ => ?_
  · intro h1
    have h2 := (LinearIndependent.pair_iff.1 hli)
      (c₁.e.redMass * inner ℝ (c₁.rel (x.1 - s • x.2)) (c₁.e.relVel x.2))⁻¹
      (-(c₂.e.redMass * inner ℝ (c₂.rel (x.1 - s • x.2)) (c₂.e.relVel x.2))⁻¹)
      (by rw [neg_smul, ← sub_eq_add_neg]; exact h1)
    exact (by positivity : (c₁.e.redMass *
      inner ℝ (c₁.rel (x.1 - s • x.2)) (c₁.e.relVel x.2))⁻¹ ≠ 0) h2.1
  · rw [mInner_sub_left, ← d₁, ← d₂]
    have h3 := (a₁.differentiableAt.hasFDerivAt.sub a₂.differentiableAt.hasFDerivAt).fderiv
    exact DFunLike.congr_fun h3 ξ

/-- Every state on a past singular flow-out is a zero of one of the functions, in its open set. -/
theorem cove_mem {x₀ : Conf ι ν × Conf ι ν} (h : M.PastSingular x₀) :
    (∃ c : M.Contact, x₀ ∈ coveTan c ∧ c.singPoly x₀ = 0) ∨
      ∃ c₁ c₂ : M.Contact, x₀ ∈ coveDbl c₁ c₂ ∧ c₁.singBack x₀ - c₂.singBack x₀ = 0 := by
  obtain ⟨σ₀, hσ₀, hfree, hsing⟩ := h
  have hx : M.UStrict x₀.1 := by simpa using hfree 0 ⟨le_rfl, hσ₀⟩
  have hstrict : ∀ᶠ x : Conf ι ν × Conf ι ν in 𝓝 x₀, M.UStrict x.1 :=
    continuousAt_fst.eventually ((Brid.isOpen_uStrict M).mem_nhds hx)
  rcases hsing with ⟨c, honly, htan, hU⟩ | ⟨c₁, c₂, hne, hn₁, hn₂, hoth, hli, ho₁, ho₂⟩
  · have ht : c.singTime x₀ = σ₀ := c.singTime_eq hU htan
    refine Or.inl ⟨c, mem_interior_iff_mem_nhds.2 ?_, ?_⟩
    · filter_upwards [hstrict, (c.sing_contDiff_relVel (N := 0)).continuous.continuousAt.eventually_ne hU,
        (c.continuousAt_singTime hU).eventually (lt_mem_nhds (by rwa [ht]))] with x h1 h2 h3
      exact ⟨h1, h2, h3⟩
    · rw [c.singPoly_eq_zero_iff hU, ht]; exact honly.1
  · obtain ⟨ht₁, ha₁, hd₁, hev₁⟩ := c₁.singBack_props hn₁ ho₁
    obtain ⟨ht₂, ha₂, hd₂, hev₂⟩ := c₂.singBack_props hn₂ ho₂
    have hcl : ∀ (c : M.Contact), AnalyticAt ℝ c.singBack x₀ →
        ContinuousAt (fun x : Conf ι ν × Conf ι ν => c.e.lift (c.rel (x.1 - c.singBack x • x.2)))
          x₀ := by
      intro c hc
      refine (liftL c.e).continuous.continuousAt.comp (c.continuous_rel.continuousAt.comp ?_)
      exact continuousAt_fst.sub (hc.continuousAt.smul continuousAt_snd)
    have e2 : ∀ᶠ x : Conf ι ν × Conf ι ν in 𝓝 x₀, LinearIndependent ℝ
        ![c₁.e.lift (c₁.rel (x.1 - c₁.singBack x • x.2)),
          c₂.e.lift (c₂.rel (x.1 - c₂.singBack x • x.2))] := by
      have h1 : ContinuousAt (fun x : Conf ι ν × Conf ι ν =>
          ![c₁.e.lift (c₁.rel (x.1 - c₁.singBack x • x.2)),
            c₂.e.lift (c₂.rel (x.1 - c₂.singBack x • x.2))]) x₀ := by
        rw [continuousAt_pi]
        intro i
        fin_cases i
        · exact hcl c₁ ha₁
        · exact hcl c₂ ha₂
      refine h1.eventually (isOpen_setOfPred_linearIndependent.mem_nhds ?_)
      change LinearIndependent ℝ ![c₁.e.lift (c₁.rel (x₀.1 - c₁.singBack x₀ • x₀.2)),
        c₂.e.lift (c₂.rel (x₀.1 - c₂.singBack x₀ • x₀.2))]
      rw [ht₁, ht₂]
      exact hli
    refine Or.inr ⟨c₁, c₂, mem_interior_iff_mem_nhds.2 ?_, by rw [ht₁, ht₂, sub_self]⟩
    filter_upwards [hstrict, ha₁.continuousAt.eventually (lt_mem_nhds (by rwa [ht₁])), hev₁, hev₂,
      e2] with x h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩

/-- A thin set is null on the past singular flow-outs. -/
theorem pastSingular_null_of_thin {B : Set (Conf ι ν × Conf ι ν)} (h : M.Thin B) :
    μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1] {x | M.PastSingular x ∧ x ∈ B} = 0 := by
  have : Countable M.Contact := Brid.countable_contact M
  have h1 : ∀ c : M.Contact, μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1]
      {x ∈ coveTan c | c.singPoly x = 0 ∧ x ∈ B} = 0 := fun c =>
    h (coveTan c) c.singPoly isOpen_interior (fun x hx => (interior_subset hx).1)
      (fun x _ => ((c.contDiff_singPoly (N := ω)).contDiffAt).analyticAt)
      fun x hx h0 => cove_tan_neg c hx h0
  have h2 : ∀ c₁ c₂ : M.Contact, μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1]
      {x ∈ coveDbl c₁ c₂ | c₁.singBack x - c₂.singBack x = 0 ∧ x ∈ B} = 0 := fun c₁ c₂ =>
    h (coveDbl c₁ c₂) (fun x => c₁.singBack x - c₂.singBack x) isOpen_interior
      (fun x hx => (interior_subset hx).1) (cove_dbl_analytic c₁ c₂)
      fun x hx h0 => cove_dbl_neg c₁ c₂ hx h0
  refine measure_mono_null (fun x hx => ?_) (measure_union_null (measure_iUnion_null h1)
    (measure_iUnion_null fun c₁ => measure_iUnion_null (h2 c₁)))
  rcases cove_mem hx.1 with ⟨c, hc, h0⟩ | ⟨c₁, c₂, hc, h0⟩
  · exact Or.inl (mem_iUnion.2 ⟨c, hc, h0, hx.2⟩)
  · exact Or.inr (mem_iUnion.2 ⟨c₁, mem_iUnion.2 ⟨c₂, hc, h0, hx.2⟩⟩)

end Cove

alias pastSingular_null_of_thin := Cove.pastSingular_null_of_thin

end Model

end HardBallsBox
