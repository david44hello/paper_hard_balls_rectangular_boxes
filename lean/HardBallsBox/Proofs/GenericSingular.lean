-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.OutgoingSufficient

/-!
# The neutral dimension is generic almost everywhere on the past singular flow-outs

For each type of a simple singularity one explicit function vanishes at all states that have a
singularity of this type in their past, because the time of the singularity is determined by the
state. Near each such state the function is analytic with a nonvanishing derivative on its zero set.
The states whose word has a neutral dimension above the minimum over a small ball are the zeros of an
analytic function. By the non-coincidence of the exceptional locus with the singular flow-out this
function does not vanish on any open part of the hypersurface, hence its zeros there are null.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology Module
open scoped BigOperators ENNReal NNReal ContDiff

namespace Model

namespace Gene

open Outs

/-! ### The equation of the flow-out of the singularities of one type -/

section Chart

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- The equation of the flow-out of the singularities of a given type: for a tangency the squared
distance at the time of the closest approach, for a double contact the difference of the two past
contact times. -/
@[expose] noncomputable def genePhi : OutsKind M → Conf ι ν × Conf ι ν → ℝ
  | .inl c => c.singPoly
  | .inr p => fun x => p.1.singBack x - p.2.singBack x

/-- All states with a singularity of the given type in their past are zeros of the equation, without
any bound on the time since the singularity. -/
theorem genePhi_eq_zero {k : OutsKind M} {x : Conf ι ν × Conf ι ν} {s : ℝ}
    (h : OutsAt k (x.1 - s • x.2, x.2)) : genePhi k x = 0 := by
  rcases k with c | ⟨c₁, c₂⟩
  · obtain ⟨h1, h2, h3⟩ := h
    simp only at h1 h2 h3
    change c.singPoly x = 0
    rw [c.singPoly_eq_zero_iff h3, c.singTime_eq h3 h2]
    exact h1
  · obtain ⟨h1, h2, -, h3, h4⟩ := h
    simp only at h1 h2 h3 h4
    change c₁.singBack x - c₂.singBack x = 0
    rw [(c₁.singBack_props h1 h3).1, (c₂.singBack_props h2 h4).1, sub_self]

/-- Near a state with a singularity of the given type in its past the equation is analytic, and on its
zeros it has the conormal `(α, -σ α)`, where `σ` is the time since the singularity. -/
theorem gene_chart {k : OutsKind M} {x₀ : Conf ι ν × Conf ι ν} {ε : ℝ} (hε : 0 < ε)
    (hk : OutsAt k (x₀.1 - ε • x₀.2, x₀.2)) :
    ∃ (W : Set (Conf ι ν × Conf ι ν)) (σ : Conf ι ν × Conf ι ν → ℝ) (c : M.Contact),
      IsOpen W ∧ x₀ ∈ W ∧ AnalyticOnNhd ℝ (genePhi k) W ∧
      ∀ x ∈ W, genePhi k x = 0 → 0 < σ x ∧ ∃ α ∈ M.velSpace, α ≠ 0 ∧
        (∀ ξ, fderiv ℝ (genePhi k) x ξ = M.massInner α (ξ.1 - σ x • ξ.2)) ∧
        c.e.relVel x.2 ≠ 0 ∧ ‖c.rel (x.1 - σ x • x.2)‖ = 2 * M.radius := by
  have hr := M.radius_pos
  rcases k with c | ⟨c₁, c₂⟩
  · -- a tangency
    obtain ⟨hn, htan, hU⟩ := hk
    simp only at hn htan hU
    have ht : c.singTime x₀ = ε := c.singTime_eq hU htan
    have hcσ := c.continuousAt_singTime (x := x₀) hU
    have e1 : ∀ᶠ x in 𝓝 x₀, 0 < c.singTime x := hcσ.eventually (lt_mem_nhds (by rwa [ht]))
    have e2 : ∀ᶠ x : Conf ι ν × Conf ι ν in 𝓝 x₀, c.e.relVel x.2 ≠ 0 :=
      (c.sing_contDiff_relVel (N := 0)).continuous.continuousAt.eventually_ne hU
    obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 (e1.and e2)
    refine ⟨W, c.singTime, c, hWo, hxW, fun x _ => ?_, ?_⟩
    · exact (c.contDiff_singPoly (N := ω)).contDiffAt.analyticAt
    intro x hx h0
    change c.singPoly x = 0 at h0
    obtain ⟨hpos, hUx⟩ := hW x hx
    have hnx := (c.singPoly_eq_zero_iff hUx).1 h0
    refine ⟨hpos, (2 * ‖c.e.relVel x.2‖ ^ 2 / c.e.redMass) •
        c.e.lift (c.rel (x.1 - c.singTime x • x.2)), ?_, ?_, fun ξ => ?_, hUx, hnx⟩
    · exact M.velSpace.smul_mem _ (normalSpace_le _ (lift_mem _ _))
    · intro h1
      have h2 := (smul_eq_zero.1 h1).resolve_left (by have := redMass_pos c.e; positivity)
      have h3 := relVel_lift c.e (c.rel (x.1 - c.singTime x • x.2))
      rw [h2, map_zero] at h3
      rw [← h3, norm_zero] at hnx
      linarith
    · change fderiv ℝ c.singPoly x ξ = _
      rw [c.fderiv_singPoly hUx h0, sing_mInner_smul_lift]
      have := (redMass_pos c.e).ne'
      field_simp
  · -- a double contact
    obtain ⟨hn₁, hn₂, hli, ho₁, ho₂⟩ := hk
    simp only at hn₁ hn₂ hli ho₁ ho₂
    obtain ⟨ht₁, ha₁, hd₁, hev₁⟩ := c₁.singBack_props (x := x₀) hn₁ ho₁
    obtain ⟨ht₂, ha₂, hd₂, hev₂⟩ := c₂.singBack_props (x := x₀) hn₂ ho₂
    have e1 : ∀ᶠ x in 𝓝 x₀, 0 < c₁.singBack x :=
      ha₁.continuousAt.eventually (lt_mem_nhds (by rwa [ht₁]))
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
    obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1
      ((e1.and e2).and ((hev₁.and hev₂).and
        (ha₁.eventually_analyticAt.and ha₂.eventually_analyticAt)))
    refine ⟨W, c₁.singBack, c₁, hWo, hxW, fun x hx => ?_, ?_⟩
    · obtain ⟨-, -, h1, h2⟩ := hW x hx
      exact h1.sub h2
    intro x hx h0
    change c₁.singBack x - c₂.singBack x = 0 at h0
    obtain ⟨⟨hpos, hlix⟩, ⟨⟨m₁, o₁⟩, ⟨m₂, o₂⟩⟩, a₁, a₂⟩ := hW x hx
    have h12 : c₂.singBack x = c₁.singBack x := (sub_eq_zero.1 h0).symm
    rw [h12] at hlix m₂ o₂
    set s := c₁.singBack x with hs
    have hU₁ : c₁.e.relVel x.2 ≠ 0 := by
      intro h1; rw [h1, inner_zero_right] at o₁; exact lt_irrefl _ o₁
    obtain ⟨-, -, d₁, -⟩ := c₁.singBack_props m₁ o₁
    obtain ⟨-, -, d₂, -⟩ := c₂.singBack_props m₂ o₂
    have hr₁ := redMass_pos c₁.e
    refine ⟨hpos,
      (c₁.e.redMass * inner ℝ (c₁.rel (x.1 - s • x.2)) (c₁.e.relVel x.2))⁻¹ •
          c₁.e.lift (c₁.rel (x.1 - s • x.2)) -
        (c₂.e.redMass * inner ℝ (c₂.rel (x.1 - s • x.2)) (c₂.e.relVel x.2))⁻¹ •
          c₂.e.lift (c₂.rel (x.1 - s • x.2)), ?_, ?_, fun ξ => ?_, hU₁, m₁⟩
    · exact M.velSpace.sub_mem (M.velSpace.smul_mem _ (normalSpace_le _ (lift_mem _ _)))
        (M.velSpace.smul_mem _ (normalSpace_le _ (lift_mem _ _)))
    · intro h1
      have h2 := (LinearIndependent.pair_iff.1 hlix)
        (c₁.e.redMass * inner ℝ (c₁.rel (x.1 - s • x.2)) (c₁.e.relVel x.2))⁻¹
        (-(c₂.e.redMass * inner ℝ (c₂.rel (x.1 - s • x.2)) (c₂.e.relVel x.2))⁻¹)
        (by rw [neg_smul, ← sub_eq_add_neg]; exact h1)
      exact (by positivity : (c₁.e.redMass *
        inner ℝ (c₁.rel (x.1 - s • x.2)) (c₁.e.relVel x.2))⁻¹ ≠ 0) h2.1
    · rw [mInner_sub_left, ← d₁, ← d₂]
      have h3 := (a₁.differentiableAt.hasFDerivAt.sub a₂.differentiableAt.hasFDerivAt).fderiv
      exact DFunLike.congr_fun h3 ξ

end Chart

/-! ### The null set for a fixed word and a fixed type -/

section Null

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν} {n : ℕ}
  (cs : Fin n → M.Contact)

/-- On a set of states that follow a fixed word with neutral dimensions at least `d`, one analytic
function tests whether the neutral dimension is larger than `d`. -/
theorem gene_rank_test {U : Set (Conf ι ν × Conf ι ν)} (hU : ∀ x ∈ U, FollowsWord cs x) {d : ℕ}
    (hd : ∀ x ∈ U, d ≤ neutralDim cs x) :
    ∃ g : Conf ι ν × Conf ι ν → ℝ, AnalyticOnNhd ℝ g U ∧
      ∀ x ∈ U, (g x = 0 ↔ d < neutralDim cs x) := by
  obtain ⟨A, hA, hker⟩ := exists_analytic_neutral (M := M) (fun i => (cs i).e) n
  have hdim : ∀ x ∈ U, finrank ℝ (LinearMap.ker (A (pmap cs x)).toLinearMap) =
      neutralDim cs x := by
    intro x hx
    rw [hker _ (pmap_props cs (hU x hx)).2.1]; rfl
  obtain ⟨g, hg, hg'⟩ := exists_analytic_rank_test (E := Conf ι ν × Conf ι ν) (U := U)
    (A := fun x => A (pmap cs x)) (d := d) (by
      intro x hx
      obtain ⟨h1, h2, -⟩ := pmap_props cs (hU x hx)
      exact AnalyticAt.comp (g := A) (f := pmap cs) (hA _ fun i hi => (h2 i hi).1) h1) (by
      intro x hx
      rw [hdim x hx]
      exact hd x hx)
  exact ⟨g, hg, fun x hx => by rw [hg' x hx, hdim x hx]⟩

/-- The states with a singularity of the given type in their past that follow the word `cs` and have
states arbitrarily near with a smaller neutral dimension. -/
@[expose] def geneBad (k : OutsKind M) : Set (Conf ι ν × Conf ι ν) :=
  {x | (∃ s > (0 : ℝ), OutsAt k (x.1 - s • x.2, x.2)) ∧ FollowsWord cs x ∧
    ∃ᶠ y in 𝓝 x, neutralDim cs y < neutralDim cs x}

theorem gene_bad_null (k : OutsKind M) :
    μH[(finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1] (geneBad cs k) = 0 := by
  refine measure_null_of_locally_null _ fun x₀ hx₀ => ?_
  obtain ⟨⟨s₀, hs₀, hk⟩, hw, -⟩ := hx₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_followsWord cs) x₀ hw
  set U : Set (Conf ι ν × Conf ι ν) := Metric.ball x₀ r with hU
  have hx₀U : x₀ ∈ U := Metric.mem_ball_self hr
  -- the minimum of the neutral dimension over the ball
  obtain ⟨y₀, hy₀, hmin⟩ : ∃ y₀ ∈ U, ∀ y ∈ U, neutralDim cs y₀ ≤ neutralDim cs y := by
    have hne : (neutralDim cs '' U).Nonempty := ⟨_, x₀, hx₀U, rfl⟩
    obtain ⟨y₀, hy₀, h1⟩ := Nat.sInf_mem hne
    exact ⟨y₀, hy₀, fun y hy => h1 ▸ Nat.sInf_le ⟨y, hy, rfl⟩⟩
  obtain ⟨g, hg, hg'⟩ := gene_rank_test cs hball hmin
  obtain ⟨W, σ, c, hWo, hxW, hφ, hchart⟩ := gene_chart hs₀ hk
  have h0 : genePhi k x₀ = 0 := genePhi_eq_zero hk
  have hsurj : Function.Surjective (fderiv ℝ (genePhi k) x₀) := by
    obtain ⟨-, α, -, hα, hfd, -⟩ := hchart x₀ hxW h0
    have h1 : fderiv ℝ (genePhi k) x₀ (α, 0) = M.massInner α α := by
      rw [hfd]; simp only [smul_zero, sub_zero]
    have h2 : M.massInner α α ≠ 0 := (mInner_self_pos (M := M) hα).ne'
    intro a
    refine ⟨(a / M.massInner α α) • (α, 0), ?_⟩
    rw [map_smul, h1, smul_eq_mul, div_mul_cancel₀ _ h2]
  have hne : ∃ᶠ y in 𝓝 x₀, genePhi k y = 0 ∧ g y ≠ 0 := by
    rw [frequently_iff]
    intro O hO
    obtain ⟨x, hxO, hxU, -, hx0, hxmin⟩ := outs_generic cs Metric.isOpen_ball
      (convex_ball x₀ r).isPreconnected hball hx₀U hWo hxW hφ h0 hchart hO
    exact ⟨x, hxO, hx0, fun h1 => absurd ((hg' x hxU).1 h1) (not_lt.2 (hxmin y₀ hy₀))⟩
  obtain ⟨O, hO, hO0⟩ := outs_null_section (f := genePhi k) (g := g) (hφ x₀ hxW).contDiffAt h0
    hsurj (hg x₀ hx₀U).contDiffAt hne (d := (finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1)
    (by rw [finrank_self, Nat.cast_one])
  refine ⟨O ∩ U ∩ geneBad cs k, inter_mem (mem_nhdsWithin_of_mem_nhds
    (inter_mem hO (Metric.ball_mem_nhds x₀ hr))) self_mem_nhdsWithin, measure_mono_null ?_ hO0⟩
  rintro x ⟨⟨hxO, hxU⟩, ⟨s, -, hxk⟩, -, hxfr⟩
  obtain ⟨y, hy, hyU⟩ := (hxfr.and_eventually (Metric.isOpen_ball.mem_nhds hxU)).exists
  exact ⟨hxO, genePhi_eq_zero hxk, (hg' x hxU).2 ((hmin y hyU).trans_lt hy)⟩

end Null

/-! ### The result -/

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- Almost every state on the past singular flow-outs has for each of its words the neutral dimension of
the generic states nearby. -/
theorem pastSingular_generic_ae :
    μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1]
      {x | M.PastSingular x ∧ ∃ (n : ℕ) (cs : Fin n → M.Contact), FollowsWord cs x ∧
        ∃ᶠ y in 𝓝 x, neutralDim cs y < neutralDim cs x} = 0 := by
  have hcount : Countable M.Contact := Brid.countable_contact M
  have hnull : μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1]
      (⋃ j : (Σ n : ℕ, Fin n → M.Contact) × OutsKind M, geneBad j.1.2 j.2) = 0 :=
    measure_iUnion_null fun j => gene_bad_null j.1.2 j.2
  refine measure_mono_null ?_ hnull
  rintro x ⟨⟨s, hs, -, hsing⟩, n, cs, hw, hfr⟩
  obtain ⟨k, hk⟩ := outs_exists_kind hsing
  exact mem_iUnion.2 ⟨(⟨n, cs⟩, k), ⟨s, hs, hk⟩, hw, hfr⟩

end Gene

alias pastSingular_generic_ae := Gene.pastSingular_generic_ae

end Model

end HardBallsBox
