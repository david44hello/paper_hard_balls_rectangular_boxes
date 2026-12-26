-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.TailBase
public import HardBallsBox.Proofs.FlowMeasure
public import HardBallsBox.Proofs.PhaseFolding
public import HardBallsBox.Proofs.FoldFactor
public import HardBallsBox.Proofs.SimpleCrossings
public import HardBallsBox.Proofs.Liouville

/-!
# Descent of ergodic properties from the unfolded to the physical flow

Invariant sets are pulled back by a factor map, so ergodicity descends. The phase spaces are
products of quotients of finite dimensional spaces by closed subgroups with finite dimensional
spaces, hence Polish. By the uniqueness of regular trajectories the unfolded flow is a one-parameter
group of maps up to null sets; the folding map carries this property and the invariance of the
measure to the physical flow, and the theorems on factors of `K`-flows and of Bernoulli
automorphisms apply.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal Uniformity

/-- Ergodicity descends to factors. -/
theorem ErgodicFlow.factor {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {κ : Measure Y} {T : ℝ → X → X} {S : ℝ → Y → Y} {π : X → Y}
    (hπ : MeasurePreserving π μ κ)
    (h : ∀ t, ∀ᵐ x ∂μ, π (T t x) = S t (π x)) (hT : ErgodicFlow μ T) : ErgodicFlow κ S := by
  intro E hE hinv
  have h1 : ∀ t, T t ⁻¹' (π ⁻¹' E) =ᵐ[μ] π ⁻¹' E := by
    intro t
    refine EventuallyEqSet.trans (eventuallyEqSet_iff.2 ?_)
      (hπ.quasiMeasurePreserving.preimage_ae_eq (hinv t))
    filter_upwards [h t] with x hx
    rw [mem_preimage, mem_preimage, mem_preimage, mem_preimage, hx]
  rcases hT _ (hπ.measurable hE) h1 with h2 | h2
  · left
    rwa [hπ.measure_preimage hE.nullMeasurableSet] at h2
  · right
    rwa [← preimage_compl, hπ.measure_preimage hE.compl.nullMeasurableSet] at h2

namespace Model

namespace Desc

/-- The quotient of a finite dimensional space by a closed subgroup is a Polish space. -/
theorem polishSpace_quotient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (K : AddSubgroup E) (hK : IsClosed (K : Set E)) :
    PolishSpace (E ⧸ K) := by
  have := FiniteDimensional.proper ℝ E
  have := hK
  let := IsTopologicalAddGroup.rightUniformSpace (E ⧸ K)
  have : IsUniformAddGroup (E ⧸ K) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (E ⧸ K) :=
    IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace _
  have : (𝓤 (E ⧸ K)).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  infer_instance

section Flow

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- The unfolded flow is a one-parameter group of maps, up to null sets. -/
theorem uflow_add {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) {t : ℝ}
    (ht : MeasurePreserving (T t) M.uliouville M.uliouville) (s : ℝ) :
    ∀ᵐ x ∂M.uliouville, T (s + t) x = T s (T t x) := by
  filter_upwards [hT.trajectory, ht.quasiMeasurePreserving.ae hT.trajectory] with x hx hy
  obtain ⟨-, q, v, hq, hqv⟩ := hx
  obtain ⟨hy0, q', v', hq', hqv'⟩ := hy
  have h1 : M.uproj (q t) = M.uproj (q' 0) := by rw [(hqv t).1, (hqv' 0).1, hy0]
  have h2 : v t = v' 0 := by rw [(hqv t).2, (hqv' 0).2, hy0]
  have hh : -q t + q' 0 ∈ M.utranslations := QuotientAddGroup.eq.1 h1
  obtain ⟨h3, h4⟩ := Semi.uregular_unique
    (Semi.uregular_add_translation (Semi.uregular_shift_time hq t) hh) hq'
    (by simp only [zero_add, add_neg_cancel_left]) (by simpa only [zero_add] using h2) s
  refine Prod.ext ?_ (Subtype.ext ?_)
  · rw [← (hqv (s + t)).1, ← (hqv' s).1]
    refine QuotientAddGroup.eq.2 ?_
    have h5 : -q (s + t) + q' s = -q t + q' 0 := by rw [← h3]; abel
    rw [h5]
    exact hh
  · rw [← (hqv (s + t)).2, ← (hqv' s).2, ← h4]

end Flow

section Descent

variable {ι : Type} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- The phase spaces are standard Borel spaces. -/
theorem standardBorel_phase : StandardBorelSpace M.Phase ∧ StandardBorelSpace M.UPhase := by
  have h1 : PolishSpace M.Reduced := polishSpace_quotient _ M.isClosed_translations
  have h2 : PolishSpace M.UReduced := polishSpace_quotient _ cross_isClosed_utranslations
  have h3 : PolishSpace M.velSpace := inferInstance
  exact ⟨inferInstance, inferInstance⟩

/-- The `K`-property and the Bernoulli property descend from the unfolded to the physical flow. -/
theorem kflow_bernoulli_descend (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    (hne : (interior M.confSpace).Nonempty) (hO : OrnsteinFactorTheorem) (hK : KFactorTheorem)
    {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) {S : ℝ → M.Phase → M.Phase}
    (hS : M.IsBilliardFlow S) :
    (KFlow M.uliouville T → KFlow M.liouville S) ∧
      (BernoulliFlow M.uliouville T → BernoulliFlow M.liouville S) := by
  obtain ⟨π, hπm, hπ', hmp, -⟩ := M.exists_phase_folding (by omega) hN hne
  have hsemi : ∀ t, ∀ᵐ x ∂M.uliouville, π (T t x) = S t (π x) :=
    folding_semiconj M (by omega) hN hne hT hS hπm hπ'
  have hTmp : ∀ t, MeasurePreserving (T t) M.uliouville M.uliouville :=
    flow_measurePreserving (by omega) hN hT
  have hTadd : ∀ s t, ∀ᵐ x ∂M.uliouville, T (s + t) x = T s (T t x) :=
    fun s t => uflow_add hT (hTmp t) s
  obtain ⟨hsb, husb⟩ := standardBorel_phase (M := M)
  have hprob : IsProbabilityMeasure M.liouville := isProbabilityMeasure_liouville M hν hN hne
  have huprob : IsProbabilityMeasure M.uliouville := by
    refine ⟨?_⟩
    rw [← preimage_univ (f := π), hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet]
    exact measure_univ
  have hSm : ∀ t, Measurable (S t) := fun t => hS.measurable.comp measurable_prodMk_left
  have hSmp : ∀ t, MeasurePreserving (S t) M.liouville M.liouville := by
    refine fun t => ⟨hSm t, ?_⟩
    have h1 : M.uliouville.map (π ∘ T t) = M.uliouville.map (S t ∘ π) :=
      Measure.map_congr (hsemi t)
    rw [← Measure.map_map hπm (hTmp t).measurable, ← Measure.map_map (hSm t) hπm, (hTmp t).map_eq,
      hmp.map_eq] at h1
    exact h1.symm
  have hSadd : ∀ s t, ∀ᵐ y ∂M.liouville, S (s + t) y = S s (S t y) := by
    intro s t
    have h0 : MeasurableSet {y | S (s + t) y = S s (S t y)} :=
      measurableSet_eq_fun (hSm (s + t)) ((hSm s).comp (hSm t))
    rw [← hmp.map_eq, ae_map_iff hπm.aemeasurable h0]
    filter_upwards [hTadd s t, hsemi (s + t), hsemi t,
      (hTmp t).quasiMeasurePreserving.ae (hsemi s)] with x h1 h2 h3 h4
    rw [← h2, h1, h4, h3]
  have hS0 : ∀ᵐ y ∂M.liouville, S 0 y = y := by
    filter_upwards [hS.trajectory] with y hy using hy.1
  refine ⟨hK M.UPhase M.Phase M.uliouville M.liouville T S π hTmp hSmp hT.measurable hS.measurable
    hTadd hSadd hmp hsemi, fun hB t ht => ?_⟩
  refine hO M.UPhase M.Phase M.uliouville M.liouville (T t) (S t) (S (-t)) π (hTmp t) (hSmp t)
    (hSm (-t)) ?_ ?_ hmp (hsemi t) (hB t ht)
  · filter_upwards [hSadd (-t) t, hS0] with y h1 h2
    rw [← h1, neg_add_cancel, h2]
  · filter_upwards [hSadd t (-t), hS0] with y h1 h2
    rw [← h1, add_neg_cancel, h2]

end Descent

end Desc

alias standardBorel_phase := Desc.standardBorel_phase
alias kflow_bernoulli_descend := Desc.kflow_bernoulli_descend


end Model

end HardBallsBox
