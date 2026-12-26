-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.FinalBase
public import HardBallsBox.Proofs.TwoSidedSlim
public import HardBallsBox.Proofs.OneSided
public import HardBallsBox.Proofs.Settled

/-!
# The main theorem

The induction on the number of balls and on the number of axes with walls. For a system whose smaller
systems are settled and satisfy one-sided exclusion, two-sided slimness holds, so the system is
settled, and then one-sided exclusion holds for it, too. The properties of the unfolded flow descend
to the billiard flow.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

namespace Fmai

/-- The induction step: two-sided slimness, the ergodic properties and one-sided exclusion. -/
theorem fmai_step (hin : InductionTheorems) {ι : Type} [Fintype ι] [LinearOrder ι] {ν : ℕ}
    (M : Model ι ν) (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hH : M.HypothesisH)
    (hs : M.SmallerSettled) (hx : M.SmallerExcluded) :
    M.Settled ∧ M.OneSidedExclusion ∧ M.LiftedSlimness ∧
      ∀ T : ℝ → M.UPhase → M.UPhase, M.IsUBilliardFlow T →
        UCompletelyHyperbolic T ∧ ErgodicFlow M.uliouville T ∧ KFlow M.uliouville T := by
  obtain ⟨hM, -⟩ := nondegenerate_of_hypothesisH hH hN
  obtain ⟨N₀, ε₀, hε₀, hphys⟩ := physicalCollisionBound_of_local hin.collisionBound hM
  obtain ⟨N₁, ε₁, hε₁, hcoll⟩ := collisionBound_of_physical M hM hε₀ hphys
  have hslim : M.LiftedSlimness := twoSidedSlimness_of_smaller hν hN hM hε₁ hcoll
    hin.semialgebraic hs hx fun V S hS => hin.richWords (M.sub V S hS)
  obtain ⟨hset, hflow⟩ := settled_of_slimness hin hν hN hH hs hslim
  obtain ⟨T, hT, -⟩ := hset.flow
  exact ⟨hset, oneSidedExclusion_of_smaller hν hN hM hin.semialgebraic hset.ansatz hε₁ hcoll hT
    (hin.richWords M) hs hx, hslim, hflow⟩

/-- All systems with the hypothesis (H) are settled and satisfy one-sided exclusion. -/
theorem fmai_induction (hin : InductionTheorems) {ν : ℕ} (hν : 2 ≤ ν) :
    ∀ (n k : ℕ) {ι : Type} [Fintype ι] [LinearOrder ι] (M : Model ι ν), Fintype.card ι = n →
      M.box.card = k → 2 ≤ Fintype.card ι → M.HypothesisH →
        M.Settled ∧ M.OneSidedExclusion := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ihk =>
      intro ι _ _ M hn hk hN hH
      have hsmall : ∀ (V : Finset ι) (S : Finset (Fin ν)) (hS : S ⊆ M.box), 2 ≤ V.card →
          (V ≠ Finset.univ ∨ S.Nonempty) →
            (M.sub V S hS).Settled ∧ (M.sub V S hS).OneSidedExclusion := by
        intro V S hS hV hsmall
        have hcard : Fintype.card V = V.card := Fintype.card_coe V
        have hHV : (M.sub V S hS).HypothesisH := hypothesisH_sub hH V S hS hV
        by_cases hVu : V = Finset.univ
        · have hSne : S.Nonempty := hsmall.resolve_left fun h => h hVu
          have hbox : (M.sub V S hS).box.card < k := by
            rw [← hk]
            exact Finset.card_lt_card (Finset.sdiff_ssubset hS hSne)
          have hVn : Fintype.card V = n := by rw [hcard, hVu, Finset.card_univ, hn]
          exact ihk _ hbox (M.sub V S hS) hVn rfl (by omega) hHV
        · have hVn : Fintype.card V < n := by
            rw [hcard, ← hn]
            exact Finset.card_lt_univ_of_notMem
              (Classical.choose_spec (not_forall.1 fun h => hVu (Finset.eq_univ_iff_forall.2 h)))
          exact ihn _ hVn _ (M.sub V S hS) rfl rfl (by omega) hHV
      have h := fmai_step hin M hν hN hH (fun V S hS hV h => (hsmall V S hS hV h).1)
        fun V S hS hV h => (hsmall V S hS hV h).2
      exact ⟨h.1, h.2.1⟩

/-- **Theorem 4.4 and Theorem 7.5** for all systems with the hypothesis (H): two-sided slimness, one-sided
exclusion, and the ergodic properties of the unfolded flow. -/
theorem settled_and_slim (hin : InductionTheorems) {ι : Type} [Fintype ι] [LinearOrder ι] {ν : ℕ}
    (M : Model ι ν) (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hH : M.HypothesisH) :
    M.Settled ∧ M.OneSidedExclusion ∧ M.LiftedSlimness ∧
      ∀ T : ℝ → M.UPhase → M.UPhase, M.IsUBilliardFlow T →
        UCompletelyHyperbolic T ∧ ErgodicFlow M.uliouville T ∧ KFlow M.uliouville T :=
  fmai_step hin M hν hN hH
    (fun V S hS hV _ => (fmai_induction hin hν _ _ (M.sub V S hS) rfl rfl
      (by rw [Fintype.card_coe]; exact hV) (hypothesisH_sub hH V S hS hV)).1)
    fun V S hS hV _ => (fmai_induction hin hν _ _ (M.sub V S hS) rfl rfl
      (by rw [Fintype.card_coe]; exact hV) (hypothesisH_sub hH V S hS hV)).2

/-- **Theorem 7.5** for all systems with the hypothesis (H): the unfolded flow is completely hyperbolic,
ergodic, a `K`-flow and Bernoulli. -/
theorem unfolded_properties (hin : PublishedTheorems) {ι : Type} [Fintype ι] [LinearOrder ι]
    {ν : ℕ} (M : Model ι ν) (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hH : M.HypothesisH)
    {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) :
    UCompletelyHyperbolic T ∧ ErgodicFlow M.uliouville T ∧ KFlow M.uliouville T ∧
      BernoulliFlow M.uliouville T := by
  obtain ⟨hhyp, herg, hK⟩ :=
    (settled_and_slim hin.toInductionTheorems M hν hN hH).2.2.2 T hT
  exact ⟨hhyp, herg, hK, hin.bernoulli M (unfoldedBilliard_of_hypothesisH hin.collisionBound hν hN hH)
    T hT hhyp herg hK⟩

/-- **Theorem 1.2**: under the hypothesis (H) the billiard flow exists, and it is completely hyperbolic,
ergodic, a `K`-flow and Bernoulli. The published theorems that are used are the hypothesis `hin`. -/
theorem hard_balls (hin : PublishedTheorems) {ι : Type} [Fintype ι] [LinearOrder ι] {ν : ℕ}
    (M : Model ι ν) (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hH : M.HypothesisH) :
    (∃ S : ℝ → M.Phase → M.Phase, M.IsBilliardFlow S) ∧
      ∀ S : ℝ → M.Phase → M.Phase, M.IsBilliardFlow S →
        M.CompletelyHyperbolic S ∧ ErgodicFlow M.liouville S ∧ KFlow M.liouville S ∧
          BernoulliFlow M.liouville S := by
  obtain ⟨hset, -⟩ := settled_and_slim hin.toInductionTheorems M hν hN hH
  obtain ⟨-, hne⟩ := nondegenerate_of_hypothesisH hH hN
  obtain ⟨T, hT, -⟩ := hset.flow
  obtain ⟨hhyp, herg, hK, hB⟩ := unfolded_properties hin M hν hN hH hT
  refine ⟨exists_billiardFlow hν hN hne hT, fun S hS => ?_⟩
  obtain ⟨π, hπm, hπ, hmp, -⟩ := M.exists_phase_folding (by omega) hN hne
  have hsemi : ∀ t, ∀ᵐ x ∂M.uliouville, π (T t x) = S t (π x) :=
    folding_semiconj M (by omega) hN hne hT hS hπm hπ
  have hdesc := kflow_bernoulli_descend hν hN hne hin.ornstein hin.kFactor hT hS
  exact ⟨hyperbolic_descend hν hN hne hT hS hhyp, ErgodicFlow.factor hmp hsemi herg,
    hdesc.1 hK, hdesc.2 hB⟩

end Fmai

alias settled_and_slim := Fmai.settled_and_slim
alias unfolded_properties := Fmai.unfolded_properties
alias hard_balls := Fmai.hard_balls

end Model

end HardBallsBox
