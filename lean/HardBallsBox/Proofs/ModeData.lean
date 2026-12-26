-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.ModeBase
public import HardBallsBox.Proofs.ModeLeaves
public import HardBallsBox.Proofs.TailClosureThin
public import HardBallsBox.Proofs.GenericWindows
public import HardBallsBox.Proofs.AvoidingNull
public import HardBallsBox.Proofs.PhaseNull

/-!
# The data of one side of time for a finest type of tails

Near a state with windows in all smaller systems the closed set of the tails of the type is thin, the
flat spaces depend in a closed way on the state, because the internal velocities do not vanish, and
the products of the leaves of the smaller systems are leaves that avoid the set.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

section Single

variable {κ : Type*} [Fintype κ] [LinearOrder κ] {ν : ℕ} {N : Model κ ν}

/-- The span of the velocity and the common translations depends in a closed way on the velocity, where
the internal velocity is not zero. -/
theorem ldmd_flat_closed [Nonempty κ] {V u : ℕ → Conf κ ν} {V₀ u₀ : Conf κ ν}
    (h0 : N.internalFun V₀ ≠ 0) (hV : Tendsto V atTop (𝓝 V₀)) (hu : Tendsto u atTop (𝓝 u₀))
    (h : ∀ n, u n ∈ N.flatSpace (V n)) : u₀ ∈ N.flatSpace V₀ := by
  have hc := Bneu.bneu_internal_continuous N
  have ha : Tendsto (fun n => N.internalFun (u n)) atTop (𝓝 (N.internalFun u₀)) :=
    (hc.tendsto _).comp hu
  have hb : Tendsto (fun n => N.internalFun (V n)) atTop (𝓝 (N.internalFun V₀)) :=
    (hc.tendsto _).comp hV
  have hpos : N.massInner (N.internalFun V₀) (N.internalFun V₀) ≠ 0 := (mInner_self_pos h0).ne'
  have hq : Tendsto (fun n => (N.massInner (N.internalFun (u n)) (N.internalFun (V n)) /
      N.massInner (N.internalFun (V n)) (N.internalFun (V n))) • N.internalFun (V n)) atTop
      (𝓝 ((N.massInner (N.internalFun u₀) (N.internalFun V₀) /
        N.massInner (N.internalFun V₀) (N.internalFun V₀)) • N.internalFun V₀)) :=
    ((stab_tendsto_mInner ha hb).div (stab_tendsto_mInner hb hb) hpos).smul hb
  have hne : ∀ᶠ n in atTop, N.internalFun (V n) ≠ 0 := hb.eventually_ne h0
  have heq : ∀ᶠ n in atTop, N.internalFun (u n) =
      (N.massInner (N.internalFun (u n)) (N.internalFun (V n)) /
        N.massInner (N.internalFun (V n)) (N.internalFun (V n))) • N.internalFun (V n) := by
    filter_upwards [hne] with n hn
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (Wnge.wnge_mem_flatSpace.1 (h n))
    rw [← hc, mInner_smul_left, mul_div_assoc, div_self (mInner_self_pos hn).ne', mul_one]
  have hlim := tendsto_nhds_unique (ha.congr' heq) hq
  rw [Wnge.wnge_mem_flatSpace, hlim]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

end Single

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

theorem ldmd_isClosed (P : Set M.Symbol) : IsClosed (M.tailClosure P) := by
  have h : M.tailClosure P = ⋂ j : ℕ, closure {y : Conf ι ν × Conf ι ν | M.UStrict y.1 ∧
      ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows y.1 y.2 s l ∧ (j : ℝ) ≤ totalTime s l ∧
        ∀ a ∈ l, a.1.e ∈ P} := by
    ext x; simp [tailClosure]
  rw [h]
  exact isClosed_iInter fun j => isClosed_closure

/-- The internal velocities of all parts are not zero near a state with windows. -/
theorem ldmd_velocities (hν : 1 ≤ ν) {m : TailMode M} {x₀ : Conf ι ν × Conf ι ν} (hw : m.HasWindows x₀) :
    ∀ᶠ x : Conf ι ν × Conf ι ν in 𝓝 x₀,
      (∀ V ∈ m.parts, 2 ≤ V.card → V ∉ m.anti → (m.small V).internalFun (m.proj V x.2) ≠ 0) ∧
        ∀ V ∈ m.anti, ∀ (hV : V.Nonempty) (b : ℤˣ),
          (m.torus V).internalFun (m.half V hV b x.2) ≠ 0 := by
  have key : ∀ {κ : Type _} [Fintype κ] [LinearOrder κ] [Nonempty κ] (N : Model κ ν)
      (π : Conf ι ν →ₗ[ℝ] Conf κ ν), 2 ≤ Fintype.card κ → N.HasWindow (π x₀.1, π x₀.2) →
        ∀ᶠ x : Conf ι ν × Conf ι ν in 𝓝 x₀, N.internalFun (π x.2) ≠ 0 := by
    intro κ _ _ _ N π hκ h
    have h1 : N.internalFun (π x₀.2) ≠ 0 := by
      intro h0
      have h2 := Avog.speed_pos_of_window hν hκ h
      unfold speed massNorm at h2
      simp only at h2
      rw [h0, mInner_zero_left, Real.sqrt_zero] at h2
      exact lt_irrefl _ h2
    have h2 : Continuous fun x : Conf ι ν × Conf ι ν => N.internalFun (π x.2) :=
      (Bneu.bneu_internal_continuous N).comp
        ((LinearMap.continuous_of_finiteDimensional π).comp continuous_snd)
    exact h2.continuousAt.eventually_ne h1
  refine Eventually.and ?_ ?_
  · refine (m.parts.eventually_all).2 fun V hV => ?_
    have : Nonempty V := (m.nonempty V hV).to_subtype
    by_cases h : 2 ≤ V.card ∧ V ∉ m.anti
    · exact (key (m.small V) (m.proj V) (by rw [Fintype.card_coe]; exact h.1) (hw.1 V hV h.1 h.2)).mono fun x hx _ _ => hx
    · exact Eventually.of_forall fun x h1 h2 => absurd ⟨h1, h2⟩ h
  · refine (m.anti.eventually_all).2 fun V hV => ?_
    have hne : V.Nonempty := m.nonempty V (m.anti_sub hV)
    have : Nonempty V := hne.to_subtype
    exact (eventually_all.2 fun b : ℤˣ => key (m.torus V) (m.half V hne b)
      (by rw [Fintype.card_coe, (m.anti_pair V hV).1]) (hw.2 V hV hne b)).mono
      fun x hx _ b => hx b

/-- The data of one side of time for a finest type, near a state with windows. -/
theorem leafData_of_mode (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate) {N₀ : ℕ}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀) (hin : SemialgebraicGraphs)
    (hs : M.SmallerSettled) {m : TailMode M} (hm : m.Proper) {x₀ : Conf ι ν × Conf ι ν}
    (hx : M.UStrict x₀.1) (hw : m.HasWindows x₀) :
    ∃ ρ c C₀ : ℝ, M.LeafData (M.tailClosure m.symbols) (fun x => m.flat x.2) x₀ ρ c C₀ := by
  obtain ⟨c, hc, C₀, H, hH, ρ₀, hρ₀, hleaves⟩ := mode_leaves hν hin hs hm hx hw
  obtain ⟨ρ₁, hρ₁, hthin⟩ := tailClosure_thin hν hN hM hε₀ hcoll hin hs hm hx hw
  obtain ⟨ρ₂, hρ₂, hvel⟩ := Metric.eventually_nhds_iff.1 (ldmd_velocities (by omega) hw)
  obtain ⟨ρ₃, hρ₃, hstr⟩ := Metric.isOpen_iff.1
    ((Brid.isOpen_uStrict M).preimage (continuous_fst (X := Conf ι ν) (Y := Conf ι ν))) x₀ hx
  refine ⟨min ρ₁ (min ρ₂ ρ₃), c, C₀, ?_⟩
  refine
    { pos := lt_min hρ₁ (lt_min hρ₂ hρ₃)
      slope_pos := hc
      strict := fun x hx => hstr (Metric.ball_subset_ball
        ((min_le_right _ _).trans (min_le_right _ _)) hx)
      isOpen_diff := Metric.isOpen_ball.sdiff (ldmd_isClosed _)
      thin := fun K hK => by
        refine measure_mono_null ?_ (hthin K hK)
        rintro x ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, Metric.ball_subset_ball (min_le_left _ _) h2⟩, h3⟩
      flat_closed := ?_
      leaves := ⟨H, hH, ρ₀, hρ₀, fun ρ' hρ' K hK => hleaves ρ' hρ' K hK⟩ }
  intro x hx y w w₀ hy hwn hwl
  obtain ⟨hv₁, hv₂⟩ := hvel (Metric.ball_subset_ball
    ((min_le_right _ _).trans (min_le_left _ _)) hx)
  have hy2 : Tendsto (fun n => (y n).2) atTop (𝓝 x.2) := (continuous_snd.tendsto _).comp hy
  have hmem : ∀ n, w n ∈ m.flat (y n).2 := hwn
  change w₀ ∈ m.flat x.2
  unfold TailMode.flat at hmem ⊢
  simp only [Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap] at hmem ⊢
  refine ⟨fun V hV h2 => ?_, fun V hV hne b => ?_⟩
  · have : Nonempty V := (m.nonempty V hV).to_subtype
    exact ldmd_flat_closed (hv₁ V hV h2.1 h2.2)
      (((LinearMap.continuous_of_finiteDimensional (m.proj V)).tendsto _).comp hy2)
      (((LinearMap.continuous_of_finiteDimensional (m.proj V)).tendsto _).comp hwl)
      fun n => (hmem n).1 V hV h2
  · have : Nonempty V := hne.to_subtype
    exact ldmd_flat_closed (hv₂ V hV hne b)
      (((LinearMap.continuous_of_finiteDimensional (m.half V hne b)).tendsto _).comp hy2)
      (((LinearMap.continuous_of_finiteDimensional (m.half V hne b)).tendsto _).comp hwl)
      fun n => (hmem n).2 V hV hne b

end Model

end HardBallsBox
