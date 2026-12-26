-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.ReductionBase
public import HardBallsBox.Proofs.OutgoingSufficient
public import HardBallsBox.Proofs.SingularNull
public import HardBallsBox.Proofs.MultipleSingularities
public import HardBallsBox.Proofs.EarlyExit
public import HardBallsBox.Proofs.CutVolume

/-!
# The Ansatz on the past singular flow-outs

A state on a past singular flow-out, with an arbitrary total momentum, is a differentiable function of
a simple outgoing singular state of energy `1/2` in `𝒵`, of the time since the singularity, of the
speed and of the common drift. The change of the speed and the common drift change neither the
contacts nor the neutral spaces of the words, so the state has a sufficient window later on when the
outgoing singular state is sufficient. By the Ansatz the other outgoing singular states form a null
set in the dimension `dim Conf + dim 𝒵 - 3`. The parameters raise the dimension to `2 dim Conf - 1`, and
differentiable maps preserve null sets.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

namespace Pans

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### The change of the time scale, the common drift and the first flight -/

theorem pans_regularAt_shift {q v : ℝ → Conf ι ν} {σ t : ℝ} (h : M.RegularAt q v (t + σ)) :
    M.RegularAt (fun u => q (u + σ)) (fun u => v (u + σ)) t := by
  obtain ⟨vm, ε, hε, h1, h2, h3⟩ := h
  refine ⟨vm, ε, hε, fun u hu => ?_, fun u hu => ?_, h3⟩
  · obtain ⟨h4, h5⟩ := h1 (u + σ) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ⟨h4, h5.trans (by rw [add_sub_add_right_eq_sub])⟩
  · obtain ⟨h4, h5⟩ := h2 (u + σ) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ⟨h4, h5.trans (by rw [add_sub_add_right_eq_sub])⟩

/-- Seen from the time `σ` on, with the speed multiplied by `β` and with a common drift `κ`, the orbit is
regular. -/
theorem pans_regularAt_move {q v : ℝ → Conf ι ν} {β σ t : ℝ} {κ : Conf ι ν} (hβ : 0 < β)
    (hκ : Final.NoncNull M κ) (h : M.RegularAt q v (β * (t + σ))) :
    M.RegularAt (fun u => q (β * (u + σ)) + (u + σ) • κ) (fun u => β • v (β * (u + σ)) + κ) t := by
  have h1 := Exit.exit_drift (h := 0) (D := κ) (fun e => map_zero _) hκ
    (Msin.msin_regularAt_scale hβ h)
  simp only [zero_add] at h1
  exact pans_regularAt_shift h1

/-- A forward orbit follows the straight line from its initial state as long as this line touches
nothing. -/
theorem pans_first_flight {q v : ℝ → Conf ι ν} {p U : Conf ι ν} (h : M.IsForwardOrbit q v (p, U))
    {T : ℝ} (hfree : ∀ u ∈ Ioc 0 T, M.UStrict (p + u • U)) :
    ∀ u ∈ Ioc 0 T, q u = p + u • U ∧ v u = U := by
  obtain ⟨h0, ⟨ε, hε, hfl⟩, hreg⟩ := h
  have hq0 : q 0 = p := congrArg Prod.fst h0
  have hv0 : v 0 = U := congrArg Prod.snd h0
  rw [hq0, hv0] at hfl
  intro u hu
  rcases lt_or_ge u ε with h1 | h1
  · exact (hfl u ⟨hu.1.le, h1⟩).symm
  set δ := ε / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδu : δ < u := by linarith
  obtain ⟨h2, h3⟩ := hfl δ ⟨hδ0.le, by linarith⟩
  have horb : M.OrbitOf (Icc 0 (u - δ)) (fun w => q (w + δ)) (fun w => v (w + δ))
      (p + δ • U, U) := by
    refine ⟨(regularOn_iff _ _ _).2 fun w hw => pans_regularAt_shift
      ((regularOn_iff _ _ _).1 hreg (w + δ) (add_pos_of_nonneg_of_pos hw.1 hδ0)), ?_⟩
    simp only [zero_add, h2, h3]
  obtain ⟨h4, h5⟩ := Exit.exit_free horb le_rfl (fun w hw => by
    have h6 : p + δ • U + w • U = p + (w + δ) • U := by module
    change M.UStrict (p + δ • U + w • U)
    rw [h6]
    exact hfree _ ⟨by linarith [hw.1], by linarith [hw.2, hu.2]⟩) (u - δ) ⟨by linarith, le_rfl⟩
  simp only [sub_add_cancel] at h4 h5
  exact ⟨h4.trans (by module), h5⟩

/-! ### A sufficient word that starts late -/

/-- The velocity space is not a line. -/
theorem pans_velSpace_ne_span (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (U : Conf ι ν) :
    M.velSpace ≠ Submodule.span ℝ {U} := by
  intro h
  obtain ⟨i, j, hij⟩ : ∃ i j : ι, i ≠ j := by
    have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 hN
    exact exists_pair_ne ι
  let e : M.Symbol := ⟨i, j, 1, hij, fun _ _ => rfl⟩
  have hmem : ∀ z, e.lift z ∈ Submodule.span ℝ {U} := fun z => by
    rw [← h]; exact normalSpace_le e (lift_mem e z)
  have hinj : Function.Injective (e.lift.codRestrict (Submodule.span ℝ {U}) hmem) := by
    intro z z' hz
    have h1 : e.lift z = e.lift z' := congrArg Subtype.val hz
    rw [← relVel_lift e z, h1, relVel_lift]
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  have h2 : Module.finrank ℝ (Submodule.span ℝ {U}) ≤ 1 :=
    (finrank_span_le_card ({U} : Set (Conf ι ν))).trans (by simp)
  rw [finrank_euclideanSpace_fin] at h1
  omega

/-- A word whose neutral space is a line contains a hit. When it starts in the first flight, before the
time `T` up to which this flight touches nothing, then it can start at a later time. -/
theorem pans_late_start (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) {p U : Conf ι ν} {T a s : ℝ}
    {l : List (M.Contact × ℝ)} (hfree : ∀ u ∈ Ioc 0 T, M.UStrict (p + u • U)) (ha : 0 < a)
    (haT : a ≤ T) (hF : Follows (p + a • U) U s l)
    (hw : Word.neutral (wordOf (p + a • U) U s l) U = Submodule.span ℝ {U}) :
    ∃ a' > T, (∀ u ∈ Ioc 0 a', M.UStrict (p + u • U)) ∧ ∃ s', Follows (p + a' • U) U s' l ∧
      Word.neutral (wordOf (p + a' • U) U s' l) U = Submodule.span ℝ {U} := by
  cases l with
  | nil => exact absurd hw (pans_velSpace_ne_span hν hN U)
  | cons c l =>
    obtain ⟨hs, h1, h2, h3, h4⟩ := id hF
    have hT : T < a + s := by
      by_contra hcon
      have h5 := hfree (a + s) ⟨by linarith, not_lt.1 hcon⟩
      have h6 : p + (a + s) • U = p + a • U + s • U := by module
      rw [h6] at h5
      exact stab_not_strict h2 h5
    set a' := (T + (a + s)) / 2 with ha'
    set δ := a' - a with hδ
    have hTa' : T < a' := by linarith
    have hs' : 0 < s - δ := by linarith
    have hpos : p + a' • U = p + a • U + δ • U := by rw [hδ]; module
    have key : ∀ x : ℝ, p + a' • U + x • U = p + a • U + (δ + x) • U := fun x => by
      rw [hpos]; module
    have hend : p + a' • U + (s - δ) • U = p + a • U + s • U := by
      rw [key, add_sub_cancel]
    refine ⟨a', hTa', fun u hu => ?_, s - δ, ⟨hs', fun u hu => ?_, ?_, ?_, ?_⟩, ?_⟩
    · rcases le_or_gt u a with h5 | h5
      · exact hfree u ⟨hu.1, h5.trans haT⟩
      · have h6 : p + u • U = p + a • U + (u - a) • U := by module
        rw [h6]
        exact h1 _ ⟨sub_pos.2 h5, by linarith [hu.2]⟩
    · rw [key]
      exact h1 _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · rw [hend]; exact h2
    · rw [hend]; exact h3
    · rw [hend]; exact h4
    · rw [hpos, ← Outs.outs_wordOf_prolong, add_sub_cancel]
      exact hw

/-! ### The window of a state on the flow-out -/

/-- A vector without a component in the velocity space has no relative projections. -/
theorem pans_noncNull [Nonempty ι] {κ : Conf ι ν} (hκ : Cutn.cutnInt M κ = 0) :
    Final.NoncNull M κ := fun e => by
  rw [← Cutn.cutn_sameRel κ e, hκ, map_zero]

/-- When a simple outgoing singular state is sufficient, then the states on its flow-out, with any speed
and any common drift, have a sufficient window later on. -/
theorem pans_windowLater [Nonempty ι] (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) {p U κ : Conf ι ν}
    {β σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) (hκ : Cutn.cutnInt M κ = 0)
    (hfree : ∀ u ∈ Ioc 0 (β * σ), M.UStrict (p + u • U)) (h : M.ForwardSufficient (p, U)) :
    M.WindowLater (p + σ • (β • U + κ), β • U + κ) := by
  have hκ0 := pans_noncNull hκ
  obtain ⟨q, v, horb, a, b, ha, -, hfa, s, l, hF, -, hw⟩ := h
  have hreg := horb.2.2
  -- a sufficient word that starts after the time of the state
  obtain ⟨a₁, ha₁, hstrict, s₁, l₁, hF₁, hw₁⟩ : ∃ a₁ > β * σ, M.UStrict (q a₁) ∧
      ∃ (s₁ : ℝ) (l₁ : List (M.Contact × ℝ)), Follows (q a₁) (v a₁) s₁ l₁ ∧
        Word.neutral (wordOf (q a₁) (v a₁) s₁ l₁) (v a₁) = Submodule.span ℝ {v a₁} := by
    rcases lt_or_ge (β * σ) a with h1 | h1
    · exact ⟨a, h1, (ustrict_iff _).2 ⟨(hreg a ha).1, hfa⟩, s, l, hF, hw⟩
    · obtain ⟨h2, h3⟩ := pans_first_flight horb hfree a ⟨ha, h1⟩
      rw [h2, h3] at hF hw
      obtain ⟨a₁, ha₁, hfree₁, s₁, hF₁, hw₁⟩ := pans_late_start hν hN hfree ha h1 hF hw
      have ha₁0 : 0 < a₁ := (ha.trans_le h1).trans ha₁
      obtain ⟨h4, h5⟩ := pans_first_flight horb hfree₁ a₁ ⟨ha₁0, le_rfl⟩
      refine ⟨a₁, ha₁, ?_, s₁, l, ?_, ?_⟩
      · rw [h4]; exact hfree₁ a₁ ⟨ha₁0, le_rfl⟩
      · rw [h4, h5]; exact hF₁
      · rw [h4, h5]; exact hw₁
  have hv₁ : v a₁ ∈ M.velSpace :=
    Word.neutral_le _ _ (by rw [hw₁]; exact Submodule.mem_span_singleton_self _)
  have hb : β * (a₁ / β - σ + σ) = a₁ := by rw [sub_add_cancel, mul_div_cancel₀ _ hβ.ne']
  obtain ⟨h0, h0'⟩ := pans_first_flight horb hfree (β * σ) ⟨mul_pos hβ hσ, le_rfl⟩
  refine ⟨fun u => q (β * (u + σ)) + (u + σ) • κ, fun u => β • v (β * (u + σ)) + κ,
    ⟨(regularOn_iff _ _ _).2 fun u hu => pans_regularAt_move hβ hκ0
      ((regularOn_iff _ _ _).1 hreg _ (mul_pos hβ (add_pos_of_nonneg_of_pos hu hσ))), ?_⟩,
    a₁ / β - σ, sub_pos.2 ((lt_div_iff₀' hβ).2 ha₁), ?_, ?_⟩
  · simp only [zero_add, h0, h0']
    refine Prod.ext ?_ rfl
    change p + (β * σ) • U + σ • κ = p + σ • (β • U + κ)
    module
  · refine ((ustrict_iff _).1 ?_).2
    simp only [hb]
    exact (Final.nonc_ustrict_add _ (Final.noncNull_smul _ hκ0)).2 hstrict
  · simp only [hb]
    obtain ⟨h1, h2⟩ := Final.nonc_follows hβ l₁ (q a₁) (v a₁) s₁ κ ((a₁ / β - σ + σ) • κ) hκ0
      (Final.noncNull_smul _ hκ0) hF₁
    refine ⟨s₁ / β, Final.noncScale β l₁, h1, ?_⟩
    have h3 : M.internalFun (β • v a₁ + κ) = β • v a₁ := by
      rw [← Cutn.cutnInt_apply, map_add, map_smul, hκ, add_zero, Cutn.cutnInt_of_mem hv₁]
    change Word.neutral (wordOf (q a₁ + (a₁ / β - σ + σ) • κ) (β • v a₁ + κ) (s₁ / β)
      (Final.noncScale β l₁)) (β • v a₁ + κ) = Submodule.span ℝ {M.internalFun (β • v a₁ + κ)}
    rw [h2, Final.nonc_neutral hβ.ne' hκ0, hw₁, h3,
      Submodule.span_singleton_smul_eq (IsUnit.mk0 β hβ.ne')]

/-! ### The outgoing singular state under a state of the flow-out -/

/-- A change of the speed and a common drift keep a simple singularity. -/
theorem pans_simple_move {q V k : Conf ι ν} {μ : ℝ} (hμ : 0 < μ) (hk : Final.NoncNull M k)
    (h : M.SimpleSingular q V) : M.SimpleSingular q (μ • V + k) := by
  rcases h with ⟨c, h1, h2, h3⟩ | ⟨c₁, c₂, h1, h2, h3, h4, h5, h6, h7⟩
  · refine Or.inl ⟨c, h1, ?_, ?_⟩
    · rw [Final.nonc_relVel _ _ _ hk, real_inner_smul_right, h2, mul_zero]
    · rw [Final.nonc_relVel _ _ _ hk]; exact smul_ne_zero hμ.ne' h3
  · refine Or.inr ⟨c₁, c₂, h1, h2, h3, h4, h5, ?_, ?_⟩
    · rw [Final.nonc_relVel _ _ _ hk, real_inner_smul_right]; exact mul_pos hμ h6
    · rw [Final.nonc_relVel _ _ _ hk, real_inner_smul_right]; exact mul_pos hμ h7

/-- The velocity at a simple singularity is not a common drift. -/
theorem pans_internal_ne_zero [Nonempty ι] {q V : Conf ι ν} (h : M.SimpleSingular q V) :
    Cutn.cutnInt M V ≠ 0 := by
  intro h0
  have h1 := pans_noncNull h0
  rcases h with ⟨c, -, -, h3⟩ | ⟨c₁, c₂, -, -, -, -, -, h6, -⟩
  · exact h3 (h1 c.e)
  · rw [h1 c₁.e, inner_zero_right] at h6
    exact lt_irrefl _ h6

/-- A state on a past singular flow-out comes from a simple outgoing singular state of energy `1/2` in
`𝒵`. If this one is sufficient, the state has a sufficient window later on. -/
theorem pans_exists_section [Nonempty ι] (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    {y : Conf ι ν × Conf ι ν} (hy : M.PastSingular y) (hwin : ¬ M.WindowLater y) :
    ∃ x ∈ {x ∈ M.outgoingSection | ¬ M.ForwardSufficient x}, ∃ (σ β : ℝ) (κ : Conf ι ν),
      Cutn.cutnInt M κ = 0 ∧ y = (x.1 + σ • (β • x.2 + κ), β • x.2 + κ) := by
  obtain ⟨q, V⟩ := y
  obtain ⟨σ, hσ, hfree, hsing⟩ := hy
  simp only at hfree hsing
  have hV0 := pans_internal_ne_zero hsing
  have hV0m : Cutn.cutnInt M V ∈ M.velSpace := Cutn.cutnInt_mem V
  set V₀ := Cutn.cutnInt M V with hV₀
  set β := M.massNorm V₀ with hβdef
  have hβ : 0 < β := Final.nonc_massNorm_pos hV0
  have hκ : Cutn.cutnInt M (V - V₀) = 0 := by
    rw [map_sub, Cutn.cutnInt_of_mem hV0m, ← hV₀, sub_self]
  have hκ0 := pans_noncNull hκ
  have hV : β • β⁻¹ • V₀ + (V - V₀) = V := by
    rw [smul_smul, mul_inv_cancel₀ hβ.ne', one_smul, add_sub_cancel]
  have hU : β⁻¹ • V₀ = β⁻¹ • V + (-β⁻¹) • (V - V₀) := by module
  have hyx : ((q, V) : Conf ι ν × Conf ι ν) =
      (q - σ • V + σ • (β • β⁻¹ • V₀ + (V - V₀)), β • β⁻¹ • V₀ + (V - V₀)) := by
    rw [hV, sub_add_cancel]
  refine ⟨(q - σ • V, β⁻¹ • V₀), ⟨⟨M.velSpace.smul_mem _ hV0m, Final.nonc_kinetic_unit hV0, ?_⟩,
    fun hsuff => hwin ?_⟩, σ, β, V - V₀, hκ, hyx⟩
  · change M.SimpleSingular (q - σ • V) (β⁻¹ • V₀)
    rw [hU]
    exact pans_simple_move (inv_pos.2 hβ) (Final.noncNull_smul _ hκ0) hsing
  · rw [hyx]
    refine pans_windowLater hν hN hβ hσ hκ (fun u hu => ?_) hsuff
    have h1 : u * β⁻¹ ≤ σ := by
      rw [← div_eq_mul_inv]; exact (div_le_iff₀' hβ).2 hu.2
    have h2 : 0 < u * β⁻¹ := mul_pos hu.1 (inv_pos.2 hβ)
    have h3 : q - σ • V + u • β⁻¹ • V₀ =
        q - (σ - u * β⁻¹) • V + (-(u * β⁻¹)) • (V - V₀) := by module
    rw [h3]
    exact (Final.nonc_ustrict_add _ (Final.noncNull_smul _ hκ0)).2
      (hfree _ ⟨by linarith, by linarith⟩)

/-! ### The dimensions and the theorem -/

/-- The dimensions of the velocity space and of the common drifts add up. -/
theorem pans_finrank [Nonempty ι] : Module.finrank ℝ M.velSpace +
    Module.finrank ℝ (LinearMap.ker (Cutn.cutnInt M)) = Module.finrank ℝ (Conf ι ν) := by
  have h1 : LinearMap.range (Cutn.cutnInt M) = M.velSpace := by
    refine le_antisymm ?_ fun V hV => ⟨V, Cutn.cutnInt_of_mem hV⟩
    rintro _ ⟨V, rfl⟩
    exact Cutn.cutnInt_mem V
  rw [← LinearMap.finrank_range_add_finrank_ker (Cutn.cutnInt M), h1]

/-- The states `(p + σ (β U + κ), β U + κ)`, for `(p, U)` in a null set, real numbers `σ` and `β` and
vectors `κ` in a subspace `K`, form a null set in the dimension that is larger by `2 + dim K`. -/
theorem pans_move_null {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (K : Submodule ℝ E) {Z : Set (E × E)} {d : ℝ} (hd : 0 < d)
    (hZ : μH[d] Z = 0) : μH[d + 1 + 1 + (Module.finrank ℝ K : ℕ)]
      {y : E × E | ∃ x ∈ Z, ∃ (σ β : ℝ), ∃ κ ∈ K,
        y = (x.1 + σ • (β • x.2 + κ), β • x.2 + κ)} = 0 := by
  have h1 : μH[d + 1] (Z ×ˢ (univ : Set ℝ)) = 0 := Ssnu.ssnu_prod_null hd hZ
  have hd1 : 0 < d + 1 := by linarith
  have h2 : μH[d + 1 + 1] ((Z ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) = 0 :=
    Ssnu.ssnu_prod_null hd1 h1
  have hd2 : 0 < d + 1 + 1 := by linarith
  have hprod : μH[d + 1 + 1 + (Module.finrank ℝ K : ℕ)] (((Z ×ˢ (univ : Set ℝ)) ×ˢ
      (univ : Set ℝ)) ×ˢ (univ : Set (Fin (Module.finrank ℝ K) → ℝ))) = 0 :=
    Cuts.cut_prod_pi_null hd2 h2 _
  let B : (Fin (Module.finrank ℝ K) → ℝ) ≃ₗ[ℝ] K := (Module.finBasis ℝ K).equivFun.symm
  obtain ⟨g, hg⟩ : ∃ g : (Fin (Module.finrank ℝ K) → ℝ) →L[ℝ] E, ∀ u, g u = B u :=
    ⟨LinearMap.toContinuousLinearMap (K.subtype ∘ₗ B.toLinearMap), fun _ => rfl⟩
  have hF : Differentiable ℝ fun p : (((E × E) × ℝ) × ℝ) × (Fin (Module.finrank ℝ K) → ℝ) =>
      (p.1.1.1.1 + p.1.1.2 • (p.1.2 • p.1.1.1.2 + g p.2), p.1.2 • p.1.1.1.2 + g p.2) := by
    fun_prop
  refine measure_mono_null ?_ (Ssnu.ssnu_image_null (fun x _ => hF x) (by positivity) hprod)
  rintro y ⟨x, hx, σ, β, κ, hκ, rfl⟩
  refine ⟨(((x, σ), β), B.symm ⟨κ, hκ⟩), ⟨⟨⟨hx, mem_univ _⟩, mem_univ _⟩, mem_univ _⟩, ?_⟩
  simp only [hg, LinearEquiv.apply_symm_apply]

/-- The dimension of the outgoing singular section is positive, and with the two real parameters and the
common drifts it is the dimension of the hypersurfaces of states. -/
theorem pans_dimension [Nonempty ι] (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) :
    0 < (Module.finrank ℝ (Conf ι ν) + Module.finrank ℝ M.velSpace : ℝ) - 3 ∧
      (Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1 =
        (Module.finrank ℝ (Conf ι ν) + Module.finrank ℝ M.velSpace : ℝ) - 3 + 1 + 1 +
          (Module.finrank ℝ (LinearMap.ker (Cutn.cutnInt M)) : ℕ) := by
  constructor
  · have h1 : Module.finrank ℝ (Conf ι ν) = Fintype.card ι * ν := by
      rw [Module.finrank_pi_fintype]; simp
    have h2 : 2 * 2 ≤ Fintype.card ι * ν := Nat.mul_le_mul hN hν
    have h3 : (4 : ℝ) ≤ Module.finrank ℝ (Conf ι ν) := by rw [h1]; exact_mod_cast h2
    have h4 : (0 : ℝ) ≤ Module.finrank ℝ M.velSpace := Nat.cast_nonneg _
    linarith
  · have h1 : (Module.finrank ℝ M.velSpace : ℝ) +
        (Module.finrank ℝ (LinearMap.ker (Cutn.cutnInt M)) : ℕ) = Module.finrank ℝ (Conf ι ν) := by
      exact_mod_cast pans_finrank (M := M)
    rw [Module.finrank_prod, Nat.cast_add]
    linarith

/-- By the Ansatz almost every state on the past singular flow-outs has a sufficient window later on, also
with an arbitrary total momentum. -/
theorem pastSingular_window_null (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (h : M.Ansatz) :
    μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1]
      {x | M.PastSingular x ∧ ¬ M.WindowLater x} = 0 := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨hd, hdim⟩ := pans_dimension (M := M) hν hN
  rw [hdim]
  refine measure_mono_null ?_ (pans_move_null (LinearMap.ker (Cutn.cutnInt M)) hd h.1)
  rintro y ⟨hy, hwin⟩
  obtain ⟨x, hx, σ, β, κ, hκ, hyx⟩ := pans_exists_section hν hN hy hwin
  exact ⟨x, hx, σ, β, κ, hκ, hyx⟩

end Pans

alias pastSingular_window_null := Pans.pastSingular_window_null

end Model

end HardBallsBox
