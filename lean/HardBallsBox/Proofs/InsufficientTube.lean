-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.ReductionBase
public import HardBallsBox.Proofs.ExclusionBase
public import HardBallsBox.Proofs.WallTube
public import HardBallsBox.Proofs.BadIncoming
public import HardBallsBox.Proofs.PhaseCompare
public import HardBallsBox.Proofs.AnsatzReduction
public import HardBallsBox.Proofs.SingularNull
public import HardBallsBox.Proofs.SingularGraphs
public import HardBallsBox.Proofs.TubeLimsup
public import HardBallsBox.Proofs.RankFamily
public import HardBallsBox.Proofs.ConstantRank
public import HardBallsBox.Proofs.OutgoingSufficient

/-!
# The tube around the singular states without a sufficient past

For a number `L` consider the states near a state `p` that runs into a singularity soon and near a state
`f` whose orbit is regular from the time `-L` until shortly before the singularity of `p`, but not
sufficient there. As the distance tends to zero these sets decrease to a closed set `Z L`. The volume
of a tube is bounded by the area of `Z L` on the singular set. By the Ansatz almost every singular state
`p` has a regular past with a sufficient interval that ends before the singularity. The states near `p`
follow the same contacts during this interval, and their first singularity is not much earlier than
that of `p`. Hence `p` does not belong to `Z L` for large `L`, and the area of `Z L` tends to zero.
-/

public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

namespace Tb74

open Rfam

/-! ### Decreasing families of sets near a set in Lipschitz graphs -/

section Families

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A bounded set in finitely many Lipschitz graphs has a closure of finite area. -/
theorem itub_closure_finite {k : ℕ} {S : Set E} (hS : Bornology.IsBounded S) {m : ℕ} {L : ℝ≥0}
    (e : Fin m → E ≃L[ℝ] (Fin k → ℝ) × ℝ) (g : Fin m → (Fin k → ℝ) → ℝ)
    (hg : ∀ i, LipschitzWith L (g i)) (hSg : ∀ x ∈ S, ∃ i, (e i x).2 = g i (e i x).1) :
    μH[(k : ℝ)] (closure S) ≠ ⊤ := by
  have hK : IsCompact (closure S) := hS.isCompact_closure
  have hcl : closure S ⊆ ⋃ i, {x | (e i x).2 = g i (e i x).1} := by
    refine closure_minimal (fun x hx => mem_iUnion.2 (hSg x hx)) (isClosed_iUnion_of_finite ?_)
    exact fun i => isClosed_eq (continuous_snd.comp (e i).continuous)
      ((hg i).continuous.comp (continuous_fst.comp (e i).continuous))
  have hsub : closure S ⊆ ⋃ i, (fun u : Fin k → ℝ => (e i).symm (u, g i u)) ''
      ((fun x => (e i x).1) '' closure S) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcl hx)
    refine mem_iUnion.2 ⟨i, (e i x).1, ⟨x, hx, rfl⟩, ?_⟩
    have hi' : (e i x).2 = g i (e i x).1 := hi
    simp only
    rw [← hi', Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply]
  refine ne_top_of_le_ne_top ?_ ((measure_mono hsub).trans (measure_iUnion_fintype_le _ _))
  refine (ENNReal.sum_lt_top.2 fun i _ => ?_).ne
  have hlip : LipschitzWith (‖((e i).symm : (Fin k → ℝ) × ℝ →L[ℝ] E)‖₊ * max 1 L)
      (fun u : Fin k → ℝ => (e i).symm (u, g i u)) :=
    ((e i).symm : (Fin k → ℝ) × ℝ →L[ℝ] E).lipschitzWith.comp (LipschitzWith.id.prodMk (hg i))
  refine (hlip.hausdorffMeasure_image_le (Nat.cast_nonneg k) _).trans_lt ?_
  have h2 : (μH[(k : ℝ)] : Measure (Fin k → ℝ)) = volume := by
    simpa using hausdorffMeasure_pi_real (ι := Fin k)
  rw [h2]
  exact ENNReal.mul_lt_top (by rw [ENNReal.rpow_natCast]; exact ENNReal.pow_lt_top ENNReal.coe_lt_top)
    (hK.image (continuous_fst.comp (e i).continuous)).measure_lt_top

theorem itub_mono {X : ℝ → Set E} (hX : ∀ ρ r x y, dist y x ≤ r → x ∈ X ρ → y ∈ X (ρ + r))
    {a b : ℝ} (hab : a ≤ b) : X a ⊆ X b := fun x hx => by
  have h := hX a (b - a) x x (by rw [dist_self]; linarith) hx
  rwa [add_sub_cancel] at h

/-- The common part of the family is closed. -/
theorem itub_isClosed {X : ℝ → Set E} (hX : ∀ ρ r x y, dist y x ≤ r → x ∈ X ρ → y ∈ X (ρ + r)) :
    IsClosed (⋂ ρ ∈ Ioi (0 : ℝ), X ρ) := by
  refine isClosed_of_closure_subset fun x hx => mem_iInter₂.2 fun ρ hρ => ?_
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx (ρ / 2) hρ2
  have h2 := hX _ _ y x hxy.le (mem_iInter₂.1 hy _ hρ2)
  rwa [add_halves] at h2

/-- For small parameters the sets lie in a given neighbourhood of the common part. -/
theorem itub_shrink {X : ℝ → Set E} (hX : ∀ ρ r x y, dist y x ≤ r → x ∈ X ρ → y ∈ X (ρ + r))
    (hK : Bornology.IsBounded (X 1)) {r : ℝ} (hr : 0 < r) :
    ∃ ρ₁ > (0 : ℝ), X ρ₁ ⊆ Metric.cthickening r (⋂ ρ ∈ Ioi (0 : ℝ), X ρ) := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ n : ℕ, ∃ x ∈ X (1 / ((n : ℝ) + 1)),
      x ∉ Metric.cthickening r (⋂ ρ ∈ Ioi (0 : ℝ), X ρ) := fun n =>
    not_subset.1 (hcon _ (by positivity))
  choose x hx hx' using h1
  have hxK : ∀ n, x n ∈ X 1 := fun n => itub_mono hX (by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (hx n)
  obtain ⟨a, -, φ, hφ, ha⟩ := tendsto_subseq_of_bounded hK hxK
  have hd := tendsto_iff_dist_tendsto_zero.1 ha
  have haZ : a ∈ ⋂ ρ ∈ Ioi (0 : ℝ), X ρ := by
    refine mem_iInter₂.2 fun ρ hρ => ?_
    have hρ2 : 0 < ρ / 2 := half_pos hρ
    have e1 := hd.eventually (gt_mem_nhds hρ2)
    have e2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
      |>.eventually (gt_mem_nhds hρ2)
    obtain ⟨n, h2, h3⟩ := (e1.and e2).exists
    have h4 := hX _ (ρ / 2) _ a (by rw [dist_comm]; exact h2.le) (itub_mono hX (le_of_lt h3) (hx (φ n)))
    rwa [add_halves] at h4
  obtain ⟨n, hn⟩ := (hd.eventually (gt_mem_nhds hr)).exists
  exact hx' (φ n) (Metric.mem_cthickening_of_dist_le _ a _ _ haZ hn.le)

/-- The volume of the sets of a decreasing family near a set in finitely many Lipschitz graphs, divided by
the distance, is bounded in the limit by a multiple of the area of the common part. -/
theorem itub_tube (μ : Measure E) [μ.IsAddHaarMeasure] {k : ℕ} {S : Set E}
    (hS : Bornology.IsBounded S) {m : ℕ} {L : ℝ≥0} (e : Fin m → E ≃L[ℝ] (Fin k → ℝ) × ℝ)
    (g : Fin m → (Fin k → ℝ) → ℝ) (hg : ∀ i, LipschitzWith L (g i))
    (hSg : ∀ x ∈ S, ∃ i, (e i x).2 = g i (e i x).1) :
    ∃ C : ℝ≥0, ∀ X : ℝ → Set E, (∀ ρ r x y, dist y x ≤ r → x ∈ X ρ → y ∈ X (ρ + r)) →
      (∀ ρ, ∀ x ∈ X ρ, ∃ s ∈ S, dist x s ≤ ρ) → ∀ c : ℝ≥0∞,
      C * μH[(k : ℝ)] (closure S ∩ ⋂ ρ ∈ Ioi (0 : ℝ), X ρ) < c →
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, μ (X ρ) ≤ ENNReal.ofReal ρ * c := by
  have hfin := itub_closure_finite hS e g hg hSg
  obtain ⟨C, hC⟩ := Tubl.tube_limsup μ hS e g hg hSg
  refine ⟨C, fun X hX hXS c hc => ?_⟩
  set Z := ⋂ ρ ∈ Ioi (0 : ℝ), X ρ with hZ
  have hZc : IsClosed Z := itub_isClosed hX
  set η : Measure E := (μH[(k : ℝ)]).restrict (closure S) with hη
  have : IsFiniteMeasure η := ⟨by rw [hη, Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  have hηZ : η Z = μH[(k : ℝ)] (closure S ∩ Z) := by
    rw [hη, Measure.restrict_apply hZc.measurableSet, inter_comm]
  rw [← hηZ] at hc
  have h1 : Tendsto (fun r => (C : ℝ≥0∞) * η (Metric.cthickening r Z)) (𝓝 0) (𝓝 (C * η Z)) :=
    ENNReal.Tendsto.const_mul (tendsto_measure_cthickening_of_isClosed
      ⟨1, one_pos, measure_ne_top _ _⟩ hZc) (Or.inr ENNReal.coe_ne_top)
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), (C : ℝ≥0∞) * η (Metric.cthickening r Z) < c :=
    (h1.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hc)
  obtain ⟨r, hr, hr0⟩ := (h2.and self_mem_nhdsWithin).exists
  obtain ⟨δ, hδ, hδc⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 hr
  have hK : Bornology.IsBounded (X 1) := by
    refine (hS.cthickening (δ := 1)).subset fun x hx => ?_
    obtain ⟨s, hs, hxs⟩ := hXS 1 x hx
    exact Metric.mem_cthickening_of_dist_le _ s _ _ hs hxs
  obtain ⟨ρ₁, hρ₁, hsub⟩ := itub_shrink hX hK hr0
  set T := Metric.cthickening r Z with hTdef
  have hT : IsClosed T := Metric.isClosed_cthickening
  have husc : UpperSemicontinuous (T.indicator (1 : E → ℝ≥0∞)) :=
    hT.upperSemicontinuous_indicator zero_le_one
  have h3 := hC (T.indicator 1) (fun x => indicator_le_self' (fun _ _ => zero_le_one) x) (by
    have : {x ∈ closure S | ¬ UpperSemicontinuousAt (T.indicator (1 : E → ℝ≥0∞)) x} = ∅ :=
      eq_empty_of_forall_notMem fun x hx => hx.2 (husc x)
    rw [this, measure_empty]) δ hδ
  have h4 : ∫⁻ x in closure S, T.indicator 1 x ∂μH[(k : ℝ)] = η T :=
    lintegral_indicator_one hT.measurableSet
  rw [h4, ENNReal.ofReal_coe_nnreal] at h3
  filter_upwards [h3, Ioo_mem_nhdsGT hρ₁] with ρ h5 h6
  refine (measure_mono fun x hx => ?_).trans (h5.trans (mul_le_mul_right hδc.le _))
  obtain ⟨s, hs, hxs⟩ := hXS ρ x hx
  refine ⟨s, hs, ?_⟩
  have hxT : x ∈ T := hsub (itub_mono hX h6.2.le hx)
  rw [indicator_of_mem hxT, Pi.one_apply, mul_one]
  exact ENNReal.ofReal_le_ofReal hxs

/-- When almost every point leaves the sets `Z L` for good, their measure tends to zero. -/
theorem itub_large {η : Measure E} [IsFiniteMeasure η] {Z : ℝ → Set E}
    (hZ : ∀ L, MeasurableSet (Z L)) (h : ∀ᵐ x ∂η, ∃ L₀ : ℝ, ∀ L ≥ L₀, x ∉ Z L) {δ : ℝ≥0∞}
    (hδ : 0 < δ) : ∃ L₀ > (0 : ℝ), ∀ L ≥ L₀, η (Z L) < δ := by
  set W : ℕ → Set E := fun n => {x | ∀ L ≥ (n : ℝ), x ∉ Z L} with hWdef
  have hW : Monotone W := fun a b hab x hx L hL =>
    hx L (le_trans (by exact_mod_cast hab) hL)
  have hU : η (⋃ n, W n) = η univ := by
    refine measure_congr (ae_eq_univ.2 (measure_mono_null (fun x hx => ?_) (ae_iff.1 h)))
    rintro ⟨L₀, hL⟩
    obtain ⟨n, hn⟩ := exists_nat_ge L₀
    exact hx (mem_iUnion.2 ⟨n, fun L hL' => hL L (hn.trans hL')⟩)
  have h1 := tendsto_measure_iUnion_atTop (μ := η) hW
  rw [hU] at h1
  have h2 : Tendsto (fun n => η (W n) + δ) atTop (𝓝 (η univ + δ)) := h1.add_const δ
  obtain ⟨n, hn⟩ := (h2.eventually
    (lt_mem_nhds (ENNReal.lt_add_right (measure_ne_top η univ) hδ.ne'))).exists
  refine ⟨n + 1, by positivity, fun L hL => ?_⟩
  have h4 : W n ⊆ (Z L)ᶜ := fun x hx => hx L (by linarith)
  have h5 : η (W n) + η (Z L) ≤ η univ := by
    rw [← measure_add_measure_compl (hZ L), add_comm]
    exact add_le_add le_rfl (measure_mono h4)
  exact lt_of_add_lt_add_left (h5.trans_lt hn)

end Families

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### The first singularity -/

/-- A word that a state follows ends before its first singularity. -/
theorem itub_follows_lt (l' : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s s' : ℝ)
    (l : List (M.Contact × ℝ)), Follows q V s l → EndsSingular q V s' l' →
    totalTime s l < totalTime s' l' := by
  induction l' with
  | nil =>
    rintro q V s s' l hF ⟨hs', hfree, ⟨c, hc⟩, hno⟩
    rw [stab_totalTime_nil]
    cases l with
    | nil =>
      rw [stab_totalTime_nil]
      by_contra hcon
      push Not at hcon
      exact (hF.2 s' ⟨hs', hcon⟩ c).ne' hc
    | cons a l =>
      obtain ⟨hs, h1, h2, h3, h4⟩ := hF
      exfalso
      rcases lt_trichotomy s s' with h | h | h
      · exact stab_not_strict h2 (hfree s ⟨hs, h⟩)
      · subst h
        exact hno ⟨a.1, h2, h3⟩
      · exact (h1 s' ⟨hs', h⟩ c).ne' hc
  | cons b l' ih =>
    rintro q V s s' l hF ⟨hs', hfree, h1', h2', h3'⟩
    rw [totalTime_cons]
    have hpos := (Good.good_singularHit l' _ _ _ h3').2
    cases l with
    | nil =>
      rw [stab_totalTime_nil]
      by_contra hcon
      push Not at hcon
      exact stab_not_strict h1' (hF.2 s' ⟨hs', by linarith⟩)
    | cons a l =>
      obtain ⟨hs, h1, h2, h3, h4⟩ := hF
      have hss : s = s' := by
        rcases lt_trichotomy s s' with h | h | h
        · exact absurd (hfree s ⟨hs, h⟩) (stab_not_strict h2)
        · exact h
        · exact absurd (h1 s' ⟨hs', h⟩) (stab_not_strict h1')
      subst hss
      obtain ⟨c, x⟩ := a
      obtain ⟨c', x'⟩ := b
      have hcc : c = c' := by
        by_contra h
        exact (h1'.2 c h).ne' h2.1
      subst hcc
      rw [totalTime_cons]
      have h5 := ih _ _ _ _ _ h4 h3'
      linarith

/-- The first singularity of a nearby state is not much earlier. -/
theorem itub_time_lower {p₀ : Conf ι ν × Conf ι ν} (h0 : M.UStrict p₀.1) {s₀ : ℝ}
    {l₀ : List (M.Contact × ℝ)} (h : EndsSingular p₀.1 p₀.2 s₀ l₀) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p : Conf ι ν × Conf ι ν in 𝓝 p₀, ∀ (s : ℝ) (l : List (M.Contact × ℝ)),
      EndsSingular p.1 p.2 s l → totalTime s₀ l₀ - η < totalTime s l := by
  obtain ⟨δ, hδ, s', l', h1, h2, -⟩ := Good.good_shorten l₀ _ _ _ h η hη
  obtain ⟨F, -, -, h3⟩ := follows_persist_strict h1 h0
  filter_upwards [h3] with p hp s l hs
  obtain ⟨-, s₁, l₁, -, h4, h5, -⟩ := hp
  have h6 := itub_follows_lt l _ _ _ _ _ h4 hs
  rw [h5, h2] at h6
  linarith [hδ.2]

/-! ### Neutral spaces of nearby states -/

/-- The neutral dimension of a word is upper semicontinuous. -/
theorem itub_neutralDim_le {n : ℕ} (cs : Fin n → M.Contact) {x : Conf ι ν × Conf ι ν}
    (h : FollowsWord cs x) :
    ∀ᶠ y in 𝓝 x, FollowsWord cs y ∧ neutralDim cs y ≤ neutralDim cs x := by
  obtain ⟨A, hA, hker⟩ := exists_analytic_neutral (M := M) (fun i => (cs i).e) n
  obtain ⟨h1, h2, -⟩ := pmap_props cs h
  have hc : ContinuousAt (fun y => A (pmap cs y)) x :=
    ContinuousAt.comp (g := A) (hA _ fun i hi => (h2 i hi).1).continuousAt h1.continuousAt
  have e : ∀ z, FollowsWord cs z → neutralDim cs z =
      Module.finrank ℝ (LinearMap.ker (A (pmap cs z)).toLinearMap) := fun z hz => by
    rw [hker _ (pmap_props cs hz).2.1]; rfl
  filter_upwards [(isOpen_followsWord cs).mem_nhds h, crank_eventually_le hc] with y hy hr
  refine ⟨hy, ?_⟩
  rw [e y hy, e x h]
  have e1 := (A (pmap cs x)).toLinearMap.finrank_range_add_finrank_ker
  have e2 := (A (pmap cs y)).toLinearMap.finrank_range_add_finrank_ker
  omega

/-- The states near a state with a sufficient word have a sufficient word of the same length. -/
theorem itub_sufficient_near {X : Conf ι ν × Conf ι ν} (h0 : M.UStrict X.1) (hne : X.2 ≠ 0) {s : ℝ}
    {l : List (M.Contact × ℝ)} (hF : Follows X.1 X.2 s l)
    (hN : Word.neutral (wordOf X.1 X.2 s l) X.2 = Submodule.span ℝ {X.2}) :
    ∀ᶠ y : Conf ι ν × Conf ι ν in 𝓝 X, y.2 ≠ 0 ∧ (y.2 ∈ M.velSpace → M.UStrict y.1 ∧
      ∃ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows y.1 y.2 s' l' ∧
        totalTime s' l' = totalTime s l ∧
        Word.neutral (wordOf y.1 y.2 s' l') y.2 = Submodule.span ℝ {y.2}) := by
  set L := l.map Prod.fst with hL
  have hl : l.map Prod.fst = List.ofFn L.get := (List.ofFn_get L).symm
  have hw : FollowsWord L.get X := ⟨h0, s, l, hF, hl⟩
  have h1 : neutralDim L.get X = 1 := by
    rw [neutralDim_eq hw hF hl, hN, finrank_span_singleton hne]
  obtain ⟨F, -, -, h2⟩ := follows_persist_strict hF h0
  have h3 : ∀ᶠ y : Conf ι ν × Conf ι ν in 𝓝 X, y.2 ≠ 0 :=
    (isOpen_ne_fun continuous_snd continuous_const).mem_nhds hne
  filter_upwards [h2, h3, itub_neutralDim_le L.get hw] with y hy hy0 hyd
  refine ⟨hy0, fun hyV => ?_⟩
  obtain ⟨g0, s', l', g1, g2, g3, -⟩ := hy
  refine ⟨g0, s', l', g2, g3, ?_⟩
  refine Outs.outs_neutral_eq_span L.get hyV hy0 hyd.1 g2 (g1.trans hl) (le_antisymm ?_ ?_)
  · exact hyd.2.trans h1.le
  · exact Outs.outs_one_le_neutralDim L.get hyV hy0

/-! ### The way back in time -/

/-- The states near the end of a word come from states near its beginning. -/
theorem itub_back {X : Conf ι ν × Conf ι ν} (h0 : M.UStrict X.1) {s : ℝ}
    {l : List (M.Contact × ℝ)} (hF : Follows X.1 X.2 s l) {U : Set (Conf ι ν × Conf ι ν)}
    (hU : U ∈ 𝓝 X) :
    ∀ᶠ z in 𝓝 (endState X.1 X.2 s l), ∃ Y ∈ U, M.UStrict Y.1 ∧
      ∃ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows Y.1 Y.2 s' l' ∧
        totalTime s' l' = totalTime s l ∧ endState Y.1 Y.2 s' l' = z := by
  obtain ⟨s₁, l₁, h1, h2, h3, -⟩ := follows_reverse l X.1 X.2 s h0 hF
  have hP0 := Follows.stab_strict_end l _ _ _ hF
  set P := endState X.1 X.2 s l with hP
  obtain ⟨F, hF1, hF2, hF3⟩ := follows_persist_strict h1 hP0
  have hc : ContinuousAt F (P.1, -P.2) := hF1.continuousAt
  let R : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν := fun z => (z.1, -z.2)
  have hR : Continuous R := by fun_prop
  have hRR : ∀ z, R (R z) = z := fun z => Prod.ext rfl (neg_neg z.2)
  have hRP : Tendsto R (𝓝 P) (𝓝 (P.1, -P.2)) := hR.tendsto P
  have hG : Tendsto (fun z => R (F (R z))) (𝓝 P) (𝓝 X) := by
    have e1 : R (F (P.1, -P.2)) = X := by
      rw [hF2, h3]; exact hRR X
    have h4 := (hR.tendsto (F (P.1, -P.2))).comp (hc.tendsto.comp hRP)
    rw [e1] at h4
    exact h4
  filter_upwards [hG hU, hRP.eventually hF3] with z hz1 hz2
  obtain ⟨g1, s₂, l₂, -, g2, g3, g4⟩ := hz2
  obtain ⟨s₃, l₃, k1, k2, k3, -⟩ := follows_reverse l₂ _ _ s₂ g1 g2
  have k4 := Follows.stab_strict_end l₂ _ _ _ g2
  rw [g4] at k1 k3 k4
  exact ⟨R (F (R z)), hz1, k4, s₃, l₃, k1, by rw [k2, g3, h2], k3.trans (hRR z)⟩

/-- A regular trajectory passes through the state from which its state at the time `0` comes. -/
theorem itub_through {Y z : Conf ι ν × Conf ι ν} (h0 : M.UStrict Y.1) {s : ℝ}
    {l : List (M.Contact × ℝ)} (hF : Follows Y.1 Y.2 s l) {T : ℝ} (hT : totalTime s l = T)
    (hz : endState Y.1 Y.2 s l = z) {q v : ℝ → Conf ι ν} {I : Set ℝ} (hI : Icc (-T) 0 ⊆ I)
    (hreg : M.IsURegularTrajectoryOn I q v) (h : (q 0, v 0) = z) : (q (-T), v (-T)) = Y := by
  obtain ⟨q', v', h1, h2, h3, h4⟩ := exists_trajectory_of_follows h0 hF
  rw [regularOn_iff] at h1
  have hT0 : 0 < T := hT ▸ hF.totalTime_pos
  rw [hT] at h1 h4
  have h5 := Good.good_unique (q := q) (v := v) (q' := fun u => q' (u - -T))
    (v' := fun u => v' (u - -T)) (I := Icc (-T) 0) isPreconnected_Icc
    (fun t ht => (regularOn_iff _ _ _).1 hreg t (hI ht))
    (fun t ht => Good.good_shift (h1 _ ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    (a := 0) (b := -T) ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩ (by
      simp only [zero_sub, neg_neg]
      exact Prod.mk.inj (h.trans (hz.symm.trans h4.symm)))
  simp only [sub_self] at h5
  exact Prod.ext (h5.1.trans h2) (h5.2.trans h3)

/-- The velocity at the beginning of a word belongs to `𝒵` when the one at its end does. -/
theorem itub_start_mem {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows q V s l)
    (h : (endState q V s l).2 ∈ M.velSpace) : V ∈ M.velSpace := by
  rw [endState_snd] at h
  have h1 := Word.map_mem_velSpace (wordOf q V s l).reverse h
  rwa [map_reverse _ (isUnit_wordOf l q V s hF)] at h1

/-! ### Singular states with a sufficient past -/

variable (M) in
/-- The state `p` comes from a state in the past that has a sufficient word, which ends before the time
`τ` after `p`. -/
@[expose] def ItubPast (p : Conf ι ν × Conf ι ν) (τ : ℝ) : Prop :=
  ∃ X : Conf ι ν × Conf ι ν, M.UStrict X.1 ∧ X.2 ≠ 0 ∧ ∃ (s : ℝ) (l : List (M.Contact × ℝ)),
    Follows X.1 X.2 s l ∧ endState X.1 X.2 s l = p ∧ ∃ (s' : ℝ) (l' : List (M.Contact × ℝ)),
      Follows X.1 X.2 s' l' ∧ totalTime s' l' - totalTime s l < τ ∧
        Word.neutral (wordOf X.1 X.2 s' l') X.2 = Submodule.span ℝ {X.2}

/-- Near a singular state with a sufficient past all orbits that are regular until shortly before the
first singularity of a nearby state are sufficient there. -/
theorem itub_good {p₀ : M.LState} (hp : p₀ ∈ M.interiorStates) {s₀ : ℝ}
    {l₀ : List (M.Contact × ℝ)} (hs : EndsSingular p₀.1 p₀.2.1 s₀ l₀)
    (hP : ItubPast M (p₀.1, p₀.2.1) (totalTime s₀ l₀)) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, ∃ ρ > (0 : ℝ), ∀ p f : M.LState, dist p₀ p ≤ ρ → dist p₀ f ≤ ρ →
      ∀ (s : ℝ) (l : List (M.Contact × ℝ)), EndsSingular p.1 p.2.1 s l → ∀ q v : ℝ → Conf ι ν,
        M.Through (Icc (-L) (totalTime s l - 1 / L)) q v f →
        ∃ a a', -L < a ∧ a' < totalTime s l - 1 / L ∧ M.SufficientOn q v a a' := by
  obtain ⟨X, hX0, hXne, s₁, l₁, hF, hend, s₂, l₂, hF', hlt, hN⟩ := hP
  have hτ : 0 < totalTime s₀ l₀ := (Good.good_singularHit l₀ _ _ _ hs).2
  have hT0 := hF.totalTime_pos
  have hT0' := hF'.totalTime_pos
  set τ := totalTime s₀ l₀ with hτdef
  set T := totalTime s₁ l₁ with hTdef
  set T' := totalTime s₂ l₂ with hTdef'
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η > (0 : ℝ), 3 * η ≤ τ - (T' - T) ∧ 3 * η ≤ τ := by
    refine ⟨min (τ - (T' - T)) τ / 3, ?_, ?_, ?_⟩
    · have : 0 < min (τ - (T' - T)) τ := lt_min (by linarith) hτ
      positivity
    · linarith [min_le_left (τ - (T' - T)) τ]
    · linarith [min_le_right (τ - (T' - T)) τ]
  let J : M.LState → Conf ι ν × Conf ι ν := fun x => (x.1, x.2.1)
  have hJ : Continuous J := continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have h1 := itub_back hX0 hF (itub_sufficient_near hX0 hXne hF' hN)
  rw [hend] at h1
  have h2 := itub_time_lower (p₀ := (p₀.1, p₀.2.1)) hp.1 hs hη
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    (((hJ.tendsto p₀).eventually h1).and ((hJ.tendsto p₀).eventually h2))
  refine ⟨max (T + 1) (1 / η), fun L hL => ⟨r / 2, half_pos hr, ?_⟩⟩
  have hLT : T < L := by linarith [(le_max_left _ _).trans hL]
  have hL0 : 0 < L := hT0.trans hLT
  have hLη : 1 / L ≤ η := (one_div_le hη hL0).1 ((le_max_right _ _).trans hL)
  intro p f hdp hdf s l hsl q v hq
  have hp2 := (hball (y := p) (by rw [dist_comm]; linarith)).2 s l hsl
  obtain ⟨Y, ⟨hY0, hYs⟩, hYu, s₃, l₃, g1, g2, g3⟩ := (hball (y := f) (by rw [dist_comm]; linarith)).1
  obtain ⟨hreg, hq0, hv0⟩ := hq
  have hYV : Y.2 ∈ M.velSpace := itub_start_mem g1 (by rw [g3]; exact f.2.2)
  obtain ⟨-, s₄, l₄, k1, k2, k3⟩ := hYs hYV
  have hY : (q (-T), v (-T)) = Y := by
    refine itub_through (I := Icc (-L) (totalTime s l - 1 / L)) hYu g1 g2 g3
      (fun t ht => ⟨?_, ?_⟩) hreg (Prod.ext hq0 hv0)
    · linarith [ht.1]
    · linarith [ht.2]
  have hYq : q (-T) = Y.1 := congrArg Prod.fst hY
  have hYv : v (-T) = Y.2 := congrArg Prod.snd hY
  refine ⟨-T, T' - T, by linarith, by linarith, by linarith, ?_, s₄, l₄, ?_, ?_, ?_⟩
  · unfold IsFree
    rw [hYq]
    exact ((ustrict_iff _).1 hYu).2
  · rw [hYq, hYv]; exact k1
  · rw [k2]; ring
  · rw [hYq, hYv]; exact k3

/-! ### The past of a good incoming singular state -/

theorem itub_neutral_append (w w' : M.Word) : ∀ (V u : Conf ι ν), u ∈ Word.neutral (w ++ w') V →
    Word.map w u ∈ Word.neutral w' (Word.map w V) := by
  induction w with
  | nil => intro V u h; exact h
  | cons a w ih =>
    intro V u h
    rw [List.cons_append, Word.mem_neutral_cons] at h
    exact ih _ _ h.2.2

/-- A word that ends with a sufficient word is sufficient. -/
theorem itub_neutral_extend {w w' : M.Word} (hw : Word.IsUnit w) {V : Conf ι ν}
    (hV : V ∈ M.velSpace)
    (h : Word.neutral w' (Word.map w V) = Submodule.span ℝ {Word.map w V}) :
    Word.neutral (w ++ w') V = Submodule.span ℝ {V} := by
  refine le_antisymm (fun u hu => ?_) ?_
  · have h1 := itub_neutral_append w w' V u hu
    rw [h, Submodule.mem_span_singleton] at h1
    obtain ⟨a, ha⟩ := h1
    refine Submodule.mem_span_singleton.2 ⟨a, ?_⟩
    have h2 := congrArg (Word.map w.reverse) ha
    rwa [map_smul, map_reverse w hw, map_reverse w hw] at h2
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Word.self_mem_neutral _ hV

theorem itub_neutral_smul (w : M.Word) {k : ℝ} (hk : k ≠ 0) : ∀ V : Conf ι ν,
    Word.neutral w (k • V) = Word.neutral w V := by
  induction w with
  | nil => intro V; rfl
  | cons a w ih =>
    intro V
    rw [Word.neutral, Word.neutral, map_smul, map_smul, ih,
      Submodule.span_singleton_smul_eq (IsUnit.mk0 k hk)]

/-- A change of the speed changes only the times. -/
theorem itub_follows_scale {k : ℝ} (hk : 0 < k) (l : List (M.Contact × ℝ)) :
    ∀ (q V : Conf ι ν) (s : ℝ), Follows q V s l →
      Follows q (k • V) (s / k) (l.map fun a => (a.1, a.2 / k)) ∧
        endState q (k • V) (s / k) (l.map fun a => (a.1, a.2 / k)) =
          ((endState q V s l).1, k • (endState q V s l).2) ∧
        wordOf q (k • V) (s / k) (l.map fun a => (a.1, a.2 / k)) = wordOf q V s l := by
  have hfl : ∀ (V : Conf ι ν) (s : ℝ), (s / k) • k • V = s • V := fun V s => by
    rw [smul_smul, div_mul_cancel₀ _ hk.ne']
  induction l with
  | nil =>
    rintro q V s ⟨h1, h2⟩
    refine ⟨⟨div_pos h1 hk, fun u hu => ?_⟩, ?_, rfl⟩
    · rw [smul_smul]
      exact h2 _ ⟨mul_pos hu.1 hk, (le_div_iff₀ hk).1 hu.2⟩
    · simp only [List.map_nil, endState, hfl]
  | cons a l ih =>
    rintro q V s ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨h6, h7, h8⟩ := ih _ _ _ h5
    have hout : a.1.out (q + s • V) (k • V) = k • a.1.out (q + s • V) V := map_smul _ _ _
    refine ⟨⟨div_pos h1 hk, fun u hu => ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [smul_smul]
      exact h2 _ ⟨mul_pos hu.1 hk, (lt_div_iff₀ hk).1 hu.2⟩
    · change a.1.Only (q + (s / k) • k • V)
      rw [hfl]; exact h3
    · change inner ℝ (a.1.rel (q + (s / k) • k • V)) (a.1.e.relVel (k • V)) < 0
      rw [hfl, map_smul, real_inner_smul_right]
      exact mul_neg_of_pos_of_neg hk h4
    · change Follows (q + (s / k) • k • V) (a.1.out (q + (s / k) • k • V) (k • V)) (a.2 / k)
        (l.map fun a => (a.1, a.2 / k))
      rw [hfl, hout]; exact h6
    · change endState (q + (s / k) • k • V) (a.1.out (q + (s / k) • k • V) (k • V)) (a.2 / k)
        (l.map fun a => (a.1, a.2 / k)) = _
      rw [hfl, hout]; exact h7
    · change (a.1.e, (2 * M.radius)⁻¹ • a.1.rel (q + (s / k) • k • V)) ::
        wordOf (q + (s / k) • k • V) (a.1.out (q + (s / k) • k • V) (k • V)) (a.2 / k)
          (l.map fun a => (a.1, a.2 / k)) = _
      rw [hfl, hout, h8]; rfl

theorem itub_totalTime_scale (k s : ℝ) (l : List (M.Contact × ℝ)) :
    totalTime (s / k) (l.map fun a => (a.1, a.2 / k)) = totalTime s l / k := by
  induction l generalizing s with
  | nil => simp [totalTime]
  | cons a l ih => rw [List.map_cons, totalTime_cons, totalTime_cons, ih, add_div]

theorem itub_past_scale {q V : Conf ι ν} {τ k : ℝ} (hk : 0 < k) (h : ItubPast M (q, V) τ) :
    ItubPast M (q, k • V) (τ / k) := by
  obtain ⟨X, hX0, hXne, s, l, hF, hend, s', l', hF', hlt, hN⟩ := h
  obtain ⟨h1, h2, -⟩ := itub_follows_scale hk l _ _ _ hF
  obtain ⟨h1', -, h3'⟩ := itub_follows_scale hk l' _ _ _ hF'
  refine ⟨(X.1, k • X.2), hX0, smul_ne_zero hk.ne' hXne, _, _, h1, ?_, _, _, h1', ?_, ?_⟩
  · rw [h2, hend]
  · rw [itub_totalTime_scale, itub_totalTime_scale, ← sub_div]
    exact div_lt_div_of_pos_right hlt hk
  · simp only
    rw [h3', itub_neutral_smul _ hk.ne', hN, Submodule.span_singleton_smul_eq (IsUnit.mk0 k hk.ne')]

/-- A state that runs into a singular state with a sufficient backward orbit has a sufficient past. -/
theorem itub_past_of_backward {q₀ V₀ : Conf ι ν} (h0 : M.UStrict q₀) (hV : V₀ ∈ M.velSpace)
    (hne : V₀ ≠ 0) {s : ℝ} {l : List (M.Contact × ℝ)} (hs : EndsSingular q₀ V₀ s l)
    (h : M.BackwardSufficient (endState q₀ V₀ s l)) : ItubPast M (q₀, V₀) (totalTime s l) := by
  obtain ⟨q, v, hb, a, b, hb0, hab, hfa, s₁, l₁, hF, hT, hN⟩ := h
  obtain ⟨hq, hv⟩ := Good.good_backward h0 hs hb
  have hreg := (regularOn_iff _ _ _).1 hb.2.2
  have hτ : 0 < totalTime s l := (Good.good_singularHit l _ _ _ hs).2
  set τ := totalTime s l with hτdef
  have ha0 : a < 0 := hab.trans hb0
  -- a free time before `a` and before the time of the given state
  obtain ⟨c, hc, hcs⟩ : ∃ c < min a (-τ), M.UStrict (q c) := by
    have h1 : min a (-τ) < 0 := (min_le_left _ _).trans_lt ha0
    obtain ⟨vm, ε, hε, -, h2, -⟩ := hreg (min a (-τ) - 1) (by rw [mem_Iio]; linarith)
    obtain ⟨c, hc1, hc2⟩ := exists_between
      (lt_min (sub_one_lt (min a (-τ))) (lt_add_of_pos_right (min a (-τ) - 1) hε))
    have hc3 := hc2.trans_le (min_le_left _ _)
    have hc4 := hc2.trans_le (min_le_right _ _)
    refine ⟨c, hc3, (hreg c (hc3.trans h1)).strict hc1 fun w hw => ?_⟩
    rw [(h2 w ⟨hw.1.le, hw.2.trans hc4⟩).1, (h2 c ⟨hc1.le, hc4⟩).1]
  have hca : c < a := hc.trans_le (min_le_left _ _)
  have hcτ : c < -τ := hc.trans_le (min_le_right _ _)
  have hpiece : ∀ t, c < t → t < 0 → M.UStrict (q t) → ∃ (s : ℝ) (l : List (M.Contact × ℝ)),
      Follows (q c) (v c) s l ∧ totalTime s l = t - c ∧
        endState (q c) (v c) s l = (q t, v t) := by
    intro t hct ht0 hts
    have e1 : (0 : ℝ) - -c = c := by ring
    have e2 : t - c - -c = t := by ring
    obtain ⟨s₂, l₂, -, f1, f2, f3, -⟩ := exists_follows_of_regular (q := fun u => q (u - -c))
      (v := fun u => v (u - -c)) (sub_pos.2 hct)
      ((regularOn_iff _ _ _).2 fun u hu => Good.good_shift
        (hreg _ (by rw [mem_Iio]; linarith [hu.2])))
      (by simp only [e1]; exact ((ustrict_iff _).1 hcs).2)
      (by simp only [e2]; exact ((ustrict_iff _).1 hts).2)
    simp only [e1, e2] at f1 f3
    exact ⟨s₂, l₂, f1, f2, f3⟩
  obtain ⟨s₂, l₂, f1, f2, f3⟩ := hpiece (-τ) hcτ (by linarith) (by rw [hq]; exact h0)
  obtain ⟨s₃, l₃, g1, g2, g3⟩ := hpiece a hca ha0
    ((ustrict_iff _).2 ⟨Good.good_admissible (hreg a ha0), hfa⟩)
  obtain ⟨r, k, k1, k2, -, -, k3⟩ := follows_append l₃ _ _ _ s₁ l₁ g1 (by rw [g3]; exact hF)
  rw [hq, hv] at f3
  have hVc : v c ∈ M.velSpace := itub_start_mem f1 (by rw [f3]; exact hV)
  have hVne : v c ≠ 0 := by
    intro h1
    have h2 := endState_snd l₂ (q c) (v c) s₂
    rw [f3] at h2
    refine hne (h2.trans ?_)
    nth_rewrite 2 [h1]
    exact map_zero _
  refine ⟨(q c, v c), hcs, hVne, s₂, l₂, f1, f3, r, k, k1, ?_, ?_⟩
  · rw [k2, f2, g2, hT]; linarith
  · simp only
    rw [k3]
    have h4 : Word.map (wordOf (q c) (v c) s₃ l₃) (v c) = v a := by
      rw [← endState_snd, g3]
    refine itub_neutral_extend (isUnit_wordOf l₃ _ _ _ g1) hVc ?_
    rw [h4, g3]
    exact hN

/-- A state that runs into a singular state whose multiple of energy `1/2` is good has a sufficient
past. -/
theorem itub_past_of_good {x : M.LState} (hx : x ∈ M.interiorStates) {s : ℝ}
    {l : List (M.Contact × ℝ)} (h : EndsSingular x.1 x.2.1 s l) {μ : ℝ} (hμ : 0 < μ)
    (hg : M.GoodIncoming ((endState x.1 x.2.1 s l).1, μ • (endState x.1 x.2.1 s l).2)) :
    ItubPast M (x.1, x.2.1) (totalTime s l) := by
  have hV : x.2.1 ≠ 0 := fun h0 => hx.2 (Subtype.ext h0)
  obtain ⟨h1, h2⟩ := Ssnu.ssnu_scale hμ l _ _ _ h
  have h3 := itub_past_of_backward hx.1 (M.velSpace.smul_mem μ x.2.2) (smul_ne_zero hμ.ne' hV) h1
    (by rw [h2]; exact hg.2.1)
  have h4 := itub_past_scale (inv_pos.2 hμ) h3
  rwa [smul_smul, inv_mul_cancel₀ hμ.ne', one_smul, itub_totalTime_scale, div_inv_eq_mul,
    div_mul_cancel₀ _ hμ.ne'] at h4

/-- Almost every state that runs into a singularity soon has a sufficient past. -/
theorem itub_bad_null (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate)
    (hA : M.Ansatz) (N : ℕ) (ℓ₀ ℓ₁ : ℝ) :
    μH[(Module.finrank ℝ M.LState : ℝ) - 1]
      {x ∈ M.singularSoon N ℓ₀ ℓ₁ | ¬ ∃ (s : ℝ) (l : List (M.Contact × ℝ)),
        EndsSingular x.1 x.2.1 s l ∧ ItubPast M (x.1, x.2.1) (totalTime s l)} = 0 := by
  have := Brid.countable_contact M
  set d : ℝ := (Module.finrank ℝ (Conf ι ν) + Module.finrank ℝ M.velSpace : ℝ) - 3 with hd
  have hd0 : 0 < d := by
    have h1 : Module.finrank ℝ (Conf ι ν) = Fintype.card ι * ν := by
      rw [Module.finrank_pi_fintype]; simp
    have h2 : 2 * 2 ≤ Fintype.card ι * ν := Nat.mul_le_mul hN hν
    have h3 : (4 : ℝ) ≤ Module.finrank ℝ (Conf ι ν) := by rw [h1]; exact_mod_cast h2
    have h4 : (0 : ℝ) ≤ Module.finrank ℝ M.velSpace := Nat.cast_nonneg _
    linarith
  have hdim : (Module.finrank ℝ M.LState : ℝ) - 1 = d + 1 + 1 := by
    rw [hd, Module.finrank_prod]; push_cast; ring
  rw [hdim]
  have hB : μH[d] {z ∈ M.incomingSingular | ¬ M.GoodIncoming z} = 0 :=
    Badi.bad_incoming_null hν hN hM hA
  set B := {z ∈ M.incomingSingular | ¬ M.GoodIncoming z}
  have hprod : μH[d + 1 + 1] ((B ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) = 0 :=
    Ssnu.ssnu_prod_null (by linarith) (Ssnu.ssnu_prod_null hd0 hB)
  have hiso : Isometry fun x : M.LState => ((x.1, x.2.1) : Conf ι ν × Conf ι ν) :=
    isometry_id.prodMap isometry_subtypeVal
  rw [← hiso.hausdorffMeasure_image (Or.inl (by linarith))]
  have hcs : ∀ cs : List M.Contact, μH[d + 1 + 1] (Ssnu.ssnuMap cs ''
      {p ∈ (B ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ) |
        DifferentiableAt ℝ (Ssnu.ssnuMap cs) p}) = 0 := by
    intro cs
    refine Ssnu.ssnu_image_null ?_ (by linarith) (measure_mono_null (sep_subset _ _) hprod)
    rintro p ⟨-, hp⟩
    exact hp
  refine measure_mono_null ?_ (measure_iUnion_null hcs)
  rintro _ ⟨x, ⟨⟨hx, s, l, h, -⟩, hbad⟩, rfl⟩
  have hV : x.2.1 ≠ 0 := fun h0 => hx.2 (Subtype.ext h0)
  set μ := (M.massNorm x.2.1)⁻¹ with hμdef
  have hμ : 0 < μ := inv_pos.2 (Comp.comp_massNorm_pos hV)
  obtain ⟨h1, h2⟩ := Ssnu.ssnu_scale hμ l _ _ _ h
  have hz : ((endState x.1 x.2.1 s l).1, μ • (endState x.1 x.2.1 s l).2) ∈ B := by
    refine ⟨?_, fun hg => hbad ⟨s, l, h, itub_past_of_good hx h hμ hg⟩⟩
    rw [← h2]
    exact Ssnu.ssnu_endState_mem _ _ _ _ h1 (M.velSpace.smul_mem _ x.2.2) (Ssnu.ssnu_kinetic_unit hV)
  obtain ⟨h3, h4⟩ := Ssnu.ssnu_map_eq h
    (z := ((endState x.1 x.2.1 s l).1, μ • (endState x.1 x.2.1 s l).2)) (β := μ⁻¹)
    (by simp only; rw [smul_smul, inv_mul_cancel₀ hμ.ne', one_smul])
  exact mem_iUnion.2 ⟨l.map Prod.fst, ((_, μ⁻¹), s), ⟨⟨⟨hz, mem_univ _⟩, mem_univ _⟩, h4⟩, h3⟩

/-! ### The theorem -/

/-- The volume of the states that are near a state running into a singularity soon and near a state
whose orbit has no sufficient interval between the time `-L` and shortly before that singularity. -/
theorem insufficient_tube (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate)
    (hin : SemialgebraicGraphs) (hA : M.Ansatz) {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hcoll : M.CollisionBound N₀ ε₀) {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T)
    (N : ℕ) {ℓ₀ ℓ₁ : ℝ} (hℓ : 0 < ℓ₀) (B : ℝ) {b : ℝ} (hb : 0 < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ > (0 : ℝ), ∀ L ≥ L₀, ∃ ρ₀ > (0 : ℝ), ∀ ρ ∈ Ioo 0 ρ₀, (Measure.addHaar : Measure M.LState)
      {x ∈ Metric.closedBall 0 B | b ≤ M.massNorm x.2.1 ∧
        ∃ p ∈ M.singularSoon N ℓ₀ ℓ₁, dist x p ≤ ρ ∧
        ∃ (s : ℝ) (l : List (M.Contact × ℝ)), EndsSingular p.1 p.2.1 s l ∧
          ∃ (f : M.LState) (q v : ℝ → Conf ι ν), dist x f ≤ ρ ∧
            M.Through (Icc (-L) (totalTime s l - 1 / L)) q v f ∧
            ¬ ∃ a a', -L < a ∧ a' < totalTime s l - 1 / L ∧ M.SufficientOn q v a a'} ≤
        ENNReal.ofReal (ε * ρ) := by
  obtain ⟨S, k, hk, hS1, hS2, hS3, hS4, m, K, e, g, hg, hSg⟩ :=
    Defi.singularSoon_graphs (M := M) hν hN hin hT N (ℓ₁ := ℓ₁) hℓ (B + 1)
  obtain ⟨C, hC⟩ := itub_tube (Measure.addHaar : Measure M.LState) hS3 e g hg hSg
  let X : ℝ → ℝ → Set M.LState := fun L ρ => {x | ∃ p ∈ S, dist x p ≤ ρ ∧
    ∃ (s : ℝ) (l : List (M.Contact × ℝ)), EndsSingular p.1 p.2.1 s l ∧
      ∃ (f : M.LState) (q v : ℝ → Conf ι ν), dist x f ≤ ρ ∧
        M.Through (Icc (-L) (totalTime s l - 1 / L)) q v f ∧
        ¬ ∃ a a', -L < a ∧ a' < totalTime s l - 1 / L ∧ M.SufficientOn q v a a'}
  have hX : ∀ L ρ r x y, dist y x ≤ r → x ∈ X L ρ → y ∈ X L (ρ + r) := by
    rintro L ρ r x y hxy ⟨p, hp, h1, s, l, h2, f, q, v, h3, h4⟩
    exact ⟨p, hp, by linarith [dist_triangle y x p], s, l, h2, f, q, v,
      by linarith [dist_triangle y x f], h4⟩
  have hfin := itub_closure_finite hS3 e g hg hSg
  set η : Measure M.LState := (μH[(k : ℝ)]).restrict (closure S) with hη
  have : IsFiniteMeasure η := ⟨by rw [hη, Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  have hae : ∀ᵐ x ∂η, ∃ L₀ : ℝ, ∀ L ≥ L₀, x ∉ ⋂ ρ ∈ Ioi (0 : ℝ), X L ρ := by
    have h1 := itub_bad_null hν hN hM hA N ℓ₀ ℓ₁
    rw [hk, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h1
    rw [hη, ae_restrict_iff' isClosed_closure.measurableSet, ae_iff]
    refine measure_mono_null (fun x hx => ?_) (measure_union_null hS4 h1)
    rw [mem_ofPred_eq, Classical.not_imp] at hx
    by_cases hxS : x ∈ S
    · refine Or.inr ⟨hS2 hxS, fun ⟨s, l, h2, h3⟩ => hx.2 ?_⟩
      obtain ⟨L₀, hL₀⟩ := itub_good (hS2 hxS).1 h2 h3
      refine ⟨L₀, fun L hL hxZ => ?_⟩
      obtain ⟨ρ, hρ, h4⟩ := hL₀ L hL
      obtain ⟨p, -, h5, s', l', h6, f, q, v, h7, h8, h9⟩ := mem_iInter₂.1 hxZ ρ hρ
      exact h9 (h4 p f h5 h7 s' l' h6 q v h8)
    · exact Or.inl ⟨hx.1, hxS⟩
  have hC1 : (0 : ℝ) < C + 1 := by positivity
  obtain ⟨L₀, hL₀, hL⟩ := itub_large (fun L => (itub_isClosed (hX L)).measurableSet) hae
    (δ := ENNReal.ofReal (ε / (C + 1))) (ENNReal.ofReal_pos.2 (by positivity))
  refine ⟨L₀, hL₀, fun L hLL => ?_⟩
  have h1 := hL L hLL
  rw [hη, Measure.restrict_apply (itub_isClosed (hX L)).measurableSet, inter_comm] at h1
  have h2 := hC (X L) (hX L) (fun ρ x ⟨p, hp, h, _⟩ => ⟨p, hp, h⟩) (ENNReal.ofReal ε) (by
    refine (mul_le_mul_right h1.le _).trans_lt ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
    refine (ENNReal.ofReal_lt_ofReal_iff hε).2 ?_
    rw [← mul_div_assoc, div_lt_iff₀ hC1]
    nlinarith)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h2
  refine ⟨min u 1, lt_min hu one_pos, fun ρ hρ => (measure_mono ?_).trans
    ((hsub ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩).trans_eq ?_)⟩
  · rintro x ⟨hxB, -, p, hp, hxp, h⟩
    refine ⟨p, hS1 ⟨hp, ?_⟩, hxp, h⟩
    rw [Metric.mem_closedBall] at hxB ⊢
    linarith [dist_triangle_left p 0 x, hρ.2.trans_le (min_le_right u 1)]
  · rw [← ENNReal.ofReal_mul hρ.1.le, mul_comm]

end Tb74

alias insufficient_tube := Tb74.insufficient_tube

end Model

end HardBallsBox
