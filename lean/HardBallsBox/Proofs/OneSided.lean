-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.ReductionBase
public import HardBallsBox.Proofs.ExclusionBase
public import HardBallsBox.Proofs.ThinOrbit
public import HardBallsBox.Proofs.InsufficiencyWall
public import HardBallsBox.Proofs.Clusters
public import HardBallsBox.Proofs.Antipodal
public import HardBallsBox.Proofs.BalancedAll
public import HardBallsBox.Proofs.SignFlips
public import HardBallsBox.Proofs.Slices
public import HardBallsBox.Proofs.SingularChart
public import HardBallsBox.Proofs.OutgoingSufficient
public import HardBallsBox.Proofs.AvoidingVolume
public import HardBallsBox.Proofs.WithinBase
public import HardBallsBox.Proofs.BalancedNeutral
public import HardBallsBox.Proofs.BalancedWindow
public import HardBallsBox.Proofs.BaireWall
public import HardBallsBox.Proofs.ExactPrefix

/-!
# One-sided exclusion

Suppose that no state of an analytic hypersurface with a negative quadratic form has a sufficient
window in the future. A state of it with a rich word would, by the rank test and the exact locus
theorem, lead to a hypersurface that is locally exactly the set of the states without a window,
which is excluded. So no regular orbit from the hypersurface is rich. By Baire's theorem an open
part of the hypersurface consists of states whose symbols belong, after a fixed time, to one
alphabet that is not rich. Two clusters and antipodal parities are thin. Balanced parities lead to
a hypersurface of the smaller system, which has a state with a window, and the states with such
windows are thin.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal ContDiff

namespace Model

namespace Os19

/-! ### Hypersurfaces -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A linear map onto a coordinate space with a given line as kernel. -/
theorem os19_exists_projection [FiniteDimensional ℝ E] {ξ : E} (hξ : ξ ≠ 0) :
    ∃ (m : ℕ) (p : E →L[ℝ] (Fin m → ℝ)), Module.finrank ℝ E = m + 1 ∧
      Function.Surjective p ∧ p ξ = 0 := by
  have h1 : Module.finrank ℝ (E ⧸ Submodule.span ℝ {ξ}) + 1 = Module.finrank ℝ E := by
    have := Submodule.finrank_quotient_add_finrank (Submodule.span ℝ {ξ})
    rwa [finrank_span_singleton hξ] at this
  set m := Module.finrank ℝ (E ⧸ Submodule.span ℝ {ξ}) with hm
  let e : (E ⧸ Submodule.span ℝ {ξ}) ≃ₗ[ℝ] (Fin m → ℝ) := LinearEquiv.ofFinrankEq _ _ (by simp [hm])
  refine ⟨m, LinearMap.toContinuousLinearMap (e.toLinearMap.comp (Submodule.mkQ _)), h1.symm,
    ?_, ?_⟩
  · intro y
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective (Submodule.span ℝ {ξ}) (e.symm y)
    refine ⟨x, ?_⟩
    change e (Submodule.mkQ (Submodule.span ℝ {ξ}) x) = y
    rw [hx, e.apply_symm_apply]
  · change e (Submodule.mkQ (Submodule.span ℝ {ξ}) ξ) = 0
    rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_span_singleton_self ξ

/-- A part of a hypersurface near one of its regular points is not a null set. -/
theorem os19_hypersurface_pos [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {W : Set E} (hW : IsOpen W) {φ : E → ℝ} (hφ : AnalyticOnNhd ℝ φ W) {x₀ : E} (hx : x₀ ∈ W)
    (h0 : φ x₀ = 0) (hd : fderiv ℝ φ x₀ ≠ 0) {U : Set E} (hU : U ∈ 𝓝 x₀) :
    μH[(Module.finrank ℝ E : ℝ) - 1] {x ∈ W | φ x = 0 ∧ x ∈ U} ≠ 0 := by
  intro hnull
  obtain ⟨e, he⟩ : ∃ e, fderiv ℝ φ x₀ e ≠ 0 := by
    by_contra! h
    exact hd (ContinuousLinearMap.ext h)
  have he0 : e ≠ 0 := by
    rintro rfl
    exact he (map_zero _)
  obtain ⟨m, p, hm, hsurj, hpe⟩ := os19_exists_projection he0
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (hW.mem_nhds hx) hU)
  have hc : ∀ᶠ y in 𝓝 x₀, ContinuousAt φ y := by
    filter_upwards [hW.mem_nhds hx] with y hy using (hφ y hy).continuousAt
  have hN := locus_exists_zero_segment hc h0 (hφ x₀ hx).differentiableAt.hasFDerivAt he hρ
  have hsub : p '' {y | ∃ (x : E) (s : ℝ), y = x + s • e ∧ φ x = 0 ∧
      ∀ θ ∈ Icc (0 : ℝ) 1, x + (θ * s) • e ∈ Metric.ball x₀ ρ} ⊆
      p '' {x ∈ W | φ x = 0 ∧ x ∈ U} := by
    rintro _ ⟨y, ⟨x, s, rfl, hx0, hseg⟩, rfl⟩
    have h1 : x ∈ Metric.ball x₀ ρ := by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩
    exact ⟨x, ⟨(hball h1).1, hx0, (hball h1).2⟩, by
      rw [map_add, map_smul, hpe, smul_zero, add_zero]⟩
  have hopen : p '' {x ∈ W | φ x = 0 ∧ x ∈ U} ∈ 𝓝 (p x₀) :=
    mem_of_superset ((p.isOpenMap hsurj).image_mem_nhds hN) hsub
  have hdim : (Module.finrank ℝ E : ℝ) - 1 = m := by rw [hm]; push_cast; ring
  rw [hdim] at hnull
  have h2 := p.lipschitzWith.hausdorffMeasure_image_le (d := (m : ℝ)) (Nat.cast_nonneg m)
    {x ∈ W | φ x = 0 ∧ x ∈ U}
  rw [hnull, mul_zero, nonpos_iff_eq_zero] at h2
  have h3 : (μH[(m : ℝ)] : Measure (Fin m → ℝ)) = volume := by
    simpa using hausdorffMeasure_pi_real (ι := Fin m)
  rw [h3] at h2
  exact (Measure.measure_pos_of_mem_nhds volume hopen).ne' h2

/-- A function that vanishes on a short segment in the direction `ξ` has a vanishing derivative in
this direction. -/
theorem os19_fderiv_eq_zero {φ : E → ℝ} {x ξ : E} (hd : DifferentiableAt ℝ φ x) (h0 : φ x = 0)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ (x + t • ξ) = 0) : fderiv ℝ φ x ξ = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add x
  have h2 : HasDerivAt (fun t : ℝ => φ (x + t • ξ)) (fderiv ℝ φ x ξ) 0 := by
    have h3 : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • ξ) := by
      rw [zero_smul, add_zero]
      exact hd.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (l := φ) (f := fun t : ℝ => x + t • ξ) (0 : ℝ) h3 h1
  have h4 : HasDerivWithinAt (fun t : ℝ => φ (x + t • ξ)) 0 (Ioi 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ioi 0) (0 : ℝ)).congr_of_eventuallyEq h (by simp [h0])
  exact (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _ h2.hasDerivWithinAt h4

end General

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- A negative form is not zero. -/
theorem os19_negForm_ne_zero {L : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ} (h : M.NegForm L) : L ≠ 0 := by
  rintro rfl
  obtain ⟨z, w, hzw, h⟩ := h
  have h1 : (0 : ℝ) = M.massInner z w + M.massInner w 0 := h (w, 0)
  rw [mInner_zero_right, add_zero] at h1
  exact hzw.ne h1.symm

/-! ### Symbols after a given time -/

variable (M) in
/-- The interior states that follow a word with a symbol outside `P`. -/
@[expose] def os19Hit (P : Set M.Symbol) : Set (Conf ι ν × Conf ι ν) :=
  {x | M.UStrict x.1 ∧ ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows x.1 x.2 s l ∧
    ∃ a ∈ l, a.1.e ∉ P}

variable (M) in
/-- The interior states that follow, after a time larger than `a`, a word with a symbol outside
`P`. -/
@[expose] def os19Bad (P : Set M.Symbol) (a : ℝ) : Set (Conf ι ν × Conf ι ν) :=
  {x | M.UStrict x.1 ∧ ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows x.1 x.2 s l ∧
    a < totalTime s l ∧ endState x.1 x.2 s l ∈ os19Hit M P}

theorem os19_isOpen_hit (P : Set M.Symbol) : IsOpen (os19Hit M P) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx, s, l, hF, a, ha, haP⟩
  obtain ⟨F, -, -, hev⟩ := follows_persist_strict hF hx
  refine hev.mono ?_
  rintro y ⟨hy, s', l', hl, hF', -, -⟩
  have h1 : a.1 ∈ l'.map Prod.fst := hl ▸ List.mem_map_of_mem ha
  obtain ⟨b, hb, hba⟩ := List.mem_map.1 h1
  exact ⟨hy, s', l', hF', b, hb, by rw [hba]; exact haP⟩

theorem os19_isOpen_bad (P : Set M.Symbol) (a : ℝ) : IsOpen (os19Bad M P a) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx, s, l, hF, ha, hE⟩
  obtain ⟨F, hFd, hF0, hev⟩ := follows_persist_strict hF hx
  have h1 : ∀ᶠ y in 𝓝 x, F y ∈ os19Hit M P := by
    refine hFd.continuousAt.eventually ((os19_isOpen_hit P).mem_nhds ?_)
    rw [hF0]
    exact hE
  filter_upwards [hev, h1] with y ⟨hy, s', l', hl, hF', hT, hE'⟩ h2
  exact ⟨hy, s', l', hF', hT.symm ▸ ha, by rw [hE']; exact h2⟩

/-- A state without a word that has a symbol outside `P` uses only symbols of `P`. -/
theorem os19_within_of_notMem_hit {P : Set M.Symbol} {x : Conf ι ν × Conf ι ν} (hx : M.UStrict x.1)
    {q v : ℝ → Conf ι ν} (hq : M.OrbitOf (Ici 0) q v x) (h : x ∉ os19Hit M P) :
    M.symbolsOn (Ioi 0) q v ⊆ P := by
  rintro e ⟨τ, hτ, h1⟩
  by_contra heP
  obtain ⟨t, ht, hfree⟩ := stab_exists_free_between hq.1 (le_of_lt hτ) (lt_add_one τ)
  obtain ⟨s, l, hF, hT, -⟩ := Wmea.exists_word hx hq (lt_trans hτ ht.1) hfree
  obtain ⟨a, ha, rfl⟩ := (Wmea.word_symbols hx hq hF e).1 ⟨τ, ⟨hτ, hT.symm ▸ ht.1.le⟩, h1⟩
  exact h ⟨hx, s, l, hF, a, ha, heP⟩

/-- The orbit of a state from a later free time on. -/
theorem os19_shift_orbit {x : Conf ι ν × Conf ι ν} {q v : ℝ → Conf ι ν}
    (hq : M.OrbitOf (Ici 0) q v x) {t : ℝ} (ht : 0 ≤ t) :
    M.OrbitOf (Ici 0) (shift q t) (shift v t) (q t, v t) :=
  ⟨hq.1.stab_shift ht, by rw [stab_shift_zero, stab_shift_zero]⟩

theorem os19_symbols_shift {x : Conf ι ν × Conf ι ν} {q v : ℝ → Conf ι ν}
    (hq : M.OrbitOf (Ici 0) q v x) {t : ℝ} (ht : 0 ≤ t) :
    M.symbolsOn (Ioi 0) (shift q t) (shift v t) = M.symbolsOn (Ioi t) q v := by
  ext e
  rw [mem_symbolsOn_iff (hq.1.stab_shift ht) Ioi_subset_Ici_self e,
    mem_symbolsOn_iff hq.1 (J := Ioi t) (fun u hu => ht.trans (le_of_lt hu)) e]
  constructor
  · rintro ⟨τ, hτ, c, hc, h1⟩
    exact ⟨t + τ, lt_add_of_pos_right _ hτ, c, hc, h1⟩
  · rintro ⟨τ, hτ, c, hc, h1⟩
    refine ⟨τ - t, sub_pos.2 hτ, c, hc, ?_⟩
    change ‖c.rel (q (t + (τ - t)))‖ = _
    rw [add_sub_cancel]
    exact h1

/-- When the symbols of the orbit belong to `P` after the time `a`, then there is no word with
another symbol after this time. -/
theorem os19_notMem_bad {P : Set M.Symbol} {x : Conf ι ν × Conf ι ν} {q v : ℝ → Conf ι ν}
    (hq : M.OrbitOf (Ici 0) q v x) {a a' : ℝ} (haa : a ≤ a')
    (ha : M.symbolsOn (Ioi a) q v ⊆ P) : x ∉ os19Bad M P a' := by
  rintro ⟨hx, s, l, hF, hT, hy, s', l', hF', c, hc, hcP⟩
  have hT0 := hF.totalTime_pos
  have hE : endState x.1 x.2 s l = (q (totalTime s l), v (totalTime s l)) := by
    obtain ⟨hreg, rfl⟩ := hq
    exact hF.stab_endState_eq (fun τ hτ => hreg τ hτ.1) hx
  rw [hE] at hy hF'
  have h1 := (Wmea.word_symbols hy (os19_shift_orbit hq hT0.le) hF' c.1.e).2 ⟨c, hc, rfl⟩
  have h2 : c.1.e ∈ M.symbolsOn (Ioi 0) (shift q (totalTime s l)) (shift v (totalTime s l)) := by
    obtain ⟨τ, hτ, h3⟩ := h1
    exact ⟨τ, hτ.1, h3⟩
  rw [os19_symbols_shift hq hT0.le] at h2
  obtain ⟨τ, hτ, h3⟩ := h2
  exact hcP (ha ⟨τ, (haa.trans_lt hT).trans hτ, h3⟩)

/-- Without such words the symbols belong to `P` after each later free time. -/
theorem os19_symbols_of_notMem_bad {P : Set M.Symbol} {x : Conf ι ν × Conf ι ν}
    (hx : M.UStrict x.1) {q v : ℝ → Conf ι ν} (hq : M.OrbitOf (Ici 0) q v x) {a : ℝ}
    (h : x ∉ os19Bad M P a) : ∃ t > a, 0 < t ∧ M.IsFree q t ∧ M.symbolsOn (Ioi t) q v ⊆ P := by
  obtain ⟨t, ht, hfree⟩ := stab_exists_free_between hq.1 (le_max_right a 0)
    (lt_add_one (max a 0))
  have ht0 : 0 < t := (le_max_right a 0).trans_lt ht.1
  have hta : a < t := (le_max_left a 0).trans_lt ht.1
  refine ⟨t, hta, ht0, hfree, ?_⟩
  obtain ⟨s, l, hF, hT, hE⟩ := Wmea.exists_word hx hq ht0 hfree
  rw [← os19_symbols_shift hq ht0.le]
  refine os19_within_of_notMem_hit (x := (q t, v t)) (hfree.stab_strict hq.1 ht0.le)
    (os19_shift_orbit hq ht0.le) fun h1 => h ⟨hx, s, l, hF, hT.symm ▸ hta, ?_⟩
  rw [hE]
  exact h1

/-! ### Sufficient windows -/

section Window

variable [Nonempty ι]

theorem os19_internal_common (b : EuclideanSpace ℝ (Fin ν)) :
    M.internalFun (Avoi.common M b) = 0 := by
  have hm : (∑ j, M.mass j) ≠ 0 :=
    (Finset.sum_pos (fun i _ => M.mass_pos i) Finset.univ_nonempty).ne'
  ext i s
  change Avoi.common M b i s - (if s ∈ M.box then 0 else
    (∑ j, M.mass j * Avoi.common M b j s) / ∑ j, M.mass j) = 0
  simp only [Avoi.common_apply]
  by_cases hs : s ∈ M.box
  · simp [hs]
  · simp only [hs, ite_false, ← Finset.sum_mul]
    rw [mul_div_cancel_left₀ _ hm, sub_self]

theorem os19_internal_add (V W : Conf ι ν) :
    M.internalFun (V + W) = M.internalFun V + M.internalFun W := by
  have h := congrArg (fun y : M.LState => (y.2 : Conf ι ν))
    ((Avoi.restLin M).map_add ((0 : Conf ι ν), V) ((0 : Conf ι ν), W))
  exact h

/-- Changes of the speed, common translations and common drifts preserve sufficient windows. -/
theorem os19_window_move {q V : Conf ι ν} (h : M.HasWindow (q, V)) {μ : ℝ} (hμ : 0 < μ)
    (a b : EuclideanSpace ℝ (Fin ν)) :
    M.HasWindow (q + Avoi.common M a, μ • V + Avoi.common M b) := by
  obtain ⟨s, l, hF, hn⟩ := h
  have hk : Final.NoncNull M (Avoi.common M b) := fun e => Avoi.relVel_common e b
  have hk' : Final.NoncNull M (Avoi.common M a) := fun e => Avoi.relVel_common e a
  obtain ⟨h1, h2⟩ := Final.nonc_follows hμ l q V s _ _ hk hk' hF
  refine ⟨s / μ, Final.noncScale μ l, h1, ?_⟩
  simp only at hn ⊢
  rw [h2, Final.nonc_neutral hμ.ne' hk, hn, os19_internal_add, os19_internal_common, add_zero,
    Avog.internalFun_smul, Submodule.span_singleton_smul_eq (IsUnit.mk0 μ hμ.ne')]

theorem os19_window_common {q V : Conf ι ν} (a b : EuclideanSpace ℝ (Fin ν)) :
    M.HasWindow (q + Avoi.common M a, V + Avoi.common M b) ↔ M.HasWindow (q, V) := by
  constructor
  · intro h
    have h1 := os19_window_move h one_pos (-a) (-b)
    simpa using h1
  · intro h
    have h1 := os19_window_move h one_pos a b
    simpa using h1

/-- A free flight before a sufficient window. -/
theorem os19_window_prolong {q V : Conf ι ν} {t : ℝ} (ht : 0 < t)
    (hfree : ∀ u ∈ Ioc 0 t, M.UStrict (q + u • V)) (h : M.HasWindow (q + t • V, V)) :
    M.HasWindow (q, V) := by
  obtain ⟨s, l, hF, hn⟩ := h
  refine ⟨t + s, l, (Follows.prolong ht hfree hF).1, ?_⟩
  simp only at hn ⊢
  rw [Rfam.wordOf_prolong]
  exact hn

/-- A window can be started a little later. -/
theorem os19_window_advance {q V : Conf ι ν} (h : M.HasWindow (q, V)) :
    ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, M.UStrict (q + t • V) ∧ M.HasWindow (q + t • V, V) := by
  obtain ⟨s, l, hF, hn⟩ := h
  refine ⟨s, hF.pos, fun t ht => ⟨Rfam.follows_free hF t ht, ?_⟩⟩
  obtain ⟨h1, -, h3⟩ := Rfam.follows_advance ht.1 ht.2 hF
  refine ⟨s - t, l, h1, ?_⟩
  simp only at hn ⊢
  rw [h3]
  exact hn

variable (M) in
/-- The states that follow a word and move relative to the common drift. -/
@[expose] def os19Dom {n : ℕ} (cs : Fin n → M.Contact) : Set (Conf ι ν × Conf ι ν) :=
  {x | FollowsWord cs x ∧ M.internalFun x.2 ≠ 0}

theorem os19_isOpen_dom {n : ℕ} (cs : Fin n → M.Contact) : IsOpen (os19Dom M cs) :=
  (isOpen_followsWord cs).inter
    (isOpen_ne.preimage ((Bneu.bneu_internal_continuous M).comp continuous_snd))

theorem os19_one_le {n : ℕ} {cs : Fin n → M.Contact} {x : Conf ι ν × Conf ι ν}
    (hx : x ∈ os19Dom M cs) : 1 ≤ neutralDim cs x := by
  obtain ⟨h1, h2⟩ := hx
  have h3 : Rfam.SameRel M x.2 (M.internalFun x.2) := fun e =>
    (Bneu.bneu_internal_sameRel M x.2 e).symm
  obtain ⟨-, h4⟩ := Rfam.followsWord_congr (q := x.1) h3 h1
  have h5 : neutralDim cs x = neutralDim cs (x.1, M.internalFun x.2) := h4.symm
  rw [h5]
  exact Outs.outs_one_le_neutralDim cs (Bneu.bneu_internal_mem M x.2) h2

/-- One analytic function tests whether the neutral space is larger than a line. -/
theorem os19_test {n : ℕ} (cs : Fin n → M.Contact) :
    ∃ g : Conf ι ν × Conf ι ν → ℝ, AnalyticOnNhd ℝ g (os19Dom M cs) ∧
      ∀ x ∈ os19Dom M cs, g x = 0 ↔ 1 < neutralDim cs x :=
  Exact.exactPrefix_test cs (U := os19Dom M cs) (fun _ hx => hx.1) le_rfl fun _ hx => os19_one_le hx

theorem os19_window_of_dim {n : ℕ} {cs : Fin n → M.Contact} {x : Conf ι ν × Conf ι ν}
    (hx : x ∈ os19Dom M cs) (h : neutralDim cs x = 1) : M.HasWindow x := by
  obtain ⟨-, s, l, hF, hl⟩ := id hx.1
  refine ⟨s, l, hF, ?_⟩
  rw [← vneutral_pmap cs hx.1 hF hl]
  exact Bneu.bneu_span (p := x.1) (V := x.2) hx.1 h hx.2

theorem os19_dim_of_window (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {x : Conf ι ν × Conf ι ν}
    (hx : M.UStrict x.1) (h : M.HasWindow x) :
    ∃ (n : ℕ) (cs : Fin n → M.Contact), x ∈ os19Dom M cs ∧ neutralDim cs x = 1 := by
  have h0 : M.internalFun x.2 ≠ 0 := by
    intro h1
    have h2 := Avog.speed_pos_of_window hν hN h
    rw [speed, h1, massNorm, mInner_zero_left, Real.sqrt_zero] at h2
    exact lt_irrefl _ h2
  obtain ⟨s, l, hF, hn⟩ := h
  have hl : l.map Prod.fst = List.ofFn (l.map Prod.fst).get := (List.ofFn_get _).symm
  have hw : FollowsWord (l.map Prod.fst).get x := ⟨hx, s, l, hF, hl⟩
  refine ⟨_, (l.map Prod.fst).get, ⟨hw, h0⟩, ?_⟩
  unfold neutralDim
  rw [vneutral_pmap _ hw hF hl, hn, finrank_span_singleton h0]

/-- The interior states with a sufficient window form an open set. -/
theorem os19_isOpen_window (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) :
    IsOpen {x : Conf ι ν × Conf ι ν | M.UStrict x.1 ∧ M.HasWindow x} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx, h⟩
  obtain ⟨n, cs, hD, h1⟩ := os19_dim_of_window hν hN hx h
  obtain ⟨g, hg, hgz⟩ := os19_test cs
  have hgx : g x ≠ 0 := fun h2 => by
    have := (hgz x hD).1 h2
    omega
  filter_upwards [(os19_isOpen_dom cs).mem_nhds hD, (hg x hD).continuousAt.eventually_ne hgx]
    with y hy hgy
  refine ⟨hy.1.1, os19_window_of_dim hy (le_antisymm (not_lt.1 fun h2 => ?_) (os19_one_le hy))⟩
  exact hgy ((hgz y hy).2 h2)

end Window

/-! ### The exact locus is excluded -/

section Wall

variable [Nonempty ι]

theorem os19_inner_common (z : Conf ι ν) (b : EuclideanSpace ℝ (Fin ν)) :
    M.massInner z (Avoi.common M b) =
      ∑ s, (if s ∈ M.box then 0 else b s) * ∑ i, M.mass i * z i s := by
  unfold massInner
  simp only [PiLp.inner_apply, Avoi.common_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem os19_inner_common_eq_zero {z : Conf ι ν} (hz : z ∈ M.velSpace)
    (b : EuclideanSpace ℝ (Fin ν)) : M.massInner z (Avoi.common M b) = 0 := by
  rw [os19_inner_common]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : s ∈ M.box
  · simp [hs]
  · rw [hz s hs, mul_zero]

theorem os19_mem_velSpace {z : Conf ι ν}
    (h : ∀ b, M.massInner z (Avoi.common M b) = 0) : z ∈ M.velSpace := by
  intro s hs
  have h1 := h (EuclideanSpace.single s 1)
  rw [os19_inner_common, Finset.sum_eq_single s] at h1
  · simpa [hs] using h1
  · intro t _ ht
    simp [ht]
  · intro h2
    exact absurd (Finset.mem_univ s) h2

/-- The derivative of the function of a hypersurface that is exactly the set of the states without a
sufficient window vanishes in the directions in which no window is gained. -/
theorem os19_dir {W : Set (Conf ι ν × Conf ι ν)} (hW : IsOpen W) {φ : Conf ι ν × Conf ι ν → ℝ}
    (hiff : ∀ x ∈ W, φ x = 0 ↔ ¬ M.HasWindow x) {x : Conf ι ν × Conf ι ν} (hx : x ∈ W)
    (hφ : DifferentiableAt ℝ φ x) (hx0 : φ x = 0) (ξ : Conf ι ν × Conf ι ν)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), M.HasWindow (x + t • ξ) → M.HasWindow x) :
    fderiv ℝ φ x ξ = 0 := by
  refine os19_fderiv_eq_zero hφ hx0 ?_
  have h2 : Continuous (fun t : ℝ => x + t • ξ) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h3 : x + (0 : ℝ) • ξ ∈ W := by rw [zero_smul, add_zero]; exact hx
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • ξ ∈ W :=
    (h2.continuousAt.eventually (hW.mem_nhds h3)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h, h1] with t ht ht1
  exact (hiff _ ht1).2 fun h2 => (hiff x hx).1 hx0 (ht h2)

theorem os19_dir_common (x : Conf ι ν × Conf ι ν) (a b : EuclideanSpace ℝ (Fin ν)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), M.HasWindow (x + t • (Avoi.common M a, Avoi.common M b)) →
      M.HasWindow x := by
  refine Eventually.of_forall fun t h => ?_
  have h2 : x + t • (Avoi.common M a, Avoi.common M b) =
      (x.1 + Avoi.common M (t • a), x.2 + Avoi.common M (t • b)) := by
    rw [map_smul, map_smul]
    rfl
  rw [h2] at h
  exact (os19_window_common _ _).1 h

theorem os19_dir_speed (x : Conf ι ν × Conf ι ν) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), M.HasWindow (x + t • ((0 : Conf ι ν), x.2)) → M.HasWindow x := by
  filter_upwards [self_mem_nhdsWithin] with t ht h
  have ht' : (0 : ℝ) < 1 + t := add_pos one_pos ht
  have h4 : x + t • ((0 : Conf ι ν), x.2) = (x.1, (1 + t) • x.2) := by
    rw [add_smul, one_smul]
    refine Prod.ext ?_ rfl
    change x.1 + t • (0 : Conf ι ν) = x.1
    rw [smul_zero, add_zero]
  rw [h4] at h
  have h5 := Avog.hasWindow_speed h (inv_pos.2 ht')
  rw [smul_smul, inv_mul_cancel₀ ht'.ne', one_smul] at h5
  exact h5

theorem os19_dir_flight {W : Set (Conf ι ν × Conf ι ν)} (hW : IsOpen W)
    (hWs : ∀ x ∈ W, M.UStrict x.1) {x : Conf ι ν × Conf ι ν} (hx : x ∈ W) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), M.HasWindow (x + t • (x.2, (0 : Conf ι ν))) → M.HasWindow x := by
  have h1 : ∀ t : ℝ, x + t • (x.2, (0 : Conf ι ν)) = (x.1 + t • x.2, x.2) := by
    intro t
    refine Prod.ext rfl ?_
    change x.2 + t • (0 : Conf ι ν) = x.2
    rw [smul_zero, add_zero]
  have h2 : Continuous (fun t : ℝ => x + t • (x.2, (0 : Conf ι ν))) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h3 : x + (0 : ℝ) • (x.2, (0 : Conf ι ν)) ∈ W := by rw [zero_smul, add_zero]; exact hx
  obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff.1 (h2.continuousAt.eventually (hW.mem_nhds h3))
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht h
  rw [h1] at h
  refine os19_window_prolong (q := x.1) (V := x.2) ht.1 (fun u hu => ?_) h
  have h5 : dist u 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
    exact hu.2.trans_lt ht.2
  have h6 := hWs _ (h4 h5)
  rw [h1] at h6
  exact h6

/-- The conormals of a hypersurface that is exactly the set of the states without a sufficient
window are orthogonal to the velocity and to the common translations and drifts. -/
theorem os19_conormal {W : Set (Conf ι ν × Conf ι ν)} (hW : IsOpen W)
    (hWs : ∀ x ∈ W, M.UStrict x.1) {φ : Conf ι ν × Conf ι ν → ℝ}
    (hiff : ∀ x ∈ W, φ x = 0 ↔ ¬ M.HasWindow x) {x : Conf ι ν × Conf ι ν} (hx : x ∈ W)
    (hφ : DifferentiableAt ℝ φ x) (hx0 : φ x = 0) {z w : Conf ι ν}
    (hzd : ∀ ξ : Conf ι ν × Conf ι ν, fderiv ℝ φ x ξ = M.massInner z ξ.1 + M.massInner w ξ.2) :
    z ∈ M.velSpace ∧ w ∈ M.velSpace ∧ M.massInner z x.2 = 0 ∧ M.massInner w x.2 = 0 := by
  have hc : Avoi.common M 0 = 0 := map_zero (Avoi.common M)
  have h1 : ∀ a b, M.massInner z (Avoi.common M a) + M.massInner w (Avoi.common M b) = 0 := by
    intro a b
    have h := os19_dir hW hiff hx hφ hx0 (Avoi.common M a, Avoi.common M b)
      (os19_dir_common x a b)
    rw [hzd] at h
    exact h
  have h2 : M.massInner z x.2 = 0 := by
    have h := os19_dir hW hiff hx hφ hx0 (x.2, (0 : Conf ι ν)) (os19_dir_flight hW hWs hx)
    rw [hzd] at h
    change M.massInner z x.2 + M.massInner w 0 = 0 at h
    rwa [mInner_zero_right, add_zero] at h
  have h3 : M.massInner w x.2 = 0 := by
    have h := os19_dir hW hiff hx hφ hx0 ((0 : Conf ι ν), x.2) (os19_dir_speed x)
    rw [hzd] at h
    change M.massInner z 0 + M.massInner w x.2 = 0 at h
    rwa [mInner_zero_right, zero_add] at h
  refine ⟨os19_mem_velSpace fun a => ?_, os19_mem_velSpace fun b => ?_, h2, h3⟩
  · have h4 := h1 a 0
    rwa [hc, mInner_zero_right, add_zero] at h4
  · have h4 := h1 0 b
    rwa [hc, mInner_zero_right, zero_add] at h4

variable (M) in
/-- The lifted states with a given common drift. -/
@[expose] noncomputable def os19Lift (m : EuclideanSpace ℝ (Fin ν)) (x : M.LState) :
    Conf ι ν × Conf ι ν := Outs.outsIncl M x + ((0 : Conf ι ν), Avoi.common M m)

theorem os19_lift_apply (m : EuclideanSpace ℝ (Fin ν)) (x : M.LState) :
    os19Lift M m x = (x.1, x.2.1 + Avoi.common M m) := by
  refine Prod.ext ?_ rfl
  change x.1 + 0 = x.1
  rw [add_zero]

theorem os19_lift_contDiff (m : EuclideanSpace ℝ (Fin ν)) : ContDiff ℝ ω (os19Lift M m) :=
  ContDiff.add (Outs.outsIncl M).contDiff contDiff_const

theorem os19_lift_fderiv (m : EuclideanSpace ℝ (Fin ν)) (x : M.LState) :
    HasFDerivAt (os19Lift M m) (Outs.outsIncl M) x :=
  HasFDerivAt.add_const _ (Outs.outsIncl M).hasFDerivAt

theorem os19_lift_window (m : EuclideanSpace ℝ (Fin ν)) (x : M.LState) :
    M.HasWindow (os19Lift M m x) ↔ M.HasWindow (x.1, x.2.1) := by
  have h1 := os19_window_common (M := M) (q := x.1) (V := x.2.1) 0 m
  rw [map_zero, add_zero] at h1
  rw [os19_lift_apply]
  exact h1

/-- A hypersurface with a negative quadratic form that is exactly the set of the states without a
sufficient window gives such a hypersurface of lifted states. -/
theorem os19_wall_of_locus {W : Set (Conf ι ν × Conf ι ν)} (hW : IsOpen W)
    (hWs : ∀ x ∈ W, M.UStrict x.1) {φ : Conf ι ν × Conf ι ν → ℝ} (hφ : AnalyticOnNhd ℝ φ W)
    (hd : ∀ x ∈ W, φ x = 0 → M.NegForm (fderiv ℝ φ x))
    (hiff : ∀ x ∈ W, φ x = 0 ↔ ¬ M.HasWindow x) {x₁ : Conf ι ν × Conf ι ν} (hx₁ : x₁ ∈ W)
    (h0 : φ x₁ = 0) (hv : M.internalFun x₁.2 ≠ 0) :
    ∃ (W' : Set M.LState) (φ' : M.LState → ℝ), M.IsInsufficiencyWall W' φ' := by
  obtain ⟨m, hm⟩ := Avoi.internal_add_common (M := M) x₁.2
  have hy : os19Lift M m (x₁.1, M.internal x₁.2) = x₁ := by
    rw [os19_lift_apply]
    exact Prod.ext rfl hm.symm
  refine ⟨os19Lift M m ⁻¹' W ∩ {x | x.2 ≠ 0}, fun x : M.LState => φ (os19Lift M m x),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hW.preimage (os19_lift_contDiff (M := M) m).continuous).inter
      (isOpen_ne.preimage continuous_snd)
  · rintro x ⟨hx, hx2⟩
    have h1 := hWs _ hx
    rw [os19_lift_apply] at h1
    exact ⟨h1, hx2⟩
  · rintro x ⟨hx, -⟩
    have h1 : AnalyticAt ℝ (fun x : M.LState => φ (os19Lift M m x)) x :=
      AnalyticAt.comp (g := φ) (f := os19Lift M m) (hφ _ hx)
        (os19_lift_contDiff (M := M) m).contDiffAt.analyticAt
    exact h1.contDiffAt.contDiffWithinAt
  · refine ⟨(x₁.1, M.internal x₁.2), ⟨?_, fun h1 => hv (congrArg Subtype.val h1)⟩, ?_⟩
    · change os19Lift M m (x₁.1, M.internal x₁.2) ∈ W
      rw [hy]
      exact hx₁
    · rw [hy]
      exact h0
  · rintro x ⟨hx, -⟩ hx0
    obtain ⟨z, w, hzw, hzd⟩ := hd _ hx hx0
    have hdf := (hφ _ hx).differentiableAt
    obtain ⟨hz, hw, h1, h2⟩ := os19_conormal hW hWs hiff hx hdf hx0 hzd
    have h4 : ∀ u ∈ M.velSpace, M.massInner u (os19Lift M m x).2 = M.massInner u x.2.1 := by
      intro u hu
      rw [os19_lift_apply, mInner_add_right, os19_inner_common_eq_zero hu, add_zero]
    refine ⟨z, hz, w, hw, hzw, by rw [← h4 z hz, h1], by rw [← h4 w hw, h2], fun ξ => ?_⟩
    have h5 : HasFDerivAt (fun x : M.LState => φ (os19Lift M m x)) _ x :=
      HasFDerivAt.comp x hdf.hasFDerivAt (os19_lift_fderiv m x)
    rw [h5.fderiv]
    exact hzd (Outs.outsIncl M ξ)
  · rintro x ⟨hx, -⟩
    exact (hiff _ hx).trans (not_congr (os19_lift_window m x))

/-- On a hypersurface with a negative quadratic form without sufficient windows no state has a word
whose neutral space is a line for states arbitrarily near. -/
theorem os19_no_rich_word
    (hwall : ¬ ∃ (W : Set M.LState) (φ : M.LState → ℝ), M.IsInsufficiencyWall W φ)
    {W : Set (Conf ι ν × Conf ι ν)} (hW : IsOpen W) (hWs : ∀ x ∈ W, M.UStrict x.1)
    {φ : Conf ι ν × Conf ι ν → ℝ} (hφ : AnalyticOnNhd ℝ φ W)
    (hd : ∀ x ∈ W, φ x = 0 → M.NegForm (fderiv ℝ φ x))
    (hno : ∀ x ∈ W, φ x = 0 → ¬ M.HasWindow x) {x₀ : Conf ι ν × Conf ι ν} (hx₀ : x₀ ∈ W)
    (h0 : φ x₀ = 0) {n : ℕ} {cs : Fin n → M.Contact} (hD : x₀ ∈ os19Dom M cs)
    (hfr : ∃ᶠ y in 𝓝 x₀, neutralDim cs y = 1) : False := by
  obtain ⟨g, hg, hgz⟩ := os19_test cs
  have hU : IsOpen (W ∩ os19Dom M cs) := hW.inter (os19_isOpen_dom cs)
  have hz : ∀ x ∈ W ∩ os19Dom M cs, φ x = 0 → g x = 0 := by
    intro x hx hx0
    refine (hgz x hx.2).2 (lt_of_le_of_ne (os19_one_le hx.2) fun h1 => ?_)
    exact hno x hx.1 hx0 (os19_window_of_dim hx.2 h1.symm)
  have hne : ∃ᶠ x in 𝓝 x₀, g x ≠ 0 := by
    refine (hfr.and_eventually ((os19_isOpen_dom cs).mem_nhds hD)).mono ?_
    rintro y ⟨h1, h2⟩ h3
    have := (hgz y h2).1 h3
    omega
  obtain ⟨x₁, ⟨hx₁0, hex⟩, hx₁⟩ := ((exists_exact_locus hU (hφ.mono inter_subset_left)
    (hg.mono inter_subset_right) ⟨hx₀, hD⟩ h0 (os19_negForm_ne_zero (hd x₀ hx₀ h0)) hz
      hne).and_eventually (hU.mem_nhds ⟨hx₀, hD⟩)).exists
  obtain ⟨W₁, hW₁sub, hW₁, hx₁W⟩ := mem_nhds_iff.1 (inter_mem hex (hU.mem_nhds hx₁))
  refine hwall (os19_wall_of_locus hW₁ (fun x hx => hWs x (hW₁sub hx).2.1)
    (hφ.mono fun x hx => (hW₁sub hx).2.1) (fun x hx => hd x (hW₁sub hx).2.1) (fun x hx => ?_)
    hx₁W hx₁0 hx₁.2.2)
  obtain ⟨h1, h2, h3⟩ := hW₁sub hx
  refine ⟨hno x h2, fun h4 => h1 ?_⟩
  refine (hgz x h3).2 (lt_of_le_of_ne (os19_one_le h3) fun h5 => ?_)
  exact h4 (os19_window_of_dim h3 h5.symm)

end Wall

/-! ### Passage to a later time -/

/-- The end states of a word, from the states of an analytic hypersurface with a negative quadratic
form, contain such a hypersurface. -/
theorem os19_push [Nonempty ι] {W : Set (Conf ι ν × Conf ι ν)} (hW : IsOpen W)
    {φ : Conf ι ν × Conf ι ν → ℝ} (hφ : AnalyticOnNhd ℝ φ W)
    (hd : ∀ x ∈ W, φ x = 0 → M.NegForm (fderiv ℝ φ x)) {x₁ : Conf ι ν × Conf ι ν} (hx₁W : x₁ ∈ W)
    (hx₁0 : φ x₁ = 0) (hx₁s : M.UStrict x₁.1) {s₁ : ℝ} {l₁ : List (M.Contact × ℝ)}
    (hF₁ : Follows x₁.1 x₁.2 s₁ l₁) :
    ∃ (W' : Set (Conf ι ν × Conf ι ν)) (ψ : Conf ι ν × Conf ι ν → ℝ), IsOpen W' ∧
      (∀ y ∈ W', M.UStrict y.1) ∧ AnalyticOnNhd ℝ ψ W' ∧
      (∀ y ∈ W', ψ y = 0 → M.NegForm (fderiv ℝ ψ y)) ∧ (∃ y ∈ W', ψ y = 0) ∧
      ∀ y ∈ W', ∃ x ∈ W, φ x = ψ y ∧ M.UStrict x.1 ∧ ∃ (s' : ℝ) (l' : List (M.Contact × ℝ)),
        Follows x.1 x.2 s' l' ∧ totalTime s' l' = totalTime s₁ l₁ ∧
          endState x.1 x.2 s' l' = y := by
  set E : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν :=
    fun y => Twop.endFun (l₁.map Prod.fst) (y, totalTime s₁ l₁) with hEdef
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hEs : ContDiffAt ℝ ω E x₁ :=
    ContDiffAt.comp x₁ (g := Twop.endFun (l₁.map Prod.fst))
      (f := fun y : Conf ι ν × Conf ι ν => (y, totalTime s₁ l₁))
      (Wmea.analytic_endFun l₁ _ _ _ hF₁ _) (contDiffAt_id.prodMk contDiffAt_const)
  have hev := Wmea.eventually_end hx₁s hF₁
  obtain ⟨-, s₂, l₂, hF₂, hT₂, hE₂, hD₂⟩ := hev.self_of_nhds
  obtain ⟨rfl, rfl⟩ := hF₂.stab_unique _ _ _ _ _ _ hF₁ hT₂
  let e' : (Conf ι ν × Conf ι ν) ≃L[ℝ] (Conf ι ν × Conf ι ν) :=
    (LinearEquiv.ofInjectiveEndo _ (tangentMap_injective hF₁)).toContinuousLinearEquiv
  have he' : (e' : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν)) =
      LinearMap.toContinuousLinearMap (tangentMap x₁.1 x₁.2 s₂ l₂) :=
    ContinuousLinearMap.ext fun y => rfl
  have hGd : HasFDerivAt E (e' : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν)) x₁ := by
    rw [he']
    exact hD₂
  let e := hEs.toOpenPartialHomeomorph E hGd hω
  have hx₁e : x₁ ∈ e.source := hEs.mem_toOpenPartialHomeomorph_source hGd hω
  have hsymm : ContDiffAt ℝ ω e.symm (E x₁) := hEs.to_localInverse hGd hω
  set x₀ := E x₁ with hx₀
  have hex₀ : e.symm x₀ = x₁ := e.left_inv hx₁e
  have hxt : x₀ ∈ e.target := e.map_source hx₁e
  set Good : Set (Conf ι ν × Conf ι ν) := {y | M.UStrict y.1 ∧ ∃ (s' : ℝ)
    (l' : List (M.Contact × ℝ)), Follows y.1 y.2 s' l' ∧ totalTime s' l' = totalTime s₂ l₂ ∧
      endState y.1 y.2 s' l' = E y ∧
      HasFDerivAt E (LinearMap.toContinuousLinearMap (tangentMap y.1 y.2 s' l')) y} with hGood
  have hGoodn : Good ∈ 𝓝 x₁ := hev
  have hnear : ∀ᶠ y in 𝓝 x₀, y ∈ e.target ∧ e.symm y ∈ W ∧ e.symm y ∈ Good ∧
      AnalyticAt ℝ e.symm y := by
    have h1 : Tendsto e.symm (𝓝 x₀) (𝓝 x₁) := by
      have := hsymm.continuousAt.tendsto
      rwa [hex₀] at this
    exact (show ∀ᶠ y in 𝓝 x₀, y ∈ e.target from e.open_target.mem_nhds hxt).and
      ((show ∀ᶠ y in 𝓝 x₀, e.symm y ∈ W from h1.eventually (hW.mem_nhds hx₁W)).and
        ((show ∀ᶠ y in 𝓝 x₀, e.symm y ∈ Good from h1.eventually hGoodn).and
          hsymm.analyticAt.eventually_analyticAt))
  obtain ⟨W', hW'sub, hW', hx₀W'⟩ := mem_nhds_iff.1 hnear
  have hback : ∀ y ∈ W', ∃ (s' : ℝ) (l' : List (M.Contact × ℝ)),
      Follows (e.symm y).1 (e.symm y).2 s' l' ∧ totalTime s' l' = totalTime s₂ l₂ ∧
        endState (e.symm y).1 (e.symm y).2 s' l' = y := by
    intro y hy
    obtain ⟨hyt, -, ⟨-, s', l', hF', hT', hE', -⟩, -⟩ := hW'sub hy
    exact ⟨s', l', hF', hT', hE'.trans (e.right_inv hyt)⟩
  refine ⟨W', fun y => φ (e.symm y), hW', fun y hy => ?_, fun y hy => ?_, fun y hy hy0 => ?_,
    ⟨x₀, hx₀W', ?_⟩, fun y hy => ?_⟩
  · obtain ⟨s', l', hF', -, hE'⟩ := hback y hy
    have h1 := hF'.stab_strict_end
    rwa [hE'] at h1
  · exact AnalyticAt.comp (g := φ) (f := e.symm) (hφ _ (hW'sub hy).2.1) (hW'sub hy).2.2.2
  · obtain ⟨hyt, hyW, ⟨-, s', l', hF', hT', -, hD'⟩, hys⟩ := hW'sub hy
    obtain ⟨z, w, hzw, hzd⟩ := hd _ hyW hy0
    obtain ⟨z', w', h1, h2⟩ := Wmea.transport_conormal l' _ _ _ hF' z w
    refine ⟨z', w', h2.trans_lt hzw, fun ξ => ?_⟩
    have hsd := hys.differentiableAt.hasFDerivAt
    have h3 : HasFDerivAt (fun y => φ (e.symm y)) _ y :=
      (hφ _ hyW).differentiableAt.hasFDerivAt.comp y hsd
    rw [h3.fderiv]
    set η := fderiv ℝ e.symm y ξ with hη
    change fderiv ℝ φ (e.symm y) η = _
    rw [hzd]
    have h4 : HasFDerivAt (fun y => E (e.symm y)) _ y := hD'.comp y hsd
    have h5 : (fun y => E (e.symm y)) =ᶠ[𝓝 y] id := by
      filter_upwards [e.open_target.mem_nhds hyt] with y' hy'
      exact e.right_inv hy'
    have h6 := h4.unique ((hasFDerivAt_id y).congr_of_eventuallyEq h5)
    have h7 : tangentMap (e.symm y).1 (e.symm y).2 s' l' η = ξ :=
      congrArg (fun L : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν) => L ξ) h6
    rw [← h1 η, h7]
  · change φ (e.symm x₀) = 0
    rw [hex₀]
    exact hx₁0
  · obtain ⟨hyt, hyW, ⟨hys, -⟩, -⟩ := hW'sub hy
    exact ⟨e.symm y, hyW, rfl, hys, hback y hy⟩

/-! ### Balanced parities -/

/-- When the states of a hypersurface with a negative quadratic form use only symbols with balanced
parities, then some of them have a window in the smaller system, by one-sided exclusion there, and
these states are thin. -/
theorem os19_no_balanced_now (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) {S : Finset (Fin ν)}
    (hS : S ⊆ M.box) {σ : Fin ν → ι → ℤˣ}
    (hthin : M.Thin {x ∈ M.Within (M.balancedSymbols S σ) |
      (M.sub Finset.univ S hS).WindowLater (signFlips S σ x.1, signFlips S σ x.2)})
    (horb : M.Thin {x | M.UStrict x.1 ∧ ¬ ∃ q v, M.OrbitOf (Ici 0) q v x})
    (hexcl : (M.sub Finset.univ S hS).OneSidedExclusion)
    {W : Set (Conf ι ν × Conf ι ν)} (hW : IsOpen W) (hWs : ∀ x ∈ W, M.UStrict x.1)
    {φ : Conf ι ν × Conf ι ν → ℝ} (hφ : AnalyticOnNhd ℝ φ W)
    (hd : ∀ x ∈ W, φ x = 0 → M.NegForm (fderiv ℝ φ x)) (hne : ∃ x ∈ W, φ x = 0)
    (hP : ∀ x ∈ W, φ x = 0 → x ∉ os19Hit M (M.balancedSymbols S σ)) : False := by
  have hι : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hι' : Nonempty (Finset.univ : Finset ι) := ⟨⟨hι.some, Finset.mem_univ _⟩⟩
  have hN' : 2 ≤ Fintype.card (Finset.univ : Finset ι) := by simpa using hN
  set e := Bwin.flipStates hS σ with he
  have hstrict : ∀ x : Conf ι ν × Conf ι ν, M.UStrict x.1 →
      (M.sub Finset.univ S hS).UStrict (e x).1 := by
    intro x hx
    rw [he, Bwin.flipStates_apply]
    have h1 := (Flip.flipEmbed hS σ).map_strict hx
    rwa [Flip.flipEmbed_map] at h1
  obtain ⟨x, hxW, hx0⟩ := hne
  -- the hypersurface of the smaller system
  obtain ⟨y, hyW, hy0, hy⟩ := hexcl (e.symm ⁻¹' W) (fun y => φ (e.symm y))
    (hW.preimage e.symm.continuous)
    (fun y hy => by
      have h1 := hstrict _ (hWs _ hy)
      rwa [e.apply_symm_apply] at h1)
    (fun y hy => AnalyticAt.comp (g := φ) (f := e.symm) (hφ _ hy)
      (e.symm.toContinuousLinearMap.analyticAt y))
    (fun y hy hy0 => by
      obtain ⟨z, w, hzw, hzd⟩ := hd _ hy hy0
      refine ⟨signFlips S σ z, signFlips S σ w, ?_, fun ξ => ?_⟩
      · rw [Bwin.massInner_signFlips]
        exact hzw
      · have h1 : HasFDerivAt (fun y => φ (e.symm y)) _ y :=
          (hφ _ hy).differentiableAt.hasFDerivAt.comp y e.symm.toContinuousLinearMap.hasFDerivAt
        rw [h1.fderiv]
        change fderiv ℝ φ (e.symm y) (e.symm ξ) = _
        rw [hzd]
        obtain ⟨η, rfl⟩ := e.surjective ξ
        rw [e.symm_apply_apply, he, Bwin.flipStates_apply, Bwin.massInner_signFlips,
          Bwin.massInner_signFlips])
    ⟨e x, by change e.symm (e x) ∈ W; rw [e.symm_apply_apply]; exact hxW, by
      rw [e.symm_apply_apply]; exact hx0⟩
  have hyW' : e.symm y ∈ W := hyW
  have hy0' : φ (e.symm y) = 0 := hy0
  -- the states with a window in the smaller system near this one
  have hO := (os19_isOpen_window (M := M.sub Finset.univ S hS) (by omega) hN').preimage e.continuous
  have hyO : e.symm y ∈ e ⁻¹' {x | (M.sub Finset.univ S hS).UStrict x.1 ∧
      (M.sub Finset.univ S hS).HasWindow x} := by
    refine ⟨hstrict _ (hWs _ hyW'), ?_⟩
    rw [e.apply_symm_apply]
    exact hy
  refine os19_hypersurface_pos hW hφ hyW' hy0' (os19_negForm_ne_zero (hd _ hyW' hy0'))
    (hO.mem_nhds hyO) ?_
  refine measure_mono_null ?_ (measure_union_null (horb W φ hW hWs hφ hd)
    (hthin W φ hW hWs hφ hd))
  rintro x ⟨hxW, hx0, -, hxw⟩
  by_cases hq : ∃ q v, M.OrbitOf (Ici 0) q v x
  swap
  · exact Or.inl ⟨hxW, hx0, hWs x hxW, hq⟩
  right
  obtain ⟨q, v, hq⟩ := hq
  have hsym := os19_within_of_notMem_hit (hWs x hxW) hq (hP x hxW hx0)
  refine ⟨hxW, hx0, ⟨hWs x hxW, q, v, hq, hsym⟩, ?_⟩
  have h0 : M.UStrict (q 0) := by
    have h1 : q 0 = x.1 := congrArg Prod.fst hq.2
    rw [h1]
    exact hWs x hxW
  have htr := (Flip.flips_trajectory hq.1 hS
    ((Bwin.symbolsOn_Ici_subset hq.1 h0).trans hsym)).1
  have hq0 : (signFlips S σ (q 0), signFlips S σ (v 0)) = e x := by
    rw [he, Bwin.flipStates_apply, ← hq.2]
  rw [he, Bwin.flipStates_apply] at hxw
  rw [he, Bwin.flipStates_apply] at hq0
  obtain ⟨ε, hε, hwin⟩ := os19_window_advance hxw
  obtain ⟨-, δ, hδ, -, hfl, -⟩ := (regularOn_iff _ _ _).1 htr 0 self_mem_Ici
  obtain ⟨b, hb0, hb⟩ := exists_between (lt_min hε hδ)
  obtain ⟨h1, h2⟩ := hwin b ⟨hb0, hb.trans_le (min_le_left _ _)⟩
  obtain ⟨h3, h4⟩ := hfl b ⟨hb0.le, by rw [zero_add]; exact hb.trans_le (min_le_right _ _)⟩
  have h5 := congrArg Prod.fst hq0
  have h6 := congrArg Prod.snd hq0
  simp only at h3 h4 h5 h6
  rw [sub_zero, h5, h6] at h4
  rw [h6] at h3
  refine ⟨_, _, ⟨htr, hq0⟩, b, hb0, ?_, ?_⟩
  · refine ((ustrict_iff _).1 ?_).2
    change (M.sub Finset.univ S hS).UStrict (signFlips S σ (q b))
    rw [h4]
    exact h1
  · rw [h4, h3]
    exact h2

/-- The same for the symbols after a given time. -/
theorem os19_no_balanced (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) {S : Finset (Fin ν)}
    (hS : S ⊆ M.box) {σ : Fin ν → ι → ℤˣ}
    (hthin : M.Thin {x ∈ M.Within (M.balancedSymbols S σ) |
      (M.sub Finset.univ S hS).WindowLater (signFlips S σ x.1, signFlips S σ x.2)})
    (horb : M.Thin {x | M.UStrict x.1 ∧ ¬ ∃ q v, M.OrbitOf (Ici 0) q v x})
    (hexcl : (M.sub Finset.univ S hS).OneSidedExclusion)
    {W : Set (Conf ι ν × Conf ι ν)} (hW : IsOpen W) (hWs : ∀ x ∈ W, M.UStrict x.1)
    {φ : Conf ι ν × Conf ι ν → ℝ} (hφ : AnalyticOnNhd ℝ φ W)
    (hd : ∀ x ∈ W, φ x = 0 → M.NegForm (fderiv ℝ φ x)) {a : ℝ}
    (hP : ∀ x ∈ W, φ x = 0 → x ∉ os19Bad M (M.balancedSymbols S σ) a)
    {x₁ : Conf ι ν × Conf ι ν} (hx₁ : x₁ ∈ W) (h0 : φ x₁ = 0) {s : ℝ}
    {l : List (M.Contact × ℝ)} (hF : Follows x₁.1 x₁.2 s l) (hT : a < totalTime s l) : False := by
  have hι : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨W', ψ, hW', hWs', hψ, hd', hne, hback⟩ := os19_push hW hφ hd hx₁ h0 (hWs x₁ hx₁) hF
  refine os19_no_balanced_now hν hN hS hthin horb hexcl hW' hWs' hψ hd' hne fun y hy hy0 hh => ?_
  obtain ⟨x, hx, hx0, hxs, s', l', hF', hT', hE'⟩ := hback y hy
  exact hP x hx (hx0.trans hy0) ⟨hxs, s', l', hF', hT'.symm ▸ hT, hE'.symm ▸ hh⟩

/-! ### The theorem -/

variable (M) in
/-- The three kinds of sets of symbols that are not rich. -/
@[expose] def Os19Kind (P : Set M.Symbol) : Prop :=
  (∃ V : Finset ι, V.Nonempty ∧ Vᶜ.Nonempty ∧ P = M.clusterSymbols V) ∨
  (∃ S : Finset (Fin ν), S ⊆ M.box ∧ S.Nonempty ∧ ∃ σ : Fin ν → ι → ℤˣ,
    P = M.balancedSymbols S σ) ∨
  (Fintype.card ι = 2 ∧ M.box = Finset.univ ∧ (∀ i j, M.mass i = M.mass j) ∧
    ∃ ε₀ : Fin ν → ℤˣ, P = M.antipodalSymbols ε₀)

theorem os19_finite_symbols : Finite M.Symbol :=
  Finite.of_injective (fun e : M.Symbol => (e.i, e.j, e.ε)) fun e e' h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h2
    exact Kind.kind_symbol_ext h1 h2 h3

/-- One-sided exclusion, the first part of Lemma 4.2 (3), for negative quadratic forms: it holds for a
system when it holds for the smaller ones. -/
theorem oneSidedExclusion_of_smaller (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    (hM : M.Nondegenerate) (hin : SemialgebraicGraphs) (hA : M.Ansatz) {N₀ : ℕ} {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀) {T : ℝ → M.UPhase → M.UPhase}
    (hT : M.IsUBilliardFlow T) (hrich : M.RichWordsTheorem) (hs : M.SmallerSettled)
    (hx : M.SmallerExcluded) : M.OneSidedExclusion := by
  intro W φ hW hWs hφ hd hne
  by_contra! hno
  have hι : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hfin := os19_finite_symbols (M := M)
  have hwall := insufficiency_wall_exclusion hν hN hM hin hA hε₀ hcoll hT
  have horb := thin_no_orbit hν hN hM hε₀ hcoll
  -- the orbits are not rich
  have hcase : ∀ x ∈ W, φ x = 0 → ∀ q v, M.OrbitOf (Ici 0) q v x →
      ∃ P, Os19Kind M P ∧ ∃ a : ℚ, x ∉ os19Bad M P a := by
    intro x hxW hx0 q v hq
    have hfree : M.IsFree q 0 := by
      have h1 : q 0 = x.1 := congrArg Prod.fst hq.2
      have h2 := ((ustrict_iff _).1 (hWs x hxW)).2
      rw [← h1] at h2
      exact h2
    have hnr : ¬ M.RichForward q v := by
      intro hr
      obtain ⟨h1, t, -, -, n, cs, s, l, -, -, -, hw, hfr⟩ :=
        Bneu.bneu_rich_state hν hN hrich hq.1 hfree fun a _ => hr a
      have h2 : (q 0, v 0) = x := hq.2
      rw [h2] at hw hfr
      have h3 : v 0 = x.2 := congrArg Prod.snd hq.2
      rw [h3] at h1
      exact os19_no_rich_word hwall hW hWs hφ hd hno hxW hx0 ⟨hw, h1⟩ hfr
    obtain ⟨a, -, h1⟩ := Flip.nonrich_cases (fun t ht => hq.1 t (le_of_lt ht)) hnr
    obtain ⟨r, hr⟩ := exists_rat_gt a
    rcases h1 with ⟨V, hV, hV', h1⟩ | ⟨S, hS, σ, hSne, h1, -⟩ | ⟨h2, h3, h4, ε, h1⟩
    · exact ⟨_, Or.inl ⟨V, hV, hV', rfl⟩, r, os19_notMem_bad hq hr.le h1⟩
    · exact ⟨_, Or.inr (Or.inl ⟨S, hS, hSne, σ, rfl⟩), r, os19_notMem_bad hq hr.le h1⟩
    · exact ⟨_, Or.inr (Or.inr ⟨h2, h3, h4, ε, rfl⟩), r, os19_notMem_bad hq hr.le h1⟩
  -- the hypersurface and its covering
  have hKopen : IsOpen (W ∩ φ ⁻¹' {0}ᶜ) :=
    hφ.continuousOn.isOpen_inter_preimage hW isOpen_compl_singleton
  have hK : IsLocallyClosed {x | x ∈ W ∧ φ x = 0} := by
    have h1 : {x | x ∈ W ∧ φ x = 0} = W ∩ (W ∩ φ ⁻¹' {0}ᶜ)ᶜ := by
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_preimage, mem_singleton_iff,
        not_and, not_not]
      exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 h.1⟩⟩
    rw [h1]
    exact hW.isLocallyClosed.inter hKopen.isClosed_compl.isLocallyClosed
  let C : ℕ ⊕ (Set M.Symbol × ℚ) → Set (Conf ι ν × Conf ι ν) := fun i =>
    match i with
    | .inl n => {x | x ∈ W ∧ φ x = 0} ∩ (Wmea.wordSet M univ n)ᶜ
    | .inr p => {x | x ∈ W ∧ φ x = 0} ∩ {x | Os19Kind M p.1 ∧ x ∉ os19Bad M p.1 p.2}
  have hCcl : ∀ i, IsLocallyClosed (C i) := by
    rintro (n | ⟨P, a⟩)
    · exact hK.inter (Wmea.isOpen_wordSet univ (n : ℝ)).isClosed_compl.isLocallyClosed
    · refine hK.inter ?_
      by_cases hP : Os19Kind M P
      · have h1 : {x | Os19Kind M P ∧ x ∉ os19Bad M P a} = (os19Bad M P a)ᶜ := by
          ext x
          simp [hP]
        change IsLocallyClosed {x | Os19Kind M P ∧ x ∉ os19Bad M P a}
        rw [h1]
        exact (os19_isOpen_bad P (a : ℝ)).isClosed_compl.isLocallyClosed
      · have h1 : {x : Conf ι ν × Conf ι ν | Os19Kind M P ∧ x ∉ os19Bad M P a} = ∅ := by
          ext x
          simp [hP]
        change IsLocallyClosed {x | Os19Kind M P ∧ x ∉ os19Bad M P a}
        rw [h1]
        exact isClosed_empty.isLocallyClosed
  have hcov : {x | x ∈ W ∧ φ x = 0} ⊆ ⋃ i, C i := by
    rintro x ⟨hxW, hx0⟩
    by_cases h1 : x ∈ M.Within univ
    · obtain ⟨-, q, v, hq, -⟩ := h1
      obtain ⟨P, hP, a, ha⟩ := hcase x hxW hx0 q v hq
      exact mem_iUnion.2 ⟨.inr (P, a), ⟨hxW, hx0⟩, hP, ha⟩
    · rw [Wmea.within_eq, mem_iInter, not_forall] at h1
      obtain ⟨n, hn⟩ := h1
      exact mem_iUnion.2 ⟨.inl n, ⟨hxW, hx0⟩, hn⟩
  obtain ⟨x₀, hx₀W, hx₀0⟩ := hne
  obtain ⟨i, G, hG, ⟨x₁, ⟨hx₁W, hx₁0⟩, hx₁G⟩, hsub⟩ :=
    wall_baire hK ⟨x₀, hx₀W, hx₀0⟩ hCcl hcov
  -- almost every state has a regular orbit
  have hpos := os19_hypersurface_pos hW hφ hx₁W hx₁0 (os19_negForm_ne_zero (hd _ hx₁W hx₁0))
    (hG.mem_nhds hx₁G)
  have hnull := horb W φ hW hWs hφ hd
  rcases i with n | ⟨P, a⟩
  · refine hpos (measure_mono_null ?_ hnull)
    rintro x ⟨hxW, hx0, hxG⟩
    refine ⟨hxW, hx0, hWs x hxW, ?_⟩
    rintro ⟨q, v, hq⟩
    have h1 : x ∈ M.Within univ := ⟨hWs x hxW, q, v, hq, subset_univ _⟩
    rw [Wmea.within_eq, mem_iInter] at h1
    exact (hsub ⟨⟨hxW, hx0⟩, hxG⟩).2 (h1 n)
  have hthin : ¬ M.Thin (M.Within P) := by
    intro h
    refine hpos (measure_mono_null ?_ (measure_union_null hnull
      (Wmea.thin_finallyWithin h W φ hW hWs hφ hd)))
    rintro x ⟨hxW, hx0, hxG⟩
    by_cases hq : ∃ q v, M.OrbitOf (Ici 0) q v x
    · obtain ⟨q, v, hq⟩ := hq
      obtain ⟨t, -, -, -, h1⟩ := os19_symbols_of_notMem_bad (hWs x hxW) hq
        (hsub ⟨⟨hxW, hx0⟩, hxG⟩).2.2
      exact Or.inr ⟨hxW, hx0, hWs x hxW, q, v, hq, t, h1⟩
    · exact Or.inl ⟨hxW, hx0, hWs x hxW, hq⟩
  obtain ⟨hP, -⟩ := (hsub ⟨⟨hx₁W, hx₁0⟩, hx₁G⟩).2
  rcases hP with ⟨V, hV, hV', rfl⟩ | ⟨S, hS, hSne, σ, rfl⟩ | ⟨h1, h2, h3, ε, rfl⟩
  · exact hthin (thin_cluster hν hin hs hV hV')
  · have hcard : 2 ≤ (Finset.univ : Finset ι).card := by simpa using hN
    -- a state with a regular orbit in the open part
    obtain ⟨x, ⟨hxW, hx0, hxG⟩, q, v, hq⟩ : ∃ x ∈ {x ∈ W | φ x = 0 ∧ x ∈ G},
        ∃ q v, M.OrbitOf (Ici 0) q v x := by
      by_contra! h
      refine hpos (measure_mono_null ?_ hnull)
      rintro x hx
      exact ⟨hx.1, hx.2.1, hWs x hx.1, fun ⟨q, v, hq⟩ => h x hx q v hq⟩
    obtain ⟨t, hta, ht0, hfree, -⟩ := os19_symbols_of_notMem_bad (hWs x hxW) hq
      (hsub ⟨⟨hxW, hx0⟩, hxG⟩).2.2
    obtain ⟨s, l, hF, hT', -⟩ := Wmea.exists_word (hWs x hxW) hq ht0 hfree
    exact os19_no_balanced hν hN hS
      (Bwin.thin_balanced_window hν hN hin hS hSne (hs Finset.univ S hS hcard (Or.inr hSne)) σ) horb
      (hx Finset.univ S hS hcard (Or.inr hSne)) (hW.inter hG) (fun x hx => hWs x hx.1)
      (hφ.mono inter_subset_left) (fun x hx => hd x hx.1)
      (fun x hx hx0 => (hsub ⟨⟨hx.1, hx0⟩, hx.2⟩).2.2) ⟨hxW, hxG⟩ hx0 hF (hT'.symm ▸ hta)
  · exact hthin (thin_antipodal hν hin hs h1 h2 h3 ε)

end Os19

alias oneSidedExclusion_of_smaller := Os19.oneSidedExclusion_of_smaller

end Model

end HardBallsBox
