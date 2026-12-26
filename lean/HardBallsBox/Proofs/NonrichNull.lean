-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.ReductionBase
public import HardBallsBox.Proofs.HausdorffProduct
public import HardBallsBox.Proofs.WithinBase
public import HardBallsBox.Proofs.PastSingularCover
public import HardBallsBox.Proofs.SignFlips
public import HardBallsBox.Proofs.Clusters
public import HardBallsBox.Proofs.Antipodal
public import HardBallsBox.Proofs.BalancedAll
public import HardBallsBox.Proofs.BalancedSingular
public import HardBallsBox.Proofs.BalancedWindow
public import HardBallsBox.Proofs.PrefixBalanced
public import HardBallsBox.Proofs.SectionFlowout
public import HardBallsBox.Proofs.AnsatzReduction
public import HardBallsBox.Proofs.NonCoincidence
public import HardBallsBox.Proofs.Duality

/-!
# Non-rich orbits of singular states are almost surely sufficient

A simple outgoing singular state with a non-rich forward orbit is moved along its first free flight,
its speed is changed, and a common drift along the axes without walls is added. The result is a
state on a past singular flow-out, with an arbitrary total momentum, whose forward orbit has the
same symbols and has no sufficient window later on. For the states of this kind the non-rich orbit
splits finally into two clusters, or has balanced parities on some axes, or uses one antipodal pair
of parities, and in each case they form a null set. The common drifts are a free factor, so the
states without a common drift form a null set in the dimension of the hypersurfaces, too.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

namespace Nrnu

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### The velocity without the common drift -/

omit [LinearOrder ι] in
theorem nrnu_internalFun_apply (V : Conf ι ν) (i : ι) (s : Fin ν) : M.internalFun V i s =
    V i s - if s ∈ M.box then 0 else (∑ j, M.mass j * V j s) / ∑ j, M.mass j := rfl

omit [LinearOrder ι] in
theorem nrnu_internalFun_add (V W : Conf ι ν) :
    M.internalFun (V + W) = M.internalFun V + M.internalFun W := by
  ext i s
  change (V + W) i s - (if s ∈ M.box then 0 else (∑ j, M.mass j * (V + W) j s) / ∑ j, M.mass j) =
    (V i s - if s ∈ M.box then 0 else (∑ j, M.mass j * V j s) / ∑ j, M.mass j) +
      (W i s - if s ∈ M.box then 0 else (∑ j, M.mass j * W j s) / ∑ j, M.mass j)
  by_cases hs : s ∈ M.box
  · simp [hs]
  · simp [hs, mul_add, Finset.sum_add_distrib, add_div]; ring

omit [LinearOrder ι] in
theorem nrnu_internalFun_smul (a : ℝ) (V : Conf ι ν) :
    M.internalFun (a • V) = a • M.internalFun V := by
  ext i s
  change (a • V) i s - (if s ∈ M.box then 0 else (∑ j, M.mass j * (a • V) j s) / ∑ j, M.mass j) =
    a * (V i s - if s ∈ M.box then 0 else (∑ j, M.mass j * V j s) / ∑ j, M.mass j)
  by_cases hs : s ∈ M.box
  · simp [hs]
  · have h : ∑ j, M.mass j * (a * V j s) = a * ∑ j, M.mass j * V j s := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    simp [hs, h]; ring

omit [LinearOrder ι] in
theorem nrnu_internalFun_of_mem {V : Conf ι ν} (hV : V ∈ M.velSpace) : M.internalFun V = V := by
  ext i s
  rw [nrnu_internalFun_apply]
  by_cases hs : s ∈ M.box
  · simp [hs]
  · simp [hs, hV s hs]

/-- A velocity that consists only of a common drift has no relative velocities. -/
theorem nrnu_noncNull {κ : Conf ι ν} (h : M.internalFun κ = 0) : Final.NoncNull M κ := by
  have h1 : κ = Final.noncShift M κ := by
    ext i s
    have h2 : M.internalFun κ i s = 0 := by rw [h]; rfl
    rw [nrnu_internalFun_apply] at h2
    rw [Final.noncShift_apply]
    exact sub_eq_zero.1 h2
  rw [h1]
  exact Final.noncNull_shift κ

variable (M) in
/-- The removal of the common drift as a linear map to the velocity space. -/
@[expose] noncomputable def nrnuInt [Nonempty ι] : Conf ι ν →ₗ[ℝ] M.velSpace where
  toFun V := M.internal V
  map_add' V W := Subtype.ext (nrnu_internalFun_add V W)
  map_smul' a V := Subtype.ext (nrnu_internalFun_smul a V)

/-! ### The common drifts are a free factor -/

/-- A set of lifted states is null in the dimension of the hypersurfaces when all its states, with
all common drifts added, belong to a set that is null in the dimension of the hypersurfaces. -/
theorem nrnu_null_of_lift [Nonempty ι] (hd : 1 < Module.finrank ℝ M.LState) {Y : Set M.LState}
    {G : Set (Conf ι ν × Conf ι ν)}
    (hG : μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1] G = 0)
    (h : ∀ y ∈ Y, ∀ κ : Conf ι ν, M.internalFun κ = 0 → (y.1, y.2.1 + κ) ∈ G) :
    μH[(Module.finrank ℝ M.LState : ℝ) - 1] Y = 0 := by
  have hP : ∀ V : M.velSpace, nrnuInt M V.1 = V := fun V =>
    Subtype.ext (nrnu_internalFun_of_mem V.2)
  let K : Submodule ℝ (Conf ι ν) := LinearMap.ker (nrnuInt M)
  let k : ℕ := Module.finrank ℝ K
  let β : K ≃ₗ[ℝ] (Fin k → ℝ) := (Module.finBasis ℝ K).equivFun
  let E : (M.LState × (Fin k → ℝ)) ≃ₗ[ℝ] (Conf ι ν × Conf ι ν) :=
    (LinearEquiv.prodAssoc ℝ (Conf ι ν) M.velSpace (Fin k → ℝ)).trans
      ((LinearEquiv.refl ℝ (Conf ι ν)).prodCongr
        (((LinearEquiv.refl ℝ M.velSpace).prodCongr β.symm).trans
          (Submodule.prodEquivOfIsCompl M.velSpace K (LinearMap.isCompl_of_proj hP))))
  have hE : ∀ (y : M.LState) (t : Fin k → ℝ), E (y, t) = (y.1, y.2.1 + (β.symm t).1) :=
    fun y t => rfl
  have hdim : (Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) = Module.finrank ℝ M.LState + k := by
    have h1 := E.finrank_eq
    rw [Module.finrank_prod, Module.finrank_fin_fun] at h1
    exact_mod_cast h1.symm
  have hd' : (1 : ℝ) < Module.finrank ℝ M.LState := by exact_mod_cast hd
  refine hausdorff_null_of_prod (k := k) (sub_pos.2 hd') one_pos ?_
  have hsub : Y ×ˢ Metric.ball (0 : Fin k → ℝ) 1 ⊆ E.toContinuousLinearEquiv.symm '' G := by
    rintro ⟨y, t⟩ ⟨hy, -⟩
    refine ⟨E (y, t), ?_, E.symm_apply_apply (y, t)⟩
    rw [hE]
    exact h y hy _ (congrArg Subtype.val (LinearMap.mem_ker.1 (β.symm t).2))
  have h2 : (Module.finrank ℝ M.LState : ℝ) - 1 + k =
      (Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1 := by rw [hdim]; ring
  rw [h2]
  have h3 : (0 : ℝ) ≤ (Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1 := by
    rw [← h2]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  refine measure_mono_null hsub (nonpos_iff_eq_zero.1 ?_)
  refine ((ContinuousLinearMap.lipschitzWith
    (E.toContinuousLinearEquiv.symm : (Conf ι ν × Conf ι ν) →L[ℝ] M.LState × (Fin k → ℝ))
      ).hausdorffMeasure_image_le h3 G).trans ?_
  rw [hG, mul_zero]

/-! ### The orbit after a change of the speed and with a common drift -/

/-- A positive affine change of time and a common drift of a regular trajectory. -/
theorem nrnu_regularAt_move {q v : ℝ → Conf ι ν} {x a t : ℝ} (hx : 0 < x) {κ : Conf ι ν}
    (hκ : Final.NoncNull M κ) (H : M.RegularAt q v (x * t + a)) :
    M.RegularAt (fun u => q (x * u + a) + u • κ) (fun u => x • v (x * u + a) + κ) t := by
  obtain ⟨vm, ε, hε, h1, h2, h3⟩ := H
  have hx' : x * (ε / x) = ε := by field_simp
  have hκt := Final.noncNull_smul t hκ
  refine ⟨x • vm + κ, ε / x, by positivity, fun u hu => ?_, fun u hu => ?_, ?_⟩
  · have hu' : x * u + a ∈ Ioo (x * t + a - ε) (x * t + a) := by
      have g1 := mul_lt_mul_of_pos_left hu.1 hx
      have g2 := mul_lt_mul_of_pos_left hu.2 hx
      constructor <;> nlinarith
    obtain ⟨g1, g2⟩ := h1 _ hu'
    refine ⟨by simp only [g1], ?_⟩
    simp only [g2]; module
  · have hu' : x * u + a ∈ Ico (x * t + a) (x * t + a + ε) := by
      have g1 := mul_le_mul_of_nonneg_left hu.1 hx.le
      have g2 := mul_lt_mul_of_pos_left hu.2 hx
      constructor <;> nlinarith
    obtain ⟨g1, g2⟩ := h2 _ hu'
    refine ⟨by simp only [g1], ?_⟩
    simp only [g2]; module
  · rcases h3 with ⟨h3, h4⟩ | ⟨c, h3, h4, h5⟩
    · exact Or.inl ⟨by simp only [h3], (Final.nonc_ustrict_add _ hκt).2 h4⟩
    · refine Or.inr ⟨c, (Final.nonc_only_add _ _ hκt).2 h3, ?_, ?_⟩
      · rw [Final.nonc_rel_add _ _ hκt, Final.nonc_relVel _ _ _ hκ, real_inner_smul_right]
        exact mul_neg_of_pos_of_neg hx h4
      · simp only [h5]
        unfold Contact.out
        rw [Final.nonc_rel_add _ _ hκt, Final.nonc_refl _ _ _ _ hκ]

/-- The forward orbit of a singular state agrees with its first free flight. -/
theorem nrnu_flight {q v : ℝ → Conf ι ν} {x : Conf ι ν × Conf ι ν} (h : M.IsForwardOrbit q v x)
    {u : ℝ} (hu : 0 < u) (hfree : ∀ w ∈ Ioc 0 u, M.UStrict (x.1 + w • x.2)) :
    q u = x.1 + u • x.2 ∧ v u = x.2 := by
  obtain ⟨rfl, ⟨ε, hε, h1⟩, h2⟩ := h
  simp only at hfree ⊢
  obtain ⟨a, ha, ha'⟩ := exists_between (lt_min hε hu)
  have haε := ha'.trans_le (min_le_left _ _)
  have hau := ha'.trans_le (min_le_right _ _)
  obtain ⟨h3, h4⟩ := h1 a ⟨ha.le, haε⟩
  have h5 : ∀ τ ∈ Icc 0 (u - a), M.RegularAt (fun s => q (1 * s + a) + s • (0 : Conf ι ν))
      (fun s => (1 : ℝ) • v (1 * s + a) + 0) τ := fun τ hτ =>
    nrnu_regularAt_move one_pos (fun e => map_zero _)
      ((regularOn_iff _ _ _).1 h2 _ (mem_Ioi.2 (by linarith [hτ.1])))
  have h6 : ∀ τ ∈ Icc 0 (u - a), M.RegularAt (fun s => q 0 + (a + s) • v 0) (fun _ => v 0) τ :=
    fun τ hτ => ⟨v 0, 1, one_pos, fun w _ => ⟨rfl, by module⟩, fun w _ => ⟨rfl, by module⟩,
      Or.inl ⟨rfl, hfree _ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩⟩⟩
  obtain ⟨h7, h8⟩ := stab_regular_unique h5 h6 (by simp [h4]) (by simp [h3]) (u - a)
    ⟨by linarith, le_rfl⟩
  simp only [one_mul, sub_add_cancel, smul_zero, add_zero, one_smul, add_sub_cancel] at h7 h8
  exact ⟨h7, h8⟩

omit [LinearOrder ι] in
/-- A larger set of symbols is box-rich when a smaller one is. -/
theorem nrnu_boxRich_mono {T T' : Set M.Symbol} (h : T ⊆ T') (hT : M.BoxRich T) : M.BoxRich T' := by
  obtain ⟨h1, h2, h3⟩ := hT
  refine ⟨fun a b => Relation.ReflTransGen.mono (fun u w ⟨e, he, h4⟩ => ⟨e, h he, h4⟩) _ _ (h1 a b),
    ?_, ?_⟩
  · rintro s hs ⟨σ, hσ⟩
    exact h2 s hs ⟨σ, fun e he => hσ e (h he)⟩
  · rintro ⟨h4, h5, h6, ε₀, h7⟩
    exact h3 ⟨h4, h5, h6, ε₀, fun e he => h7 e (h he)⟩

variable (M) in
/-- The states on a past singular flow-out, with an arbitrary total momentum, that have a forward
orbit that is not rich and no sufficient window later on. -/
@[expose] def nrnuBad : Set (Conf ι ν × Conf ι ν) :=
  {x | M.PastSingular x ∧ ¬ M.WindowLater x ∧
    ∃ q v, M.OrbitOf (Ici 0) q v x ∧ ¬ M.RichForward q v}

/-- A singular state with a forward orbit that is neither rich nor sufficient, after a part of its
first free flight, with another speed and with a common drift. -/
theorem nrnu_move_mem {x : Conf ι ν × Conf ι ν} (hx : x ∈ M.nonrichOutgoing)
    (hns : ¬ M.ForwardSufficient x) {u : ℝ} (hu : 0 < u)
    (hfree : ∀ w ∈ Ioc 0 u, M.UStrict (x.1 + w • x.2)) {c : ℝ} (hc : 0 < c) {κ : Conf ι ν}
    (h0 : M.internalFun κ = 0) : (x.1 + u • x.2, c • x.2 + κ) ∈ nrnuBad M := by
  have hκ := nrnu_noncNull h0
  obtain ⟨⟨hxv, -, hxs⟩, q, v, hq, hr⟩ := hx
  obtain ⟨hqu, hvu⟩ := nrnu_flight hq hu hfree
  have hreg := (regularOn_iff _ _ _).1 hq.2.2
  have hpos : ∀ t : ℝ, 0 ≤ t → 0 < c * t + u := fun t ht => by positivity
  -- the new orbit
  set Q : ℝ → Conf ι ν := fun t => q (c * t + u) + t • κ with hQ
  set V : ℝ → Conf ι ν := fun t => c • v (c * t + u) + κ with hV
  have hQreg : M.IsURegularTrajectoryOn (Ici 0) Q V := (regularOn_iff _ _ _).2 fun t ht =>
    nrnu_regularAt_move hc hκ (hreg _ (hpos t ht))
  have hQ0 : (Q 0, V 0) = (x.1 + u • x.2, c • x.2 + κ) := by
    simp only [hQ, hV, mul_zero, zero_add, zero_smul, add_zero, hqu, hvu]
  -- the orbit without the drift
  have hWreg : M.IsURegularTrajectoryOn (Ici 0) (fun t => q (c * t + u) + t • (0 : Conf ι ν))
      (fun t => c • v (c * t + u) + 0) := (regularOn_iff _ _ _).2 fun t ht =>
    nrnu_regularAt_move hc (fun e => map_zero _) (hreg _ (hpos t ht))
  refine ⟨?_, ?_, Q, V, ⟨hQreg, hQ0⟩, ?_⟩
  · -- the past singularity
    refine Final.nonc_pastSingular hc hκ ⟨u, hu, fun w hw => ?_, ?_⟩
    · have h1 : x.1 + u • x.2 - w • x.2 = x.1 + (u - w) • x.2 := by module
      simp only
      rw [h1]
      exact hfree _ ⟨sub_pos.2 hw.2, by linarith [hw.1]⟩
    · simp only [add_sub_cancel_right]
      exact hxs
  · -- a window of the new orbit gives a window of the old one
    rintro ⟨q', v', ⟨hreg', h0'⟩, b, hb, hfr, s, l, hF, hneu⟩
    refine hns ⟨q, v, hq, ?_⟩
    have h1 := h0'.trans hQ0.symm
    obtain ⟨h2, h3⟩ := stab_regular_unique (T := b)
      (fun τ hτ => (regularOn_iff _ _ _).1 hreg' τ hτ.1)
      (fun τ hτ => (regularOn_iff _ _ _).1 hQreg τ hτ.1) (congrArg Prod.fst h1)
      (congrArg Prod.snd h1) b ⟨hb.le, le_rfl⟩
    have hstr : M.UStrict (Q b) := by
      rw [← h2]; exact IsFree.stab_strict hreg' hb.le hfr
    have hstr' : M.UStrict (q (c * b + u)) := (Final.nonc_ustrict_add _
      (Final.noncNull_smul b hκ)).1 hstr
    simp only at hF hneu
    rw [h2, h3] at hF hneu
    -- the velocity stays in `𝒵`
    have hmem : c • v (c * b + u) ∈ M.velSpace := by
      have h4 := dual_velocity_mem hWreg (t := b) ?_ ?_ hb.le ?_
      · simpa using h4
      · refine ((ustrict_iff _).1 ?_).2
        simp only [mul_zero, zero_add, smul_zero, add_zero, hqu]
        exact hfree u ⟨hu, le_rfl⟩
      · simp only [mul_zero, zero_add, add_zero, hvu]
        exact M.velSpace.smul_mem _ hxv
      · refine ((ustrict_iff _).1 ?_).2
        simpa using hstr'
    have hint : M.internalFun (V b) = c • v (c * b + u) := by
      simp only [hV]
      rw [nrnu_internalFun_add, h0, add_zero, nrnu_internalFun_of_mem hmem]
    -- back to the old orbit
    have hc' : 0 < c⁻¹ := inv_pos.2 hc
    have hk : Final.NoncNull M (-(c⁻¹ • κ)) := by
      rw [← neg_smul]; exact Final.noncNull_smul _ hκ
    have hk' : Final.NoncNull M (-(b • κ)) := by
      rw [← neg_smul]; exact Final.noncNull_smul _ hκ
    have e1 : Q b + -(b • κ) = q (c * b + u) := by simp only [hQ]; abel
    have e2 : c⁻¹ • V b + -(c⁻¹ • κ) = v (c * b + u) := by
      simp only [hV]
      rw [smul_add, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]; abel
    obtain ⟨h5, h6⟩ := Final.nonc_follows hc' l (Q b) (V b) s _ _ hk hk' hF
    have h7 := Final.nonc_neutral hc'.ne' hk (wordOf (Q b) (V b) s l) (V b)
    rw [e1, e2] at h5 h6
    rw [e2] at h7
    refine ⟨c * b + u, c * b + u + totalTime (s / c⁻¹) (Final.noncScale c⁻¹ l), hpos b hb.le,
      lt_add_of_pos_right _ h5.totalTime_pos, ((ustrict_iff _).1 hstr').2, _, _, h5, by ring, ?_⟩
    rw [h6, h7, hneu, hint, Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc.ne')]
  · -- the symbols
    intro hR
    refine hr fun a => ?_
    obtain ⟨b, hb, hB⟩ := hR ((max a u - u) / c)
    have ha0 : 0 ≤ (max a u - u) / c := div_nonneg (sub_nonneg.2 (le_max_right _ _)) hc.le
    have hle : ∀ t, (max a u - u) / c < t → max a u < c * t + u := fun t ht => by
      have := (div_lt_iff₀ hc).1 ht
      linarith
    refine ⟨c * b + u, (le_max_left _ _).trans_lt (hle b hb), nrnu_boxRich_mono ?_ hB⟩
    intro e he
    obtain ⟨τ, hτ, c', rfl, h1⟩ :=
      (mem_symbolsOn_iff hQreg (J := Ioc ((max a u - u) / c) b)
        (fun τ hτ => mem_Ici.2 (ha0.trans hτ.1.le)) e).1 he
    have h2 := (Final.nonc_rel_add c' (q (c * τ + u)) (Final.noncNull_smul τ hκ)).symm
    have h3 : c'.e ∈ M.symbolsOn (Ioc (max a u) (c * b + u)) q v := by
      refine (mem_symbolsOn_iff hq.2.2 (J := Ioc (max a u) (c * b + u))
        (fun t ht => mem_Ioi.2 ((hu.trans_le (le_max_right a u)).trans ht.1)) _).2
        ⟨c * τ + u, ⟨hle τ hτ.1, ?_⟩, c', rfl, ?_⟩
      · have := mul_le_mul_of_nonneg_left hτ.2 hc.le
        linarith
      · rw [h2]; exact h1
    obtain ⟨t, ht, h4⟩ := h3
    exact ⟨t, ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩, h4⟩

/-! ### The states with an arbitrary total momentum -/

/-- Almost no state on the past singular flow-outs has a forward orbit that is neither rich nor
sufficient later on. -/
theorem nrnu_bad_null (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hin : SemialgebraicGraphs)
    (hs : M.SmallerSettled)
    (hrich : ∀ (S : Finset (Fin ν)) (hS : S ⊆ M.box), (M.sub Finset.univ S hS).RichWordsTheorem) :
    μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1] (nrnuBad M) = 0 := by
  set μ : Measure (Conf ι ν × Conf ι ν) :=
    μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1] with hμ
  have hN' : 2 ≤ (Finset.univ : Finset ι).card := by rwa [Finset.card_univ]
  have h1 : ∀ᵐ x ∂μ, ∀ V : Finset ι, V.Nonempty → Vᶜ.Nonempty →
      x ∉ {x | M.PastSingular x ∧ x ∈ M.FinallyWithin (M.clusterSymbols V)} := by
    simp only [ae_all_iff]
    exact fun V hV hV' => measure_eq_zero_iff_ae_notMem.1
      (pastSingular_null_of_thin (thin_finallyWithin (thin_cluster hν hin hs hV hV')))
  have h2 : ∀ᵐ x ∂μ, ∀ _ : M.box = Finset.univ, ∀ σ : Fin ν → ι → ℤˣ,
      x ∉ {x | M.PastSingular x ∧ x ∈ M.FinallyWithin (M.balancedSymbols Finset.univ σ)} := by
    simp only [ae_all_iff]
    exact fun hbox σ => measure_eq_zero_iff_ae_notMem.1
      (pastSingular_null_of_thin (thin_finallyWithin (thin_balanced_all hν hN hin hbox hs σ)))
  have h3 : ∀ᵐ x ∂μ, ∀ _ : Fintype.card ι = 2 ∧ M.box = Finset.univ ∧
      ∀ i j, M.mass i = M.mass j, ∀ ε₀ : Fin ν → ℤˣ,
      x ∉ {x | M.PastSingular x ∧ x ∈ M.FinallyWithin (M.antipodalSymbols ε₀)} := by
    simp only [ae_all_iff]
    exact fun h ε₀ => measure_eq_zero_iff_ae_notMem.1 (pastSingular_null_of_thin
      (thin_finallyWithin (thin_antipodal hν hin hs h.1 h.2.1 h.2.2 ε₀)))
  have h4 : ∀ᵐ x ∂μ, ∀ (S : Finset (Fin ν)) (hS : S ⊆ M.box) (_ : S ≠ Finset.univ)
      (σ : Fin ν → ι → ℤˣ), x ∉ {x | M.PastSingular x ∧ ¬ M.WindowLater x ∧
        (∃ q v, M.OrbitOf (Ici 0) q v x ∧
          (∃ a : ℝ, M.symbolsOn (Ioi a) q v ⊆ M.balancedSymbols S σ) ∧
          (M.sub Finset.univ S hS).RichForward (fun t => signFlips S σ (q t))
            (fun t => signFlips S σ (v t))) ∧
        ∀ s ∈ S, x ∉ M.Within (M.balancedSymbols {s} σ)} := by
    simp only [ae_all_iff]
    exact fun S hS hS' σ => measure_eq_zero_iff_ae_notMem.1
      (pastSingular_prefix_balanced hν hN hS hS' (hrich S hS) σ)
  have hset : ∀ (s : Fin ν) (hbox : s ∈ M.box),
      (M.sub Finset.univ {s} (Finset.singleton_subset_iff.2 hbox)).Settled := fun s hbox =>
    hs Finset.univ {s} _ hN' (Or.inr (Finset.singleton_nonempty s))
  have h5 : ∀ᵐ x ∂μ, ∀ (s : Fin ν) (hbox : s ∈ M.box) (σ : Fin ν → ι → ℤˣ),
      x ∉ {x | M.PastSingular x ∧ x ∈ M.Within (M.balancedSymbols {s} σ) ∧
        ¬ (M.sub Finset.univ {s} (Finset.singleton_subset_iff.2 hbox)).WindowLater
          (signFlips {s} σ x.1, signFlips {s} σ x.2)} := by
    simp only [ae_all_iff]
    exact fun s hbox σ => measure_eq_zero_iff_ae_notMem.1
      (pastSingular_balanced_window_null hν hN hbox (hset s hbox) σ)
  have h6 : ∀ᵐ x ∂μ, ∀ (s : Fin ν) (hbox : s ∈ M.box) (σ : Fin ν → ι → ℤˣ),
      x ∉ {x | M.PastSingular x ∧ x ∈ {x ∈ M.Within (M.balancedSymbols {s} σ) |
        (M.sub Finset.univ {s} (Finset.singleton_subset_iff.2 hbox)).WindowLater
          (signFlips {s} σ x.1, signFlips {s} σ x.2)}} := by
    simp only [ae_all_iff]
    exact fun s hbox σ => measure_eq_zero_iff_ae_notMem.1 (pastSingular_null_of_thin
      (thin_balanced_window hν hN hin _ (Finset.singleton_nonempty s) (hset s hbox) σ))
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [h1, h2, h3, h4, h5, h6] with x g1 g2 g3 g4 g5 g6
  rintro ⟨hP, hW, q, v, hq, hr⟩
  have hU : M.UStrict x.1 := by
    obtain ⟨σ, hσ, h, -⟩ := hP
    simpa using h 0 ⟨le_rfl, hσ⟩
  obtain ⟨a, -, ⟨V, hV, hV', h⟩ | ⟨S, hS, σ, hne, h, hR⟩ | ⟨hc, hbox, hm, ε₀, h⟩⟩ :=
    nonrich_cases (fun t ht => hq.1 t (mem_Ici.2 (mem_Ioi.1 ht).le)) hr
  · exact g1 V hV hV' ⟨hP, hU, q, v, hq, a, h⟩
  · by_cases hS' : S = Finset.univ
    · subst hS'
      exact g2 (Finset.univ_subset_iff.1 hS) σ ⟨hP, hU, q, v, hq, a, h⟩
    · obtain ⟨s, hsS, hw⟩ : ∃ s ∈ S, x ∈ M.Within (M.balancedSymbols {s} σ) := by
        by_contra hcon
        push Not at hcon
        exact g4 S hS hS' σ ⟨hP, hW, ⟨q, v, hq, ⟨a, h⟩, hR⟩, hcon⟩
      by_cases hwin : (M.sub Finset.univ {s} (Finset.singleton_subset_iff.2 (hS hsS))).WindowLater
          (signFlips {s} σ x.1, signFlips {s} σ x.2)
      · exact g6 s (hS hsS) σ ⟨hP, hw, hwin⟩
      · exact g5 s (hS hsS) σ ⟨hP, hw, hwin⟩
  · exact g3 ⟨hc, hbox, hm⟩ ε₀ ⟨hP, hU, q, v, hq, a, h⟩

/-! ### The result -/

/-- Almost every simple outgoing singular state with a regular forward orbit that is not rich has a
sufficient one, when all smaller systems are settled. -/
theorem nonrich_insufficient_null (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    (hin : SemialgebraicGraphs) (hs : M.SmallerSettled)
    (hrich : ∀ (S : Finset (Fin ν)) (hS : S ⊆ M.box), (M.sub Finset.univ S hS).RichWordsTheorem) :
    M.SectionNull {x ∈ M.nonrichOutgoing | ¬ M.ForwardSufficient x} := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hd : 1 < Module.finrank ℝ M.LState := by
    have h1 : Module.finrank ℝ (Conf ι ν) = Fintype.card ι * ν := by
      simp [Module.finrank_pi_fintype]
    have h2 : 2 * 2 ≤ Fintype.card ι * ν := Nat.mul_le_mul hN hν
    rw [Module.finrank_prod, h1]
    omega
  refine sectionNull_of_flowout hν hN (fun x hx => hx.1.1) one_lt_two ?_
  refine nrnu_null_of_lift hd (nrnu_bad_null hν hN hin hs hrich) ?_
  rintro y ⟨x, ⟨hx, hns⟩, u, hu, hfree, c, hc, h1, h2⟩ κ hκ
  rw [h1, h2]
  exact nrnu_move_mem hx hns hu hfree ((by norm_num : (0 : ℝ) < 2⁻¹).trans hc.1) hκ

/-- **Theorem 6.16**, the Ansatz, from the properties of the smaller systems. -/
theorem ansatz_of_smaller (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate)
    {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀)
    (hin : SemialgebraicGraphs) (hs : M.SmallerSettled) (hrich0 : M.RichWordsTheorem)
    (hrich : ∀ (S : Finset (Fin ν)) (hS : S ⊆ M.box), (M.sub Finset.univ S hS).RichWordsTheorem) :
    M.Ansatz :=
  ansatz_of_nonrich_null hν hN hM hε₀ hcoll hrich0 (nonrich_insufficient_null hν hN hin hs hrich)

end Nrnu

alias nonrich_insufficient_null := Nrnu.nonrich_insufficient_null
alias ansatz_of_smaller := Nrnu.ansatz_of_smaller

end Model

end HardBallsBox
