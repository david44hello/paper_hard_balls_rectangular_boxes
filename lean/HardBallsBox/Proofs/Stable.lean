-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Definitions
public import HardBallsBox.Proofs.Slopes
public import HardBallsBox.Proofs.Trajectory

/-!
# Stable vectors of a regular forward half-orbit

The derivatives of the unfolded flow along a regular orbit exist at the free times, are unique and
compose. The slopes of the flat terminal graphs increase with the horizon and are bounded by the
reciprocal of the first free time, hence they converge to the curvature operator of the stable
graph. Stable vectors are transported to stable vectors, the pairing of their two components is
nonpositive and nondecreasing, and their velocity component is small at a suitable free time of
every interval `[t, 2 t]`.
-/

public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HardBallsBox

open Set Filter Topology
open scoped BigOperators

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ}

section Definitions

variable (M : Model ι ν)

/-- `B` is the curvature operator of the stable graph `{(p, -B p)}`. -/
@[expose] def IsStableSlope (q v : ℝ → Conf ι ν) (B : Conf ι ν →ₗ[ℝ] Conf ι ν) : Prop :=
  ∀ p ∈ M.velSpace, B p ∈ M.velSpace ∧ M.StableVec q v p (-B p)

/-- The orbit seen from time `t` on. -/
@[expose] def shift (q : ℝ → Conf ι ν) (t : ℝ) : ℝ → Conf ι ν := fun u => q (t + u)

end Definitions

variable {M : Model ι ν}

/-! ### Comparison of the norms -/

theorem stab_tendsto_mInner {α : Type*} {F : Filter α} {f g : α → Conf ι ν} {a b : Conf ι ν}
    (hf : Tendsto f F (𝓝 a)) (hg : Tendsto g F (𝓝 b)) :
    Tendsto (fun x => M.massInner (f x) (g x)) F (𝓝 (M.massInner a b)) := by
  unfold massInner
  exact tendsto_finsetSum _ fun i _ =>
    ((tendsto_pi_nhds.1 hf i).inner (tendsto_pi_nhds.1 hg i)).const_mul (M.mass i)

variable (M) in
theorem stab_norm_sq_le : ∃ C > 0, ∀ x : Conf ι ν, ‖x‖ ^ 2 ≤ C * M.massInner x x := by
  have hnn : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ (M.mass i)⁻¹ := fun i _ =>
    (inv_pos.2 (M.mass_pos i)).le
  refine ⟨1 + ∑ i, (M.mass i)⁻¹, by have := Finset.sum_nonneg hnn; linarith, fun x => ?_⟩
  have hx := mInner_self_nonneg (M := M) x
  have hC : 0 ≤ (1 + ∑ i, (M.mass i)⁻¹) * M.massInner x x :=
    mul_nonneg (by have := Finset.sum_nonneg hnn; linarith) hx
  rw [← Real.le_sqrt (norm_nonneg _) hC, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.le_sqrt (norm_nonneg _) hC]
  have h1 : M.mass i * ‖x i‖ ^ 2 ≤ M.massInner x x := by
    rw [← real_inner_self_eq_norm_sq]
    exact Finset.single_le_sum (f := fun j => M.mass j * inner ℝ (x j) (x j))
      (fun j _ => mul_nonneg (M.mass_pos j).le real_inner_self_nonneg) (Finset.mem_univ i)
  have h2 : (M.mass i)⁻¹ ≤ 1 + ∑ i, (M.mass i)⁻¹ := by
    have := Finset.single_le_sum hnn (Finset.mem_univ i); linarith
  have h3 := M.mass_pos i
  calc ‖x i‖ ^ 2 = (M.mass i)⁻¹ * (M.mass i * ‖x i‖ ^ 2) := by field_simp
    _ ≤ (M.mass i)⁻¹ * M.massInner x x := mul_le_mul_of_nonneg_left h1 (inv_pos.2 h3).le
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 hx

theorem stab_massNorm_lt {x : Conf ι ν} {ε : ℝ} (hε : 0 < ε) :
    M.massNorm x < ε ↔ M.massInner x x < ε ^ 2 := by
  unfold massNorm; exact Real.sqrt_lt' hε

/-- Every neighbourhood of zero contains a ball of the mass norm. -/
theorem stab_massNorm_small {U : Set (Conf ι ν)} (hU : U ∈ 𝓝 (0 : Conf ι ν)) :
    ∃ δ > 0, ∀ x : Conf ι ν, M.massNorm x < δ → x ∈ U := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨C, hC, hCx⟩ := stab_norm_sq_le M
  refine ⟨ε / √C, by positivity, fun x hx => h ?_⟩
  rw [stab_massNorm_lt (by positivity), div_pow, Real.sq_sqrt hC.le, lt_div_iff₀ hC] at hx
  rw [mem_ball_zero_iff]
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  linarith [hCx x]

/-- Every ball of the mass norm is a neighbourhood of its centre. -/
theorem stab_eventually_massNorm {α : Type*} {F : Filter α} {f : α → Conf ι ν}
    (hf : Tendsto f F (𝓝 0)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x in F, M.massNorm (f x) < ε := by
  have h := stab_tendsto_mInner (M := M) hf hf
  rw [mInner_zero_left] at h
  filter_upwards [h.eventually (gt_mem_nhds (pow_pos hε 2))] with x hx
  exact (stab_massNorm_lt hε).2 hx

/-! ### Words of one state -/

theorem stab_totalTime_nil (s : ℝ) : totalTime s ([] : List (M.Contact × ℝ)) = s := by
  simp [totalTime]

theorem stab_not_strict {c : M.Contact} {x : Conf ι ν} (h : c.Only x) : ¬ M.UStrict x :=
  fun h' => (h' _).ne' h.1

/-- Two words of the same total time that are followed by the same state are equal. -/
theorem Follows.stab_unique (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s s' : ℝ)
    (l' : List (M.Contact × ℝ)), Follows q V s l → Follows q V s' l' →
    totalTime s l = totalTime s' l' → s = s' ∧ l = l' := by
  induction l with
  | nil =>
    intro q V s s' l' hF hF' hT
    rw [stab_totalTime_nil] at hT
    cases l' with
    | nil => exact ⟨by rw [hT, stab_totalTime_nil], rfl⟩
    | cons b l' =>
      exfalso
      obtain ⟨hs, h1⟩ := hF
      obtain ⟨hs', _, h2, _, h4⟩ := hF'
      have h5 := h4.totalTime_pos
      rw [totalTime_cons] at hT
      exact stab_not_strict h2 (h1 s' ⟨hs', by linarith⟩)
  | cons a l ih =>
    intro q V s s' l' hF hF' hT
    obtain ⟨hs, h1, h2, h3, h4⟩ := hF
    cases l' with
    | nil =>
      exfalso
      obtain ⟨hs', h1'⟩ := hF'
      have h5 := h4.totalTime_pos
      rw [totalTime_cons, stab_totalTime_nil] at hT
      exact stab_not_strict h2 (h1' s ⟨hs, by linarith⟩)
    | cons b l' =>
      obtain ⟨hs', h1', h2', h3', h4'⟩ := hF'
      have hss : s = s' := by
        rcases lt_trichotomy s s' with h | h | h
        · exact absurd (h1' s ⟨hs, h⟩) (stab_not_strict h2)
        · exact h
        · exact absurd (h1 s' ⟨hs', h⟩) (stab_not_strict h2')
      subst hss
      obtain ⟨c, x⟩ := a
      obtain ⟨c', x'⟩ := b
      have hcc : c = c' := by
        by_contra h
        exact (h2'.2 c h).ne' h2.1
      subst hcc
      rw [totalTime_cons, totalTime_cons] at hT
      obtain ⟨h5, h6⟩ := ih _ _ _ _ _ h4 h4' (by simpa using hT)
      simp only at h5
      subst h5; subst h6
      exact ⟨rfl, rfl⟩

theorem stab_freeMap_add (s s' : ℝ) (ξ : Conf ι ν × Conf ι ν) :
    freeMap ι ν (s + s') ξ = freeMap ι ν s' (freeMap ι ν s ξ) := by
  obtain ⟨p, w⟩ := ξ
  rw [freeMap_apply, freeMap_apply, freeMap_apply]
  exact Prod.ext (by module) rfl

/-- Two words that follow each other join to one word: the last flight of the first one and the
first flight of the second one become one flight. -/
theorem Follows.stab_append (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s s' : ℝ)
    (l' : List (M.Contact × ℝ)), Follows q V s l →
    Follows (endState q V s l).1 (endState q V s l).2 s' l' →
    ∃ (r : ℝ) (k : List (M.Contact × ℝ)), Follows q V r k ∧
      totalTime r k = totalTime s l + totalTime s' l' ∧
      tangentMap q V r k =
        tangentMap (endState q V s l).1 (endState q V s l).2 s' l' ∘ₗ tangentMap q V s l := by
  induction l with
  | nil =>
    intro q V s s' l' hF hF'
    simp only [endState] at hF' ⊢
    refine ⟨s + s', l', (hF'.prolong hF.1 hF.2).1, ?_, LinearMap.ext fun ξ => ?_⟩
    · unfold totalTime; simp; ring
    · have key : q + (s + s') • V = q + s • V + s' • V := by module
      cases l' with
      | nil => exact stab_freeMap_add s s' ξ
      | cons b l' =>
        simp only [tangentMap, LinearMap.comp_apply, key]
        rw [stab_freeMap_add]
  | cons a l ih =>
    intro q V s s' l' hF hF'
    obtain ⟨hs, h1, h2, h3, h4⟩ := hF
    obtain ⟨r, k, h5, h6, h7⟩ := ih _ _ _ _ _ h4 hF'
    refine ⟨s, (a.1, r) :: k, ⟨hs, h1, h2, h3, h5⟩, ?_, ?_⟩
    · rw [totalTime_cons, totalTime_cons, h6]; ring
    · simp only [tangentMap, endState]
      rw [h7]; rfl

theorem Follows.stab_strict_end (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → M.UStrict (endState q V s l).1 := by
  induction l with
  | nil => intro q V s hF; exact hF.2 s ⟨hF.1, le_rfl⟩
  | cons a l ih => intro q V s hF; exact ih _ _ _ hF.2.2.2.2

/-! ### Uniqueness of regular trajectories -/

/-- Two trajectories that are regular at `τ` and agree shortly before `τ` agree at `τ`. -/
theorem RegularAt.stab_eq_of_left {q v q' v' : ℝ → Conf ι ν} {τ a : ℝ} (h : M.RegularAt q v τ)
    (h' : M.RegularAt q' v' τ) (ha : a < τ)
    (heq : ∀ u ∈ Ioo a τ, q u = q' u ∧ v u = v' u) : q τ = q' τ ∧ v τ = v' τ := by
  obtain ⟨vm, ε, hε, h1, -, h2⟩ := h
  obtain ⟨vm', ε', hε', h1', -, h2'⟩ := h'
  obtain ⟨u, hu1, hu2⟩ := exists_between
    (max_lt ha (max_lt (sub_lt_self τ hε) (sub_lt_self τ hε')))
  have hua : a < u := (le_max_left _ _).trans_lt hu1
  have hu3 := (le_max_right _ _).trans_lt hu1
  obtain ⟨h3, h4⟩ := h1 u ⟨(le_max_left _ _).trans_lt hu3, hu2⟩
  obtain ⟨h3', h4'⟩ := h1' u ⟨(le_max_right _ _).trans_lt hu3, hu2⟩
  obtain ⟨h5, h6⟩ := heq u ⟨hua, hu2⟩
  have hvm : vm = vm' := by rw [← h3, ← h3', h6]
  subst hvm
  have hq : q τ = q' τ := by
    rw [h4, h4'] at h5
    exact add_right_cancel h5
  refine ⟨hq, ?_⟩
  rw [← hq] at h2'
  rcases h2 with ⟨h7, h8⟩ | ⟨c, h7, h8, h9⟩ <;> rcases h2' with ⟨h7', h8'⟩ | ⟨c', h7', h8', h9'⟩
  · rw [h7, h7']
  · exact absurd h8 (stab_not_strict h7')
  · exact absurd h8' (stab_not_strict h7)
  · have hcc : c = c' := by
      by_contra hne
      exact (h7'.2 c hne).ne' h7.1
    rw [h9, h9', hcc]

/-- Two regular trajectories with the same initial state agree. -/
theorem stab_regular_unique {q v q' v' : ℝ → Conf ι ν} {T : ℝ}
    (h : ∀ τ ∈ Icc 0 T, M.RegularAt q v τ) (h' : ∀ τ ∈ Icc 0 T, M.RegularAt q' v' τ)
    (hq : q 0 = q' 0) (hv : v 0 = v' 0) : ∀ τ ∈ Icc 0 T, q τ = q' τ ∧ v τ = v' τ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨τ₀, hτ₀, hne⟩ := hcon
  set S : Set ℝ := {τ | τ ∈ Icc 0 T ∧ ¬ (q τ = q' τ ∧ v τ = v' τ)} with hS
  have hbdd : BddBelow S := ⟨0, fun a ha => ha.1.1⟩
  have hmem : τ₀ ∈ S := ⟨hτ₀, fun h1 => hne h1.1 h1.2⟩
  have hneS : S.Nonempty := ⟨τ₀, hmem⟩
  set m := sInf S with hm
  have hm0 : 0 ≤ m := le_csInf hneS fun a ha => ha.1.1
  have hmT : m ≤ T := (csInf_le hbdd hmem).trans hτ₀.2
  have hbefore : ∀ u ∈ Ico 0 m, q u = q' u ∧ v u = v' u := by
    intro u hu
    by_contra h1
    exact absurd (csInf_le hbdd ⟨⟨hu.1, hu.2.le.trans hmT⟩, h1⟩) (not_le.2 hu.2)
  have hat : q m = q' m ∧ v m = v' m := by
    rcases hm0.eq_or_lt with h1 | h1
    · rw [← h1]; exact ⟨hq, hv⟩
    · exact (h m ⟨hm0, hmT⟩).stab_eq_of_left (h' m ⟨hm0, hmT⟩) h1
        fun u hu => hbefore u ⟨hu.1.le, hu.2⟩
  obtain ⟨_, ε, hε, -, h1, -⟩ := h m ⟨hm0, hmT⟩
  obtain ⟨_, ε', hε', -, h1', -⟩ := h' m ⟨hm0, hmT⟩
  obtain ⟨b, hbS, hb⟩ := exists_lt_of_csInf_lt hneS (lt_add_of_pos_right m (lt_min hε hε'))
  have hmb : m ≤ b := csInf_le hbdd hbS
  obtain ⟨h2, h3⟩ := h1 b ⟨hmb, by linarith [min_le_left ε ε']⟩
  obtain ⟨h2', h3'⟩ := h1' b ⟨hmb, by linarith [min_le_right ε ε']⟩
  exact hbS.2 ⟨by rw [h3, h3', hat.1, hat.2], by rw [h2, h2', hat.2]⟩

/-- A word that is followed by the initial state of a regular trajectory ends at the state of the
trajectory. -/
theorem Follows.stab_endState_eq {q v : ℝ → Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)}
    (hreg : M.IsURegularTrajectoryOn (Icc 0 (totalTime s l)) q v) (h0 : M.UStrict (q 0))
    (hF : Follows (q 0) (v 0) s l) :
    endState (q 0) (v 0) s l = (q (totalTime s l), v (totalTime s l)) := by
  obtain ⟨q', v', h1, h2, h3, h4⟩ := exists_trajectory_of_follows h0 hF
  obtain ⟨h5, h6⟩ := stab_regular_unique ((regularOn_iff _ _ _).1 hreg) ((regularOn_iff _ _ _).1 h1)
    h2.symm h3.symm _ ⟨hF.totalTime_pos.le, le_rfl⟩
  rw [← h4, h5, h6]

/-! ### Free times and derivatives along an orbit -/

theorem IsFree.stab_strict {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Ici 0) q v)
    {t : ℝ} (ht : 0 ≤ t) (h : M.IsFree q t) : M.UStrict (q t) :=
  (ustrict_iff _).2 ⟨(hreg t ht).1, h⟩

theorem stab_free_right {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Ici 0) q v) {a : ℝ}
    (ha : 0 ≤ a) : ∃ ε > 0, ∀ t ∈ Ioo a (a + ε), M.IsFree q t := by
  obtain ⟨vm, ε, hε, -, h1, -⟩ := (regularOn_iff _ _ _).1 hreg a ha
  refine ⟨ε, hε, fun t ht => ?_⟩
  have h2 := ((regularOn_iff _ _ _).1 hreg t (ha.trans ht.1.le)).strict ht.1 fun w hw => by
    rw [(h1 w ⟨hw.1.le, hw.2.trans ht.2⟩).1, (h1 t ⟨ht.1.le, ht.2⟩).1]
  exact ((ustrict_iff _).1 h2).2

/-- Every interval of positive times contains free times. -/
theorem stab_exists_free_between {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Ici 0) q v)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : ∃ t ∈ Ioo a b, M.IsFree q t := by
  obtain ⟨ε, hε, h⟩ := stab_free_right hreg ha
  obtain ⟨t, h1, h2⟩ := exists_between (lt_min hab (lt_add_of_pos_right a hε))
  exact ⟨t, ⟨h1, h2.trans_le (min_le_left _ _)⟩, h t ⟨h1, h2.trans_le (min_le_right _ _)⟩⟩

theorem stab_shift_zero (q : ℝ → Conf ι ν) (t : ℝ) : shift q t 0 = q t := by
  unfold shift; rw [add_zero]

theorem IsURegularTrajectoryOn.stab_shift {q v : ℝ → Conf ι ν}
    (hreg : M.IsURegularTrajectoryOn (Ici 0) q v) {t : ℝ} (ht : 0 ≤ t) :
    M.IsURegularTrajectoryOn (Ici 0) (shift q t) (shift v t) := by
  intro τ hτ
  obtain ⟨h1, vm, ε, hε, h2, h3, h4⟩ := hreg (t + τ) (add_nonneg ht hτ)
  refine ⟨h1, vm, ε, hε, fun u hu => ?_, fun u hu => ?_, h4⟩
  · obtain ⟨h5, h6⟩ := h2 (t + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ⟨h5, h6.trans (by rw [add_sub_add_left_eq_sub]; rfl)⟩
  · obtain ⟨h5, h6⟩ := h3 (t + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ⟨h5, h6.trans (by rw [add_sub_add_left_eq_sub]; rfl)⟩

theorem IsFree.stab_shift {q : ℝ → Conf ι ν} {t : ℝ} (h : M.IsFree q t) :
    M.IsFree (shift q t) 0 := by
  unfold IsFree; rw [stab_shift_zero]; exact h

theorem IsTangent.stab_exists {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Ici 0) q v)
    (h0 : M.IsFree q 0) {t : ℝ} (ht : 0 < t) (h : M.IsFree q t) : ∃ A, M.IsTangent q v t A := by
  obtain ⟨s, l, -, h2, h3, -⟩ := exists_follows_of_regular ht
    (fun τ hτ => hreg τ hτ.1) h0 h
  exact ⟨_, s, l, h2, h3, rfl⟩

theorem IsTangent.stab_unique {q v : ℝ → Conf ι ν} {t : ℝ}
    {A A' : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)} (h : M.IsTangent q v t A)
    (h' : M.IsTangent q v t A') : A = A' := by
  obtain ⟨s, l, h1, h2, rfl⟩ := h
  obtain ⟨s', l', h1', h2', rfl⟩ := h'
  obtain ⟨rfl, rfl⟩ := h1.stab_unique l _ _ _ _ _ h1' (h2.trans h2'.symm)
  rfl

theorem IsTangent.stab_pos {q v : ℝ → Conf ι ν} {t : ℝ}
    {A : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)} (h : M.IsTangent q v t A) :
    0 < t := by
  obtain ⟨s, l, h1, rfl, rfl⟩ := h
  exact h1.totalTime_pos

theorem IsTangent.stab_free {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Ici 0) q v)
    (h0 : M.IsFree q 0) {t : ℝ} {A : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)}
    (h : M.IsTangent q v t A) : M.IsFree q t := by
  obtain ⟨s, l, h1, rfl, rfl⟩ := h
  have h2 := h1.stab_endState_eq (fun τ hτ => hreg τ hτ.1) (h0.stab_strict hreg le_rfl)
  have h3 := h1.stab_strict_end
  rw [h2] at h3
  exact ((ustrict_iff _).1 h3).2

theorem IsTangent.stab_comp {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Ici 0) q v)
    (h0 : M.IsFree q 0) {t t' : ℝ} {A A' : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)}
    (h : M.IsTangent q v t A) (h' : M.IsTangent (shift q t) (shift v t) t' A') :
    M.IsTangent q v (t + t') (A' ∘ₗ A) := by
  obtain ⟨s, l, h1, rfl, rfl⟩ := h
  obtain ⟨s', l', h1', rfl, rfl⟩ := h'
  have h2 := h1.stab_endState_eq (fun τ hτ => hreg τ hτ.1) (h0.stab_strict hreg le_rfl)
  rw [stab_shift_zero, stab_shift_zero] at h1' ⊢
  have h3 : Follows (endState (q 0) (v 0) s l).1 (endState (q 0) (v 0) s l).2 s' l' := by
    rw [h2]; exact h1'
  obtain ⟨r, k, h4, h5, h6⟩ := h1.stab_append l _ _ _ _ _ h3
  refine ⟨r, k, h4, h5, ?_⟩
  rw [h6, h2]

/-- Along a regular orbit the derivatives of the flow exist at all free times, are unique, and
compose. -/
theorem isTangent_props {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Ici 0) q v)
    (h0 : M.IsFree q 0) :
    (∀ t > 0, M.IsFree q t → ∃! A, M.IsTangent q v t A) ∧
    (∀ t A, M.IsTangent q v t A → 0 < t ∧ M.IsFree q t) ∧
    (∀ t > 0, M.IsFree q t → M.IsURegularTrajectoryOn (Ici 0) (shift q t) (shift v t)) ∧
    ∀ t t' A A', M.IsTangent q v t A → M.IsTangent (shift q t) (shift v t) t' A' →
      M.IsTangent q v (t + t') (A' ∘ₗ A) := by
  refine ⟨fun t ht h => ?_, fun t A h => ⟨h.stab_pos, h.stab_free hreg h0⟩,
    fun t ht _ => hreg.stab_shift ht.le, fun t t' A A' h h' => h.stab_comp hreg h0 h'⟩
  obtain ⟨A, hA⟩ := IsTangent.stab_exists hreg h0 ht h
  exact ⟨A, hA, fun A' hA' => hA'.stab_unique hA⟩

/-! ### Properties of the derivatives -/

theorem IsTangent.stab_mem {q v : ℝ → Conf ι ν} {t : ℝ}
    {A : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)} (h : M.IsTangent q v t A)
    {p u : Conf ι ν} (hp : p ∈ M.velSpace) (hu : u ∈ M.velSpace) :
    (A (p, u)).1 ∈ M.velSpace ∧ (A (p, u)).2 ∈ M.velSpace := by
  obtain ⟨s, l, h1, rfl, rfl⟩ := h
  exact tangentMap_mem l _ _ _ (p, u) hp hu

/-- The pairing of the two components does not decrease. -/
theorem IsTangent.stab_monotone {q v : ℝ → Conf ι ν} {t : ℝ}
    {A : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)} (h : M.IsTangent q v t A)
    (p u : Conf ι ν) : M.massInner p u ≤ M.massInner (A (p, u)).1 (A (p, u)).2 := by
  obtain ⟨s, l, h1, rfl, rfl⟩ := h
  have h2 := tangentMap_monotone l _ _ _ h1 (p, u)
  have h3 := mul_nonneg h1.pos.le (mInner_self_nonneg (M := M) u)
  simp only at h2
  linarith

/-- The first flight lasts at least as long as no contact is active. -/
theorem stab_first_flight {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Ici 0) q v)
    (h0 : M.IsFree q 0) {s₀ : ℝ} (hs₀ : ∀ u ∈ Ioo 0 s₀, M.IsFree q u) {s : ℝ}
    {l : List (M.Contact × ℝ)} (hF : Follows (q 0) (v 0) s l) (hT : s₀ ≤ totalTime s l) :
    s₀ ≤ s := by
  by_contra hlt
  rw [not_le] at hlt
  have hs := hF.pos
  cases l with
  | nil => rw [stab_totalTime_nil] at hT; linarith
  | cons a l =>
    obtain ⟨s₁, l₁, -, h1, h2, -⟩ := exists_follows_of_regular hs
      (fun τ hτ => hreg τ hτ.1) h0 (hs₀ s ⟨hs, hlt⟩)
    cases l₁ with
    | nil =>
      rw [stab_totalTime_nil] at h2
      subst h2
      exact stab_not_strict hF.2.2.1 (h1.2 s₁ ⟨hs, le_rfl⟩)
    | cons b l₁ =>
      have h3 := h1.2.2.2.2.totalTime_pos
      rw [totalTime_cons] at h2
      exact stab_not_strict h1.2.2.1 (hF.2.1 s₁ ⟨h1.1, by linarith⟩)

/-- The slope of the flat terminal graph at a free horizon `T`. -/
theorem stab_exists_horizonSlope {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Ici 0) q v)
    (h0 : M.IsFree q 0) {T : ℝ} (hT : 0 < T) (h : M.IsFree q T) :
    ∃ B : Conf ι ν →ₗ[ℝ] Conf ι ν, (∀ p ∈ M.velSpace, B p ∈ M.velSpace) ∧
      (∀ A, M.IsTangent q v T A → ∀ p ∈ M.velSpace, (A (p, -B p)).2 = 0) ∧
      (∀ A, M.IsTangent q v T A → ∀ p ∈ M.velSpace, ∀ u ∈ M.velSpace, (A (p, u)).2 = 0 →
        u = -B p) ∧
      (∀ p ∈ M.velSpace, ∀ u ∈ M.velSpace, M.massInner (B p) u = M.massInner p (B u)) ∧
      ∀ s, (∀ u ∈ Ioo 0 s, M.IsFree q u) → s ≤ T → ∀ p ∈ M.velSpace,
        s * M.massInner (B p) (B p) ≤ M.massInner p (B p) := by
  obtain ⟨A₀, hA₀⟩ := IsTangent.stab_exists hreg h0 hT h
  obtain ⟨s, l, h1, h2, h3⟩ := id hA₀
  obtain ⟨B, h4, h5, h6, h7⟩ := exists_flatSlope h1
  rw [← h3] at h4 h5
  refine ⟨B, fun p hp => (h4 p hp).1, fun A hA p hp => ?_, fun A hA p hp u hu hflat => ?_, h6,
    fun s' hs' hs'T p hp => ?_⟩
  · rw [hA.stab_unique hA₀]; exact (h4 p hp).2
  · rw [hA.stab_unique hA₀] at hflat; exact h5 p hp u hu hflat
  · have h8 := stab_first_flight hreg h0 hs' h1 (by rw [h2]; exact hs'T)
    exact (mul_le_mul_of_nonneg_right h8 (mInner_self_nonneg _)).trans (h7 p hp)

/-- The slopes increase with the horizon. -/
theorem stab_horizonSlope_mono {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Ici 0) q v)
    (h0 : M.IsFree q 0) {T T' : ℝ} (hT : 0 < T) (hTT : T < T') (h : M.IsFree q T)
    (h' : M.IsFree q T') {p u u' : Conf ι ν} (hp : p ∈ M.velSpace) (hu : u ∈ M.velSpace)
    (hu' : u' ∈ M.velSpace) (hf : ∀ A, M.IsTangent q v T A → (A (p, u)).2 = 0)
    (hf' : ∀ A, M.IsTangent q v T' A → (A (p, u')).2 = 0) :
    M.massInner p u' ≤ M.massInner p u := by
  obtain ⟨A, hA⟩ := IsTangent.stab_exists hreg h0 hT h
  obtain ⟨A', hA'⟩ := IsTangent.stab_exists hreg h0 (hT.trans hTT) h'
  have h1 := hf A hA
  have h2 := hf' A' hA'
  obtain ⟨s, l, h3, h4, rfl⟩ := hA
  obtain ⟨s', l', h3', h4', rfl⟩ := hA'
  exact (flatSlope_mono hT hTT (fun τ hτ => hreg τ hτ.1) h0 h h' h3 h4 h3' h4' p u u' hp hu hu'
    h1 h2).1

theorem stab_neg_right (x y : Conf ι ν) : M.massInner x (-y) = -M.massInner x y := by
  rw [← neg_one_smul ℝ y, mInner_smul_right]; ring

theorem stab_neg_left (x y : Conf ι ν) : M.massInner (-x) y = -M.massInner x y := by
  rw [← neg_one_smul ℝ x, mInner_smul_left]; ring

/-- A symmetric nonnegative operator `B` with `s ‖B p‖² ≤ ⟨p, B p⟩` is bounded by `1 / s`. -/
theorem stab_slope_bound {s : ℝ} (hs : 0 < s) {p x : Conf ι ν}
    (h : s * M.massInner x x ≤ M.massInner p x) : s * M.massInner p x ≤ M.massInner p p := by
  have h1 := mInner_self_nonneg (M := M) (p - s • x)
  simp only [mInner_sub_left, mInner_sub_right, mInner_smul_left, mInner_smul_right] at h1
  rw [mInner_comm x p] at h1
  nlinarith

/-- The flat terminal graphs converge: there is a linear operator `B` such that the velocity
variations that are flat for the horizon `T` tend to `-B p`. -/
theorem stab_exists_limitSlope {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Ici 0) q v)
    (h0 : M.IsFree q 0) :
    ∃ B : Conf ι ν →ₗ[ℝ] Conf ι ν, ∃ (T : ℕ → ℝ) (Bn : ℕ → Conf ι ν →ₗ[ℝ] Conf ι ν),
      Tendsto T atTop atTop ∧ (∀ p ∈ M.velSpace, Tendsto (fun n => Bn n p) atTop (𝓝 (B p))) ∧
      (∀ n, 0 < T n ∧ M.IsFree q (T n) ∧ (∀ p ∈ M.velSpace, Bn n p ∈ M.velSpace) ∧
        (∀ A, M.IsTangent q v (T n) A → ∀ p ∈ M.velSpace, (A (p, -Bn n p)).2 = 0) ∧
        (∀ A, M.IsTangent q v (T n) A → ∀ p ∈ M.velSpace, ∀ u ∈ M.velSpace, (A (p, u)).2 = 0 →
          u = -Bn n p) ∧
        (∀ p ∈ M.velSpace, ∀ u ∈ M.velSpace, M.massInner (Bn n p) u = M.massInner p (Bn n u)) ∧
        ∀ s, (∀ u ∈ Ioo 0 s, M.IsFree q u) → s ≤ T n → ∀ p ∈ M.velSpace,
          s * M.massInner (Bn n p) (Bn n p) ≤ M.massInner p (Bn n p)) ∧
      ∀ p ∈ M.velSpace, M.StableVec q v p (-B p) := by
  obtain ⟨s₀, hs₀, hfree⟩ := stab_free_right hreg (le_refl (0 : ℝ))
  rw [zero_add] at hfree
  -- the free horizons after the first free time
  let F : Type := {T : ℝ // s₀ ≤ T ∧ M.IsFree q T}
  have hF : ∀ a : ℝ, ∃ T : F, a < T.1 := fun a => by
    obtain ⟨T, h1, h2⟩ := stab_exists_free_between hreg (le_max_of_le_right hs₀.le : 0 ≤ max a s₀)
      (lt_add_one (max a s₀))
    exact ⟨⟨T, (le_max_right _ _).trans h1.1.le, h2⟩, (le_max_left _ _).trans_lt h1.1⟩
  have : Nonempty F := ⟨(hF 0).choose⟩
  have hpos : ∀ T : F, 0 < T.1 := fun T => hs₀.trans_le T.2.1
  choose Bf hB1 hB2 hB3 hB4 hB5 using fun T : F => stab_exists_horizonSlope hreg h0 (hpos T) T.2.2
  have hbd : ∀ T : F, ∀ p ∈ M.velSpace,
      s₀ * M.massInner (Bf T p) (Bf T p) ≤ M.massInner p (Bf T p) := fun T =>
    hB5 T s₀ hfree T.2.1
  have hmono : ∀ p ∈ M.velSpace, Monotone fun T : F => M.massInner p (Bf T p) := by
    intro p hp T T' hTT
    rcases (show T.1 ≤ T'.1 from hTT).eq_or_lt with h1 | h1
    · rw [Subtype.ext h1]
    · have h2 := stab_horizonSlope_mono hreg h0 (hpos T) h1 T.2.2 T'.2.2 hp
        (M.velSpace.neg_mem (hB1 T p hp)) (M.velSpace.neg_mem (hB1 T' p hp))
        (fun A hA => hB2 T A hA p hp) (fun A hA => hB2 T' A hA p hp)
      rw [stab_neg_right, stab_neg_right] at h2
      exact neg_le_neg_iff.1 h2
  have hbdd : ∀ p ∈ M.velSpace, BddAbove (range fun T : F => M.massInner p (Bf T p)) := by
    rintro p hp
    refine ⟨M.massInner p p / s₀, ?_⟩
    rintro _ ⟨T, rfl⟩
    rw [le_div_iff₀ hs₀, mul_comm]
    exact stab_slope_bound hs₀ (hbd T p hp)
  -- the squared distance of two slopes is bounded by the difference of the forms
  have hdiff : ∀ p ∈ M.velSpace, ∀ T T' : F, T ≤ T' →
      s₀ * M.massInner (Bf T' p - Bf T p) (Bf T' p - Bf T p) ≤
        M.massInner p (Bf T' p) - M.massInner p (Bf T p) := by
    intro p hp T T' hTT
    set x := Bf T' p - Bf T p with hx
    have hxm : x ∈ M.velSpace := M.velSpace.sub_mem (hB1 T' p hp) (hB1 T p hp)
    have h1 := hmono (p - s₀ • x) (M.velSpace.sub_mem hp (M.velSpace.smul_mem _ hxm)) hTT
    have h2 := stab_slope_bound hs₀ (hbd T' x hxm)
    have h3 : 0 ≤ M.massInner x (Bf T x) :=
      (mul_nonneg hs₀.le (mInner_self_nonneg _)).trans (hbd T x hxm)
    have h4 : M.massInner p (Bf T' x) - M.massInner p (Bf T x) = M.massInner x x := by
      rw [← hB4 T' p hp x hxm, ← hB4 T p hp x hxm, ← mInner_sub_left]
    have h5 : M.massInner x (Bf T' p) - M.massInner x (Bf T p) = M.massInner x x := by
      rw [← mInner_sub_right]
    simp only [map_sub, map_smul, mInner_sub_left, mInner_sub_right, mInner_smul_left,
      mInner_smul_right] at h1
    nlinarith [mul_nonneg hs₀.le h3, mul_nonneg hs₀.le (sub_nonneg.2 h2)]
  obtain ⟨C, hC, hCx⟩ := stab_norm_sq_le M
  have hcauchy : ∀ p ∈ M.velSpace, ∃ b, Tendsto (fun T : F => Bf T p) atTop (𝓝 b) := by
    intro p hp
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
    have h1 := (tendsto_atTop_ciSup (hmono p hp) (hbdd p hp)).cauchySeq
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 h1 (s₀ * ε ^ 2 / C) (by positivity)
    refine ⟨N, fun T hT => ?_⟩
    have h2 := (le_abs_self _).trans_lt (hN T hT)
    have h3 := (hdiff p hp N T hT).trans_lt h2
    rw [lt_div_iff₀ hC] at h3
    rw [dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ((hCx _).trans_lt ?_)
    refine lt_of_mul_lt_mul_left ?_ hs₀.le
    linarith
  choose! f hf using hcauchy
  have hlim : Tendsto (fun (T : F) (p : M.velSpace) => ((Bf T).comp M.velSpace.subtype) p) atTop
      (𝓝 fun p : M.velSpace => f p.1) := tendsto_pi_nhds.2 fun p => hf p.1 p.2
  obtain ⟨B, hB⟩ := LinearMap.exists_extend (linearMapOfTendsto _ _ hlim)
  have hBf : ∀ p ∈ M.velSpace, B p = f p := fun p hp => LinearMap.congr_fun hB ⟨p, hp⟩
  have hBt : ∀ p ∈ M.velSpace, Tendsto (fun T : F => Bf T p) atTop (𝓝 (B p)) := fun p hp => by
    rw [hBf p hp]; exact hf p hp
  -- a sequence of horizons
  choose Tn hTn using fun n : ℕ => hF n
  have hTn1 : Tendsto (fun n => (Tn n).1) atTop atTop :=
    tendsto_atTop_mono (fun n => (hTn n).le) tendsto_natCast_atTop_atTop
  have hTn2 : Tendsto Tn atTop atTop := by
    refine tendsto_atTop.2 fun T => ?_
    filter_upwards [hTn1.eventually_ge_atTop T.1] with n hn
    exact hn
  refine ⟨B, fun n => (Tn n).1, fun n => Bf (Tn n), hTn1, fun p hp => (hBt p hp).comp hTn2,
    fun n => ⟨hpos _, (Tn n).2.2, hB1 _, hB2 _, hB3 _, hB4 _, hB5 _⟩, fun p hp => ?_⟩
  have hBm : B p ∈ M.velSpace := by
    have hcl : IsClosed (M.velSpace : Set (Conf ι ν)) := M.velSpace.isClosed_of_finiteDimensional
    exact hcl.mem_of_tendsto (hBt p hp) (Eventually.of_forall fun T => hB1 T p hp)
  refine ⟨hp, M.velSpace.neg_mem hBm, fun ε hε => ?_⟩
  have h1 : Tendsto (fun T : F => Bf T p - B p) atTop (𝓝 0) := by
    simpa using (hBt p hp).sub_const (B p)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (stab_eventually_massNorm (M := M) h1 hε)
  refine ⟨T₁.1, fun T hT A hA u' hu' hflat => ?_⟩
  have h2 := hT₁ ⟨T, T₁.2.1.trans hT.le, hA.stab_free hreg h0⟩ hT.le
  rw [hB3 ⟨T, T₁.2.1.trans hT.le, hA.stab_free hreg h0⟩ A hA p hp u' hu' hflat, sub_neg_eq_add,
    neg_add_eq_sub]
  exact h2

/-- A stable vector is the limit of the flat vectors along every sequence of free horizons. -/
theorem StableVec.stab_tendsto {q v : ℝ → Conf ι ν} {p u : Conf ι ν} (h : M.StableVec q v p u)
    {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    {A : ℕ → (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)}
    (hA : ∀ n, M.IsTangent q v (T n) (A n)) {u' : ℕ → Conf ι ν} (hu' : ∀ n, u' n ∈ M.velSpace)
    (hflat : ∀ n, (A n (p, u' n)).2 = 0) : Tendsto u' atTop (𝓝 u) := by
  have h1 : Tendsto (fun n => u - u' n) atTop (𝓝 0) := by
    refine tendsto_iff_eventually.2 fun {U} hU => ?_
    obtain ⟨δ, hδ, h2⟩ := stab_massNorm_small (M := M) hU
    obtain ⟨T₀, h3⟩ := h.2.2 δ hδ
    filter_upwards [hT.eventually_gt_atTop T₀] with n hn
    exact h2 _ (h3 _ hn _ (hA n) _ (hu' n) (hflat n))
  simpa using h1.const_sub u

/-- The stable graph of a regular forward half-orbit exists. Its curvature operator is symmetric and
nonnegative, bounded by the reciprocal of the first free time, unique on `𝒵`, and it vanishes on
the velocity. -/
theorem exists_stableSlope {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Ici 0) q v)
    (h0 : M.IsFree q 0) (hZ : v 0 ∈ M.velSpace) :
    ∃ B, M.IsStableSlope q v B ∧
      (∀ p u, M.StableVec q v p u → u = -B p) ∧
      (∀ p ∈ M.velSpace, ∀ u ∈ M.velSpace, M.massInner (B p) u = M.massInner p (B u)) ∧
      (∀ p ∈ M.velSpace, 0 ≤ M.massInner p (B p)) ∧
      (∀ s > 0, (∀ u ∈ Ioo 0 s, M.IsFree q u) → ∀ p ∈ M.velSpace,
        s * M.massInner (B p) (B p) ≤ M.massInner p (B p)) ∧
      B (v 0) = 0 := by
  obtain ⟨B, T, Bn, hT, hlim, hprop, hst⟩ := stab_exists_limitSlope hreg h0
  choose hTpos hTfree hB1 hB2 hB3 hB4 hB5 using hprop
  choose A hA using fun n => IsTangent.stab_exists hreg h0 (hTpos n) (hTfree n)
  have hbound : ∀ s > 0, (∀ u ∈ Ioo 0 s, M.IsFree q u) → ∀ p ∈ M.velSpace,
      s * M.massInner (B p) (B p) ≤ M.massInner p (B p) := by
    intro s hs hfree p hp
    refine le_of_tendsto_of_tendsto
      ((stab_tendsto_mInner (M := M) (hlim p hp) (hlim p hp)).const_mul s)
      (stab_tendsto_mInner (M := M) tendsto_const_nhds (hlim p hp)) ?_
    filter_upwards [hT.eventually_ge_atTop s] with n hn
    exact hB5 n s hfree hn p hp
  refine ⟨B, fun p hp => ⟨?_, hst p hp⟩, fun p u h => ?_, fun p hp u hu => ?_, fun p hp => ?_,
    hbound, ?_⟩
  · have := (hst p hp).2.1
    rwa [neg_mem_iff] at this
  · refine tendsto_nhds_unique (h.stab_tendsto hT hA (fun n => M.velSpace.neg_mem (hB1 n p h.1))
      fun n => hB2 n _ (hA n) p h.1) (hlim p h.1).neg
  · refine tendsto_nhds_unique
      (stab_tendsto_mInner (M := M) (hlim p hp) (tendsto_const_nhds (x := u))) ?_
    have h1 := stab_tendsto_mInner (M := M) (tendsto_const_nhds (x := p)) (hlim u hu)
    exact h1.congr fun n => (hB4 n p hp u hu).symm
  · obtain ⟨s₀, hs₀, hfree⟩ := stab_free_right hreg (le_refl (0 : ℝ))
    rw [zero_add] at hfree
    exact (mul_nonneg hs₀.le (mInner_self_nonneg _)).trans (hbound s₀ hs₀ hfree p hp)
  · refine tendsto_nhds_unique (hlim (v 0) hZ) (tendsto_const_nhds.congr fun n => ?_)
    have h1 : (A n (v 0, 0)).2 = 0 := by
      obtain ⟨s, l, h1, h2, h3⟩ := hA n
      rw [h3, tangentMap_flow l _ _ _ h1]
    have h2 := hB3 n _ (hA n) (v 0) hZ 0 M.velSpace.zero_mem h1
    exact (neg_eq_zero.1 h2.symm).symm

/-! ### Transport of stable vectors -/

/-- The pairing of the two components of a stable vector is nonpositive. -/
theorem StableVec.stab_pairing_nonpos {q v : ℝ → Conf ι ν}
    (hreg : M.IsURegularTrajectoryOn (Ici 0) q v) (h0 : M.IsFree q 0) {p u : Conf ι ν}
    (h : M.StableVec q v p u) : M.massInner p u ≤ 0 := by
  obtain ⟨B, T, Bn, hT, -, hprop, -⟩ := stab_exists_limitSlope hreg h0
  choose hTpos hTfree hB1 hB2 _ _ _ using hprop
  choose A hA using fun n => IsTangent.stab_exists hreg h0 (hTpos n) (hTfree n)
  have h1 := h.stab_tendsto hT hA (fun n => M.velSpace.neg_mem (hB1 n p h.1))
      fun n => hB2 n _ (hA n) p h.1
  refine le_of_tendsto (stab_tendsto_mInner (M := M) (tendsto_const_nhds (x := p)) h1)
    (Eventually.of_forall fun n => ?_)
  have h2 := (hA n).stab_monotone p (-Bn n p)
  rwa [hB2 n _ (hA n) p h.1, mInner_zero_right] at h2

/-- A flat vector for a horizon after the first free time has a bounded slope. -/
theorem stab_flat_bound {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Ici 0) q v)
    (h0 : M.IsFree q 0) {s₀ : ℝ} (hs₀ : 0 < s₀) (hfree : ∀ u ∈ Ioo 0 s₀, M.IsFree q u) {T : ℝ}
    (hT : s₀ ≤ T) {A : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)}
    (hA : M.IsTangent q v T A) {p u : Conf ι ν} (hflat : (A (p, u)).2 = 0) :
    s₀ ^ 2 * M.massInner u u ≤ M.massInner p p := by
  obtain ⟨s, l, h1, h2, rfl⟩ := hA
  have h3 := stab_first_flight hreg h0 hfree h1 (by rw [h2]; exact hT)
  have h4 := tangentMap_monotone l _ _ _ h1 (p, u)
  rw [hflat, mInner_zero_right] at h4
  simp only at h4
  have h5 := mul_le_mul_of_nonneg_right h3 (mInner_self_nonneg (M := M) u)
  have h6 : s₀ * (M.massInner p u + s₀ * M.massInner u u) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hs₀.le (by linarith)
  have h7 := mInner_self_nonneg (M := M) (p + s₀ • u)
  simp only [mInner_add_left, mInner_add_right, mInner_smul_left, mInner_smul_right] at h7
  rw [mInner_comm u p] at h7
  linarith

theorem stab_sub_le (x y : Conf ι ν) :
    M.massInner (x - y) (x - y) ≤ 2 * M.massInner x x + 2 * M.massInner y y := by
  have h := mInner_self_nonneg (M := M) (x + y)
  simp only [mInner_add_left, mInner_add_right] at h
  simp only [mInner_sub_left, mInner_sub_right]
  linarith

theorem StableVec.stab_map {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Ici 0) q v)
    (h0 : M.IsFree q 0) {p u : Conf ι ν} (h : M.StableVec q v p u) {t : ℝ}
    {A : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)} (hA : M.IsTangent q v t A) :
    M.StableVec (shift q t) (shift v t) (A (p, u)).1 (A (p, u)).2 := by
  have hreg' := hreg.stab_shift hA.stab_pos.le
  have h0' := (hA.stab_free hreg h0).stab_shift
  obtain ⟨s₀, hs₀, hfree⟩ := stab_free_right hreg' (le_refl (0 : ℝ))
  rw [zero_add] at hfree
  obtain ⟨hm1, hm2⟩ := hA.stab_mem h.1 h.2.1
  refine ⟨hm1, hm2, fun ε hε => ?_⟩
  -- the size of the image of a small velocity variation
  have hAc : Tendsto (fun x : Conf ι ν => A (0, x)) (𝓝 0) (𝓝 (0, 0)) := by
    have h1 : Continuous fun x : Conf ι ν => A (0, x) :=
      (LinearMap.continuous_of_finiteDimensional A).comp (Continuous.prodMk_right 0)
    have h2 := h1.tendsto 0
    rwa [show ((0 : Conf ι ν), (0 : Conf ι ν)) = 0 from rfl, map_zero] at h2
  have h1 := (Continuous.fst continuous_id).tendsto ((0 : Conf ι ν), (0 : Conf ι ν)) |>.comp hAc
  have h2 := (Continuous.snd continuous_id).tendsto ((0 : Conf ι ν), (0 : Conf ι ν)) |>.comp hAc
  have h3 := ((stab_tendsto_mInner (M := M) h2 h2).const_mul 2).add
    ((stab_tendsto_mInner (M := M) h1 h1).const_mul (2 / s₀ ^ 2))
  simp only [id_eq, mInner_zero_left, mul_zero, add_zero, Function.comp_apply] at h3
  obtain ⟨δ, hδ, h4⟩ := stab_massNorm_small (M := M)
    (h3.eventually (gt_mem_nhds (pow_pos hε 2)))
  obtain ⟨T₀, hT₀⟩ := h.2.2 δ hδ
  refine ⟨max (T₀ - t) s₀, fun T' hT' A' hA' x hx hflat => ?_⟩
  have hcomp := hA.stab_comp hreg h0 hA'
  obtain ⟨B, hB1, hB2, -⟩ := stab_exists_horizonSlope hreg h0 hcomp.stab_pos
    (hcomp.stab_free hreg h0)
  have h5 := hB2 _ hcomp p h.1
  have h6 := h4 _ (hT₀ (t + T') (by linarith [(le_max_left (T₀ - t) s₀).trans_lt hT']) _ hcomp _
    (M.velSpace.neg_mem (hB1 p h.1)) h5)
  set y := -B p with hy
  have h7 : A (0, u - y) = A (p, u) - A (p, y) := by rw [← map_sub]; simp
  simp only [mem_ofPred_eq, h7, Prod.fst_sub, Prod.snd_sub] at h6
  -- the difference of the two flat vectors is flat
  have h8 : (A' ((A (p, u)).1 - (A (p, y)).1, x - (A (p, y)).2)).2 = 0 := by
    have h9 : A' ((A (p, u)).1 - (A (p, y)).1, x - (A (p, y)).2) =
        A' ((A (p, u)).1, x) - A' (A (p, y)) := by rw [← map_sub]; rfl
    rw [h9, Prod.snd_sub, hflat, zero_sub, neg_eq_zero]
    exact h5
  have h9 := stab_flat_bound hreg' h0' hs₀ hfree ((le_max_right (T₀ - t) s₀).trans hT'.le) hA' h8
  rw [stab_massNorm_lt hε]
  have h10 := stab_sub_le (M := M) ((A (p, u)).2 - (A (p, y)).2) (x - (A (p, y)).2)
  rw [sub_sub_sub_cancel_right] at h10
  refine h10.trans_lt (lt_of_le_of_lt ?_ h6)
  have h11 := (le_div_iff₀' (pow_pos hs₀ 2)).2 h9
  rw [div_mul_eq_mul_div, mul_div_assoc]
  linarith

/-- The growth of the spatial norm is bounded by the final pairing. -/
theorem stab_norm_fst_le (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → ∀ p w : Conf ι ν,
    M.massInner (tangentMap q V s l (p, w)).1 (tangentMap q V s l (p, w)).1 ≤ M.massInner p p +
      2 * totalTime s l *
        M.massInner (tangentMap q V s l (p, w)).1 (tangentMap q V s l (p, w)).2 := by
  have hfree : ∀ (s : ℝ) (p w : Conf ι ν), M.massInner (p + s • w) (p + s • w) ≤
      M.massInner p p + 2 * s * M.massInner (p + s • w) w := by
    intro s p w
    have h1 := mul_nonneg (sq_nonneg s) (mInner_self_nonneg (M := M) w)
    simp only [mInner_add_left, mInner_add_right, mInner_smul_left, mInner_smul_right]
    rw [mInner_comm w p]
    linarith
  induction l with
  | nil =>
    intro q V s hF p w
    rw [stab_totalTime_nil]
    exact hfree s p w
  | cons a l ih =>
    intro q V s hF p w
    obtain ⟨hs, _, h3, h4, h5⟩ := hF
    have h6 := tangentMap_monotone l _ _ _ h5 (a.1.out (q + s • V) (p + s • w),
          a.1.out (q + s • V) w + a.1.kick (q + s • V) V (p + s • w))
    have h7 := mul_nonneg h5.pos.le (mInner_self_nonneg (M := M)
      (a.1.out (q + s • V) w + a.1.kick (q + s • V) V (p + s • w)))
    have h8 := kick_nonneg a.1 (q + s • V) V (p + s • w) h3.1 h4
    have h9 := ih _ _ _ h5 (a.1.out (q + s • V) (p + s • w))
      (a.1.out (q + s • V) w + a.1.kick (q + s • V) V (p + s • w))
    rw [← tangentMap_cons] at h6 h9
    simp only at h6
    rw [mInner_add_right (a.1.out (q + s • V) (p + s • w)), mInner_out _ _ _ _ h3.1] at h6
    rw [mInner_out _ _ _ _ h3.1] at h9
    have h10 := hfree s p w
    rw [totalTime_cons]
    have h11 : 0 ≤ s * (M.massInner (tangentMap q V s (a :: l) (p, w)).1
        (tangentMap q V s (a :: l) (p, w)).2 - M.massInner (p + s • w) w) :=
      mul_nonneg hs.le (by linarith)
    linarith

/-- Stable vectors are carried to stable vectors, and along a stable vector the pairing `⟨p, u⟩` of
the two components is nonpositive and nondecreasing, so that the spatial norm decreases at least
at the rate of the final pairing. -/
theorem StableVec.transport {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Ici 0) q v)
    (h0 : M.IsFree q 0) {p u : Conf ι ν} (h : M.StableVec q v p u) {t : ℝ}
    {A : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)} (hA : M.IsTangent q v t A) :
    M.StableVec (shift q t) (shift v t) (A (p, u)).1 (A (p, u)).2 ∧
    M.massInner (A (p, u)).1 (A (p, u)).2 ≤ 0 ∧
    M.massInner p u ≤ M.massInner (A (p, u)).1 (A (p, u)).2 ∧
    M.massInner (A (p, u)).1 (A (p, u)).1 ≤
      M.massInner p p + 2 * t * M.massInner (A (p, u)).1 (A (p, u)).2 := by
  have h1 := h.stab_map hreg h0 hA
  refine ⟨h1, h1.stab_pairing_nonpos (hreg.stab_shift hA.stab_pos.le)
    (hA.stab_free hreg h0).stab_shift,
    hA.stab_monotone p u, ?_⟩
  obtain ⟨s, l, h2, rfl, rfl⟩ := hA
  exact stab_norm_fst_le l _ _ _ h2 p u

/-! ### A time of small velocity -/

/-- If the squared norm of the velocity variation exceeds `c` at all times up to the end of a word,
then the pairing grows by more than `c` times the total time. -/
theorem stab_pairing_gain (c : ℝ) (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → ∀ p w : Conf ι ν,
    (∀ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows q V s' l' →
      totalTime s' l' ≤ totalTime s l →
      c < M.massInner (tangentMap q V s' l' (p, w)).2 (tangentMap q V s' l' (p, w)).2) →
    M.massInner p w + c * totalTime s l <
      M.massInner (tangentMap q V s l (p, w)).1 (tangentMap q V s l (p, w)).2 := by
  have hfree : ∀ (s : ℝ) (p w : Conf ι ν), 0 < s → c < M.massInner w w →
      M.massInner p w + c * s < M.massInner (p + s • w) w := by
    intro s p w hs h
    rw [mInner_add_left, mInner_smul_left]
    have := mul_lt_mul_of_pos_left h hs
    linarith
  induction l with
  | nil =>
    intro q V s hF p w H
    have h1 := H s [] hF le_rfl
    rw [stab_totalTime_nil]
    exact hfree s p w hF.1 h1
  | cons a l ih =>
    intro q V s hF p w H
    obtain ⟨hs, h1, h2, h3, h4⟩ := hF
    have h5 := h4.totalTime_pos
    rw [totalTime_cons] at H ⊢
    have h6 : c < M.massInner w w := by
      refine H (s / 2) [] ⟨half_pos hs, fun u hu => h1 u ⟨hu.1, by linarith [hu.2]⟩⟩ ?_
      rw [stab_totalTime_nil]; linarith
    have h7 := ih _ _ _ h4 (a.1.out (q + s • V) (p + s • w))
      (a.1.out (q + s • V) w + a.1.kick (q + s • V) V (p + s • w)) fun s' l' hF' hT' =>
        H s ((a.1, s') :: l') ⟨hs, h1, h2, h3, hF'⟩ (by rw [totalTime_cons]; simp only; linarith)
    rw [← tangentMap_cons, mInner_add_right (a.1.out (q + s • V) (p + s • w)),
      mInner_out _ _ _ _ h2.1] at h7
    have h8 := kick_nonneg a.1 (q + s • V) V (p + s • w) h2.1 h3
    have h9 := hfree s p w hs h6
    linarith

/-- In every interval `[t, 2 t]` there is a free time at which the velocity component of a given
stable vector is small. -/
theorem StableVec.exists_small_velocity {q v : ℝ → Conf ι ν}
    (hreg : M.IsURegularTrajectoryOn (Ici 0) q v) (h0 : M.IsFree q 0) {p u : Conf ι ν}
    (h : M.StableVec q v p u) {t : ℝ} (ht : 0 < t) :
    ∃ t' ∈ Icc t (2 * t), ∃ A, M.IsTangent q v t' A ∧
      t ^ 2 * M.massInner (A (p, u)).2 (A (p, u)).2 ≤ M.massInner p p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t₁, ht₁, hf₁⟩ := stab_exists_free_between hreg ht.le (show t < 11 / 10 * t by linarith)
  obtain ⟨t₂, ht₂, hf₂⟩ := stab_exists_free_between hreg (show 0 ≤ 19 / 10 * t by linarith)
    (show 19 / 10 * t < 2 * t by linarith)
  obtain ⟨A₁, hA₁⟩ := IsTangent.stab_exists hreg h0 (ht.trans ht₁.1) hf₁
  have hf₂' : M.IsFree (shift q t₁) (t₂ - t₁) := by
    unfold IsFree shift; rw [add_sub_cancel]; exact hf₂
  obtain ⟨A₂, hA₂⟩ := IsTangent.stab_exists (hreg.stab_shift hA₁.stab_pos.le) hf₁.stab_shift
    (show 0 < t₂ - t₁ by linarith [ht₁.2, ht₂.1]) hf₂'
  have h1 := (h.transport hreg h0 (hA₁.stab_comp hreg h0 hA₂)).2.1
  have h2 := (h.transport hreg h0 hA₁).2.2.2
  have h3 := mInner_self_nonneg (M := M) (A₁ (p, u)).1
  obtain ⟨s, l, h4, h5, rfl⟩ := hA₂
  set c := M.massInner p p / t ^ 2 with hc
  have hc0 : 0 ≤ c := div_nonneg (mInner_self_nonneg _) (sq_nonneg t)
  have hct : M.massInner p p = c * t ^ 2 := by rw [hc]; field_simp
  have h6 := stab_pairing_gain c l _ _ _ h4 (A₁ (p, u)).1 (A₁ (p, u)).2 fun s' l' hF' hT' => by
    have h7 : M.IsTangent (shift q t₁) (shift v t₁) (totalTime s' l') _ := ⟨s', l', hF', rfl, rfl⟩
    have h8 := hF'.totalTime_pos
    have h9 := hcon (t₁ + totalTime s' l')
      ⟨by linarith [ht₁.1], by linarith [ht₂.2]⟩ _ (hA₁.stab_comp hreg h0 h7)
    rw [hc, div_lt_iff₀' (pow_pos ht 2)]
    exact h9
  rw [h5] at h6
  simp only [LinearMap.comp_apply] at h1
  have h7 : M.massInner (A₁ (p, u)).1 (A₁ (p, u)).2 + c * (t₂ - t₁) < 0 := h6.trans_le h1
  have h8 := mul_pos_of_neg_of_neg h7 (show -(2 * t₁) < 0 by linarith [ht₁.1])
  have h9 : t ^ 2 ≤ 2 * t₁ * (t₂ - t₁) := by
    have h10 : t * (8 / 10 * t) ≤ t₁ * (t₂ - t₁) :=
      mul_le_mul ht₁.1.le (by linarith [ht₁.2, ht₂.1]) (by linarith) (by linarith [ht₁.1])
    nlinarith
  have h10 := mul_le_mul_of_nonneg_left h9 hc0
  nlinarith

end Model

end HardBallsBox
