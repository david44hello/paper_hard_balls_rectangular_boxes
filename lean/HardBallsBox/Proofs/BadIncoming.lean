-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.NonSimple
public import HardBallsBox.Proofs.WallBase
public import HardBallsBox.Proofs.PhaseNull
public import HardBallsBox.Proofs.UnfoldedNormals

/-!
# Almost every incoming singular state is good

At a tangency the only branch goes straight on. At a double contact the velocity is reflected
alternately in the two contacts. The reflections end after finitely many steps, because each of them
increases the component along a vector that points out of both cylinders by a multiple of the normal
velocity, while the energy is constant. Outside a null set the last velocity is not tangent to a
contact, so that it is a branch. A branch determines the incoming state by a smooth map; hence the
incoming states with a branch that is not sufficient form a null set.
-/

public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

namespace Badi

/-- A smooth map between finite dimensional spaces maps null sets of a Hausdorff measure to null
sets. -/
theorem badi_image_null {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] {f : E → F} (hf : ContDiff ℝ 1 f) {d : ℝ}
    (hd : 0 ≤ d) {A : Set E} (hA : μH[d] A = 0) : μH[d] (f '' A) = 0 := by
  have hsub : f '' A ⊆ ⋃ n : ℕ, f '' (A ∩ Metric.closedBall 0 n) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
    exact mem_iUnion.2 ⟨n, x, ⟨hx, by simpa using hn⟩, rfl⟩
  refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
  obtain ⟨K, hK⟩ := (hf.contDiffOn (s := Metric.closedBall (0 : E) n)).exists_lipschitzOnWith
    one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  have h := (hK.mono (inter_subset_right (s := A))).hausdorffMeasure_image_le hd
  rw [measure_mono_null inter_subset_left hA, mul_zero] at h
  exact le_antisymm h bot_le

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### Alternating reflections -/

/-- The contact of the reflection number `m + 1`. -/
@[expose] def badiX (c c' : M.Contact) (m : ℕ) : M.Contact := if Even m then c else c'

theorem badiX_cases (c c' : M.Contact) (m : ℕ) : badiX c c' m = c ∨ badiX c c' m = c' := by
  unfold badiX; split_ifs <;> simp

theorem badi_altOut_succ (c c' : M.Contact) (q V : Conf ι ν) (m : ℕ) :
    altOut c c' q V (m + 1) = (badiX c c' m).out q (altOut c c' q V m) := rfl

theorem badiX_active {c c' : M.Contact} {q : Conf ι ν} (hc : ‖c.rel q‖ = 2 * M.radius)
    (hc' : ‖c'.rel q‖ = 2 * M.radius) (m : ℕ) : ‖(badiX c c' m).rel q‖ = 2 * M.radius := by
  rcases badiX_cases c c' m with h | h <;> rw [h] <;> assumption

/-- The reflections in the opposite order. -/
@[expose] noncomputable def badiBack (c c' : M.Contact) :
    ℕ → Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν
  | 0, z => z
  | m + 1, z => badiBack c c' m (z.1, (badiX c c' m).out z.1 z.2)

theorem badiBack_altOut {c c' : M.Contact} {q : Conf ι ν} (hc : ‖c.rel q‖ = 2 * M.radius)
    (hc' : ‖c'.rel q‖ = 2 * M.radius) (V : Conf ι ν) (m : ℕ) :
    badiBack c c' m (q, altOut c c' q V m) = (q, V) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change badiBack c c' m (q, (badiX c c' m).out q (altOut c c' q V (m + 1))) = _
    rw [badi_altOut_succ, out_out _ _ _ (badiX_active hc hc' m), ih]

theorem badi_contDiff_out (c : M.Contact) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → Conf ι ν} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 fun x => c.out (f x) (g x) := by
  have h1 : ContDiff ℝ 1 fun x => c.rel (f x) := ((relL c.e).contDiff.comp hf).sub contDiff_const
  have h2 : ContDiff ℝ 1 fun x => c.e.relVel (g x) := (relL c.e).contDiff.comp hg
  have h3 : ContDiff ℝ 1 fun x => c.e.lift (c.rel (f x)) := (liftL c.e).contDiff.comp h1
  have h4 : (fun x => c.out (f x) (g x)) = fun x => g x -
      (2 / (2 * M.radius) ^ 2 * inner ℝ (c.rel (f x)) (c.e.relVel (g x))) •
        c.e.lift (c.rel (f x)) := by
    funext x; exact c.out_eq _ _
  rw [h4]
  exact hg.sub ((contDiff_const.mul (h1.inner ℝ h2)).smul h3)

theorem badi_contDiff_back (c c' : M.Contact) (m : ℕ) : ContDiff ℝ 1 (badiBack c c' m) := by
  induction m with
  | zero => exact contDiff_id
  | succ m ih =>
    exact ih.comp (contDiff_fst.prodMk (badi_contDiff_out _ contDiff_fst contDiff_snd))

theorem badi_contDiff_altOut (c c' : M.Contact) (m : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → Conf ι ν} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 fun x => altOut c c' (f x) (g x) m := by
  induction m with
  | zero => exact hg
  | succ m ih => exact badi_contDiff_out _ hf ih

theorem badi_altOut_mem (c c' : M.Contact) (q : Conf ι ν) {V : Conf ι ν} (hV : V ∈ M.velSpace)
    (m : ℕ) : altOut c c' q V m ∈ M.velSpace := by
  induction m with
  | zero => exact hV
  | succ m ih => exact out_mem _ _ ih

theorem badi_altOut_mInner {c c' : M.Contact} {q : Conf ι ν} (hc : ‖c.rel q‖ = 2 * M.radius)
    (hc' : ‖c'.rel q‖ = 2 * M.radius) (V : Conf ι ν) (m : ℕ) :
    M.massInner (altOut c c' q V m) (altOut c c' q V m) = M.massInner V V := by
  induction m with
  | zero => rfl
  | succ m ih => rw [badi_altOut_succ, mInner_out _ _ _ _ (badiX_active hc hc' m), ih]

/-- The normal vector of a contact, not normalized. -/
@[expose] noncomputable def badiN (c : M.Contact) (q : Conf ι ν) : Conf ι ν := c.e.lift (c.rel q)

theorem badi_mInner_N (c : M.Contact) (q w : Conf ι ν) :
    M.massInner w (badiN c q) = c.e.redMass * inner ℝ (c.rel q) (c.e.relVel w) := by
  rw [badiN, mInner_lift, real_inner_comm]

theorem badiN_ne {c : M.Contact} {q : Conf ι ν} (hc : ‖c.rel q‖ = 2 * M.radius) :
    badiN c q ≠ 0 := by
  intro h
  have h1 := relVel_lift c.e (c.rel q)
  rw [← badiN, h, map_zero] at h1
  rw [← h1, norm_zero] at hc
  have := M.radius_pos
  linarith

theorem badiN_mem (c : M.Contact) (q : Conf ι ν) : badiN c q ∈ M.velSpace :=
  normalSpace_le _ (lift_mem _ _)

/-- The reflections in the opposite order are adjoint to the reflections. -/
theorem badi_adjoint {c c' : M.Contact} {q : Conf ι ν} (hc : ‖c.rel q‖ = 2 * M.radius)
    (hc' : ‖c'.rel q‖ = 2 * M.radius) (m : ℕ) : ∀ W N : Conf ι ν,
    M.massInner (altOut c c' q W m) N = M.massInner W (badiBack c c' m (q, N)).2 := by
  induction m with
  | zero => intro W N; rfl
  | succ m ih =>
    intro W N
    have h := badiX_active hc hc' m
    rw [badi_altOut_succ]
    refine Eq.trans ?_ (ih W ((badiX c c' m).out q N))
    rw [← mInner_out (badiX c c' m) q (altOut c c' q W m) _ h, out_out _ _ _ h]

theorem badi_back_mem (c c' : M.Contact) (q : Conf ι ν) (m : ℕ) : ∀ {N : Conf ι ν},
    N ∈ M.velSpace → (badiBack c c' m (q, N)).2 ∈ M.velSpace := by
  induction m with
  | zero => intro N hN; exact hN
  | succ m ih => intro N hN; exact ih (out_mem _ _ hN)

theorem badi_back_mInner {c c' : M.Contact} {q : Conf ι ν} (hc : ‖c.rel q‖ = 2 * M.radius)
    (hc' : ‖c'.rel q‖ = 2 * M.radius) (m : ℕ) : ∀ N : Conf ι ν,
    M.massInner (badiBack c c' m (q, N)).2 (badiBack c c' m (q, N)).2 = M.massInner N N := by
  induction m with
  | zero => intro N; rfl
  | succ m ih =>
    intro N
    refine (ih ((badiX c c' m).out q N)).trans ?_
    exact mInner_out _ _ _ _ (badiX_active hc hc' m)

/-! ### Termination -/

/-- The derivative of a quadratic polynomial at zero. -/
theorem badi_hasDerivAt_quad (a b c : ℝ) :
    HasDerivAt (fun t : ℝ => a + t * b + t ^ 2 * c) b 0 := by
  have h1 : HasDerivAt (fun t : ℝ => a + t * b) (1 * b) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * c) (((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) * c) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).mul_const c
  exact (h1.fun_add h2).congr_deriv (by simp)

theorem badi_two_mInner_le (u w : Conf ι ν) :
    2 * M.massInner u w ≤ M.massInner u u + M.massInner w w := by
  have h := mInner_self_nonneg (M := M) (u - w)
  rw [mInner_sub_left, mInner_sub_right, mInner_sub_right, mInner_comm w u] at h
  linarith

/-- The alternating reflections in two contacts end after finitely many steps. -/
theorem badi_terminate {c c' : M.Contact} {q V w : Conf ι ν} (hc : ‖c.rel q‖ = 2 * M.radius)
    (hc' : ‖c'.rel q‖ = 2 * M.radius) (hw : 0 < inner ℝ (c.rel q) (c.e.relVel w))
    (hw' : 0 < inner ℝ (c'.rel q) (c'.e.relVel w))
    (h : ∀ k, inner ℝ ((badiX c c' k).rel q)
      ((badiX c c' k).e.relVel (altOut c c' q V k)) < 0) : False := by
  have hr := M.radius_pos
  set u : ℕ → Conf ι ν := altOut c c' q V with hu
  set κ : ℝ := 2 / (2 * M.radius) ^ 2 with hκ
  have hκ0 : 0 < κ := by positivity
  set a : ℕ → ℝ := fun k => -inner ℝ ((badiX c c' k).rel q) ((badiX c c' k).e.relVel (u k)) with ha
  have ha0 : ∀ k, 0 < a k := fun k => neg_pos.2 (h k)
  set L : ℕ → Conf ι ν := fun k => badiN (badiX c c' k) q with hL
  have hstep : ∀ k, u (k + 1) = u k + (κ * a k) • L k := by
    intro k
    rw [hu, badi_altOut_succ, Contact.out_eq, sub_eq_add_neg, ← neg_smul]
    simp only [ha, hL, badiN, hu, hκ, mul_neg]
  -- the component along `w` grows
  obtain ⟨δ, hδ, hδL⟩ : ∃ δ > 0, ∀ k, δ ≤ M.massInner (L k) w := by
    have h1 : 0 < M.massInner (badiN c q) w := by
      rw [mInner_comm, badi_mInner_N]; exact mul_pos (redMass_pos _) hw
    have h2 : 0 < M.massInner (badiN c' q) w := by
      rw [mInner_comm, badi_mInner_N]; exact mul_pos (redMass_pos _) hw'
    refine ⟨_, lt_min h1 h2, fun k => ?_⟩
    simp only [hL]
    rcases badiX_cases c c' k with h3 | h3 <;> rw [h3]
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hnorm : ∀ k, M.massInner (u k) (u k) = M.massInner V V := badi_altOut_mInner hc hc' V
  have hsum : ∀ n, ∑ k ∈ Finset.range n, κ * a k * δ ≤ M.massInner (u n) w - M.massInner V w := by
    intro n
    induction n with
    | zero => simp [hu, altOut]
    | succ n ih =>
      rw [Finset.sum_range_succ, hstep, mInner_add_left, mInner_smul_left]
      have := mul_le_mul_of_nonneg_left (hδL n) (mul_pos hκ0 (ha0 n)).le
      linarith
  have hsa' : Summable fun k => κ * a k * δ := by
    refine summable_of_sum_range_le (c := (M.massInner V V + M.massInner w w) / 2 - M.massInner V w)
      (fun k => (mul_pos (mul_pos hκ0 (ha0 k)) hδ).le) fun n => (hsum n).trans ?_
    have := badi_two_mInner_le (M := M) (u n) w
    rw [hnorm] at this
    linarith
  have hsa : Summable fun k => κ * a k := by
    have := hsa'.mul_right δ⁻¹
    refine this.congr fun k => ?_
    field_simp
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    have := (hsa.mul_left κ⁻¹).tendsto_atTop_zero
    refine this.congr fun k => ?_
    field_simp
  -- the velocities converge
  have hsv : Summable fun k => (κ * a k) • L k := by
    refine Summable.of_norm_bounded (hsa.mul_right (max ‖badiN c q‖ ‖badiN c' q‖)) fun k => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hκ0 (ha0 k))]
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos hκ0 (ha0 k)).le
    simp only [hL]
    rcases badiX_cases c c' k with h3 | h3 <;> rw [h3]
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hun : ∀ n, u n = V + ∑ k ∈ Finset.range n, (κ * a k) • L k := by
    intro n
    induction n with
    | zero => simp [hu, altOut]
    | succ n ih => rw [hstep, ih, Finset.sum_range_succ, add_assoc]
  obtain ⟨U, hU⟩ : ∃ U, Tendsto u atTop (𝓝 U) := by
    refine ⟨V + ∑' k, (κ * a k) • L k, ?_⟩
    refine (hsv.hasSum.tendsto_sum_nat.const_add V).congr fun n => (hun n).symm
  -- the limit is orthogonal to both normals
  have hpair : ∀ k, M.massInner (u k) (L k) = -(badiX c c' k).e.redMass * a k := by
    intro k
    simp only [hL, ha]
    rw [badi_mInner_N]; ring
  have horth : ∀ (d : M.Contact) (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      (∀ j, badiX c c' (φ j) = d) → M.massInner U (badiN d q) = 0 := by
    intro d φ hφ hd
    have h1 : Tendsto (fun j => M.massInner (u (φ j)) (badiN d q)) atTop
        (𝓝 (M.massInner U (badiN d q))) :=
      stab_tendsto_mInner (hU.comp hφ) tendsto_const_nhds
    have h2 : Tendsto (fun j => -d.e.redMass * a (φ j)) atTop (𝓝 (-d.e.redMass * 0)) :=
      (ha_lim.comp hφ).const_mul _
    rw [mul_zero] at h2
    refine tendsto_nhds_unique (h1.congr fun j => ?_) h2
    have h3 := hpair (φ j)
    simp only [hL, hd j] at h3
    exact h3
  have h1 : M.massInner U (badiN c q) = 0 := by
    refine horth c (fun j => 2 * j)
      (tendsto_atTop_mono (fun j => show j ≤ _ by omega) tendsto_id) fun j => ?_
    simp [badiX]
  have h2 : M.massInner U (badiN c' q) = 0 := by
    refine horth c' (fun j => 2 * j + 1)
      (tendsto_atTop_mono (fun j => show j ≤ _ by omega) tendsto_id) fun j => ?_
    have : ¬ Even (2 * j + 1) := by simp
    simp [badiX, this]
  have hUL : ∀ k, M.massInner U (L k) = 0 := by
    intro k
    simp only [hL]
    rcases badiX_cases c c' k with h3 | h3 <;> rw [h3] <;> assumption
  have hconst : ∀ k, M.massInner U (u k) = M.massInner U V := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [hstep, mInner_add_right, mInner_smul_right, hUL, ih]; ring
  have h3 : M.massInner U U = M.massInner U V :=
    tendsto_nhds_unique ((stab_tendsto_mInner tendsto_const_nhds hU).congr hconst)
      tendsto_const_nhds
  have h4 : M.massInner U U = M.massInner V V :=
    tendsto_nhds_unique ((stab_tendsto_mInner hU hU).congr hnorm) tendsto_const_nhds
  have h5 : V = U := by
    refine sub_eq_zero.1 (mInner_self_eq_zero (M := M).1 ?_)
    rw [mInner_sub_left, mInner_sub_right, mInner_sub_right, mInner_comm V U]
    linarith
  have h6 := hpair 0
  have h7 : u 0 = V := rfl
  rw [h7, h5, hUL] at h6
  have h8 := mul_pos (redMass_pos (badiX c c' 0).e) (ha0 0)
  linarith

/-- The first of the alternating reflections after which the velocity does not point into the next
contact. -/
theorem badi_exists_last {c c' : M.Contact} {q V w : Conf ι ν} (hc : ‖c.rel q‖ = 2 * M.radius)
    (hc' : ‖c'.rel q‖ = 2 * M.radius) (hw : 0 < inner ℝ (c.rel q) (c.e.relVel w))
    (hw' : 0 < inner ℝ (c'.rel q) (c'.e.relVel w)) (hV : inner ℝ (c.rel q) (c.e.relVel V) < 0) :
    ∃ m, 1 ≤ m ∧ (∀ k < m, inner ℝ ((badiX c c' k).rel q)
        ((badiX c c' k).e.relVel (altOut c c' q V k)) < 0) ∧
      0 ≤ inner ℝ ((badiX c c' m).rel q) ((badiX c c' m).e.relVel (altOut c c' q V m)) := by
  classical
  have h : ∃ m, 0 ≤ inner ℝ ((badiX c c' m).rel q)
      ((badiX c c' m).e.relVel (altOut c c' q V m)) := by
    by_contra hcon
    push Not at hcon
    exact badi_terminate hc hc' hw hw' hcon
  refine ⟨Nat.find h, ?_, fun k hk => not_le.1 (Nat.find_min h hk), Nat.find_spec h⟩
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  have h1 := Nat.find_spec h
  rw [h0] at h1
  have h2 : badiX c c' 0 = c := by simp [badiX]
  rw [h2] at h1
  exact absurd hV (not_lt.2 h1)

/-! ### The velocities that are tangent to a contact -/

variable (M) in
/-- The equations of the lifted states at which two contacts are active, the energy is `1/2` and the
velocity after `m` reflections is tangent to the next contact. -/
@[expose] noncomputable def badiF (j : M.Contact × M.Contact × ℕ) (x : M.LState) : ℝ × ℝ × ℝ × ℝ :=
  (‖j.1.rel x.1‖ ^ 2 - (2 * M.radius) ^ 2, ‖j.2.1.rel x.1‖ ^ 2 - (2 * M.radius) ^ 2,
    M.massInner x.2.1 x.2.1 - 1,
    inner ℝ ((badiX j.1 j.2.1 j.2.2).rel x.1)
      ((badiX j.1 j.2.1 j.2.2).e.relVel (altOut j.1 j.2.1 x.1 x.2.1 j.2.2)))

theorem badi_contDiff_val : ContDiff ℝ 1 fun x : M.LState => (x.2 : Conf ι ν) :=
  M.velSpace.subtypeL.contDiff.comp contDiff_snd

theorem badi_contDiff_mInner {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → Conf ι ν} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 fun x => M.massInner (f x) (g x) := by
  unfold massInner
  exact ContDiff.sum fun i _ => contDiff_const.mul
    ((contDiff_pi.1 hf i).inner ℝ (contDiff_pi.1 hg i))

theorem badi_contDiff_rel (c : M.Contact) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Conf ι ν} (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 fun x => c.rel (f x) :=
  ((relL c.e).contDiff.comp hf).sub contDiff_const

theorem badi_contDiff_F (j : M.Contact × M.Contact × ℕ) : ContDiff ℝ 1 (badiF M j) := by
  have h1 : ContDiff ℝ 1 fun x : M.LState => x.1 := contDiff_fst
  have h2 := badi_contDiff_val (M := M)
  refine ContDiff.prodMk (((badi_contDiff_rel _ h1).norm_sq ℝ).sub contDiff_const)
    (ContDiff.prodMk (((badi_contDiff_rel _ h1).norm_sq ℝ).sub contDiff_const)
      (ContDiff.prodMk ((badi_contDiff_mInner h2 h2).sub contDiff_const) ?_))
  exact (badi_contDiff_rel _ h1).inner ℝ
    ((relL (badiX j.1 j.2.1 j.2.2).e).contDiff.comp (badi_contDiff_altOut _ _ _ h1 h2))

/-- Two independent normals: the two normal components of a vector can be prescribed. -/
theorem badi_exists_normal {L₁ L₂ : Conf ι ν} (h : LinearIndependent ℝ ![L₁, L₂]) (a b : ℝ) :
    ∃ p : Conf ι ν, M.massInner p L₁ = a ∧ M.massInner p L₂ = b := by
  rw [LinearIndependent.pair_iff] at h
  have h1 : L₁ ≠ 0 := by
    intro h0
    have := h 1 0 (by simp [h0])
    exact one_ne_zero this.1
  have hG := mInner_self_pos (M := M) h1
  set G := M.massInner L₁ L₁ with hGdef
  set g := M.massInner L₁ L₂ with hg
  set L : Conf ι ν := L₂ - (g / G) • L₁ with hL
  have h2 : L ≠ 0 := by
    intro h0
    have := h (-(g / G)) 1 (by rw [one_smul, neg_smul, neg_add_eq_sub]; exact h0)
    exact one_ne_zero this.2
  have h3 : M.massInner L L₁ = 0 := by
    rw [hL, mInner_sub_left, mInner_smul_left, mInner_comm L₂ L₁, ← hg, ← hGdef]
    field_simp
    ring
  have h4 : M.massInner L L₂ = M.massInner L L := by
    conv_rhs => rw [hL, mInner_sub_right, ← hL, mInner_smul_right, h3]
    ring
  have hL0 := mInner_self_pos (M := M) h2
  refine ⟨(a / G) • L₁ + ((b - a / G * g) / M.massInner L L) • L, ?_, ?_⟩
  · rw [mInner_add_left, mInner_smul_left, mInner_smul_left, h3, ← hGdef]
    field_simp
    ring
  · rw [mInner_add_left, mInner_smul_left, mInner_smul_left, h4, ← hg]
    field_simp
    ring

/-- The equations are independent at a state with independent normals. -/
theorem badi_surjective {c c' : M.Contact} {m : ℕ} {x : M.LState}
    (hc : ‖c.rel x.1‖ = 2 * M.radius) (hc' : ‖c'.rel x.1‖ = 2 * M.radius)
    (hli : LinearIndependent ℝ ![c.e.lift (c.rel x.1), c'.e.lift (c'.rel x.1)])
    (hE : M.massInner x.2.1 x.2.1 = 1)
    (hg : inner ℝ ((badiX c c' m).rel x.1)
      ((badiX c c' m).e.relVel (altOut c c' x.1 x.2.1 m)) = 0) :
    Function.Surjective (fderiv ℝ (badiF M (c, c', m)) x) := by
  obtain ⟨q, V⟩ := x
  simp only at hc hc' hli hE hg
  set T := fderiv ℝ (badiF M (c, c', m)) (q, V) with hT
  have hd : HasFDerivAt (badiF M (c, c', m)) T (q, V) :=
    ((badi_contDiff_F (c, c', m)).differentiable one_ne_zero _).hasFDerivAt
  have hline : ∀ ξ : M.LState,
      HasDerivAt (fun t : ℝ => badiF M (c, c', m) ((q, V) + t • ξ)) (T ξ) 0 := fun ξ =>
    hd.hasLineDerivAt ξ
  set X := badiX c c' m with hX
  have hXa : ‖X.rel q‖ = 2 * M.radius := badiX_active hc hc' m
  set N : Conf ι ν := (badiBack c c' m (q, badiN X q)).2 with hN
  have hNm : N ∈ M.velSpace := badi_back_mem c c' q m (badiN_mem X q)
  have hNN : 0 < M.massInner N N := by
    rw [hN, badi_back_mInner hc hc']; exact mInner_self_pos (badiN_ne hXa)
  have hμ := redMass_pos X.e
  have hlast : ∀ W : Conf ι ν, inner ℝ (X.rel q) (X.e.relVel (altOut c c' q W m)) =
      X.e.redMass⁻¹ * M.massInner W N := by
    intro W
    have h1 := badi_mInner_N X q (altOut c c' q W m)
    rw [badi_adjoint hc hc', ← hN] at h1
    rw [h1]; field_simp
  have hVN : M.massInner V.1 N = 0 := by
    have h1 := hlast V.1
    rw [hg] at h1
    rcases mul_eq_zero.1 h1.symm with h2 | h2
    · exact absurd h2 (inv_ne_zero hμ.ne')
    · exact h2
  -- variations of the velocity
  have hvel : ∀ W : M.velSpace,
      T (0, W) = (0, 0, 2 * M.massInner V.1 W.1, X.e.redMass⁻¹ * M.massInner W.1 N) := by
    intro W
    refine (hline (0, W)).unique ?_
    have h1 : (fun t : ℝ => badiF M (c, c', m) ((q, V) + t • ((0, W) : M.LState))) = fun t =>
        (‖c.rel q‖ ^ 2 - (2 * M.radius) ^ 2, ‖c'.rel q‖ ^ 2 - (2 * M.radius) ^ 2,
          (M.massInner V.1 V.1 - 1) + t * (2 * M.massInner V.1 W.1) + t ^ 2 * M.massInner W.1 W.1,
          X.e.redMass⁻¹ * M.massInner V.1 N + t * (X.e.redMass⁻¹ * M.massInner W.1 N)) := by
      funext t
      have h2 : ((q, V) + t • ((0, W) : M.LState)) = (q, V + t • W) := by simp
      rw [h2]
      simp only [badiF]
      rw [← hX, hlast]
      simp only [Submodule.coe_add, Submodule.coe_smul, mInner_add_left, mInner_add_right,
        mInner_smul_left, mInner_smul_right, mInner_comm W.1 V.1]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)) <;> simp only <;> ring
    rw [h1]
    refine (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (HasDerivAt.prodMk ?_ ?_))
    · exact badi_hasDerivAt_quad _ _ _
    · simpa using badi_hasDerivAt_quad (X.e.redMass⁻¹ * M.massInner V.1 N)
        (X.e.redMass⁻¹ * M.massInner W.1 N) 0
  -- variations of the position
  have hpos : ∀ p : Conf ι ν, (T (p, 0)).1 = 2 * inner ℝ (c.rel q) (c.e.relVel p) ∧
      (T (p, 0)).2.1 = 2 * inner ℝ (c'.rel q) (c'.e.relVel p) ∧ (T (p, 0)).2.2.1 = 0 := by
    intro p
    have h0 := hline (p, 0)
    have h2 : ∀ t : ℝ, ((q, V) + t • ((p, 0) : M.LState)) = (q + t • p, V) := by
      intro t; simp
    have hsq : ∀ d : M.Contact, HasDerivAt (fun t : ℝ => ‖d.rel (q + t • p)‖ ^ 2 -
        (2 * M.radius) ^ 2) (2 * inner ℝ (d.rel q) (d.e.relVel p)) 0 := by
      intro d
      have h3 : (fun t : ℝ => ‖d.rel (q + t • p)‖ ^ 2 - (2 * M.radius) ^ 2) = fun t =>
          (‖d.rel q‖ ^ 2 - (2 * M.radius) ^ 2) + t * (2 * inner ℝ (d.rel q) (d.e.relVel p)) +
            t ^ 2 * ‖d.e.relVel p‖ ^ 2 := by
        funext t
        rw [d.rel_add_smul, norm_add_smul_sq]; ring
      rw [h3]
      exact badi_hasDerivAt_quad _ _ _
    have h1 : HasDerivAt (fun t : ℝ => (badiF M (c, c', m) ((q, V) + t • ((p, 0) : M.LState))).1)
        (T (p, 0)).1 0 :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0 h0
    have h3 : HasDerivAt (fun t : ℝ => (badiF M (c, c', m) ((q, V) + t • ((p, 0) : M.LState))).2.1)
        (T (p, 0)).2.1 0 :=
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt 0 h0
    have h4 : HasDerivAt (fun t : ℝ =>
        (badiF M (c, c', m) ((q, V) + t • ((p, 0) : M.LState))).2.2.1) (T (p, 0)).2.2.1 0 :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))).hasFDerivAt.comp_hasDerivAt 0 h0
    refine ⟨h1.unique ?_, h3.unique ?_, h4.unique ?_⟩
    · refine (hsq c).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp only [h2, badiF]
    · refine (hsq c').congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp only [h2, badiF]
    · refine (hasDerivAt_const (0 : ℝ) (M.massInner V.1 V.1 - 1)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => ?_)
      simp only [h2, badiF]
  rintro ⟨a, b, e, h⟩
  obtain ⟨p, hp1, hp2⟩ := badi_exists_normal (M := M) hli (c.e.redMass * (a / 2))
    (c'.e.redMass * (b / 2))
  have hp1' : inner ℝ (c.rel q) (c.e.relVel p) = a / 2 :=
    mul_left_cancel₀ (redMass_pos c.e).ne' ((badi_mInner_N c q p).symm.trans hp1)
  have hp2' : inner ℝ (c'.rel q) (c'.e.relVel p) = b / 2 :=
    mul_left_cancel₀ (redMass_pos c'.e).ne' ((badi_mInner_N c' q p).symm.trans hp2)
  obtain ⟨hT1, hT2, hT3⟩ := hpos p
  rw [hp1'] at hT1
  rw [hp2'] at hT2
  set s : ℝ := X.e.redMass * (h - (T (p, 0)).2.2.2) / M.massInner N N with hs
  set W : M.velSpace := (e / 2) • V + s • ⟨N, hNm⟩ with hW
  have hWv : W.1 = (e / 2) • V.1 + s • N := rfl
  have h5 := hvel W
  rw [hWv] at h5
  simp only [mInner_add_left, mInner_add_right, mInner_smul_left, mInner_smul_right, hVN, hE] at h5
  refine ⟨(p, W), ?_⟩
  have h6 : ((p, W) : M.LState) = (p, 0) + (0, W) := by simp
  rw [h6, map_add, h5]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only [Prod.fst_add, hT1]; ring
  · simp only [Prod.fst_add, Prod.snd_add, hT2]; ring
  · simp only [Prod.fst_add, Prod.snd_add, hT3]; ring
  · simp only [Prod.snd_add, hs]
    field_simp
    ring

variable (M) in
/-- The states at a double contact with independent normals such that some velocity of the
alternating reflections is tangent to the next contact. -/
@[expose] def badiTangent : Set (Conf ι ν × Conf ι ν) :=
  {z | z.2 ∈ M.velSpace ∧ M.massInner z.2 z.2 = 1 ∧ ∃ (c c' : M.Contact) (m : ℕ),
    ‖c.rel z.1‖ = 2 * M.radius ∧ ‖c'.rel z.1‖ = 2 * M.radius ∧
    LinearIndependent ℝ ![c.e.lift (c.rel z.1), c'.e.lift (c'.rel z.1)] ∧
    inner ℝ ((badiX c c' m).rel z.1)
      ((badiX c c' m).e.relVel (altOut c c' z.1 z.2 m)) = 0}

theorem badi_dim_nonneg (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) :
    0 ≤ (Module.finrank ℝ (Conf ι ν) + Module.finrank ℝ M.velSpace : ℝ) - 3 := by
  have h1 : Module.finrank ℝ (Conf ι ν) = Fintype.card ι * ν := by
    rw [Module.finrank_pi_fintype]; simp
  have h2 : 4 ≤ Module.finrank ℝ (Conf ι ν) := by rw [h1]; nlinarith
  have h3 : (4 : ℝ) ≤ Module.finrank ℝ (Conf ι ν) := by exact_mod_cast h2
  have h4 : (0 : ℝ) ≤ Module.finrank ℝ M.velSpace := Nat.cast_nonneg _
  linarith

theorem badi_tangent_null (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) :
    M.SectionNull (badiTangent M) := by
  have hd := badi_dim_nonneg (M := M) hν hN
  have := Brid.countable_contact M
  set A : Set M.LState := {x | (x.1, (x.2 : Conf ι ν)) ∈ badiTangent M} with hA
  have h1 : μH[(Module.finrank ℝ (Conf ι ν) + Module.finrank ℝ M.velSpace : ℝ) - 3] A = 0 := by
    refine hausdorff_null_of_submersions (f := badiF M) badi_contDiff_F ?_ ?_ hd
    · rintro ⟨q, V⟩ ⟨_, hE, c, c', m, hc, hc', hli, hg⟩
      refine ⟨(c, c', m), ?_, badi_surjective hc hc' hli hE hg⟩
      simp only at hE hc hc' hg
      simp only [badiF, hE, hc, hc', hg, sub_self]
      rfl
    · rw [Module.finrank_prod]
      simp only [Module.finrank_prod, Module.finrank_self]
      push_cast
      linarith
  have h2 : ContDiff ℝ 1 fun x : M.LState => (x.1, (x.2 : Conf ι ν)) :=
    contDiff_fst.prodMk badi_contDiff_val
  refine measure_mono_null ?_ (badi_image_null h2 hd h1)
  rintro ⟨q, V⟩ hz
  exact ⟨(q, ⟨V, hz.1⟩), hz, rfl⟩

/-! ### Branches -/

/-- A double contact has a branch when no velocity of the alternating reflections is tangent to a
contact. -/
theorem badi_exists_branch {z : Conf ι ν × Conf ι ν} (hM : M.Nondegenerate) (hz : M.UAdmissible z.1)
    (hV : z.2 ∈ M.velSpace) (hE : M.massInner z.2 z.2 = 1) (hS : M.SimpleSingular z.1 (-z.2))
    (hT : z ∉ badiTangent M) : ∃ V', M.IsBranch z.1 z.2 V' := by
  classical
  obtain ⟨q, V⟩ := z
  simp only at hz hV hE hS ⊢
  rcases id hS with ⟨c, hc, h0, hne⟩ | ⟨c₁, c₂, hne, hc₁, hc₂, hrest, hli, h1, h2⟩
  · rw [map_neg, inner_neg_right, neg_eq_zero] at h0
    rw [map_neg, neg_ne_zero] at hne
    exact ⟨V, Or.inl ⟨c, hc, h0, hne⟩, hS, Or.inl ⟨rfl, c, hc⟩⟩
  rw [map_neg, inner_neg_right, neg_pos] at h1 h2
  obtain ⟨w, hw⟩ := exists_unfolded_inward hM hz {c₁, c₂} (by
    intro c hc
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact hc₁
    · rw [Finset.mem_singleton.1 hc]; exact hc₂)
  obtain ⟨m, hm, hlt, hge⟩ := badi_exists_last hc₁ hc₂ (hw c₁ (by simp)) (hw c₂ (by simp)) h1
  have hpos : 0 < inner ℝ ((badiX c₁ c₂ m).rel q)
      ((badiX c₁ c₂ m).e.relVel (altOut c₁ c₂ q V m)) :=
    lt_of_le_of_ne hge fun h => hT ⟨hV, hE, c₁, c₂, m, hc₁, hc₂, hli, h.symm⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hprev : 0 < inner ℝ ((badiX c₁ c₂ k).rel q)
      ((badiX c₁ c₂ k).e.relVel (altOut c₁ c₂ q V (k + 1))) := by
    rw [badi_altOut_succ, Contact.inner_rel_out _ _ _ (badiX_active hc₁ hc₂ k)]
    exact neg_pos.2 (hlt k (Nat.lt_succ_self k))
  have hboth : 0 < inner ℝ (c₁.rel q) (c₁.e.relVel (altOut c₁ c₂ q V (k + 1))) ∧
      0 < inner ℝ (c₂.rel q) (c₂.e.relVel (altOut c₁ c₂ q V (k + 1))) := by
    by_cases hk : Even k
    · have e1 : badiX c₁ c₂ k = c₁ := by simp [badiX, hk]
      have e2 : badiX c₁ c₂ (k + 1) = c₂ := by
        have : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.2 hk
        simp [badiX, this]
      rw [e1] at hprev
      rw [e2] at hpos
      exact ⟨hprev, hpos⟩
    · have e1 : badiX c₁ c₂ k = c₂ := by simp [badiX, hk]
      have e2 : badiX c₁ c₂ (k + 1) = c₁ := by
        have : Even (k + 1) := by rw [Nat.even_add_one]; exact hk
        simp [badiX, this]
      rw [e1] at hprev
      rw [e2] at hpos
      exact ⟨hpos, hprev⟩
  exact ⟨altOut c₁ c₂ q V (k + 1),
    Or.inr ⟨c₁, c₂, hne, hc₁, hc₂, hrest, hli, hboth.1, hboth.2⟩, hS,
    Or.inr ⟨c₁, c₂, k + 1, hne, hc₁, hc₂, hm, rfl, hlt⟩⟩

/-- Without a tangent velocity in the alternating reflections both orders end in a simple outgoing
velocity. -/
theorem badi_noTangency {z : Conf ι ν × Conf ι ν} (hM : M.Nondegenerate) (hz : M.UAdmissible z.1)
    (hV : z.2 ∈ M.velSpace) (hE : M.massInner z.2 z.2 = 1) (hS : M.SimpleSingular z.1 (-z.2))
    (hT : z ∉ badiTangent M) : M.NoInternalTangency z.1 z.2 := by
  classical
  obtain ⟨q, V⟩ := z
  simp only at hz hV hE hS ⊢
  intro c c' hne hc hc'
  obtain ⟨hrest, hli, h1⟩ : (∀ d, d ≠ c → d ≠ c' → 2 * M.radius < ‖d.rel q‖) ∧
      LinearIndependent ℝ ![c.e.lift (c.rel q), c'.e.lift (c'.rel q)] ∧
      inner ℝ (c.rel q) (c.e.relVel V) < 0 := by
    rcases hS with ⟨d, hd, -, -⟩ | ⟨c₁, c₂, -, h1, h2, hrest, hli, g1, g2⟩
    · have hall : ∀ a : M.Contact, ‖a.rel q‖ = 2 * M.radius → a = d := fun a ha => by
        by_contra had
        exact (hd.2 a had).ne' ha
      exact absurd ((hall c hc).trans (hall c' hc').symm) hne
    rw [map_neg, inner_neg_right, neg_pos] at g1 g2
    have hall : ∀ a : M.Contact, ‖a.rel q‖ = 2 * M.radius → a = c₁ ∨ a = c₂ := fun a ha => by
      by_contra hcon
      push Not at hcon
      exact (hrest a hcon.1 hcon.2).ne' ha
    rcases hall c hc with rfl | rfl <;> rcases hall c' hc' with rfl | rfl
    · exact absurd rfl hne
    · exact ⟨hrest, hli, g1⟩
    · refine ⟨fun d hd hd' => hrest d hd' hd, ?_, g2⟩
      rw [LinearIndependent.pair_iff] at hli ⊢
      intro a b hab
      have := hli b a (by rw [add_comm]; exact hab)
      exact ⟨this.2, this.1⟩
    · exact absurd rfl hne
  obtain ⟨w, hw⟩ := exists_unfolded_inward hM hz {c, c'} (by
    intro d hd
    rcases Finset.mem_insert.1 hd with rfl | hd
    · exact hc
    · rw [Finset.mem_singleton.1 hd]; exact hc')
  obtain ⟨m, hm, hlt, hge⟩ := badi_exists_last hc hc' (hw c (by simp)) (hw c' (by simp)) h1
  have hpos : 0 < inner ℝ ((badiX c c' m).rel q)
      ((badiX c c' m).e.relVel (altOut c c' q V m)) :=
    lt_of_le_of_ne hge fun h => hT ⟨hV, hE, c, c', m, hc, hc', hli, h.symm⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hprev : 0 < inner ℝ ((badiX c c' k).rel q)
      ((badiX c c' k).e.relVel (altOut c c' q V (k + 1))) := by
    rw [badi_altOut_succ, Contact.inner_rel_out _ _ _ (badiX_active hc hc' k)]
    exact neg_pos.2 (hlt k (Nat.lt_succ_self k))
  have hboth : 0 < inner ℝ (c.rel q) (c.e.relVel (altOut c c' q V (k + 1))) ∧
      0 < inner ℝ (c'.rel q) (c'.e.relVel (altOut c c' q V (k + 1))) := by
    by_cases hk : Even k
    · have e1 : badiX c c' k = c := by simp [badiX, hk]
      have e2 : badiX c c' (k + 1) = c' := by
        have : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.2 hk
        simp [badiX, this]
      rw [e1] at hprev
      rw [e2] at hpos
      exact ⟨hprev, hpos⟩
    · have e1 : badiX c c' k = c' := by simp [badiX, hk]
      have e2 : badiX c c' (k + 1) = c := by
        have : Even (k + 1) := by rw [Nat.even_add_one]; exact hk
        simp [badiX, this]
      rw [e1] at hprev
      rw [e2] at hpos
      exact ⟨hpos, hprev⟩
  exact ⟨k + 1, hm, Or.inr ⟨c, c', hne, hc, hc', hrest, hli, hboth.1, hboth.2⟩, hlt⟩

/-- Almost every incoming singular state is good. -/
theorem bad_incoming_null (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate)
    (hA : M.Ansatz) : M.SectionNull {z ∈ M.incomingSingular | ¬ M.GoodIncoming z} := by
  have hd := badi_dim_nonneg (M := M) hν hN
  have := Brid.countable_contact M
  set A : Set (Conf ι ν × Conf ι ν) := {x ∈ M.outgoingSection | ¬ M.ForwardSufficient x} with hAdef
  have hsub : {z ∈ M.incomingSingular | ¬ M.GoodIncoming z} ⊆
      (M.incomingSingular \ M.incomingSection) ∪
        ({x ∈ M.incomingSection | ¬ M.BackwardSufficient x} ∪ (badiTangent M ∪ (A ∪
          ⋃ j : M.Contact × M.Contact × ℕ, badiBack j.1 j.2.1 j.2.2 '' A))) := by
    rintro z ⟨hz, hbad⟩
    by_cases hin : z ∈ M.incomingSection
    swap
    · exact Or.inl ⟨hz, hin⟩
    by_cases hB : M.BackwardSufficient z
    swap
    · exact Or.inr (Or.inl ⟨hin, hB⟩)
    by_cases hT : z ∈ badiTangent M
    · exact Or.inr (Or.inr (Or.inl hT))
    refine Or.inr (Or.inr (Or.inr ?_))
    obtain ⟨hV, hK, hadm, -, -⟩ := hz
    have hE : M.massInner z.2 z.2 = 1 := by
      unfold kinetic at hK; linarith
    have hex := badi_exists_branch hM hadm hV hE hin.2.2 hT
    have hbr : ∃ V', M.IsBranch z.1 z.2 V' ∧ ¬ M.ForwardSufficient (z.1, V') := by
      by_contra hcon
      push Not at hcon
      exact hbad ⟨hin, hB, hex, hcon, badi_noTangency hM hadm hV hE hin.2.2 hT⟩
    obtain ⟨V', ⟨hS, -, hV'⟩, hF⟩ := hbr
    rcases hV' with ⟨rfl, -⟩ | ⟨c, c', m, -, hc, hc', -, rfl, -⟩
    · exact Or.inl ⟨⟨hV, hK, hS⟩, hF⟩
    · refine Or.inr (mem_iUnion.2 ⟨(c, c', m), (z.1, altOut c c' z.1 z.2 m), ⟨⟨?_, ?_, hS⟩, hF⟩,
        badiBack_altOut hc hc' z.2 m⟩)
      · exact badi_altOut_mem c c' z.1 hV m
      · unfold kinetic at hK ⊢
        rw [badi_altOut_mInner hc hc', hK]
  refine measure_mono_null hsub (measure_union_null (nonsimple_null hν hN hM)
    (measure_union_null hA.2 (measure_union_null (badi_tangent_null hν hN)
      (measure_union_null hA.1 (measure_iUnion_null fun j => ?_)))))
  exact badi_image_null (badi_contDiff_back _ _ _) hd hA.1

end Badi

alias bad_incoming_null := Badi.bad_incoming_null

end Model

end HardBallsBox
